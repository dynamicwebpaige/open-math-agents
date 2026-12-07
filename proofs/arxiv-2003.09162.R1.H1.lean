-- Credit: @dynamicwebpaige

import OMAReductions.R_arxiv_2003_09162_R1

namespace OMA.P_arxiv_2003_09162_R1_H1

open OMA.S_arxiv_2003_09162 OMA.R_arxiv_2003_09162_R1
open scoped BigOperators

/-! ### Section 1: Net outflow and Tutte's ZMod k flow lifting theorem -/

private def net {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) (v : V) : ℤ :=
  ∑ e : E, ((if tail e = v then f e else 0) - (if head e = v then f e else 0))

private lemma net_eq_sub_filter {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) (v : V) :
    net tail head f v =
      (∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e) -
      (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) := by
  unfold net
  rw [Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter]

private lemma sum_net_subset {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) (S : Finset V) :
    ∑ v ∈ S, net tail head f v =
      ∑ e : E, ((if tail e ∈ S then f e else 0) - (if head e ∈ S then f e else 0)) := by
  unfold net
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq]

private lemma sum_net_univ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) :
    ∑ v : V, net tail head f v = 0 := by
  rw [sum_net_subset]
  simp

private lemma net_update {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (f : E → ℤ) (e0 : E) (c : ℤ) (v : V) :
    net tail head (Function.update f e0 c) v =
      net tail head f v +
      (c - f e0) * ((if tail e0 = v then 1 else 0) - (if head e0 = v then 1 else 0)) := by
  unfold net
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
    ← Finset.add_sum_erase (s := Finset.univ) (a := e0)
      (f := fun e => (if tail e = v then f e else 0) - (if head e = v then f e else 0))
      (Finset.mem_univ e0)]
  have hrest :
      (∑ e ∈ Finset.univ.erase e0,
        ((if tail e = v then Function.update f e0 c e else 0) -
         (if head e = v then Function.update f e0 c e else 0))) =
      ∑ e ∈ Finset.univ.erase e0,
        ((if tail e = v then f e else 0) - (if head e = v then f e else 0)) := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [hrest, Function.update_self]
  split_ifs <;> ring

private def Adm {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (k : ℕ) (f : E → ℤ) : Prop :=
  (∀ e, 0 < |f e| ∧ |f e| < k) ∧ ∀ v : V, (k : ℤ) ∣ net tail head f v

private def deviation {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) : ℕ :=
  ∑ v : V, (net tail head f v).natAbs

private def FlowStep {V E : Type} (tail head : E → V) (f : E → ℤ) (u w : V) : Prop :=
  ∃ e : E, (0 < f e ∧ tail e = u ∧ head e = w) ∨ (f e < 0 ∧ head e = u ∧ tail e = w)

private def WalkLen {V : Type} (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, w => u = w
  | n + 1, u, w => ∃ z, R u z ∧ WalkLen R n z w

private def pushVal (k : ℕ) (a : ℤ) : ℤ :=
  if 0 < a then a - k else a + k

private lemma pushVal_bounds {k : ℕ} {a : ℤ} (h : 0 < |a| ∧ |a| < k) :
    0 < |pushVal k a| ∧ |pushVal k a| < k := by
  unfold pushVal
  by_cases ha : 0 < a
  · rw [if_pos ha]
    have habs : |a| = a := abs_of_pos ha
    have hneg : a - (k : ℤ) < 0 := by omega
    rw [abs_of_neg hneg]
    omega
  · rw [if_neg ha]
    have hlt : a < 0 := by
      rcases lt_trichotomy a 0 with h1 | rfl | h1
      · exact h1
      · simp at h
      · exact absurd h1 ha
    have habs : |a| = -a := abs_of_neg hlt
    have hpos : 0 < a + (k : ℤ) := by omega
    rw [abs_of_pos hpos]
    omega

private lemma net_push {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (k : ℕ) (f : E → ℤ) (e0 : E) (x y : V)
    (h : (0 < f e0 ∧ tail e0 = x ∧ head e0 = y) ∨ (f e0 < 0 ∧ head e0 = x ∧ tail e0 = y))
    (v : V) :
    net tail head (Function.update f e0 (pushVal k (f e0))) v =
      net tail head f v + (if x = v then -(k : ℤ) else 0) + (if y = v then (k : ℤ) else 0) := by
  rw [net_update]
  rcases h with ⟨hpos, rfl, rfl⟩ | ⟨hneg, rfl, rfl⟩
  · rw [pushVal, if_pos hpos]
    split_ifs <;> ring
  · rw [pushVal, if_neg (by omega)]
    split_ifs <;> ring

private lemma adm_push {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (k : ℕ) (f : E → ℤ) (e0 : E) (x y : V)
    (h : (0 < f e0 ∧ tail e0 = x ∧ head e0 = y) ∨ (f e0 < 0 ∧ head e0 = x ∧ tail e0 = y))
    (hf : Adm tail head k f) :
    Adm tail head k (Function.update f e0 (pushVal k (f e0))) := by
  refine ⟨fun e => ?_, fun v => ?_⟩
  · by_cases he : e = e0
    · subst he
      rw [Function.update_self]
      exact pushVal_bounds (hf.1 e)
    · rw [Function.update_of_ne he]
      exact hf.1 e
  · rw [net_push tail head k f e0 x y h v]
    have h1 : (k : ℤ) ∣ net tail head f v := hf.2 v
    have h2 : (k : ℤ) ∣ (if x = v then -(k : ℤ) else 0) := by
      split_ifs
      · exact dvd_neg.mpr dvd_rfl
      · exact dvd_zero _
    have h3 : (k : ℤ) ∣ (if y = v then (k : ℤ) else 0) := by
      split_ifs
      · exact dvd_rfl
      · exact dvd_zero _
    exact dvd_add (dvd_add h1 h2) h3

private lemma int_le_of_dvd_pos {k : ℕ} {a : ℤ} (hd : (k : ℤ) ∣ a) (ha : 0 < a) :
    (k : ℤ) ≤ a := by
  obtain ⟨q, hq⟩ := hd
  have hqpos : 1 ≤ q := by nlinarith
  nlinarith

private lemma int_le_neg_of_dvd_neg {k : ℕ} {a : ℤ} (hd : (k : ℤ) ∣ a) (ha : a < 0) :
    a ≤ -(k : ℤ) := by
  have h := int_le_of_dvd_pos (dvd_neg.mpr hd) (by omega : 0 < -a)
  omega

private lemma deviation_split_two {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) {x y : V} (hxy : x ≠ y) :
    deviation tail head f =
      (net tail head f x).natAbs + (net tail head f y).natAbs +
      ∑ v ∈ (Finset.univ.erase x).erase y, (net tail head f v).natAbs := by
  unfold deviation
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  rw [← Finset.add_sum_erase _ _ hy]
  omega

private lemma deviation_push_neg {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) {k : ℕ} (hk : 0 < k) (f : E → ℤ) (e0 : E) {x y : V} (hxy : x ≠ y)
    (h : (0 < f e0 ∧ tail e0 = x ∧ head e0 = y) ∨ (f e0 < 0 ∧ head e0 = x ∧ tail e0 = y))
    (hf : Adm tail head k f) (hx : 0 < net tail head f x) (hy : net tail head f y < 0) :
    deviation tail head (Function.update f e0 (pushVal k (f e0))) < deviation tail head f := by
  set f' := Function.update f e0 (pushVal k (f e0))
  rw [deviation_split_two tail head f' hxy, deviation_split_two tail head f hxy]
  have hrest :
      (∑ v ∈ (Finset.univ.erase x).erase y, (net tail head f' v).natAbs) =
      ∑ v ∈ (Finset.univ.erase x).erase y, (net tail head f v).natAbs := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    have hvx : v ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    rw [net_push tail head k f e0 x y h v, if_neg hvx.symm, if_neg hvy.symm]
    simp
  have hnx : net tail head f' x = net tail head f x - k := by
    rw [net_push tail head k f e0 x y h x, if_pos rfl, if_neg hxy.symm]
    ring
  have hny : net tail head f' y = net tail head f y + k := by
    rw [net_push tail head k f e0 x y h y, if_neg hxy, if_pos rfl]
    ring
  have hkx : (k : ℤ) ≤ net tail head f x := int_le_of_dvd_pos (hf.2 x) hx
  have hky : net tail head f y ≤ -(k : ℤ) := int_le_neg_of_dvd_neg (hf.2 y) hy
  have hax : (net tail head f' x).natAbs + k = (net tail head f x).natAbs := by
    omega
  have hay : (net tail head f' y).natAbs + k = (net tail head f y).natAbs := by
    omega
  rw [hrest]
  omega

private lemma deviation_push_nonneg {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (tail head : E → V) (k : ℕ) (f : E → ℤ) (e0 : E) {x y : V} (hxy : x ≠ y)
    (h : (0 < f e0 ∧ tail e0 = x ∧ head e0 = y) ∨ (f e0 < 0 ∧ head e0 = x ∧ tail e0 = y))
    (hf : Adm tail head k f) (hx : 0 < net tail head f x) (hy : 0 ≤ net tail head f y) :
    deviation tail head (Function.update f e0 (pushVal k (f e0))) = deviation tail head f := by
  set f' := Function.update f e0 (pushVal k (f e0))
  rw [deviation_split_two tail head f' hxy, deviation_split_two tail head f hxy]
  have hrest :
      (∑ v ∈ (Finset.univ.erase x).erase y, (net tail head f' v).natAbs) =
      ∑ v ∈ (Finset.univ.erase x).erase y, (net tail head f v).natAbs := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    have hvx : v ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    rw [net_push tail head k f e0 x y h v, if_neg hvx.symm, if_neg hvy.symm]
    simp
  have hnx : net tail head f' x = net tail head f x - k := by
    rw [net_push tail head k f e0 x y h x, if_pos rfl, if_neg hxy.symm]
    ring
  have hny : net tail head f' y = net tail head f y + k := by
    rw [net_push tail head k f e0 x y h y, if_neg hxy, if_pos rfl]
    ring
  have hkx : (k : ℤ) ≤ net tail head f x := int_le_of_dvd_pos (hf.2 x) hx
  have hax : (net tail head f' x).natAbs + k = (net tail head f x).natAbs := by
    omega
  have hay : (net tail head f' y).natAbs = (net tail head f y).natAbs + k := by
    omega
  rw [hrest]
  omega

private lemma walk_survive_or_hit {V E : Type} [DecidableEq E]
    (tail head : E → V) (k : ℕ) (f : E → ℤ) (e0 : E) (x y : V)
    (h0 : (0 < f e0 ∧ tail e0 = x ∧ head e0 = y) ∨ (f e0 < 0 ∧ head e0 = x ∧ tail e0 = y)) :
    ∀ n u w, WalkLen (FlowStep tail head f) n u w →
      WalkLen (FlowStep tail head (Function.update f e0 (pushVal k (f e0)))) n u w ∨
      ∃ m ≤ n, WalkLen (FlowStep tail head f) m x w := by
  intro n
  induction n with
  | zero =>
    intro u w hw
    exact Or.inl hw
  | succ n ih =>
    intro u w ⟨z, ⟨e, he⟩, hrest⟩
    by_cases hee : e = e0
    · subst hee
      have hux : u = x := by
        rcases h0 with ⟨hp0, ht0, _⟩ | ⟨hn0, hh0, _⟩ <;>
        rcases he with ⟨hp, ht, _⟩ | ⟨hn, hh, _⟩
        · exact ht.symm.trans ht0
        · omega
        · omega
        · exact hh.symm.trans hh0
      subst hux
      exact Or.inr ⟨n + 1, le_rfl, ⟨z, ⟨e, he⟩, hrest⟩⟩
    · have hstep' : FlowStep tail head (Function.update f e0 (pushVal k (f e0))) u z := by
        refine ⟨e, ?_⟩
        rw [Function.update_of_ne hee]
        exact he
      rcases ih z w hrest with h' | ⟨m, hm, hw⟩
      · exact Or.inl ⟨z, hstep', h'⟩
      · exact Or.inr ⟨m, Nat.le_succ_of_le hm, hw⟩

private lemma exists_smaller_deviation_of_walk {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V) {k : ℕ} (hk : 0 < k) :
    ∀ n, ∀ (f : E → ℤ) (x x' : V),
      Adm tail head k f →
      0 < net tail head f x →
      net tail head f x' < 0 →
      WalkLen (FlowStep tail head f) n x x' →
      ∃ f', Adm tail head k f' ∧ deviation tail head f' < deviation tail head f := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f x x' hf hx hx' hw
    cases n with
    | zero =>
      dsimp [WalkLen] at hw
      subst hw
      omega
    | succ n =>
      rcases hw with ⟨y, ⟨e0, he0⟩, hrest⟩
      by_cases hxy : x = y
      · subst hxy
        exact ih n (Nat.lt_succ_self n) f x x' hf hx hx' hrest
      · rcases walk_survive_or_hit tail head k f e0 x y he0 n y x' hrest with hrest' | ⟨m, hm, hw'⟩
        · set f' := Function.update f e0 (pushVal k (f e0))
          have hf' : Adm tail head k f' := adm_push tail head k f e0 x y he0 hf
          by_cases hy : net tail head f y < 0
          · exact ⟨f', hf', deviation_push_neg tail head hk f e0 hxy he0 hf hx hy⟩
          · push Not at hy
            have hdev : deviation tail head f' = deviation tail head f :=
              deviation_push_nonneg tail head k f e0 hxy he0 hf hx hy
            have hy' : 0 < net tail head f' y := by
              rw [net_push tail head k f e0 x y he0 y, if_neg hxy, if_pos rfl]
              omega
            have hyx' : y ≠ x' := by
              intro hEq
              subst hEq
              omega
            have hxx' : x ≠ x' := by
              intro hEq
              subst hEq
              omega
            have hx'' : net tail head f' x' < 0 := by
              rw [net_push tail head k f e0 x y he0 x', if_neg hxx', if_neg hyx']
              omega
            obtain ⟨f'', hf'', hlt⟩ := ih n (Nat.lt_succ_self n) f' y x' hf' hy' hx'' hrest'
            exact ⟨f'', hf'', hdev ▸ hlt⟩
        · exact ih m (Nat.lt_succ_of_le hm) f x x' hf hx hx' hw'

private lemma reflTransGen_to_walkLen {V : Type} {R : V → V → Prop} {u w : V}
    (h : Relation.ReflTransGen R u w) : ∃ n, WalkLen R n u w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hab, hn⟩

private lemma exists_adm_zero_deviation {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V) {k : ℕ} (hk : 0 < k) :
    ∀ d, ∀ (f : E → ℤ), Adm tail head k f → deviation tail head f = d →
      ∃ f', Adm tail head k f' ∧ deviation tail head f' = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro f hf hd
    by_cases hd0 : d = 0
    · exact ⟨f, hf, hd.trans hd0⟩
    · have hpos_x : ∃ x : V, 0 < net tail head f x := by
        by_contra hno
        push Not at hno
        have hall0 : ∀ v : V, net tail head f v = 0 := by
          have hsum := sum_net_univ tail head f
          have hle : ∀ v ∈ (Finset.univ : Finset V), net tail head f v ≤ 0 := fun v _ => hno v
          intro v
          exact (Finset.sum_eq_zero_iff_of_nonpos hle).mp hsum v (Finset.mem_univ v)
        have hdev0 : deviation tail head f = 0 := by
          unfold deviation
          simp [hall0]
        exact hd0 (hd.symm.trans hdev0)
      obtain ⟨x, hx⟩ := hpos_x
      classical
      let R : Finset V := Finset.univ.filter (fun w => Relation.ReflTransGen (FlowStep tail head f) x w)
      have hxR : x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ x, Relation.ReflTransGen.refl⟩
      have hsumR : ∑ v ∈ R, net tail head f v ≤ 0 := by
        rw [sum_net_subset]
        refine Finset.sum_nonpos fun e _ => ?_
        by_cases ht : tail e ∈ R <;> by_cases hh : head e ∈ R
        · simp [ht, hh]
        · simp only [ht, hh, if_true, if_false, sub_zero]
          by_contra hpos
          push Not at hpos
          have hxt : Relation.ReflTransGen (FlowStep tail head f) x (tail e) :=
            (Finset.mem_filter.mp ht).2
          have hstep : FlowStep tail head f (tail e) (head e) :=
            ⟨e, Or.inl ⟨hpos, rfl, rfl⟩⟩
          exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hxt hstep⟩)
        · simp only [ht, hh, if_true, if_false, zero_sub, neg_nonpos]
          by_contra hneg
          push Not at hneg
          have hxh : Relation.ReflTransGen (FlowStep tail head f) x (head e) :=
            (Finset.mem_filter.mp hh).2
          have hstep : FlowStep tail head f (head e) (tail e) :=
            ⟨e, Or.inr ⟨hneg, rfl, rfl⟩⟩
          exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hxh hstep⟩)
        · simp [ht, hh]
      have hneg_x' : ∃ x' ∈ R, net tail head f x' < 0 := by
        by_contra hno
        push Not at hno
        have hle : net tail head f x ≤ ∑ v ∈ R, net tail head f v :=
          Finset.single_le_sum (fun v hv => hno v hv) hxR
        omega
      obtain ⟨x', hx'R, hx'⟩ := hneg_x'
      obtain ⟨n, hn⟩ := reflTransGen_to_walkLen (Finset.mem_filter.mp hx'R).2
      obtain ⟨f', hf', hlt⟩ := exists_smaller_deviation_of_walk tail head hk n f x x' hf hx hx' hn
      exact ih (deviation tail head f') (hd ▸ hlt) f' hf' rfl

private theorem exists_int_flow_of_zmod {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V) {k : ℕ} (hk : 2 ≤ k)
    (g : E → ZMod k) (hg_nz : ∀ e, g e ≠ 0)
    (hg_bal : ∀ v : V,
      (∑ e ∈ Finset.univ.filter (fun e => head e = v), g e) =
      ∑ e ∈ Finset.univ.filter (fun e => tail e = v), g e) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head k f := by
  have : NeZero k := ⟨by omega⟩
  let f0 : E → ℤ := fun e => ((g e).val : ℤ)
  have hf0_adm : Adm tail head k f0 := by
    refine ⟨fun e => ?_, fun v => ?_⟩
    · have hval_pos : 0 < (g e).val :=
        Nat.pos_of_ne_zero (fun h => hg_nz e ((ZMod.val_eq_zero (g e)).mp h))
      have hval_lt : (g e).val < k := ZMod.val_lt (g e)
      dsimp only [f0]
      rw [abs_of_pos (by omega)]
      exact ⟨by omega, by omega⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [net_eq_sub_filter]
      push_cast
      have hcast : ∀ e : E, (f0 e : ZMod k) = g e := fun e => by
        dsimp only [f0]
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      simp only [hcast]
      rw [hg_bal v, sub_self]
  obtain ⟨f', hf', hdev0⟩ := exists_adm_zero_deviation tail head (by omega)
    (deviation tail head f0) f0 hf0_adm rfl
  refine ⟨f', hf'.1, fun v => ?_⟩
  have hzero : (net tail head f' v).natAbs = 0 :=
    (Finset.sum_eq_zero_iff.mp hdev0) v (Finset.mem_univ v)
  have hnet0 : net tail head f' v = 0 := Int.natAbs_eq_zero.mp hzero
  rw [net_eq_sub_filter] at hnet0
  omega

/-! ### Section 2: Contraction zero-extension helpers -/

private def extendZero {E : Type} [DecidableEq E] (e₁ : E) (f : {x : E // x ≠ e₁} → ℤ) : E → ℤ :=
  fun e => if h : e = e₁ then 0 else f ⟨e, h⟩

private lemma sum_subtype_ne_eq {E : Type} [Fintype E] [DecidableEq E]
    (e₁ : E) (h : E → ℤ) (h0 : h e₁ = 0) :
    (∑ x : {x : E // x ≠ e₁}, h x.1) = ∑ e : E, h e := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₁), h0, zero_add]
  refine Finset.sum_bij (fun x _ => x.1)
    (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩)
    (fun x₁ _ x₂ _ hEq => Subtype.ext hEq)
    (fun e he => ⟨⟨e, (Finset.mem_erase.mp he).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

private lemma net_extendZero_of_ne {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (e₁ : E) (f : {x : E // x ≠ e₁} → ℤ)
    (hf : IsNowhereZeroFlow (fun x => merge tail head e₁ (tail x.1))
      (fun x => merge tail head e₁ (head x.1)) 3 f)
    {w : V} (hw1 : w ≠ tail e₁) (hw2 : w ≠ head e₁) :
    net tail head (extendZero e₁ f) w = 0 := by
  have hmerge : ∀ v : V, merge tail head e₁ v = w ↔ v = w := by
    intro v
    unfold merge
    split_ifs with hv
    · subst hv
      exact ⟨fun h => absurd h.symm hw1, fun h => absurd h.symm hw2⟩
    · rfl
  have hbal : net (fun x => merge tail head e₁ (tail x.1))
      (fun x => merge tail head e₁ (head x.1)) f w = 0 := by
    rw [net_eq_sub_filter, hf.2 w, sub_self]
  rw [← hbal]
  symm
  unfold net
  have hsub :
      (∑ x : {x : E // x ≠ e₁},
        ((if merge tail head e₁ (tail x.1) = w then f x else 0) -
         (if merge tail head e₁ (head x.1) = w then f x else 0))) =
      ∑ x : {x : E // x ≠ e₁},
        ((if tail x.1 = w then extendZero e₁ f x.1 else 0) -
         (if head x.1 = w then extendZero e₁ f x.1 else 0)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hmerge, extendZero, dif_neg x.2]
  rw [hsub]
  exact sum_subtype_ne_eq e₁
    (fun e => (if tail e = w then extendZero e₁ f e else 0) -
      (if head e = w then extendZero e₁ f e else 0))
    (by simp [extendZero])

private lemma net_extendZero_head {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (tail head : E → V) (hloop : ∀ e, tail e ≠ head e) (e₁ : E)
    (f : {x : E // x ≠ e₁} → ℤ)
    (hf : IsNowhereZeroFlow (fun x => merge tail head e₁ (tail x.1))
      (fun x => merge tail head e₁ (head x.1)) 3 f) :
    net tail head (extendZero e₁ f) (head e₁) = - net tail head (extendZero e₁ f) (tail e₁) := by
  have hsum := sum_net_univ tail head (extendZero e₁ f)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (tail e₁))] at hsum
  have hmem : head e₁ ∈ Finset.univ.erase (tail e₁) :=
    Finset.mem_erase.mpr ⟨(hloop e₁).symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem] at hsum
  have hrest :
      ∑ w ∈ (Finset.univ.erase (tail e₁)).erase (head e₁), net tail head (extendZero e₁ f) w = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    have hw2 : w ≠ head e₁ := (Finset.mem_erase.mp hw).1
    have hw1 : w ≠ tail e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    exact net_extendZero_of_ne tail head e₁ f hf hw1 hw2
  rw [hrest, add_zero] at hsum
  omega

/-! ### Section 3: Theorem 1 — No parallel edges -/

private lemma zmod3_eq_add_nonzero (s : ZMod 3) :
    ∃ a b : ZMod 3, a ≠ 0 ∧ b ≠ 0 ∧ a + b = s := by
  fin_cases s
  · exact ⟨1, 2, by decide, by decide, rfl⟩
  · exact ⟨2, 2, by decide, by decide, rfl⟩
  · exact ⟨1, 1, by decide, by decide, rfl⟩

private lemma int_cast_zmod3_ne_zero {z : ℤ} (h1 : 0 < |z|) (h2 : |z| < 3) :
    (z : ZMod 3) ≠ 0 := by
  intro hz
  have hd : (3 : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp hz
  obtain ⟨q, hq⟩ := hd
  have hq0 : q ≠ 0 := by
    intro h0
    subst h0
    rw [hq] at h1
    simp at h1
  have hge : 3 ≤ |z| := by
    rw [hq, abs_mul]
    have hq1 : 1 ≤ |q| := Int.one_le_abs hq0
    have h3 : |(3 : ℤ)| = 3 := by norm_num
    rw [h3]
    omega
  omega

private def netZMod3 {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (g : E → ZMod 3) (v : V) : ZMod 3 :=
  ∑ e : E, ((if tail e = v then g e else 0) - (if head e = v then g e else 0))

private lemma netZMod3_update {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (g : E → ZMod 3) (e0 : E) (c : ZMod 3) (v : V) :
    netZMod3 tail head (Function.update g e0 c) v =
      netZMod3 tail head g v +
      (c - g e0) * ((if tail e0 = v then 1 else 0) - (if head e0 = v then 1 else 0)) := by
  unfold netZMod3
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
    ← Finset.add_sum_erase (s := Finset.univ) (a := e0)
      (f := fun e => (if tail e = v then g e else 0) - (if head e = v then g e else 0))
      (Finset.mem_univ e0)]
  have hrest :
      (∑ e ∈ Finset.univ.erase e0,
        ((if tail e = v then Function.update g e0 c e else 0) -
         (if head e = v then Function.update g e0 c e else 0))) =
      ∑ e ∈ Finset.univ.erase e0,
        ((if tail e = v then g e else 0) - (if head e = v then g e else 0)) := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [hrest, Function.update_self]
  split_ifs <;> ring

private lemma no_parallel_edges {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V)
    (hloop : ∀ e, tail e ≠ head e) (hcrit : IsThreeFlowCritical tail head) :
    ∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ¬ ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂)) := by
  intro e₁ e₂ hne hpar
  obtain ⟨f, hf⟩ := hcrit.2.2 e₁
  let f0 : E → ℤ := extendZero e₁ f
  let f1 : E → ℤ := Function.update f0 e₂ 0
  have hf1_e1 : f1 e₁ = 0 := by
    dsimp only [f1, f0]
    rw [Function.update_of_ne hne, extendZero, dif_pos rfl]
  have hf1_e2 : f1 e₂ = 0 := by
    dsimp only [f1]
    rw [Function.update_self]
  have hnet_other : ∀ w : V, w ≠ tail e₁ → w ≠ head e₁ → net tail head f1 w = 0 := by
    intro w hw1 hw2
    dsimp only [f1]
    rw [net_update, net_extendZero_of_ne tail head e₁ f hf hw1 hw2]
    rcases hpar with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rw [← ht, ← hh, if_neg hw1.symm, if_neg hw2.symm]
      simp
    · rw [← hh, ← ht, if_neg hw2.symm, if_neg hw1.symm]
      simp
  have hnet_head : net tail head f1 (head e₁) = - net tail head f1 (tail e₁) := by
    have hsum := sum_net_univ tail head f1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (tail e₁))] at hsum
    have hmem : head e₁ ∈ Finset.univ.erase (tail e₁) :=
      Finset.mem_erase.mpr ⟨(hloop e₁).symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem] at hsum
    have hrest :
        ∑ w ∈ (Finset.univ.erase (tail e₁)).erase (head e₁), net tail head f1 w = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have hw2 : w ≠ head e₁ := (Finset.mem_erase.mp hw).1
      have hw1 : w ≠ tail e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      exact hnet_other w hw1 hw2
    rw [hrest, add_zero] at hsum
    omega
  obtain ⟨a, b, ha, hb, hab⟩ := zmod3_eq_add_nonzero (-(net tail head f1 (tail e₁) : ZMod 3))
  let b' : ZMod 3 := if tail e₂ = tail e₁ then b else -b
  let g0 : E → ZMod 3 := fun e => (f1 e : ZMod 3)
  let g1 : E → ZMod 3 := Function.update g0 e₁ a
  let g : E → ZMod 3 := Function.update g1 e₂ b'
  have hg_nz : ∀ e : E, g e ≠ 0 := by
    intro e
    by_cases he2 : e = e₂
    · subst he2
      dsimp only [g, b']
      rw [Function.update_self]
      split_ifs
      · exact hb
      · exact neg_ne_zero.mpr hb
    · dsimp only [g]
      rw [Function.update_of_ne he2]
      by_cases he1 : e = e₁
      · subst he1
        dsimp only [g1]
        rw [Function.update_self]
        exact ha
      · dsimp only [g1, g0, f1, f0]
        rw [Function.update_of_ne he1, Function.update_of_ne he2, extendZero, dif_neg he1]
        have hbnd := hf.1 ⟨e, he1⟩
        exact int_cast_zmod3_ne_zero hbnd.1 (by exact_mod_cast hbnd.2)
  have hnet_g0 : ∀ w : V, netZMod3 tail head g0 w = (net tail head f1 w : ZMod 3) := by
    intro w
    unfold netZMod3 net
    simp [g0]
  have hg0_e1 : g0 e₁ = 0 := by simp [g0, hf1_e1]
  have hg1_e2 : g1 e₂ = 0 := by
    dsimp only [g1, g0]
    rw [Function.update_of_ne hne.symm, hf1_e2]
    simp
  have hg_bal : ∀ w : V,
      (∑ e ∈ Finset.univ.filter (fun e => head e = w), g e) =
      ∑ e ∈ Finset.univ.filter (fun e => tail e = w), g e := by
    intro w
    have hnet0 : netZMod3 tail head g w = 0 := by
      dsimp only [g]
      rw [netZMod3_update, hg1_e2, sub_zero]
      dsimp only [g1]
      rw [netZMod3_update, hg0_e1, sub_zero, hnet_g0]
      by_cases hw1 : w = tail e₁
      · subst hw1
        have hne_th : tail e₁ ≠ head e₁ := hloop e₁
        rw [if_pos rfl, if_neg hne_th.symm]
        rcases hpar with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · have hb' : b' = b := by dsimp only [b']; rw [if_pos ht.symm]
          rw [hb', ← ht, ← hh, if_pos rfl, if_neg hne_th.symm]
          linear_combination hab
        · have hb' : b' = -b := by
            dsimp only [b']
            rw [if_neg (by rw [← hh]; exact hne_th.symm)]
          rw [hb', ← hh, ← ht, if_neg hne_th.symm, if_pos rfl]
          linear_combination hab
      · by_cases hw2 : w = head e₁
        · subst hw2
          have hne_th : tail e₁ ≠ head e₁ := hloop e₁
          rw [hnet_head, Int.cast_neg, if_neg hne_th, if_pos rfl]
          rcases hpar with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · have hb' : b' = b := by dsimp only [b']; rw [if_pos ht.symm]
            rw [hb', ← ht, ← hh, if_neg hne_th, if_pos rfl]
            linear_combination -hab
          · have hb' : b' = -b := by
              dsimp only [b']
              rw [if_neg (by rw [← hh]; exact hne_th.symm)]
            rw [hb', ← hh, ← ht, if_pos rfl, if_neg hne_th]
            linear_combination -hab
        · rw [hnet_other w hw1 hw2, Int.cast_zero, if_neg (Ne.symm hw1), if_neg (Ne.symm hw2)]
          rcases hpar with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · rw [← ht, ← hh, if_neg (Ne.symm hw1), if_neg (Ne.symm hw2)]
            simp
          · rw [← hh, ← ht, if_neg (Ne.symm hw2), if_neg (Ne.symm hw1)]
            simp
    unfold netZMod3 at hnet0
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hnet0
    exact (sub_eq_zero.mp hnet0).symm
  exact hcrit.2.1 (exists_int_flow_of_zmod tail head (by norm_num) g hg_nz hg_bal)

/-! ### Section 4: Theorem 2 — No 1-edge-cuts or 2-edge-cuts -/

private def cutEdges {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e : E => (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S))

private lemma cutEdges_compl {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset V) :
    cutEdges tail head (Finset.univ \ S) = cutEdges tail head S := by
  ext e
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  tauto

private lemma no_one_edge_cut {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (hbridge : Bridgeless tail head) (S : Finset V) :
    (cutEdges tail head S).card ≠ 1 := by
  intro hcard
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have he_mem : e ∈ cutEdges tail head S := by rw [he]; exact Finset.mem_singleton_self e
  have hcross : (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S) :=
    (Finset.mem_filter.mp he_mem).2
  have hreach := hbridge e
  have hsame : ∀ a b, Relation.ReflTransGen (AdjAvoiding tail head {e}) a b → (a ∈ S ↔ b ∈ S) := by
    intro a b hr
    induction hr with
    | refl => exact Iff.rfl
    | @tail b c _ hstep ih =>
      obtain ⟨e', he'_not, hdir⟩ := hstep
      have he'_ne : e' ≠ e := by
        simpa [Finset.mem_singleton] using he'_not
      have he'_not_cut : e' ∉ cutEdges tail head S := by
        rw [he, Finset.mem_singleton]
        exact he'_ne
      have he'_iff : tail e' ∈ S ↔ head e' ∈ S := by
        have hnot := (Finset.mem_filter.not.mp he'_not_cut)
        simp only [Finset.mem_univ, true_and] at hnot
        tauto
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.trans he'_iff
      · exact ih.trans he'_iff.symm
  have hth : tail e ∈ S ↔ head e ∈ S := hsame (tail e) (head e) hreach
  tauto

private lemma no_two_edge_cut_aux {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V)
    (hloop : ∀ e, tail e ≠ head e) (hcrit : IsThreeFlowCritical tail head)
    (S : Finset V) (e₁ e₂ : E) (hne : e₁ ≠ e₂)
    (hcut : cutEdges tail head S = {e₁, e₂})
    (hu : tail e₁ ∈ S) (hv : head e₁ ∉ S) : False := by
  obtain ⟨f, hf⟩ := hcrit.2.2 e₁
  let f0 : E → ℤ := extendZero e₁ f
  have hsum_lhs : ∑ w ∈ S, net tail head f0 w = net tail head f0 (tail e₁) := by
    refine Finset.sum_eq_single (tail e₁) (fun w hw hwne => ?_) (fun h => absurd hu h)
    have hwv : w ≠ head e₁ := fun hEq => hv (hEq ▸ hw)
    exact net_extendZero_of_ne tail head e₁ f hf hwne hwv
  have hsum_rhs :
      ∑ w ∈ S, net tail head f0 w =
        (if tail e₂ ∈ S then f0 e₂ else 0) - (if head e₂ ∈ S then f0 e₂ else 0) := by
    rw [sum_net_subset]
    refine Finset.sum_eq_single e₂ (fun e _ he2 => ?_) (fun h => absurd (Finset.mem_univ e₂) h)
    by_cases he1 : e = e₁
    · subst he1
      simp [f0, extendZero]
    · have he_not : e ∉ cutEdges tail head S := by
        rw [hcut, Finset.mem_insert, Finset.mem_singleton]
        push Not
        exact ⟨he1, he2⟩
      have hnot := Finset.mem_filter.not.mp he_not
      simp only [Finset.mem_univ, true_and] at hnot
      by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;> simp [ht, hh] at hnot ⊢
  have hnet_u : net tail head f0 (tail e₁) =
      (if tail e₂ ∈ S then f0 e₂ else 0) - (if head e₂ ∈ S then f0 e₂ else 0) :=
    hsum_lhs.symm.trans hsum_rhs
  have he2_mem : e₂ ∈ cutEdges tail head S := by
    rw [hcut]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
  have he2_cross : (tail e₂ ∈ S ∧ head e₂ ∉ S) ∨ (tail e₂ ∉ S ∧ head e₂ ∈ S) :=
    (Finset.mem_filter.mp he2_mem).2
  let c : ℤ := - net tail head f0 (tail e₁)
  have hc_abs : |c| = |f ⟨e₂, Ne.symm hne⟩| := by
    have hf0_e2 : f0 e₂ = f ⟨e₂, Ne.symm hne⟩ := by
      dsimp only [f0, extendZero]
      rw [dif_neg (Ne.symm hne)]
    dsimp only [c]
    rw [abs_neg, hnet_u]
    rcases he2_cross with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · simp [ht, hh, hf0_e2]
    · simp [ht, hh, hf0_e2]
  have hc_bnd : 0 < |c| ∧ |c| < (3 : ℕ) := by
    rw [hc_abs]
    exact hf.1 ⟨e₂, Ne.symm hne⟩
  let g : E → ℤ := Function.update f0 e₁ c
  have hg_flow : IsNowhereZeroFlow tail head 3 g := by
    refine ⟨fun e => ?_, fun w => ?_⟩
    · by_cases he1 : e = e₁
      · subst he1
        dsimp only [g]
        rw [Function.update_self]
        exact hc_bnd
      · dsimp only [g, f0]
        rw [Function.update_of_ne he1, extendZero, dif_neg he1]
        exact hf.1 ⟨e, he1⟩
    · have hnet0 : net tail head g w = 0 := by
        dsimp only [g]
        rw [net_update]
        have hf0_e1 : f0 e₁ = 0 := by simp [f0, extendZero]
        rw [hf0_e1, sub_zero]
        by_cases hw1 : w = tail e₁
        · subst hw1
          rw [if_pos rfl, if_neg (hloop e₁).symm]
          dsimp only [c]
          ring
        · by_cases hw2 : w = head e₁
          · subst hw2
            rw [net_extendZero_head tail head hloop e₁ f hf, if_neg (hloop e₁), if_pos rfl]
            dsimp only [c]
            ring
          · rw [net_extendZero_of_ne tail head e₁ f hf hw1 hw2,
              if_neg (Ne.symm hw1), if_neg (Ne.symm hw2)]
            ring
      rw [net_eq_sub_filter] at hnet0
      omega
  exact hcrit.2.1 ⟨g, hg_flow⟩

private lemma no_small_edge_cut {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V)
    (hloop : ∀ e, tail e ≠ head e) (hcrit : IsThreeFlowCritical tail head) :
    ∀ S : Finset V,
      (cutEdges tail head S).card = 0 ∨ 3 ≤ (cutEdges tail head S).card := by
  intro S
  have hne1 : (cutEdges tail head S).card ≠ 1 := no_one_edge_cut tail head hcrit.1 S
  have hne2 : (cutEdges tail head S).card ≠ 2 := by
    intro hcard2
    obtain ⟨e₁, e₂, hne, hcut⟩ := Finset.card_eq_two.mp hcard2
    have he1_mem : e₁ ∈ cutEdges tail head S := by rw [hcut]; exact Finset.mem_insert_self _ _
    rcases (Finset.mem_filter.mp he1_mem).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact no_two_edge_cut_aux tail head hloop hcrit S e₁ e₂ hne hcut hu hv
    · have hcut' : cutEdges tail head (Finset.univ \ S) = {e₁, e₂} := by
        rw [cutEdges_compl, hcut]
      have hu' : tail e₁ ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
      have hv' : head e₁ ∉ Finset.univ \ S := fun h => (Finset.mem_sdiff.mp h).2 hv
      exact no_two_edge_cut_aux tail head hloop hcrit (Finset.univ \ S) e₁ e₂ hne hcut' hu' hv'
  omega

/-! ### Section 5: Theorem 3 — Non-Eulerian -/

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : y = x := by
  revert x y h
  decide

private lemma exists_odd_degree {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V)
    (hloop : ∀ e, tail e ≠ head e) (hcrit : IsThreeFlowCritical tail head) :
    ∃ v : V, Odd ((Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)).card) := by
  by_contra hno
  push Not at hno
  have heven : ∀ v : V, Even ((Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)).card) :=
    fun v => Nat.not_odd_iff_even.mp (hno v)
  let g : E → ZMod 2 := fun _ => 1
  have hg_nz : ∀ e : E, g e ≠ 0 := fun _ => by decide
  have hg_bal : ∀ v : V,
      (∑ e ∈ Finset.univ.filter (fun e => head e = v), g e) =
      ∑ e ∈ Finset.univ.filter (fun e => tail e = v), g e := by
    intro v
    set A : Finset E := Finset.univ.filter (fun e => tail e = v)
    set B : Finset E := Finset.univ.filter (fun e => head e = v)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro e heA heB
      have ht : tail e = v := (Finset.mem_filter.mp heA).2
      have hh : head e = v := (Finset.mem_filter.mp heB).2
      exact hloop e (ht.trans hh.symm)
    have hunion : A ∪ B = Finset.univ.filter (fun e : E => tail e = v ∨ head e = v) := by
      ext e
      simp [A, B]
    have hcard : A.card + B.card =
        (Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    obtain ⟨m, hm⟩ := heven v
    have hsum2 : (A.card : ZMod 2) + (B.card : ZMod 2) = 0 := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [← Nat.cast_add, hcard, hm, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]
    have heq : (B.card : ZMod 2) = (A.card : ZMod 2) := zmod2_eq_of_add_eq_zero hsum2
    simpa [g, A, B] using heq
  obtain ⟨f, hf⟩ := exists_int_flow_of_zmod tail head (by norm_num) g hg_nz hg_bal
  have hf3 : IsNowhereZeroFlow tail head 3 f :=
    ⟨fun e => ⟨(hf.1 e).1, lt_trans (hf.1 e).2 (by norm_num)⟩, hf.2⟩
  exact hcrit.2.1 ⟨f, hf3⟩

/-! ### Section 6: Theorem 4 — Non-complete -/

private def IsCompleteZMod3Flow {n : ℕ} (A : Fin n → Fin n → ZMod 3) : Prop :=
  (∀ i, A i i = 0) ∧
  (∀ i j, A j i = - A i j) ∧
  (∀ i j, i ≠ j → A i j ≠ 0) ∧
  (∀ i, ∑ j : Fin n, A i j = 0)

private def A6 (i j : Fin 6) : ZMod 3 :=
  if i = j then 0
  else if i.val < 3 ∧ j.val < 3 then
    if (j.val + 3 - i.val) % 3 = 1 then 1 else 2
  else if 3 ≤ i.val ∧ 3 ≤ j.val then
    if (j.val + 3 - i.val) % 3 = 1 then 1 else 2
  else if i.val < 3 then 1
  else 2

private lemma A6_isCompleteZMod3Flow : IsCompleteZMod3Flow A6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private lemma exists_nonzero_vec_nonzero_sum (n : ℕ) (hn : 0 < n) :
    ∃ c : Fin n → ZMod 3, (∀ i, c i ≠ 0) ∧ (∑ i : Fin n, c i) ≠ 0 := by
  by_cases hdiv : (n : ZMod 3) = 0
  · let z0 : Fin n := ⟨0, hn⟩
    let c : Fin n → ZMod 3 := fun i => if i = z0 then 2 else 1
    refine ⟨c, fun i => ?_, ?_⟩
    · dsimp only [c]
      split_ifs <;> decide
    · have hdecomp : ∀ i : Fin n, c i = 1 + (if i = z0 then (1 : ZMod 3) else 0) := by
        intro i
        dsimp only [c]
        split_ifs <;> decide
      have hsum : (∑ i : Fin n, c i) = 1 := by
        simp_rw [hdecomp]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, hdiv, zero_add]
        simp
      rw [hsum]
      decide
  · refine ⟨fun _ => 1, fun _ => one_ne_zero, ?_⟩
    simpa using hdiv

private def stepMatrix {n : ℕ} (A : Fin n → Fin n → ZMod 3) (c : Fin n → ZMod 3)
    (i j : Fin (n + 2)) : ZMod 3 :=
  let S : ZMod 3 := ∑ k : Fin n, c k
  if hi : i.val < n then
    if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
    else if j.val = n then - c ⟨i.val, hi⟩
    else c ⟨i.val, hi⟩
  else if i.val = n then
    if hj : j.val < n then c ⟨j.val, hj⟩
    else if j.val = n then 0
    else -S
  else
    if hj : j.val < n then - c ⟨j.val, hj⟩
    else if j.val = n then S
    else 0

private lemma stepMatrix_isCompleteZMod3Flow {n : ℕ} {A : Fin n → Fin n → ZMod 3}
    (hA : IsCompleteZMod3Flow A) {c : Fin n → ZMod 3}
    (hc : ∀ i, c i ≠ 0) (hS : (∑ k : Fin n, c k) ≠ 0) :
    IsCompleteZMod3Flow (stepMatrix A c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold stepMatrix
    by_cases hi : i.val < n
    · simp [hi, hA.1]
    · by_cases hi2 : i.val = n <;> simp [hi, hi2]
  · intro i j
    unfold stepMatrix
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · rw [dif_pos hj, dif_pos hi, dif_pos hi, dif_pos hj]
      exact hA.2.1 _ _
    · by_cases hj2 : j.val = n
      · rw [dif_neg hj, if_pos hj2, dif_pos hi, dif_pos hi, dif_neg hj, if_pos hj2, neg_neg]
      · rw [dif_neg hj, if_neg hj2, dif_pos hi, dif_pos hi, dif_neg hj, if_neg hj2]
    · by_cases hi2 : i.val = n
      · rw [dif_pos hj, dif_neg hi, if_pos hi2, dif_neg hi, if_pos hi2, dif_pos hj]
      · rw [dif_pos hj, dif_neg hi, if_neg hi2, dif_neg hi, if_neg hi2, dif_pos hj, neg_neg]
    · by_cases hi2 : i.val = n <;> by_cases hj2 : j.val = n
      · rw [dif_neg hj, if_pos hj2, dif_neg hi, if_pos hi2, dif_neg hi, if_pos hi2, dif_neg hj,
          if_pos hj2, neg_zero]
      · rw [dif_neg hj, if_neg hj2, dif_neg hi, if_pos hi2, dif_neg hi, if_pos hi2, dif_neg hj,
          if_neg hj2, neg_neg]
      · rw [dif_neg hj, if_pos hj2, dif_neg hi, if_neg hi2, dif_neg hi, if_neg hi2, dif_neg hj,
          if_pos hj2]
      · rw [dif_neg hj, if_neg hj2, dif_neg hi, if_neg hi2, dif_neg hi, if_neg hi2, dif_neg hj,
          if_neg hj2, neg_zero]
  · intro i j hij
    unfold stepMatrix
    by_cases hi : i.val < n
    · by_cases hj : j.val < n
      · rw [dif_pos hi, dif_pos hj]
        refine hA.2.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
        intro hEq
        have hval : i.val = j.val := congrArg (fun x : Fin n => x.val) hEq
        exact hij (Fin.ext hval)
      · by_cases hj2 : j.val = n
        · rw [dif_pos hi, dif_neg hj, if_pos hj2]
          exact neg_ne_zero.mpr (hc ⟨i.val, hi⟩)
        · rw [dif_pos hi, dif_neg hj, if_neg hj2]
          exact hc ⟨i.val, hi⟩
    · by_cases hi2 : i.val = n
      · by_cases hj : j.val < n
        · rw [dif_neg hi, if_pos hi2, dif_pos hj]
          exact hc ⟨j.val, hj⟩
        · by_cases hj2 : j.val = n
          · exact absurd (Fin.ext (hi2.trans hj2.symm)) hij
          · rw [dif_neg hi, if_pos hi2, dif_neg hj, if_neg hj2]
            exact neg_ne_zero.mpr hS
      · by_cases hj : j.val < n
        · rw [dif_neg hi, if_neg hi2, dif_pos hj]
          exact neg_ne_zero.mpr (hc ⟨j.val, hj⟩)
        · by_cases hj2 : j.val = n
          · rw [dif_neg hi, if_neg hi2, dif_neg hj, if_pos hj2]
            exact hS
          · have hi_eq : i.val = n + 1 := by omega
            have hj_eq : j.val = n + 1 := by omega
            exact absurd (Fin.ext (hi_eq.trans hj_eq.symm)) hij
  · intro i
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlt_n : ∀ j : Fin n, (j.castSucc.castSucc : Fin (n + 2)).val < n := fun j => j.isLt
    have hval_n : ((Fin.last n).castSucc : Fin (n + 2)).val = n := rfl
    have hval_n1 : (Fin.last (n + 1) : Fin (n + 2)).val = n + 1 := rfl
    have hnot_n : ¬ (((Fin.last n).castSucc : Fin (n + 2)).val < n) := by rw [hval_n]; omega
    have hnot_n1 : ¬ ((Fin.last (n + 1) : Fin (n + 2)).val < n) := by rw [hval_n1]; omega
    have hne_n1 : (Fin.last (n + 1) : Fin (n + 2)).val ≠ n := by rw [hval_n1]; omega
    by_cases hi : i.val < n
    · have hsum1 :
          (∑ j : Fin n, stepMatrix A c i j.castSucc.castSucc) = ∑ j : Fin n, A ⟨i.val, hi⟩ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold stepMatrix
        rw [dif_pos hi, dif_pos (hlt_n j)]
        rfl
      have hterm1 : stepMatrix A c i (Fin.last n).castSucc = - c ⟨i.val, hi⟩ := by
        unfold stepMatrix
        rw [dif_pos hi, dif_neg hnot_n, if_pos hval_n]
      have hterm2 : stepMatrix A c i (Fin.last (n + 1)) = c ⟨i.val, hi⟩ := by
        unfold stepMatrix
        rw [dif_pos hi, dif_neg hnot_n1, if_neg hne_n1]
      rw [hsum1, hterm1, hterm2, hA.2.2.2 ⟨i.val, hi⟩]
      ring
    · by_cases hi2 : i.val = n
      · have hsum1 :
            (∑ j : Fin n, stepMatrix A c i j.castSucc.castSucc) = ∑ j : Fin n, c j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold stepMatrix
          rw [dif_neg hi, if_pos hi2, dif_pos (hlt_n j)]
          rfl
        have hterm1 : stepMatrix A c i (Fin.last n).castSucc = 0 := by
          unfold stepMatrix
          rw [dif_neg hi, if_pos hi2, dif_neg hnot_n, if_pos hval_n]
        have hterm2 : stepMatrix A c i (Fin.last (n + 1)) = -(∑ k : Fin n, c k) := by
          unfold stepMatrix
          rw [dif_neg hi, if_pos hi2, dif_neg hnot_n1, if_neg hne_n1]
        rw [hsum1, hterm1, hterm2]
        ring
      · have hsum1 :
            (∑ j : Fin n, stepMatrix A c i j.castSucc.castSucc) = -(∑ j : Fin n, c j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold stepMatrix
          rw [dif_neg hi, if_neg hi2, dif_pos (hlt_n j)]
          rfl
        have hterm1 : stepMatrix A c i (Fin.last n).castSucc = ∑ k : Fin n, c k := by
          unfold stepMatrix
          rw [dif_neg hi, if_neg hi2, dif_neg hnot_n, if_pos hval_n]
        have hterm2 : stepMatrix A c i (Fin.last (n + 1)) = 0 := by
          unfold stepMatrix
          rw [dif_neg hi, if_neg hi2, dif_neg hnot_n1, if_neg hne_n1]
        rw [hsum1, hterm1, hterm2]
        ring

private lemma exists_complete_zmod3_matrix (m : ℕ) :
    ∃ A : Fin (6 + 2 * m) → Fin (6 + 2 * m) → ZMod 3, IsCompleteZMod3Flow A := by
  induction m with
  | zero => exact ⟨A6, A6_isCompleteZMod3Flow⟩
  | succ m ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨c, hc, hS⟩ := exists_nonzero_vec_nonzero_sum (6 + 2 * m) (by omega)
    exact ⟨stepMatrix A c, stepMatrix_isCompleteZMod3Flow hA hc hS⟩

private lemma exists_nonadjacent_pair {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V)
    (hloop : ∀ e, tail e ≠ head e) (hcrit : IsThreeFlowCritical tail head)
    (hcard : 7 ≤ Fintype.card V)
    (hsimple : ∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ¬ ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂)))
    (heuler : ∃ v : V, Odd ((Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)).card)) :
    ∃ u v : V, u ≠ v ∧ ¬ ∃ e : E, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u) := by
  by_contra hcomp
  push Not at hcomp
  let other : V → E → V := fun v e => if tail e = v then head e else tail e
  have hother_mem : ∀ (v : V) (e : E),
      e ∈ Finset.univ.filter (fun e : E => tail e = v ∨ head e = v) →
      other v e ∈ Finset.univ.erase v := by
    intro v e he
    rcases (Finset.mem_filter.mp he).2 with ht | hh
    · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      dsimp only [other]
      rw [if_pos ht]
      exact fun hEq => hloop e (ht.trans hEq.symm)
    · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      dsimp only [other]
      have htv : tail e ≠ v := fun hEq => hloop e (hEq.trans hh.symm)
      rw [if_neg htv]
      exact htv
  have hother_inj : ∀ (v : V) (e₁ : E),
      e₁ ∈ Finset.univ.filter (fun e : E => tail e = v ∨ head e = v) →
      ∀ (e₂ : E), e₂ ∈ Finset.univ.filter (fun e : E => tail e = v ∨ head e = v) →
      other v e₁ = other v e₂ → e₁ = e₂ := by
    intro v e₁ he₁ e₂ he₂ heq
    by_contra hne
    have h1 := (Finset.mem_filter.mp he₁).2
    have h2 := (Finset.mem_filter.mp he₂).2
    dsimp only [other] at heq
    by_cases ht1 : tail e₁ = v <;> by_cases ht2 : tail e₂ = v
    · rw [if_pos ht1, if_pos ht2] at heq
      exact hsimple e₁ e₂ hne (Or.inl ⟨ht1.trans ht2.symm, heq⟩)
    · have hh2 : head e₂ = v := h2.resolve_left ht2
      rw [if_pos ht1, if_neg ht2] at heq
      exact hsimple e₁ e₂ hne (Or.inr ⟨ht1.trans hh2.symm, heq⟩)
    · have hh1 : head e₁ = v := h1.resolve_left ht1
      rw [if_neg ht1, if_pos ht2] at heq
      exact hsimple e₁ e₂ hne (Or.inr ⟨heq, hh1.trans ht2.symm⟩)
    · have hh1 : head e₁ = v := h1.resolve_left ht1
      have hh2 : head e₂ = v := h2.resolve_left ht2
      rw [if_neg ht1, if_neg ht2] at heq
      exact hsimple e₁ e₂ hne (Or.inl ⟨heq, hh1.trans hh2.symm⟩)
  have hother_surj : ∀ (v u : V), u ∈ Finset.univ.erase v →
      ∃ e ∈ Finset.univ.filter (fun e : E => tail e = v ∨ head e = v), other v e = u := by
    intro v u hu
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    obtain ⟨e, he⟩ := hcomp u v huv
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩, ?_⟩
    · rcases he with ⟨_, hh⟩ | ⟨ht, _⟩
      · exact Or.inr hh
      · exact Or.inl ht
    · dsimp only [other]
      rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have htv : tail e ≠ v := ht ▸ huv
        rw [if_neg htv]
        exact ht
      · rw [if_pos ht]
        exact hh
  rcases Nat.even_or_odd (Fintype.card V) with hev | hodd
  · obtain ⟨k, hk⟩ := hev
    have hm_eq : Fintype.card V = 6 + 2 * (k - 3) := by omega
    obtain ⟨A, hA⟩ := exists_complete_zmod3_matrix (k - 3)
    let σ : V ≃ Fin (6 + 2 * (k - 3)) := Fintype.equivOfCardEq (by simp [hm_eq])
    let g : E → ZMod 3 := fun e => A (σ (tail e)) (σ (head e))
    have hg_nz : ∀ e : E, g e ≠ 0 := by
      intro e
      exact hA.2.2.1 _ _ (fun hEq => hloop e (σ.injective hEq))
    have hg_bal : ∀ v : V,
        (∑ e ∈ Finset.univ.filter (fun e => head e = v), g e) =
        ∑ e ∈ Finset.univ.filter (fun e => tail e = v), g e := by
      intro v
      set T : Finset E := Finset.univ.filter (fun e => tail e = v)
      set H : Finset E := Finset.univ.filter (fun e => head e = v)
      set I : Finset E := Finset.univ.filter (fun e => tail e = v ∨ head e = v)
      have hdisj : Disjoint T H := by
        rw [Finset.disjoint_left]
        intro e heT heH
        exact hloop e ((Finset.mem_filter.mp heT).2.trans (Finset.mem_filter.mp heH).2.symm)
      have hunion : T ∪ H = I := by
        ext e
        simp [T, H, I]
      have hT : ∑ e ∈ T, g e = ∑ e ∈ T, A (σ v) (σ (other v e)) := by
        refine Finset.sum_congr rfl fun e he => ?_
        have ht : tail e = v := (Finset.mem_filter.mp he).2
        dsimp only [g, other]
        rw [ht, if_pos rfl]
      have hH : -(∑ e ∈ H, g e) = ∑ e ∈ H, A (σ v) (σ (other v e)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e he => ?_
        have hh : head e = v := (Finset.mem_filter.mp he).2
        have htv : tail e ≠ v := fun hEq => hloop e (hEq.trans hh.symm)
        dsimp only [g, other]
        rw [hh, if_neg htv, hA.2.1 (σ (tail e)) (σ v)]
      have hdiff : (∑ e ∈ T, g e) - (∑ e ∈ H, g e) = 0 := by
        rw [sub_eq_add_neg, hT, hH, ← Finset.sum_union hdisj, hunion]
        have hbij :
            (∑ e ∈ I, A (σ v) (σ (other v e))) =
            ∑ u ∈ Finset.univ.erase v, A (σ v) (σ u) :=
          Finset.sum_bij (fun e _ => other v e)
            (fun e he => hother_mem v e he)
            (fun e₁ he₁ e₂ he₂ heq => hother_inj v e₁ he₁ e₂ he₂ heq)
            (fun u hu => let ⟨e, he, hEq⟩ := hother_surj v u hu; ⟨e, he, hEq⟩)
            (fun _ _ => rfl)
        rw [hbij]
        have herase :
            (∑ u ∈ Finset.univ.erase v, A (σ v) (σ u)) =
            ∑ u : V, A (σ v) (σ u) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hA.1 (σ v), zero_add]
        rw [herase, Equiv.sum_comp σ (fun j => A (σ v) j), hA.2.2.2 (σ v)]
      exact (sub_eq_zero.mp hdiff).symm
    exact hcrit.2.1 (exists_int_flow_of_zmod tail head (by norm_num) g hg_nz hg_bal)
  · obtain ⟨v, hv⟩ := heuler
    have hdeg :
        (Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)).card =
        (Finset.univ.erase v).card :=
      Finset.card_bij (fun e _ => other v e)
        (fun e he => hother_mem v e he)
        (fun e₁ he₁ e₂ he₂ heq => hother_inj v e₁ he₁ e₂ he₂ heq)
        (fun u hu => let ⟨e, he, hEq⟩ := hother_surj v u hu; ⟨e, he, hEq⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hdeg
    obtain ⟨m, hm⟩ := hodd
    have hev_deg : Even ((Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)).card) := by
      refine ⟨m, ?_⟩
      omega
    exact (Nat.not_odd_iff_even.mpr hev_deg) hv

/-! ### Section 7: Final assembly of H1 -/

private lemma h1_proof : OMA.R_arxiv_2003_09162_R1.H1 := by
  intro V E _ _ _ _ tail head hloop hcrit hcard
  have hsimple := no_parallel_edges tail head hloop hcrit
  have hcut := no_small_edge_cut tail head hloop hcrit
  have heuler := exists_odd_degree tail head hloop hcrit
  have hnoncomp := exists_nonadjacent_pair tail head hloop hcrit hcard hsimple heuler
  exact ⟨hsimple, hcut, heuler, hnoncomp⟩

end OMA.P_arxiv_2003_09162_R1_H1

theorem OMA.solution : OMA.R_arxiv_2003_09162_R1.H1 :=
  OMA.P_arxiv_2003_09162_R1_H1.h1_proof
