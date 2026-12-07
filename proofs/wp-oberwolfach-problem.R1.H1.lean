-- Credit: @dynamicwebpaige

import OMAReductions.R_wp_oberwolfach_problem_R1

namespace OMA.P_wp_oberwolfach_problem_R1_H1

open OMA.S_wp_oberwolfach_problem
open OMA.R_wp_oberwolfach_problem_R1
open SimpleGraph

/-! ### Part 1: Connected 2-regular finite graphs are cycles -/

private lemma exists_unique_other_neighbor {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : ∀ w : W, H.degree w = 2)
    {u v : W} (huv : H.Adj u v) :
    ∃! w : W, H.Adj v w ∧ w ≠ u := by
  have hcard : (H.neighborFinset v).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg v
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
  have hu_mem : u ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v u).mpr huv.symm
  rw [hset] at hu_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hu_mem with rfl | rfl
  · refine ⟨b, ⟨(SimpleGraph.mem_neighborFinset H v b).mp (by rw [hset]; simp), hab.symm⟩, ?_⟩
    rintro w ⟨hvw, hwu⟩
    have hw_mem : w ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v w).mpr hvw
    rw [hset] at hw_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with rfl | rfl
    · exact absurd rfl hwu
    · rfl
  · refine ⟨a, ⟨(SimpleGraph.mem_neighborFinset H v a).mp (by rw [hset]; simp), hab⟩, ?_⟩
    rintro w ⟨hvw, hwu⟩
    have hw_mem : w ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v w).mpr hvw
    rw [hset] at hw_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with rfl | rfl
    · rfl
    · exact absurd rfl hwu

private lemma adj_eq_or_eq_of_two_distinct_neighbors {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : ∀ w : W, H.degree w = 2)
    {v a b y : W} (hva : H.Adj v a) (hvb : H.Adj v b) (hab : a ≠ b) (hvy : H.Adj v y) :
    y = a ∨ y = b := by
  by_cases hya : y = a
  · exact Or.inl hya
  · right
    obtain ⟨w, _, hw_uniq⟩ := exists_unique_other_neighbor H hdeg hva.symm
    exact (hw_uniq y ⟨hvy, hya⟩).trans (hw_uniq b ⟨hvb, hab.symm⟩).symm

private lemma connected_two_regular_iso_cycle {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg : ∀ w : W, H.degree w = 2) :
    3 ≤ Fintype.card W ∧
    ∃ e : Fin (Fintype.card W) ≃ W,
      ∀ a b : Fin (Fintype.card W),
        H.Adj (e a) (e b) ↔
          b.val = (a.val + 1) % Fintype.card W ∨ a.val = (b.val + 1) % Fintype.card W := by
  classical
  let D := {p : W × W // H.Adj p.1 p.2}
  let nextVert : D → W := fun d =>
    Classical.choose (exists_unique_other_neighbor H hdeg d.2)
  have hnext_adj : ∀ d : D, H.Adj d.1.2 (nextVert d) := fun d =>
    (Classical.choose_spec (exists_unique_other_neighbor H hdeg d.2)).1.1
  have hnext_ne : ∀ d : D, nextVert d ≠ d.1.1 := fun d =>
    (Classical.choose_spec (exists_unique_other_neighbor H hdeg d.2)).1.2
  let step : D → D := fun d => ⟨(d.1.2, nextVert d), hnext_adj d⟩
  have hstep_inj : Function.Injective step := by
    intro d1 d2 h
    have h12 : d1.1.2 = d2.1.2 := congrArg (fun x : D => x.1.1) h
    have hnx : nextVert d1 = nextVert d2 := congrArg (fun x : D => x.1.2) h
    have h11 : d1.1.1 = d2.1.1 := by
      have hadj1 : H.Adj d1.1.2 d1.1.1 := d1.2.symm
      have hadj2 : H.Adj d1.1.2 d2.1.1 := h12 ▸ d2.2.symm
      have hadj_n : H.Adj (nextVert d1) d1.1.2 := (hnext_adj d1).symm
      obtain ⟨w, _, hw_uniq⟩ := exists_unique_other_neighbor H hdeg hadj_n
      have hne1 : d1.1.1 ≠ nextVert d1 := (hnext_ne d1).symm
      have hne2 : d2.1.1 ≠ nextVert d1 := by rw [hnx]; exact (hnext_ne d2).symm
      exact (hw_uniq d1.1.1 ⟨hadj1, hne1⟩).trans (hw_uniq d2.1.1 ⟨hadj2, hne2⟩).symm
    exact Subtype.ext (Prod.ext h11 h12)
  obtain ⟨w0⟩ := hconn.nonempty
  have hcard0 : (H.neighborFinset w0).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg w0
  have hne0 : (H.neighborFinset w0).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w1, hw1⟩ := hne0
  have h01 : H.Adj w0 w1 := (SimpleGraph.mem_neighborFinset H w0 w1).mp hw1
  let d0 : D := ⟨(w0, w1), h01⟩
  let f : ℕ → W := fun t => (step^[t] d0).1.1
  have hf_snd : ∀ t : ℕ, (step^[t] d0).1.2 = f (t + 1) := by
    intro t
    change (step^[t] d0).1.2 = (step^[t + 1] d0).1.1
    rw [Function.iterate_succ_apply']
  have hf_adj : ∀ t : ℕ, H.Adj (f t) (f (t + 1)) := by
    intro t
    have h := (step^[t] d0).2
    rwa [hf_snd t] at h
  have hf_ne_two : ∀ t : ℕ, f (t + 2) ≠ f t := by
    intro t
    have h := hnext_ne (step^[t] d0)
    change (step (step^[t] d0)).1.2 ≠ f t at h
    rw [← Function.iterate_succ_apply' step t d0, hf_snd (t + 1)] at h
    exact h
  have hf_neighbors : ∀ (t : ℕ) (y : W), H.Adj (f (t + 1)) y → y = f t ∨ y = f (t + 2) := by
    intro t y hy
    exact adj_eq_or_eq_of_two_distinct_neighbors H hdeg
      (hf_adj t).symm (hf_adj (t + 1)) (hf_ne_two t).symm hy
  have hex_repeat : ∃ k : ℕ, 0 < k ∧ ∃ i : ℕ, f (i + k) = f i := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun t : ℕ => step^[t] d0)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨b - a, by omega, a, ?_⟩
      have hba : a + (b - a) = b := by omega
      rw [hba]
      exact congrArg (fun x : D => x.1.1) heq.symm
    · refine ⟨a - b, by omega, b, ?_⟩
      have hab' : b + (a - b) = a := by omega
      rw [hab']
      exact congrArg (fun x : D => x.1.1) heq
  let k0 : ℕ := Nat.find hex_repeat
  have hk0_spec : 0 < k0 ∧ ∃ i : ℕ, f (i + k0) = f i := Nat.find_spec hex_repeat
  have hk0_pos : 0 < k0 := hk0_spec.1
  have hk0_min : ∀ k : ℕ, 0 < k → k < k0 → ∀ i : ℕ, f (i + k) ≠ f i := by
    intro k hkpos hklt i heq
    exact Nat.find_min hex_repeat hklt ⟨hkpos, i, heq⟩
  have hk0_ge3 : 3 ≤ k0 := by
    obtain ⟨i, hi⟩ := hk0_spec.2
    have hne1 : k0 ≠ 1 := by
      intro h1
      rw [h1] at hi
      exact (hf_adj i).ne hi.symm
    have hne2 : k0 ≠ 2 := by
      intro h2
      rw [h2] at hi
      exact hf_ne_two i hi
    omega
  have hstep_period : step^[k0] d0 = d0 := by
    obtain ⟨i, hi⟩ := hk0_spec.2
    have hi_next : f (i + k0 + 1) = f (i + 1) := by
      have hadj : H.Adj (f (i + k0)) (f (i + 1)) := by
        rw [hi]
        exact hf_adj i
      have hdecomp : i + k0 = (i + k0 - 1) + 1 := by omega
      rw [hdecomp] at hadj
      rcases hf_neighbors (i + k0 - 1) (f (i + 1)) hadj with hback | hfwd
      · exfalso
        have heq_idx : i + k0 - 1 = (i + 1) + (k0 - 2) := by omega
        rw [heq_idx] at hback
        exact hk0_min (k0 - 2) (by omega) (by omega) (i + 1) hback.symm
      · have heq_idx : i + k0 - 1 + 2 = i + k0 + 1 := by omega
        rw [heq_idx] at hfwd
        exact hfwd.symm
    have hstep_eq : step^[i + k0] d0 = step^[i] d0 := by
      apply Subtype.ext
      apply Prod.ext
      · exact hi
      · rw [hf_snd (i + k0), hf_snd i]
        exact hi_next
    have hcomp : step^[i] (step^[k0] d0) = step^[i] d0 := by
      rw [← Function.iterate_add_apply]
      exact hstep_eq
    exact hstep_inj.iterate i hcomp
  have hf_period : ∀ t : ℕ, f (t + k0) = f t := by
    intro t
    change (step^[t + k0] d0).1.1 = (step^[t] d0).1.1
    rw [Function.iterate_add_apply, hstep_period]
  have hf_mod : ∀ t : ℕ, f (t % k0) = f t := by
    intro t
    have hmul : ∀ q r : ℕ, f (r + k0 * q) = f r := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, hf_period, ih]
    conv_rhs => rw [← Nat.mod_add_div t k0]
    exact (hmul (t / k0) (t % k0)).symm
  have hf_fin_inj : Function.Injective (fun a : Fin k0 => f a.val) := by
    intro a b hab
    by_contra hne
    have hval_ne : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hsub : a.val + (b.val - a.val) = b.val := by omega
      have hbad : f (a.val + (b.val - a.val)) = f a.val := by rw [hsub]; exact hab.symm
      exact hk0_min (b.val - a.val) (by omega) (by omega) a.val hbad
    · have hsub : b.val + (a.val - b.val) = a.val := by omega
      have hbad : f (b.val + (a.val - b.val)) = f b.val := by rw [hsub]; exact hab
      exact hk0_min (a.val - b.val) (by omega) (by omega) b.val hbad
  have hf_adj_pred_succ : ∀ (a : Fin k0) (y : W), H.Adj (f a.val) y →
      y = f ((a.val + k0 - 1) % k0) ∨ y = f ((a.val + 1) % k0) := by
    intro a y hy
    have hrew : f a.val = f ((a.val + k0 - 1) + 1) := by
      have h1 : a.val + k0 - 1 + 1 = a.val + k0 := by omega
      rw [h1, hf_period]
    rw [hrew] at hy
    rcases hf_neighbors (a.val + k0 - 1) y hy with h1 | h2
    · left
      rw [h1, hf_mod]
    · right
      have h3 : a.val + k0 - 1 + 2 = (a.val + 1) + k0 := by omega
      rw [h2, h3, hf_period, hf_mod]
  have hf_fin_surj : Function.Surjective (fun a : Fin k0 => f a.val) := by
    intro w
    have hclosed : ∀ {u v : W}, H.Walk u v → (∃ a : Fin k0, f a.val = u) →
        ∃ b : Fin k0, f b.val = v := by
      intro u v p hu
      induction p with
      | nil => exact hu
      | @cons x y z hxy _ ih =>
        obtain ⟨a, rfl⟩ := hu
        rcases hf_adj_pred_succ a y hxy with rfl | rfl
        · exact ih ⟨⟨(a.val + k0 - 1) % k0, Nat.mod_lt _ hk0_pos⟩, rfl⟩
        · exact ih ⟨⟨(a.val + 1) % k0, Nat.mod_lt _ hk0_pos⟩, rfl⟩
    obtain ⟨p⟩ := hconn (f 0) w
    exact hclosed p ⟨⟨0, hk0_pos⟩, rfl⟩
  let e0 : Fin k0 ≃ W := Equiv.ofBijective (fun a : Fin k0 => f a.val) ⟨hf_fin_inj, hf_fin_surj⟩
  have hcard_eq : k0 = Fintype.card W := by
    simpa [Fintype.card_fin] using Fintype.card_congr e0
  refine ⟨by omega, (finCongr hcard_eq).symm.trans e0, ?_⟩
  intro a b
  have hcast : ∀ x : Fin (Fintype.card W),
      (((finCongr hcard_eq).symm.trans e0) x) = f x.val := fun _ => rfl
  rw [hcast a, hcast b]
  let a' : Fin k0 := ⟨a.val, by omega⟩
  let b' : Fin k0 := ⟨b.val, by omega⟩
  have hmod_eq : ∀ x : ℕ, x % Fintype.card W = x % k0 :=
    fun x => congrArg (x % ·) hcard_eq.symm
  constructor
  · intro hadj
    rcases hf_adj_pred_succ a' (f b'.val) hadj with hpred | hsucc
    · right
      have hb_eq : b' = ⟨(a'.val + k0 - 1) % k0, Nat.mod_lt _ hk0_pos⟩ := hf_fin_inj hpred
      have hbv : b.val = (a.val + k0 - 1) % k0 := congrArg Fin.val hb_eq
      rw [hmod_eq, hbv]
      have hmod1 : ((a.val + k0 - 1) % k0 + 1) % k0 = (a.val + k0) % k0 := by
        rw [Nat.mod_add_mod]
        congr 1
        omega
      rw [hmod1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · left
      have hb_eq : b' = ⟨(a'.val + 1) % k0, Nat.mod_lt _ hk0_pos⟩ := hf_fin_inj hsucc
      rw [hmod_eq]
      exact congrArg Fin.val hb_eq
  · rintro (h1 | h2)
    · rw [hmod_eq] at h1
      rw [h1, hf_mod]
      exact hf_adj a.val
    · rw [hmod_eq] at h2
      rw [h2, hf_mod]
      exact (hf_adj b.val).symm

/-! ### Part 2: Family 1 — Single-cycle graphs OP(n) (Walecki's Theorem) -/

private def waleckiRim (k : ℕ) (j : Fin (2 * k)) : ZMod (2 * k) :=
  if j.val % 2 = 0 then -((j.val / 2 : ℕ) : ZMod (2 * k))
  else (((j.val + 1) / 2 : ℕ) : ZMod (2 * k))

private def waleckiRimInv (k : ℕ) (hk : 1 ≤ k) (x : ZMod (2 * k)) : Fin (2 * k) :=
  haveI : NeZero (2 * k) := ⟨by omega⟩
  if hx0 : x.val = 0 then ⟨0, by omega⟩
  else if hxle : x.val ≤ k then ⟨2 * x.val - 1, by omega⟩
  else ⟨2 * (2 * k - x.val), by have := ZMod.val_lt x; omega⟩

private lemma zmod_neg_natCast_val {N a : ℕ} (hN : 0 < N) (ha0 : 0 < a) (ha : a < N) :
    (-((a : ℕ) : ZMod N)).val = N - a := by
  have : NeZero N := ⟨by omega⟩
  have heq : -((a : ℕ) : ZMod N) = ((N - a : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private def waleckiRimEquiv (k : ℕ) (hk : 1 ≤ k) : Fin (2 * k) ≃ ZMod (2 * k) where
  toFun := waleckiRim k
  invFun := waleckiRimInv k hk
  left_inv j := by
    have : NeZero (2 * k) := ⟨by omega⟩
    ext
    unfold waleckiRim waleckiRimInv
    by_cases h0 : j.val = 0
    · simp only [h0, Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.cast_zero, neg_zero,
        ZMod.val_zero, ↓reduceDIte]
    · by_cases hev : j.val % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hval : (-((j.val / 2 : ℕ) : ZMod (2 * k))).val = 2 * k - j.val / 2 :=
          zmod_neg_natCast_val (by omega) (by omega) (by omega)
        have hne0 : (-((j.val / 2 : ℕ) : ZMod (2 * k))).val ≠ 0 := by omega
        have hgt : ¬ (-((j.val / 2 : ℕ) : ZMod (2 * k))).val ≤ k := by omega
        simp only [hne0, hgt, ↓reduceDIte]
        omega
      · simp only [hev, ↓reduceIte]
        have hval : ((((j.val + 1) / 2 : ℕ) : ZMod (2 * k))).val = (j.val + 1) / 2 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hne0 : ((((j.val + 1) / 2 : ℕ) : ZMod (2 * k))).val ≠ 0 := by omega
        have hle : ((((j.val + 1) / 2 : ℕ) : ZMod (2 * k))).val ≤ k := by omega
        simp only [hne0, hle, ↓reduceDIte]
        omega
  right_inv x := by
    have : NeZero (2 * k) := ⟨by omega⟩
    have hxlt : x.val < 2 * k := ZMod.val_lt x
    unfold waleckiRim waleckiRimInv
    by_cases hx0 : x.val = 0
    · simp only [hx0, ↓reduceDIte, Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.cast_zero, neg_zero]
      exact (ZMod.val_eq_zero x).mp hx0 |>.symm
    · by_cases hxle : x.val ≤ k
      · simp only [hx0, hxle, ↓reduceDIte]
        have hodd : ¬ (2 * x.val - 1) % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte]
        have hdiv : (2 * x.val - 1 + 1) / 2 = x.val := by omega
        rw [hdiv, ZMod.natCast_zmod_val]
      · simp only [hx0, hxle, ↓reduceDIte]
        have hev : (2 * (2 * k - x.val)) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte]
        have hdiv : 2 * (2 * k - x.val) / 2 = 2 * k - x.val := by omega
        rw [hdiv, Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val]
        ring

private def waleckiVertexEquiv (k : ℕ) (hk : 1 ≤ k) :
    Fin (2 * k + 1) ≃ ZMod (2 * k) ⊕ Unit where
  toFun a :=
    if h0 : a.val = 0 then Sum.inr ()
    else Sum.inl (waleckiRimEquiv k hk ⟨a.val - 1, by omega⟩)
  invFun s := match s with
    | Sum.inr () => ⟨0, by omega⟩
    | Sum.inl x => ⟨(waleckiRimEquiv k hk).symm x + 1, by
        have := ((waleckiRimEquiv k hk).symm x).isLt; omega⟩
  left_inv a := by
    ext
    by_cases h0 : a.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceDIte, Equiv.symm_apply_apply]
      omega
  right_inv s := by
    cases s with
    | inr u =>
      cases u
      simp
    | inl x =>
      have hne : ((waleckiRimEquiv k hk).symm x).val + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      have hfin : (⟨((waleckiRimEquiv k hk).symm x).val + 1 - 1,
          ((waleckiRimEquiv k hk).symm x).isLt⟩ : Fin (2 * k)) =
          (waleckiRimEquiv k hk).symm x := Fin.ext rfl
      rw [hfin, Equiv.apply_symm_apply]

private def waleckiAdj (k : ℕ) : ZMod (2 * k) ⊕ Unit → ZMod (2 * k) ⊕ Unit → Prop
  | Sum.inr (), Sum.inl x => x = 0 ∨ x = (k : ZMod (2 * k))
  | Sum.inl x, Sum.inr () => x = 0 ∨ x = (k : ZMod (2 * k))
  | Sum.inl x, Sum.inl y => x ≠ y ∧ (x + y = 0 ∨ x + y = 1)
  | Sum.inr (), Sum.inr () => False

private lemma waleckiRim_consec_iff {k : ℕ} (hk : 1 ≤ k) (i j : Fin (2 * k)) :
    (j.val = i.val + 1 ∨ i.val = j.val + 1) ↔
      (waleckiRimEquiv k hk i ≠ waleckiRimEquiv k hk j ∧
        (waleckiRimEquiv k hk i + waleckiRimEquiv k hk j = 0 ∨
         waleckiRimEquiv k hk i + waleckiRimEquiv k hk j = 1)) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  constructor
  · intro hconsec
    have hne : waleckiRimEquiv k hk i ≠ waleckiRimEquiv k hk j := by
      intro heq
      have := (waleckiRimEquiv k hk).injective heq
      have := congrArg Fin.val this
      omega
    refine ⟨hne, ?_⟩
    have hstep : ∀ a b : Fin (2 * k), b.val = a.val + 1 →
        waleckiRimEquiv k hk a + waleckiRimEquiv k hk b = 0 ∨
        waleckiRimEquiv k hk a + waleckiRimEquiv k hk b = 1 := by
      intro a b hba
      change waleckiRim k a + waleckiRim k b = 0 ∨ waleckiRim k a + waleckiRim k b = 1
      unfold waleckiRim
      by_cases ha : a.val % 2 = 0
      · have hb : ¬ b.val % 2 = 0 := by omega
        simp only [ha, hb, ↓reduceIte]
        have hdiv : (b.val + 1) / 2 = a.val / 2 + 1 := by omega
        rw [hdiv, Nat.cast_add, Nat.cast_one]
        right
        ring
      · have hb : b.val % 2 = 0 := by omega
        simp only [ha, hb, ↓reduceIte]
        have hdiv : (a.val + 1) / 2 = b.val / 2 := by omega
        rw [hdiv]
        left
        ring
    rcases hconsec with h | h
    · exact hstep i j h
    · rw [add_comm]
      exact hstep j i h
  · rintro ⟨hne, hsum⟩
    set x := waleckiRimEquiv k hk i
    set y := waleckiRimEquiv k hk j
    have hi_eq : i = waleckiRimInv k hk x := by
      change i = (waleckiRimEquiv k hk).symm (waleckiRimEquiv k hk i)
      exact ((waleckiRimEquiv k hk).symm_apply_apply i).symm
    have hj_eq : j = waleckiRimInv k hk y := by
      change j = (waleckiRimEquiv k hk).symm (waleckiRimEquiv k hk j)
      exact ((waleckiRimEquiv k hk).symm_apply_apply j).symm
    have hxlt : x.val < 2 * k := ZMod.val_lt x
    have hylt : y.val < 2 * k := ZMod.val_lt y
    have hxy_ne : x.val ≠ y.val := fun h => hne (ZMod.val_injective (2 * k) h)
    have hinv_val : ∀ z : ZMod (2 * k), (waleckiRimInv k hk z).val =
        if z.val = 0 then 0
        else if z.val ≤ k then 2 * z.val - 1
        else 2 * (2 * k - z.val) := by
      intro z
      unfold waleckiRimInv
      split_ifs <;> rfl
    rw [hi_eq, hj_eq, hinv_val x, hinv_val y]
    rcases hsum with h0 | h1
    · have hmod : (x.val + y.val) % (2 * k) = 0 := by
        rw [← ZMod.val_add, h0, ZMod.val_zero]
      have hdm := Nat.div_add_mod (x.val + y.val) (2 * k)
      have hqlt : (x.val + y.val) / (2 * k) < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hsum_val : x.val + y.val = 2 * k := by
        rcases hq : (x.val + y.val) / (2 * k) with _ | _ | q'
        · rw [hq, hmod] at hdm; omega
        · rw [hq, hmod] at hdm; omega
        · rw [hq] at hqlt; omega
      split_ifs <;> omega
    · have h1val : (1 : ZMod (2 * k)).val = 1 := by
        rw [← Nat.cast_one (R := ZMod (2 * k)), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hmod : (x.val + y.val) % (2 * k) = 1 := by
        rw [← ZMod.val_add, h1, h1val]
      have hdm := Nat.div_add_mod (x.val + y.val) (2 * k)
      have hqlt : (x.val + y.val) / (2 * k) < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hsum_val : x.val + y.val = 1 ∨ x.val + y.val = 2 * k + 1 := by
        rcases hq : (x.val + y.val) / (2 * k) with _ | _ | q'
        · rw [hq, hmod] at hdm; omega
        · rw [hq, hmod] at hdm; omega
        · rw [hq] at hqlt; omega
      split_ifs <;> omega

private lemma waleckiVertexEquiv_adj_iff {k : ℕ} (hk : 1 ≤ k) (a b : Fin (2 * k + 1)) :
    (b.val = (a.val + 1) % (2 * k + 1) ∨ a.val = (b.val + 1) % (2 * k + 1)) ↔
      waleckiAdj k (waleckiVertexEquiv k hk a) (waleckiVertexEquiv k hk b) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hrim0 : waleckiRimEquiv k hk ⟨0, by omega⟩ = 0 := by
    change waleckiRim k ⟨0, by omega⟩ = 0
    simp [waleckiRim]
  have hrimLast : waleckiRimEquiv k hk ⟨2 * k - 1, by omega⟩ = (k : ZMod (2 * k)) := by
    change waleckiRim k ⟨2 * k - 1, by omega⟩ = (k : ZMod (2 * k))
    unfold waleckiRim
    have hodd : ¬ (2 * k - 1) % 2 = 0 := by omega
    simp only [hodd, ↓reduceIte]
    have hdiv : (2 * k - 1 + 1) / 2 = k := by omega
    rw [hdiv]
  have hval_spoke : ∀ c : Fin (2 * k),
      (c.val = 0 ∨ c.val = 2 * k - 1) ↔
        (waleckiRimEquiv k hk c = 0 ∨ waleckiRimEquiv k hk c = (k : ZMod (2 * k))) := by
    intro c
    constructor
    · rintro (hc0 | hclast)
      · left
        have hc : c = ⟨0, by omega⟩ := Fin.ext hc0
        rw [hc, hrim0]
      · right
        have hc : c = ⟨2 * k - 1, by omega⟩ := Fin.ext hclast
        rw [hc, hrimLast]
    · rintro (hc0 | hclast)
      · left
        rw [← hrim0] at hc0
        exact congrArg Fin.val ((waleckiRimEquiv k hk).injective hc0)
      · right
        rw [← hrimLast] at hclast
        exact congrArg Fin.val ((waleckiRimEquiv k hk).injective hclast)
  have hmod_step : ∀ x y : Fin (2 * k + 1),
      y.val = (x.val + 1) % (2 * k + 1) ↔
        (x.val < 2 * k ∧ y.val = x.val + 1) ∨ (x.val = 2 * k ∧ y.val = 0) := by
    intro x y
    by_cases hx : x.val = 2 * k
    · rw [hx, Nat.mod_self]
      constructor <;> intro h <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      constructor <;> intro h <;> omega
  have ha_lt : a.val < 2 * k + 1 := a.isLt
  have hb_lt : b.val < 2 * k + 1 := b.isLt
  rw [hmod_step a b, hmod_step b a]
  by_cases ha0 : a.val = 0
  · by_cases hb0 : b.val = 0
    · simp only [waleckiVertexEquiv, Equiv.coe_fn_mk, dif_pos ha0, dif_pos hb0, waleckiAdj]
      constructor
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)) <;> omega
      · exact False.elim
    · simp only [waleckiVertexEquiv, Equiv.coe_fn_mk, dif_pos ha0, dif_neg hb0, waleckiAdj]
      rw [← hval_spoke ⟨b.val - 1, by omega⟩]
      dsimp only
      constructor
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
        · exact Or.inl (by omega)
        · omega
        · omega
        · exact Or.inr (by omega)
      · rintro (h | h)
        · exact Or.inl (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · by_cases hb0 : b.val = 0
    · simp only [waleckiVertexEquiv, Equiv.coe_fn_mk, dif_neg ha0, dif_pos hb0, waleckiAdj]
      rw [← hval_spoke ⟨a.val - 1, by omega⟩]
      dsimp only
      constructor
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
        · omega
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
        · omega
      · rintro (h | h)
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    · simp only [waleckiVertexEquiv, Equiv.coe_fn_mk, dif_neg ha0, dif_neg hb0, waleckiAdj]
      rw [← waleckiRim_consec_iff hk ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩]
      dsimp only
      constructor
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
        · exact Or.inl (by omega)
        · omega
        · exact Or.inr (by omega)
        · omega
      · rintro (h | h)
        · exact Or.inl (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

private def waleckiShift (k : ℕ) (i : Fin k) :
    Equiv.Perm (ZMod (2 * k) ⊕ Unit) where
  toFun s := match s with
    | Sum.inl x => Sum.inl (x + (i.val : ZMod (2 * k)))
    | Sum.inr u => Sum.inr u
  invFun s := match s with
    | Sum.inl x => Sum.inl (x - (i.val : ZMod (2 * k)))
    | Sum.inr u => Sum.inr u
  left_inv s := by cases s <;> simp
  right_inv s := by cases s <;> simp

private lemma walecki_decomp_sum {k : ℕ} (hk : 1 ≤ k) :
    ∀ u v : ZMod (2 * k) ⊕ Unit, u ≠ v →
      ∃! i : Fin k, waleckiAdj k ((waleckiShift k i).symm u) ((waleckiShift k i).symm v) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hspoke : ∀ (x : ZMod (2 * k)) (i : Fin k),
      (x - (i.val : ZMod (2 * k)) = 0 ∨ x - (i.val : ZMod (2 * k)) = (k : ZMod (2 * k))) ↔
        x.val % k = i.val := by
    intro x i
    have hxlt : x.val < 2 * k := ZMod.val_lt x
    have hilt : i.val < k := i.isLt
    have h1 : x - (i.val : ZMod (2 * k)) = 0 ↔ x.val = i.val := by
      rw [sub_eq_zero, ← ZMod.val_injective (2 * k) |>.eq_iff, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
    have h2 : x - (i.val : ZMod (2 * k)) = (k : ZMod (2 * k)) ↔ x.val = i.val + k := by
      rw [sub_eq_iff_eq_add, ← Nat.cast_add, ← (ZMod.val_injective (2 * k)).eq_iff,
        ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h1, h2]
    have hdm := Nat.div_add_mod x.val k
    have hmod_lt : x.val % k < k := Nat.mod_lt _ (by omega)
    have hqlt : x.val / k < 2 := Nat.div_lt_of_lt_mul (by omega)
    rcases hq : x.val / k with _ | _ | q'
    · rw [hq] at hdm; omega
    · rw [hq] at hdm; omega
    · rw [hq] at hqlt; omega
  have hrim : ∀ (x y : ZMod (2 * k)) (i : Fin k),
      ((x - (i.val : ZMod (2 * k))) + (y - (i.val : ZMod (2 * k))) = 0 ∨
       (x - (i.val : ZMod (2 * k))) + (y - (i.val : ZMod (2 * k))) = 1) ↔
        (x + y).val / 2 = i.val := by
    intro x y i
    have hsumlt : (x + y).val < 2 * k := ZMod.val_lt (x + y)
    have hilt : i.val < k := i.isLt
    have heq0 : (x - (i.val : ZMod (2 * k))) + (y - (i.val : ZMod (2 * k))) = 0 ↔
        (x + y).val = 2 * i.val := by
      have hring : (x - (i.val : ZMod (2 * k))) + (y - (i.val : ZMod (2 * k))) = 0 ↔
          x + y = ((2 * i.val : ℕ) : ZMod (2 * k)) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        constructor <;> intro h
        · linear_combination h
        · linear_combination h
      rw [hring, ← (ZMod.val_injective (2 * k)).eq_iff, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
    have heq1 : (x - (i.val : ZMod (2 * k))) + (y - (i.val : ZMod (2 * k))) = 1 ↔
        (x + y).val = 2 * i.val + 1 := by
      have hring : (x - (i.val : ZMod (2 * k))) + (y - (i.val : ZMod (2 * k))) = 1 ↔
          x + y = ((2 * i.val + 1 : ℕ) : ZMod (2 * k)) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        constructor <;> intro h
        · linear_combination h
        · linear_combination h
      rw [hring, ← (ZMod.val_injective (2 * k)).eq_iff, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
    rw [heq0, heq1]
    omega
  intro u v huv
  cases u with
  | inr u0 =>
    cases u0
    cases v with
    | inr v0 =>
      cases v0
      exact absurd rfl huv
    | inl y =>
      refine ⟨⟨y.val % k, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
      · change y - ((y.val % k : ℕ) : ZMod (2 * k)) = 0 ∨
          y - ((y.val % k : ℕ) : ZMod (2 * k)) = (k : ZMod (2 * k))
        exact (hspoke y ⟨y.val % k, Nat.mod_lt _ (by omega)⟩).mpr rfl
      · intro i hi
        exact Fin.ext ((hspoke y i).mp hi).symm
  | inl x =>
    cases v with
    | inr v0 =>
      cases v0
      refine ⟨⟨x.val % k, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
      · change x - ((x.val % k : ℕ) : ZMod (2 * k)) = 0 ∨
          x - ((x.val % k : ℕ) : ZMod (2 * k)) = (k : ZMod (2 * k))
        exact (hspoke x ⟨x.val % k, Nat.mod_lt _ (by omega)⟩).mpr rfl
      · intro i hi
        exact Fin.ext ((hspoke x i).mp hi).symm
    | inl y =>
      have hxy : x ≠ y := fun h => huv (congrArg Sum.inl h)
      have hdiv_lt : (x + y).val / 2 < k := by
        have := ZMod.val_lt (x + y); omega
      refine ⟨⟨(x + y).val / 2, hdiv_lt⟩, ?_, ?_⟩
      · refine ⟨fun h => hxy (sub_left_inj.mp h), ?_⟩
        exact (hrim x y ⟨(x + y).val / 2, hdiv_lt⟩).mpr rfl
      · intro i hi
        exact Fin.ext ((hrim x y i).mp hi.2).symm

private lemma family1_connected {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hodd : Odd n) (hdeg : ∀ v, G.degree v = 2) (hconn : G.Connected) :
    ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      ∀ u v : Fin n, u ≠ v → ∃! i : Fin m, G.Adj ((σ i).symm u) ((σ i).symm v) := by
  obtain ⟨k, rfl⟩ := hodd
  obtain ⟨hge3, e_cyc, he_cyc⟩ := connected_two_regular_iso_cycle G hconn hdeg
  rw [Fintype.card_fin] at hge3
  have hk : 1 ≤ k := by omega
  let e1 : Fin (2 * k + 1) ≃ Fin (2 * k + 1) :=
    (finCongr (Fintype.card_fin (2 * k + 1)).symm).trans e_cyc
  have he1 : ∀ a b : Fin (2 * k + 1),
      G.Adj (e1 a) (e1 b) ↔
        b.val = (a.val + 1) % (2 * k + 1) ∨ a.val = (b.val + 1) % (2 * k + 1) := by
    intro a b
    simpa [e1, Fintype.card_fin] using
      he_cyc (finCongr (Fintype.card_fin (2 * k + 1)).symm a)
             (finCongr (Fintype.card_fin (2 * k + 1)).symm b)
  let ψ : Fin (2 * k + 1) ≃ ZMod (2 * k) ⊕ Unit := e1.symm.trans (waleckiVertexEquiv k hk)
  have hψ_adj : ∀ u v : Fin (2 * k + 1), G.Adj u v ↔ waleckiAdj k (ψ u) (ψ v) := by
    intro u v
    have h1 : G.Adj u v ↔ G.Adj (e1 (e1.symm u)) (e1 (e1.symm v)) := by simp
    rw [h1, he1, waleckiVertexEquiv_adj_iff hk]
    rfl
  refine ⟨k, fun i => ψ.trans ((waleckiShift k i).trans ψ.symm), ?_⟩
  intro u v huv
  have hψne : ψ u ≠ ψ v := fun h => huv (ψ.injective h)
  have hiff : ∀ i : Fin k,
      G.Adj (((ψ.trans ((waleckiShift k i).trans ψ.symm)).symm) u)
            (((ψ.trans ((waleckiShift k i).trans ψ.symm)).symm) v) ↔
        waleckiAdj k ((waleckiShift k i).symm (ψ u)) ((waleckiShift k i).symm (ψ v)) := by
    intro i
    rw [hψ_adj]
    simp [Equiv.trans_apply]
  simpa only [hiff] using walecki_decomp_sum hk (ψ u) (ψ v) hψne

/-! ### Part 3: Family 2 — Prime-power uniform cycle factors OP(p, ..., p) -/

private def coordEquiv (p r : ℕ) (hr : 1 ≤ r) :
    ((Fin (r - 1) → ZMod p) × ZMod p) ≃ (Fin r → ZMod p) where
  toFun qa j :=
    if h : j.val = 0 then qa.2 else qa.1 ⟨j.val - 1, by omega⟩
  invFun x :=
    (fun j => x ⟨j.val + 1, by omega⟩, x ⟨0, by omega⟩)
  left_inv qa := by
    ext j
    · have hne : j.val + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      exact congrArg qa.1 (Fin.ext (Nat.add_sub_cancel j.val 1))
    · simp
  right_inv x := by
    ext j
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte]
      congr 1
      exact Fin.ext h0.symm
    · simp only [h0, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp; omega)

private def vecCycleAdj (p r : ℕ) (hr : 1 ≤ r) (x y : Fin r → ZMod p) : Prop :=
  y - x = Pi.single ⟨0, by omega⟩ (1 : ZMod p) ∨
  x - y = Pi.single ⟨0, by omega⟩ (1 : ZMod p)

private lemma coordEquiv_vecCycleAdj_iff {p r : ℕ} (hr : 1 ≤ r)
    (q1 q2 : Fin (r - 1) → ZMod p) (a1 a2 : ZMod p) :
    vecCycleAdj p r hr (coordEquiv p r hr (q1, a1)) (coordEquiv p r hr (q2, a2)) ↔
      q1 = q2 ∧ (a2 - a1 = 1 ∨ a1 - a2 = 1) := by
  have hdir : ∀ (r1 r2 : Fin (r - 1) → ZMod p) (b1 b2 : ZMod p),
      coordEquiv p r hr (r2, b2) - coordEquiv p r hr (r1, b1) =
        Pi.single ⟨0, by omega⟩ (1 : ZMod p) ↔
      r1 = r2 ∧ b2 - b1 = 1 := by
    intro r1 r2 b1 b2
    constructor
    · intro heq
      constructor
      · ext j
        have hj := congrFun heq ⟨j.val + 1, by omega⟩
        have hne : (⟨j.val + 1, by omega⟩ : Fin r) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne0 : j.val + 1 ≠ 0 := by omega
        simp only [Pi.sub_apply, coordEquiv, Equiv.coe_fn_mk, hne0, ↓reduceDIte,
          Pi.single_eq_of_ne hne] at hj
        exact (sub_eq_zero.mp hj).symm
      · have h0 := congrFun heq ⟨0, by omega⟩
        simp only [Pi.sub_apply, coordEquiv, Equiv.coe_fn_mk, ↓reduceDIte,
          Pi.single_eq_same] at h0
        exact h0
    · rintro ⟨rfl, hb⟩
      ext j
      by_cases h0 : j.val = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj0]
        simp [coordEquiv, hb]
      · have hjne : j ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
        simp [coordEquiv, h0, Pi.single_eq_of_ne hjne]
  unfold vecCycleAdj
  rw [hdir q1 q2 a1 a2, hdir q2 q1 a2 a1]
  tauto

private lemma lineAddEquiv {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (v : Fin r → ZMod p) (hv : v ≠ 0) :
    ∃ T : (Fin r → ZMod p) ≃+ (Fin r → ZMod p),
      T (Pi.single ⟨0, by omega⟩ (1 : ZMod p)) = v := by
  have hex : ∃ j : Fin r, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨j0, hj0⟩ := hex
  let z0 : Fin r := ⟨0, by omega⟩
  let s : Equiv.Perm (Fin r) := Equiv.swap z0 j0
  have hs0 : s z0 = j0 := Equiv.swap_apply_left z0 j0
  have hsj0 : s j0 = z0 := Equiv.swap_apply_right z0 j0
  have hss : ∀ j : Fin r, s (s j) = j := Equiv.swap_apply_self z0 j0
  let fwd : (Fin r → ZMod p) → (Fin r → ZMod p) := fun x j =>
    x z0 * v j + if j = j0 then 0 else x (s j)
  let bwd : (Fin r → ZMod p) → (Fin r → ZMod p) := fun y k =>
    if k = z0 then y j0 * (v j0)⁻¹ else y (s k) - y j0 * (v j0)⁻¹ * v (s k)
  refine ⟨{
    toFun := fwd
    invFun := bwd
    left_inv := fun x => by
      ext k
      by_cases hk : k = z0
      · subst hk
        simp only [bwd, fwd, ↓reduceIte, add_zero]
        exact mul_inv_cancel_right₀ hj0 (x z0)
      · have hsk : s k ≠ j0 := by
          intro h
          apply hk
          rw [← hss k, h, hsj0]
        simp only [bwd, fwd, hk, hsk, ↓reduceIte, add_zero, hss]
        rw [mul_inv_cancel_right₀ hj0 (x z0)]
        ring
    right_inv := fun y => by
      ext j
      by_cases hj : j = j0
      · rw [hj]
        simp only [fwd, bwd, ↓reduceIte, add_zero]
        exact inv_mul_cancel_right₀ hj0 (y j0)
      · have hsj : s j ≠ z0 := by
          intro h
          apply hj
          rw [← hss j, h, hs0]
        simp only [fwd, bwd, hj, hsj, ↓reduceIte, hss]
        ring
    map_add' := fun x y => by
      ext j
      simp only [fwd, Pi.add_apply]
      split_ifs <;> ring
  }, ?_⟩
  ext j
  change fwd (Pi.single z0 (1 : ZMod p)) j = v j
  simp only [fwd, Pi.single_eq_same, one_mul]
  by_cases hj : j = j0
  · simp [hj]
  · have hsj : s j ≠ z0 := by
      intro h
      apply hj
      rw [← hss j, h, hs0]
    simp [hj, Pi.single_eq_of_ne hsj]

private def isHalfRep {p r : ℕ} (v : Fin r → ZMod p) : Prop :=
  ∃ j : Fin r, (∀ i : Fin r, i < j → v i = 0) ∧ 0 < (v j).val ∧ (v j).val ≤ (p - 1) / 2

private lemma halfRep_partition {p r : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    (∀ v : Fin r → ZMod p, isHalfRep v → v ≠ 0) ∧
    (∀ v : Fin r → ZMod p, ¬ (isHalfRep v ∧ isHalfRep (-v))) ∧
    (∀ w : Fin r → ZMod p, w ≠ 0 → isHalfRep w ∨ isHalfRep (-w)) := by
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨by omega⟩
  have hp_ge3 : 3 ≤ p := by
    have h2 := hp.two_le
    obtain ⟨t, ht⟩ := hp_odd
    omega
  have hneg_val : ∀ a : ZMod p, a ≠ 0 → (-a).val = p - a.val := by
    intro a ha
    have ha_pos : 0 < a.val := by
      by_contra h0
      exact ha ((ZMod.val_eq_zero a).mp (by omega))
    have ha_lt : a.val < p := ZMod.val_lt a
    have heq : -a = ((p - a.val : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨j, -, hjpos, -⟩ h0
    rw [h0] at hjpos
    simp at hjpos
  · rintro v ⟨⟨j1, h1z, h1pos, h1le⟩, ⟨j2, h2z, h2pos, h2le⟩⟩
    have hj_eq : j1 = j2 := by
      rcases lt_trichotomy j1 j2 with hlt | heq | hgt
      · have hv0 : (-v) j1 = 0 := h2z j1 hlt
        simp only [Pi.neg_apply, neg_eq_zero] at hv0
        rw [hv0, ZMod.val_zero] at h1pos
        omega
      · exact heq
      · have hv0 : v j2 = 0 := h1z j2 hgt
        simp only [Pi.neg_apply, hv0, neg_zero, ZMod.val_zero] at h2pos
        omega
    subst hj_eq
    have hvne : v j1 ≠ 0 := by
      intro h0
      rw [h0, ZMod.val_zero] at h1pos
      omega
    have hnv : ((-v) j1).val = p - (v j1).val := hneg_val (v j1) hvne
    obtain ⟨t, ht⟩ := hp_odd
    omega
  · intro w hw
    classical
    let S : Finset (Fin r) := Finset.univ.filter (fun j => w j ≠ 0)
    have hS : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hw
      ext j
      by_contra hne
      have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty j hmem
    let j0 : Fin r := S.min' hS
    have hj0_mem : j0 ∈ S := Finset.min'_mem S hS
    have hj0_ne : w j0 ≠ 0 := (Finset.mem_filter.mp hj0_mem).2
    have hj0_zero : ∀ i : Fin r, i < j0 → w i = 0 := by
      intro i hi
      by_contra hne
      have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      have hle : j0 ≤ i := Finset.min'_le S i himem
      exact not_lt_of_ge hle hi
    have hj0_pos : 0 < (w j0).val := by
      by_contra h0
      exact hj0_ne ((ZMod.val_eq_zero (w j0)).mp (by omega))
    have hj0_lt : (w j0).val < p := ZMod.val_lt (w j0)
    by_cases hle : (w j0).val ≤ (p - 1) / 2
    · exact Or.inl ⟨j0, hj0_zero, hj0_pos, hle⟩
    · right
      refine ⟨j0, fun i hi => by simp [hj0_zero i hi], ?_, ?_⟩
      · rw [Pi.neg_apply, hneg_val (w j0) hj0_ne]
        omega
      · rw [Pi.neg_apply, hneg_val (w j0) hj0_ne]
        obtain ⟨t, ht⟩ := hp_odd
        omega

private lemma induce_supp_connected {n : ℕ} (G : SimpleGraph (Fin n))
    (C : G.ConnectedComponent) : (G.induce C.supp).Connected := by
  obtain ⟨v0, hv0⟩ := C.nonempty_supp
  have : Nonempty ↥C.supp := ⟨⟨v0, hv0⟩⟩
  refine ⟨?_⟩
  intro x y
  have hreach : G.Reachable x.1 y.1 := by
    have hx : G.connectedComponentMk x.1 = C := x.2
    have hy : G.connectedComponentMk y.1 = C := y.2
    exact SimpleGraph.ConnectedComponent.exact (hx.trans hy.symm)
  obtain ⟨w⟩ := hreach
  have liftWalk : ∀ {u v : Fin n} (p : G.Walk u v) (hu : u ∈ C.supp),
      ∃ (hv : v ∈ C.supp), Nonempty ((G.induce C.supp).Walk ⟨u, hu⟩ ⟨v, hv⟩) := by
    intro u v p
    induction p with
    | nil =>
      intro hu
      exact ⟨hu, ⟨SimpleGraph.Walk.nil⟩⟩
    | @cons a b c hab _ ih =>
      intro ha
      have hb : b ∈ C.supp := by
        change G.connectedComponentMk b = C
        rw [← ha]
        exact SimpleGraph.ConnectedComponent.sound hab.symm.reachable
      obtain ⟨hc, ⟨q⟩⟩ := ih hb
      have hab' : (G.induce C.supp).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      exact ⟨hc, ⟨SimpleGraph.Walk.cons hab' q⟩⟩
  obtain ⟨_, ⟨q⟩⟩ := liftWalk w x.2
  exact ⟨q⟩

private lemma induce_supp_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 2) (C : G.ConnectedComponent)
    [Fintype ↥C.supp] [DecidableRel (G.induce C.supp).Adj]
    (x : ↥C.supp) : (G.induce C.supp).degree x = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard : ((G.induce C.supp).neighborFinset x).card = (G.neighborFinset x.1).card := by
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy
    · intro y1 _ y2 _ h
      exact Subtype.ext h
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      have hv_mem : v ∈ C.supp := by
        change G.connectedComponentMk v = C
        have hx : G.connectedComponentMk x.1 = C := x.2
        rw [← hx]
        exact SimpleGraph.ConnectedComponent.sound hv.symm.reachable
      exact ⟨⟨v, hv_mem⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hv, rfl⟩
  rw [hcard, SimpleGraph.card_neighborFinset_eq_degree]
  exact hdeg x.1

private lemma family2_prime_power {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 2)
    {p r : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hr : 1 ≤ r) (hn : n = p ^ r)
    (hcomp : ∀ c ∈ componentSizes G, c = p) :
    ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      ∀ u v : Fin n, u ≠ v → ∃! i : Fin m, G.Adj ((σ i).symm u) ((σ i).symm v) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_ge3 : 3 ≤ p := by
    have h2 := hp.two_le
    obtain ⟨t, ht⟩ := hp_odd
    omega
  have hcomp_card : ∀ C : G.ConnectedComponent, Fintype.card ↥C.supp = p := by
    intro C
    have hmem : C.supp.ncard ∈ componentSizes G := by
      simp only [componentSizes, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
      exact ⟨C, rfl⟩
    have hnc : C.supp.ncard = p := hcomp _ hmem
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hnc
  have hcomp_iso : ∀ C : G.ConnectedComponent,
      ∃ φ : ZMod p ≃ ↥C.supp,
        ∀ a b : ZMod p, G.Adj (φ a).1 (φ b).1 ↔ b - a = 1 ∨ a - b = 1 := by
    intro C
    obtain ⟨_, eC, heC⟩ := connected_two_regular_iso_cycle (G.induce C.supp)
      (induce_supp_connected G C) (induce_supp_degree G hdeg C)
    let zToFin : ZMod p ≃ Fin p := {
      toFun := fun z => ⟨z.val, ZMod.val_lt z⟩
      invFun := fun i => (i.val : ZMod p)
      left_inv := fun z => ZMod.natCast_zmod_val z
      right_inv := fun i => Fin.ext (by
        dsimp
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
    }
    let φ : ZMod p ≃ ↥C.supp :=
      zToFin.trans ((finCongr (hcomp_card C).symm).trans eC)
    refine ⟨φ, fun a b => ?_⟩
    have hadj_iff := heC (finCongr (hcomp_card C).symm (zToFin a))
                         (finCongr (hcomp_card C).symm (zToFin b))
    change (G.induce C.supp).Adj (eC (finCongr (hcomp_card C).symm (zToFin a)))
      (eC (finCongr (hcomp_card C).symm (zToFin b))) ↔ b - a = 1 ∨ a - b = 1
    have hval_cong : ∀ i : Fin p, (finCongr (hcomp_card C).symm i).val = i.val := fun _ => rfl
    have hmod_eq : ∀ x : ℕ, x % Fintype.card ↥C.supp = x % p :=
      fun x => congrArg (x % ·) (hcomp_card C)
    rw [hadj_iff, hval_cong, hval_cong, hmod_eq, hmod_eq]
    have hstep_zmod : ∀ x y : ZMod p, y.val = (x.val + 1) % p ↔ y - x = 1 := by
      intro x y
      have h1val : (1 : ZMod p).val = 1 := by
        rw [← Nat.cast_one (R := ZMod p), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [sub_eq_iff_eq_add, ← (ZMod.val_injective p).eq_iff, ZMod.val_add, h1val, add_comm 1 x.val]
    dsimp [zToFin]
    rw [hstep_zmod a b, hstep_zmod b a]
  choose φ hφ using hcomp_iso
  let sigmaEquiv : (Σ C : G.ConnectedComponent, ↥C.supp) ≃ Fin n := {
    toFun := fun p => p.2.1
    invFun := fun v => ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
    left_inv := fun ⟨C, ⟨v, hv⟩⟩ => by
      change (⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩ : Σ C : G.ConnectedComponent, ↥C.supp) = ⟨C, ⟨v, hv⟩⟩
      cases hv
      rfl
    right_inv := fun _ => rfl
  }
  have hnum_comp : Fintype.card G.ConnectedComponent = p ^ (r - 1) := by
    have h1 : Fintype.card (Σ C : G.ConnectedComponent, ↥C.supp) = n := by
      simpa [Fintype.card_fin] using Fintype.card_congr sigmaEquiv
    rw [Fintype.card_sigma] at h1
    simp only [hcomp_card, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    have hpow : p ^ r = p ^ (r - 1) * p := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    have h2 : Fintype.card G.ConnectedComponent * p = p ^ (r - 1) * p :=
      h1.trans (hn.trans hpow)
    exact Nat.eq_of_mul_eq_mul_right hp.pos h2
  have hcard_tail : Fintype.card G.ConnectedComponent = Fintype.card (Fin (r - 1) → ZMod p) := by
    rw [hnum_comp, Fintype.card_fun, ZMod.card p, Fintype.card_fin]
  let γ : G.ConnectedComponent ≃ (Fin (r - 1) → ZMod p) := Fintype.equivOfCardEq hcard_tail
  let prodToFin : ((Fin (r - 1) → ZMod p) × ZMod p) ≃ Fin n :=
    ((γ.symm.prodCongr (Equiv.refl (ZMod p))).trans
      ((Equiv.sigmaEquivProd G.ConnectedComponent (ZMod p)).symm.trans
        ((Equiv.sigmaCongrRight φ).trans sigmaEquiv)))
  let ψ : Fin n ≃ (Fin r → ZMod p) := prodToFin.symm.trans (coordEquiv p r hr)
  have hψ_symm_adj : ∀ x y : Fin r → ZMod p,
      G.Adj (ψ.symm x) (ψ.symm y) ↔ vecCycleAdj p r hr x y := by
    intro x y
    obtain ⟨⟨q1, a1⟩, rfl⟩ := (coordEquiv p r hr).surjective x
    obtain ⟨⟨q2, a2⟩, rfl⟩ := (coordEquiv p r hr).surjective y
    rw [coordEquiv_vecCycleAdj_iff hr]
    have hpt : ∀ q a, ψ.symm (coordEquiv p r hr (q, a)) = (φ (γ.symm q) a).1 := by
      intro q a
      simp [ψ, prodToFin, sigmaEquiv]
    rw [hpt q1 a1, hpt q2 a2]
    by_cases hq : q1 = q2
    · subst hq
      simp only [true_and]
      exact hφ (γ.symm q1) a1 a2
    · simp only [hq, false_and, iff_false]
      intro hadj
      have hcomp_eq : G.connectedComponentMk (φ (γ.symm q1) a1).1 =
          G.connectedComponentMk (φ (γ.symm q2) a2).1 :=
        SimpleGraph.ConnectedComponent.sound hadj.reachable
      have h1 : G.connectedComponentMk (φ (γ.symm q1) a1).1 = γ.symm q1 := (φ (γ.symm q1) a1).2
      have h2 : G.connectedComponentMk (φ (γ.symm q2) a2).1 = γ.symm q2 := (φ (γ.symm q2) a2).2
      rw [h1, h2] at hcomp_eq
      exact hq (γ.symm.injective hcomp_eq)
  obtain ⟨hrep_ne0, hrep_disj, hrep_cover⟩ := halfRep_partition (r := r) hp hp_odd
  let repSet : Finset (Fin r → ZMod p) := Finset.univ.filter isHalfRep
  let m : ℕ := repSet.card
  let repEquiv : Fin m ≃ repSet := (repSet.equivFin).symm
  have hlin : ∀ i : Fin m, ∃ T : (Fin r → ZMod p) ≃+ (Fin r → ZMod p),
      T (Pi.single ⟨0, by omega⟩ (1 : ZMod p)) = (repEquiv i).1 := by
    intro i
    have hmem : isHalfRep (repEquiv i).1 := (Finset.mem_filter.mp (repEquiv i).2).2
    exact lineAddEquiv hr (repEquiv i).1 (hrep_ne0 _ hmem)
  choose T hT using hlin
  refine ⟨m, fun i => ψ.trans ((T i).toEquiv.trans ψ.symm), ?_⟩
  intro u v huv
  have hiff : ∀ i : Fin m,
      G.Adj (((ψ.trans ((T i).toEquiv.trans ψ.symm)).symm) u)
            (((ψ.trans ((T i).toEquiv.trans ψ.symm)).symm) v) ↔
        (ψ v - ψ u = (repEquiv i).1 ∨ ψ v - ψ u = -(repEquiv i).1) := by
    intro i
    have hsymm : ∀ w : Fin n,
        ((ψ.trans ((T i).toEquiv.trans ψ.symm)).symm) w = ψ.symm ((T i).symm (ψ w)) := by
      intro w
      simp [Equiv.trans_apply]
    rw [hsymm u, hsymm v, hψ_symm_adj]
    unfold vecCycleAdj
    rw [← map_sub (T i).symm, ← map_sub (T i).symm]
    have h1 : (T i).symm (ψ v - ψ u) = Pi.single ⟨0, by omega⟩ (1 : ZMod p) ↔
        ψ v - ψ u = (repEquiv i).1 := by
      rw [AddEquiv.symm_apply_eq, hT i]
    have h2 : (T i).symm (ψ u - ψ v) = Pi.single ⟨0, by omega⟩ (1 : ZMod p) ↔
        ψ v - ψ u = -(repEquiv i).1 := by
      rw [AddEquiv.symm_apply_eq, hT i]
      constructor <;> intro h
      · rw [← neg_sub (ψ u) (ψ v), h]
      · rw [← neg_sub (ψ v) (ψ u), h, neg_neg]
    rw [h1, h2]
  simp only [hiff]
  have hne0 : ψ v - ψ u ≠ 0 := by
    intro h0
    exact huv (ψ.injective (sub_eq_zero.mp h0).symm)
  rcases hrep_cover (ψ v - ψ u) hne0 with hpos | hneg
  · let wsub : repSet := ⟨ψ v - ψ u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩
    refine ⟨repEquiv.symm wsub, ?_, ?_⟩
    · left
      simp [wsub]
    · intro i hi
      have hmem_i : isHalfRep (repEquiv i).1 := (Finset.mem_filter.mp (repEquiv i).2).2
      rcases hi with heq | hneq
      · apply repEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext heq.symm
      · exfalso
        have hneg_rep : isHalfRep (-(repEquiv i).1) := hneq ▸ hpos
        exact hrep_disj (repEquiv i).1 ⟨hmem_i, hneg_rep⟩
  · let wsub : repSet := ⟨-(ψ v - ψ u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩⟩
    refine ⟨repEquiv.symm wsub, ?_, ?_⟩
    · right
      simp [wsub]
    · intro i hi
      have hmem_i : isHalfRep (repEquiv i).1 := (Finset.mem_filter.mp (repEquiv i).2).2
      rcases hi with heq | hneq
      · exfalso
        have hpos_rep : isHalfRep (-(repEquiv i).1) := by
          rw [← heq]
          exact hneg
        exact hrep_disj (repEquiv i).1 ⟨hmem_i, hpos_rep⟩
      · apply repEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext (by simp [wsub, hneq])

/-! ### Assembly of H1 -/

private lemma h1_proof : OMA.R_wp_oberwolfach_problem_R1.H1 := by
  intro n G _ hodd hdeg _ _ hcase
  rcases hcase with hconn | ⟨p, r, hp, hp_odd, hr, hn, hcomp⟩
  · exact family1_connected G hodd hdeg hconn
  · exact family2_prime_power G hdeg hp hp_odd hr hn hcomp

end OMA.P_wp_oberwolfach_problem_R1_H1

theorem OMA.solution : OMA.R_wp_oberwolfach_problem_R1.H1 :=
  OMA.P_wp_oberwolfach_problem_R1_H1.h1_proof
