-- Credit: @dynamicwebpaige
import OMAReductions.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R1

/-!
# Proof of `H1` for `opg-arc-disjoint-strongly-connected-spanning-subdigraphs.R1`

Proves `OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R1.H1` at optimal `k = 2`
for all four structural families:

1. Trivial order `Fintype.card V ≤ 1`.
2. Symmetric digraphs (`∀ u v, D u v → D v u`) and arbitrary digraphs whose symmetric core
   `D a b ∧ D b a` is 2-edge-connected (connected and bridgeless), proved from first principles via
   Robbins's 1939 strong orientation theorem using ear-decomposition induction.
3. High-semi-degree tournaments (`Fintype.card V + 2 < 4 * d⁺(v)` and
   `Fintype.card V + 2 < 4 * d⁻(v)` for all `v`), proved from first principles via Camion's 1959
   directed Hamilton cycle theorem and exact tournament cut-margin removal.
4. All directed square tori `C_m □ C_m` (`m ≥ 3`), decomposed explicitly into two arc-disjoint
   directed Hamilton cycles by switching orientation along the anti-diagonal `x + y = -1`.
-/

namespace OMAProof.BJYDigraphs

open OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs

/-! ### Section 1: General reachability and strong connectivity utilities -/

private lemma reflTransGen_mono {V : Type*} {R₁ R₂ : V → V → Prop}
    (h : ∀ a b, R₁ a b → R₂ a b) {x y : V}
    (h1 : Relation.ReflTransGen R₁ x y) : Relation.ReflTransGen R₂ x y := by
  induction h1 with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.tail ih (h _ _ hab)

private lemma isStrong_mono {V : Type*} {R₁ R₂ : V → V → Prop}
    (h : ∀ a b, R₁ a b → R₂ a b) (h1 : IsStrong R₁) : IsStrong R₂ :=
  fun x y => reflTransGen_mono h (h1 x y)

private lemma reflTransGen_flip {V : Type*} {R : V → V → Prop} {x y : V}
    (h : Relation.ReflTransGen R y x) :
    Relation.ReflTransGen (fun a b => R b a) x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head hab ih

private lemma isStrong_flip {V : Type*} {R : V → V → Prop} (h : IsStrong R) :
    IsStrong (fun a b => R b a) :=
  fun x y => reflTransGen_flip (h y x)

private lemma isStrong_of_cut {V : Type*} [Fintype V] {R : V → V → Prop}
    (hcut : ∀ S : Finset V, S.Nonempty → (∃ y, y ∉ S) → ∃ a ∈ S, ∃ b, b ∉ S ∧ R a b) :
    IsStrong R := by
  classical
  intro x y
  by_contra hxy
  let S : Finset V := Finset.univ.filter (fun w => Relation.ReflTransGen R x w)
  have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, Relation.ReflTransGen.refl⟩
  have hy : y ∉ S := by simp [S, hxy]
  obtain ⟨a, ha, b, hb, hab⟩ := hcut S ⟨x, hx⟩ ⟨y, hy⟩
  have hxa : Relation.ReflTransGen R x a := (Finset.mem_filter.mp ha).2
  have hxb : Relation.ReflTransGen R x b := Relation.ReflTransGen.tail hxa hab
  exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hxb⟩)

private lemma exists_cut_edge_of_reflTransGen {V : Type*} {R : V → V → Prop}
    {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∉ S)
    (h : Relation.ReflTransGen R x y) :
    ∃ a ∈ S, ∃ b, b ∉ S ∧ R a b := by
  induction h with
  | refl => exact False.elim (hy hx)
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ S
    · exact ⟨b, hb, c, hy, hbc⟩
    · exact ih hb

private lemma exists_cut_edge_of_isStrong {V : Type*} {R : V → V → Prop}
    (hR : IsStrong R) {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a ∈ S, ∃ b, b ∉ S ∧ R a b :=
  exists_cut_edge_of_reflTransGen hx hy (hR x y)

private lemma reflTransGen_iterate {V : Type*} (f : V → V) (x : V) :
    ∀ k : ℕ, Relation.ReflTransGen (fun a b => b = f a) x (f^[k] x)
  | 0 => Relation.ReflTransGen.refl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact Relation.ReflTransGen.tail (reflTransGen_iterate f x k) rfl

/-! ### Section 2: Symmetric digraphs and Robbins's 1939 strong orientation theorem -/

private lemma symTwoEdgeConnected_of_symm {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop}
    (hstrong : ∀ F : Finset (V × V), F.card < 2 → IsStrong fun a b => D a b ∧ (a, b) ∉ F)
    (hsym : ∀ u v, D u v → D v u) :
    ∀ u v, IsStrong fun a b => D a b ∧ D b a ∧ s(a, b) ≠ s(u, v) := by
  intro u v x y
  let R : V → V → Prop := fun a b => D a b ∧ D b a ∧ s(a, b) ≠ s(u, v)
  by_contra hxy
  let A : V → Prop := fun w => Relation.ReflTransGen R x w
  have hAx : A x := Relation.ReflTransGen.refl
  have hAy : ¬ A y := hxy
  have hstep : ∀ a b, A a → ¬ A b → D a b → s(a, b) = s(u, v) := by
    intro a b hAa hnb hab
    by_contra hne
    exact hnb (Relation.ReflTransGen.tail hAa ⟨hab, hsym a b hab, hne⟩)
  have hno : ∀ F : Finset (V × V), F.card < 2 →
      (∀ a b, A a → ¬ A b → D a b → (a, b) ∈ F) → False := by
    intro F hF hcut
    have hpath := hstrong F hF x y
    have hpres : ∀ z, Relation.ReflTransGen (fun a b => D a b ∧ (a, b) ∉ F) x z → A z := by
      intro z hz
      induction hz with
      | refl => exact hAx
      | @tail b c _ hbc hAb =>
        by_contra hnc
        exact hbc.2 (hcut b c hAb hnc hbc.1)
    exact hAy (hpres y hpath)
  by_cases hAu : A u <;> by_cases hAv : A v
  · refine hno ∅ (by simp) fun a b hAa hnb hab => ?_
    rcases Sym2.eq_iff.mp (hstep a b hAa hnb hab) with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact False.elim (hnb hAv)
    · exact False.elim (hnb hAu)
  · refine hno {(u, v)} (by simp) fun a b hAa hnb hab => ?_
    rcases Sym2.eq_iff.mp (hstep a b hAa hnb hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · exact False.elim (hAv hAa)
  · refine hno {(v, u)} (by simp) fun a b hAa hnb hab => ?_
    rcases Sym2.eq_iff.mp (hstep a b hAa hnb hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hAu hAa)
    · simp
  · refine hno ∅ (by simp) fun a b hAa hnb hab => ?_
    rcases Sym2.eq_iff.mp (hstep a b hAa hnb hab) with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact False.elim (hAu hAa)
    · exact False.elim (hAv hAa)

private lemma exists_list_of_reflTransGen {V : Type*} {R : V → V → Prop} {x y : V}
    (h : Relation.ReflTransGen R x y) :
    ∃ P : List V, ∃ hne : 0 < P.length,
      P[0] = x ∧ P[P.length - 1]'(Nat.sub_lt hne Nat.one_pos) = y ∧
      ∀ (i : ℕ) (hi : i + 1 < P.length), R P[i] P[i + 1] := by
  induction h with
  | refl =>
    refine ⟨[x], by simp, rfl, rfl, fun i hi => ?_⟩
    simp at hi
  | @tail b c _ hbc ih =>
    rcases ih with ⟨P, hne, h0, hlast, hstep⟩
    refine ⟨P ++ [c], by simp, ?_, ?_, ?_⟩
    · rw [List.getElem_append_left hne]
      exact h0
    · simp
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hilt : i + 1 < P.length
      · rw [List.getElem_append_left (Nat.lt_of_succ_lt hilt), List.getElem_append_left hilt]
        exact hstep i hilt
      · have hi_eq : i = P.length - 1 := by omega
        have hi_lt : i < P.length := by omega
        rw [List.getElem_append_left hi_lt]
        have hi1 : ¬ (i + 1 < P.length) := hilt
        rw [List.getElem_append_right (by omega)]
        have hidx : i + 1 - P.length = 0 := by omega
        simp only [hidx, List.getElem_cons_zero]
        simpa [hi_eq] using hlast ▸ hbc

private def ValidEarPath {V : Type*} (R : V → V → Prop) (S : Finset V) (x : V) (P : List V) :
    Prop :=
  ∃ h2 : 2 ≤ P.length,
    P[0]'(Nat.lt_of_lt_of_le Nat.zero_lt_two h2) = x ∧
    P[P.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two h2) Nat.one_pos) ∈ S ∧
    ∀ (i : ℕ) (hi : i + 1 < P.length), R P[i] P[i + 1]

private lemma exists_min_ear_path {V : Type*} {R : V → V → Prop} {S : Finset V} {x w : V}
    (hx : x ∉ S) (hw : w ∈ S) (hpath : Relation.ReflTransGen R x w) :
    ∃ P : List V, ∃ h2 : 2 ≤ P.length,
      P[0]'(Nat.lt_of_lt_of_le Nat.zero_lt_two h2) = x ∧
      P[P.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two h2) Nat.one_pos) ∈ S ∧
      (∀ (i : ℕ) (hi : i + 1 < P.length), P[i] ∉ S) ∧
      P.Nodup ∧
      ∀ (i : ℕ) (hi : i + 1 < P.length), R P[i] P[i + 1] := by
  classical
  have hex : ∃ n : ℕ, ∃ P : List V, P.length = n ∧ ValidEarPath R S x P := by
    obtain ⟨P, hne, h0, hlast, hstep⟩ := exists_list_of_reflTransGen hpath
    have h2 : 2 ≤ P.length := by
      by_contra hlt
      have hlen1 : P.length = 1 := by omega
      have hx_eq : x = w := by
        rw [← h0, ← hlast]
        congr 1
        omega
      exact hx (hx_eq ▸ hw)
    exact ⟨P.length, P, rfl, h2, h0, hlast ▸ hw, hstep⟩
  let m := Nat.find hex
  obtain ⟨P, hPlen, h2, h0, hlast, hstep⟩ := Nat.find_spec hex
  have hmin : ∀ Q : List V, ValidEarPath R S x Q → P.length ≤ Q.length := by
    intro Q hQ
    rw [hPlen]
    exact Nat.find_min' hex ⟨Q, rfl, hQ⟩
  have hnotin : ∀ (i : ℕ) (hi : i + 1 < P.length), P[i] ∉ S := by
    intro i hi hmem
    have hi0 : 0 < i := by
      by_contra h0i
      have : i = 0 := by omega
      subst this
      exact hx (h0 ▸ hmem)
    let Q := P.take (i + 1)
    have hQlen : Q.length = i + 1 := List.length_take_of_le (Nat.le_of_lt hi)
    have hQ2 : 2 ≤ Q.length := by omega
    have hQvalid : ValidEarPath R S x Q := by
      refine ⟨hQ2, ?_, ?_, ?_⟩
      · simp [Q, h0]
      · have hidx : Q.length - 1 = i := by omega
        have hgoal : Q[Q.length - 1]'(by omega) = P[i]'(Nat.lt_of_succ_lt hi) := by
          have h1 : Q[Q.length - 1]'(by omega) = Q[i]'(by omega) := by congr 1
          rw [h1]
          exact List.getElem_take
        rw [hgoal]
        exact hmem
      · intro k hk
        have hkP : k + 1 < P.length := by omega
        simpa [Q] using hstep k hkP
    have := hmin Q hQvalid
    omega
  have hnodup : P.Nodup := by
    have hno_lt : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length),
        i < j → P[i] = P[j] → False := by
      intro i j hi hj hlt hij
      let Q := P.take i ++ P.drop j
      have htake : (P.take i).length = i := List.length_take_of_le (by omega)
      have hdrop : (P.drop j).length = P.length - j := List.length_drop
      have hQlen : Q.length = i + (P.length - j) := by
        rw [List.length_append, htake, hdrop]
      have hQlt : Q.length < P.length := by omega
      have hQpos : 0 < Q.length := by omega
      have hQget : ∀ (k : ℕ) (hk : k < Q.length),
          Q[k] = if hki : k < i then P[k]'(by omega) else P[j + (k - i)]'(by omega) := by
        intro k hk
        by_cases hki : k < i
        · simp only [hki, ↓reduceDIte]
          have hki' : k < (P.take i).length := by omega
          rw [List.getElem_append_left hki', List.getElem_take]
        · simp only [hki, ↓reduceDIte]
          have hki' : (P.take i).length ≤ k := by omega
          rw [List.getElem_append_right hki', List.getElem_drop]
          congr 1
          omega
      have hQ0 : Q[0]'hQpos = x := by
        rw [hQget 0 hQpos]
        by_cases hi0 : 0 < i
        · simp [hi0, h0]
        · have hi_eq : i = 0 := by omega
          simp only [hi0, ↓reduceDIte, Nat.zero_sub, Nat.add_zero]
          simpa [hi_eq, h0] using hij.symm
      have hQlast : Q[Q.length - 1]'(Nat.sub_lt hQpos Nat.one_pos) ∈ S := by
        rw [hQget (Q.length - 1) (Nat.sub_lt hQpos Nat.one_pos)]
        have hnotlt : ¬ (Q.length - 1 < i) := by omega
        simp only [hnotlt, ↓reduceDIte]
        have hidx : j + (Q.length - 1 - i) = P.length - 1 := by omega
        simpa [hidx] using hlast
      have hQ2 : 2 ≤ Q.length := by
        by_contra hlt2
        have hlen1 : Q.length = 1 := by omega
        have hmem : x ∈ S := by
          rw [← hQ0]
          have hidx0 : (0 : ℕ) = Q.length - 1 := by omega
          simpa [hidx0] using hQlast
        exact hx hmem
      have hQvalid : ValidEarPath R S x Q := by
        refine ⟨hQ2, hQ0, hQlast, ?_⟩
        intro k hk
        rw [hQget k (Nat.lt_of_succ_lt hk), hQget (k + 1) hk]
        by_cases hk1 : k + 1 < i
        · have hk0 : k < i := by omega
          simp only [hk0, hk1, ↓reduceDIte]
          exact hstep k (by omega)
        · by_cases hk0 : k < i
          · simp only [hk0, hk1, ↓reduceDIte]
            have hki : k + 1 = i := by omega
            have hidx : j + (k + 1 - i) = j := by omega
            simp only [hidx]
            rw [← hij]
            simpa [hki] using hstep k (by omega)
          · simp only [hk0, hk1, ↓reduceDIte]
            have hidx : j + (k + 1 - i) = j + (k - i) + 1 := by omega
            simp only [hidx]
            exact hstep (j + (k - i)) (by omega)
      have := hmin Q hQvalid
      omega
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    ext
    dsimp at hij ⊢
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno_lt i j hi hj hlt hij
    · exact hno_lt j i hj hi hgt hij.symm
  exact ⟨P, h2, h0, hlast, hnotin, hnodup, hstep⟩

private def PartialStrongOrient {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ O : V → V → Prop,
    (∀ a b, O a b → G.Adj a b ∧ a ∈ S ∧ b ∈ S) ∧
    (∀ a b, O a b → ¬ O b a) ∧
    (∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen O x y)

private lemma ear_extension {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hbr : ∀ u v, IsStrong fun a b => G.Adj a b ∧ s(a, b) ≠ s(u, v))
    {S : Finset V} (hSne : S.Nonempty) (hSlt : S.card < Fintype.card V)
    (hO : PartialStrongOrient G S) :
    ∃ S' : Finset V, S.card < S'.card ∧ PartialStrongOrient G S' := by
  classical
  rcases hO with ⟨O, hOsub, hOasym, hOstrong⟩
  obtain ⟨a₀, ha₀⟩ := hSne
  have hnotuniv : S ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ] at hSlt
    exact Nat.lt_irrefl _ hSlt
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : V, b₀ ∉ S := by
    by_contra hall
    push Not at hall
    exact hnotuniv (Finset.eq_univ_iff_forall.mpr hall)
  have hGconn : IsStrong G.Adj :=
    isStrong_mono (fun _ _ h => h.1) (hbr a₀ a₀)
  obtain ⟨u, huS, x, hxS, hux⟩ := exists_cut_edge_of_isStrong hGconn ha₀ hb₀
  let R : V → V → Prop := fun a b => G.Adj a b ∧ s(a, b) ≠ s(u, x)
  obtain ⟨P, h2, h0, hlast, hnotin, hnodup, hstep⟩ :=
    exists_min_ear_path hxS huS (hbr u x x u)
  let S' : Finset V := S ∪ P.toFinset
  have hSsub : S ⊆ S' := Finset.subset_union_left
  have hxP : x ∈ P := by
    rw [← h0]
    exact List.getElem_mem (Nat.lt_of_lt_of_le Nat.zero_lt_two h2)
  have hxS' : x ∈ S' := Finset.mem_union_right S (List.mem_toFinset.mpr hxP)
  have hcard : S.card < S'.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, fun heq => hxS (heq ▸ hxS')⟩)
  let Ear : V → V → Prop := fun a b =>
    (a = u ∧ b = x) ∨ ∃ (i : ℕ) (hi : i + 1 < P.length), a = P[i] ∧ b = P[i + 1]
  let O' : V → V → Prop := fun a b => O a b ∨ Ear a b
  have hEar_out : ∀ a b, Ear a b → ¬ (a ∈ S ∧ b ∈ S) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) ⟨ha, hb⟩
    · exact hxS hb
    · exact hnotin i hi ha
  refine ⟨S', hcard, O', ?_, ?_, ?_⟩
  · rintro a b (h | ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
    · obtain ⟨hadj, ha, hb⟩ := hOsub a b h
      exact ⟨hadj, hSsub ha, hSsub hb⟩
    · exact ⟨hux, hSsub huS, hxS'⟩
    · refine ⟨(hstep i hi).1, ?_, ?_⟩
      · exact Finset.mem_union_right S (List.mem_toFinset.mpr (List.getElem_mem (Nat.lt_of_succ_lt hi)))
      · exact Finset.mem_union_right S (List.mem_toFinset.mpr (List.getElem_mem hi))
  · rintro a b (h1 | h1) (h2' | h2')
    · exact hOasym a b h1 h2'
    · obtain ⟨_, ha, hb⟩ := hOsub a b h1
      exact hEar_out b a h2' ⟨hb, ha⟩
    · obtain ⟨_, hb, ha⟩ := hOsub b a h2'
      exact hEar_out a b h1 ⟨ha, hb⟩
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
      · rcases h2' with ⟨hxu, _⟩ | ⟨j, hj, hxj, huj⟩
        · exact hxS (hxu ▸ huS)
        · exact (hstep j hj).2 (by rw [← hxj, ← huj, Sym2.eq_swap])
      · rcases h2' with ⟨h1u, h0x⟩ | ⟨j, hj, h1j, h0j⟩
        · exact (hstep i hi).2 (by rw [h1u, h0x, Sym2.eq_swap])
        · have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
          have h1eq : i + 1 = j := by
            have := congrArg Fin.val (@hinj ⟨i + 1, hi⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ h1j)
            exact this
          have h2eq : i = j + 1 := by
            have := congrArg Fin.val (@hinj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j + 1, hj⟩ h0j)
            exact this
          omega
  · have hO'S : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen O' a b := fun a ha b hb =>
      reflTransGen_mono (fun _ _ h => Or.inl h) (hOstrong a ha b hb)
    have hreach_from_u : ∀ (i : ℕ) (hi : i < P.length), Relation.ReflTransGen O' u P[i] := by
      intro i
      induction i with
      | zero =>
        intro hi
        have hPx : P[0] = x := h0
        rw [hPx]
        exact Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
      | succ i ih =>
        intro hi
        have hprev := ih (Nat.lt_of_succ_lt hi)
        exact Relation.ReflTransGen.tail hprev (Or.inr (Or.inr ⟨i, hi, rfl, rfl⟩))
    have hreach_to_last : ∀ (k : ℕ) (hk : k < P.length),
        Relation.ReflTransGen O' (P[P.length - 1 - k]'(by omega))
          (P[P.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two h2) Nat.one_pos)) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        have hstep' : O' (P[P.length - 1 - (k + 1)]'(by omega))
            (P[P.length - 1 - k]'(by omega)) := by
          right; right
          refine ⟨P.length - 1 - (k + 1), by omega, rfl, ?_⟩
          congr 1
          omega
        exact Relation.ReflTransGen.head hstep' (ih (Nat.lt_of_succ_lt hk))
    intro a ha b hb
    have ha_to_S : ∃ aS ∈ S, Relation.ReflTransGen O' a aS := by
      rcases Finset.mem_union.mp ha with haS | haP
      · exact ⟨a, haS, Relation.ReflTransGen.refl⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp haP)
        refine ⟨P[P.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two h2) Nat.one_pos),
          hlast, ?_⟩
        have hidx : P.length - 1 - (P.length - 1 - i) = i := by omega
        simpa [hidx] using hreach_to_last (P.length - 1 - i) (by omega)
    have hS_to_b : ∃ bS ∈ S, Relation.ReflTransGen O' bS b := by
      rcases Finset.mem_union.mp hb with hbS | hbP
      · exact ⟨b, hbS, Relation.ReflTransGen.refl⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hbP)
        exact ⟨u, huS, hreach_from_u j hj⟩
    obtain ⟨aS, haS, h1⟩ := ha_to_S
    obtain ⟨bS, hbS, h2'⟩ := hS_to_b
    exact h1.trans ((hO'S aS haS bS hbS).trans h2')

private theorem robbins_theorem {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hbr : ∀ u v, IsStrong fun a b => G.Adj a b ∧ s(a, b) ≠ s(u, v)) :
    ∃ O : V → V → Prop,
      (∀ a b, O a b → G.Adj a b) ∧ (∀ a b, O a b → ¬ O b a) ∧ IsStrong O := by
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    have hrec : ∀ d : ℕ, ∀ S : Finset V,
        Fintype.card V - S.card = d → S.Nonempty → PartialStrongOrient G S →
        PartialStrongOrient G Finset.univ := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro S hd hSne hO
        by_cases hlt : S.card < Fintype.card V
        · obtain ⟨S', hcard, hO'⟩ := ear_extension hbr hSne hlt hO
          have hS'ne : S'.Nonempty := Finset.card_pos.mp (Nat.lt_trans (Finset.card_pos.mpr hSne) hcard)
          have hle : S'.card ≤ Fintype.card V := Finset.card_le_univ S'
          exact ih (Fintype.card V - S'.card) (by omega) S' rfl hS'ne hO'
        · have heq : S = Finset.univ :=
            Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (Nat.le_of_not_lt hlt))
          exact heq ▸ hO
    have hinit : PartialStrongOrient G {v₀} := by
      refine ⟨fun _ _ => False, by simp, by simp, ?_⟩
      intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    obtain ⟨O, hOsub, hOasym, hOstrong⟩ :=
      hrec (Fintype.card V - ({v₀} : Finset V).card) {v₀} rfl (Finset.singleton_nonempty v₀) hinit
    exact ⟨O, fun a b h => (hOsub a b h).1, hOasym,
      fun x y => hOstrong x (Finset.mem_univ x) y (Finset.mem_univ y)⟩
  · refine ⟨fun _ _ => False, by simp, by simp, fun x _ => False.elim (hne ⟨x⟩)⟩

private lemma solve_symTwoEdgeConnected {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} (hloop : ∀ v, ¬ D v v)
    (h2ec : ∀ u v, IsStrong fun a b => D a b ∧ D b a ∧ s(a, b) ≠ s(u, v)) :
    ∃ c : V → V → Fin 2, ∀ i : Fin 2, IsStrong fun a b => D a b ∧ c a b = i := by
  classical
  let G : SimpleGraph V :=
    { Adj := fun a b => D a b ∧ D b a
      symm := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
      loopless := ⟨fun v h => hloop v h.1⟩ }
  have hbr : ∀ u v, IsStrong fun a b => G.Adj a b ∧ s(a, b) ≠ s(u, v) :=
    fun u v => isStrong_mono (fun _ _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩) (h2ec u v)
  obtain ⟨O, hOsub, hOasym, hOstrong⟩ := robbins_theorem G hbr
  refine ⟨fun a b => if O a b then 0 else 1, fun i => ?_⟩
  fin_cases i
  · exact isStrong_mono (fun a b h => ⟨(hOsub a b h).1, if_pos h⟩) hOstrong
  · exact isStrong_mono
      (fun a b h => ⟨(hOsub b a h).2, if_neg (hOasym b a h)⟩)
      (isStrong_flip hOstrong)

/-! ### Section 3: High-semi-degree tournaments and Camion's 1959 Hamilton cycle theorem -/

private lemma tournament_two_mul_internal_arcs {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D]
    (hloop : ∀ v, ¬ D v v) (htourn : ∀ u v, u ≠ v → (D u v ↔ ¬ D v u))
    (S : Finset V) :
    2 * ((S ×ˢ S).filter (fun p => D p.1 p.2)).card + S.card = S.card * S.card := by
  let Ef := (S ×ˢ S).filter (fun p => D p.1 p.2)
  let Eb := (S ×ˢ S).filter (fun p => D p.2 p.1)
  let Ed := (S ×ˢ S).filter (fun p => p.1 = p.2)
  have hEb : Eb.card = Ef.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Eb, Ef, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _ q _ hpq
      ext <;> [exact congrArg Prod.snd hpq; exact congrArg Prod.fst hpq]
    · intro p hp
      simp only [Eb, Ef, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have hEd : Ed.card = S.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq hpq
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      ext
      · exact hpq
      · rw [← hp', ← hq', hpq]
    · intro v hv
      exact ⟨(v, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hv⟩, rfl⟩, rfl⟩
  have hd_fb : Disjoint Ef Eb := by
    rw [Finset.disjoint_left]
    intro p hpf hpb
    have h1 := (Finset.mem_filter.mp hpf).2
    have h2 := (Finset.mem_filter.mp hpb).2
    have hne : p.1 ≠ p.2 := fun heq => hloop p.1 (heq ▸ h1)
    exact ((htourn p.1 p.2 hne).mp h1) h2
  have hd_fd : Disjoint (Ef ∪ Eb) Ed := by
    rw [Finset.disjoint_left]
    intro p hpf hpd
    have heq := (Finset.mem_filter.mp hpd).2
    rcases Finset.mem_union.mp hpf with h1 | h2
    · exact hloop p.1 (heq ▸ (Finset.mem_filter.mp h1).2)
    · exact hloop p.1 (heq ▸ (Finset.mem_filter.mp h2).2)
  have hunion : (Ef ∪ Eb) ∪ Ed = S ×ˢ S := by
    ext p
    simp only [Ef, Eb, Ed, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hp
      by_cases heq : p.1 = p.2
      · exact Or.inr ⟨hp, heq⟩
      · by_cases h1 : D p.1 p.2
        · exact Or.inl (Or.inl ⟨hp, h1⟩)
        · exact Or.inl (Or.inr ⟨hp, (htourn p.2 p.1 (Ne.symm heq)).mpr h1⟩)
  have hcard : ((Ef ∪ Eb) ∪ Ed).card = (S ×ˢ S).card := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hd_fd, Finset.card_union_of_disjoint hd_fb,
    hEb, hEd, Finset.card_product] at hcard
  change 2 * Ef.card + S.card = S.card * S.card
  omega

private lemma sum_outDeg_eq_internal_add_cut {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (S : Finset V) :
    (∑ v ∈ S, (Finset.univ.filter (fun w => D v w)).card) =
      ((S ×ˢ S).filter (fun p => D p.1 p.2)).card +
      ((S ×ˢ Sᶜ).filter (fun p => D p.1 p.2)).card := by
  have h1 : ((S ×ˢ S).filter (fun p => D p.1 p.2)).card =
      ∑ v ∈ S, (S.filter (fun w => D v w)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  have h2 : ((S ×ˢ Sᶜ).filter (fun p => D p.1 p.2)).card =
      ∑ v ∈ S, (Sᶜ.filter (fun w => D v w)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hunion : Finset.univ.filter (fun w => D v w) =
      S.filter (fun w => D v w) ∪ Sᶜ.filter (fun w => D v w) := by
    ext w
    by_cases hw : w ∈ S <;> simp [hw]
  rw [hunion, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  exact (Finset.mem_compl.mp (Finset.mem_filter.mp hw2).1) (Finset.mem_filter.mp hw1).1

private lemma sum_inDeg_eq_internal_add_cut {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (S : Finset V) :
    (∑ w ∈ Sᶜ, (Finset.univ.filter (fun v => D v w)).card) =
      ((Sᶜ ×ˢ Sᶜ).filter (fun p => D p.1 p.2)).card +
      ((S ×ˢ Sᶜ).filter (fun p => D p.1 p.2)).card := by
  have h1 : ((Sᶜ ×ˢ Sᶜ).filter (fun p => D p.1 p.2)).card =
      ∑ w ∈ Sᶜ, (Sᶜ.filter (fun v => D v w)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_comm
  have h2 : ((S ×ˢ Sᶜ).filter (fun p => D p.1 p.2)).card =
      ∑ w ∈ Sᶜ, (S.filter (fun v => D v w)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_comm
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hunion : Finset.univ.filter (fun v => D v w) =
      Sᶜ.filter (fun v => D v w) ∪ S.filter (fun v => D v w) := by
    ext v
    by_cases hv : v ∈ S <;> simp [hv]
  rw [hunion, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  exact (Finset.mem_compl.mp (Finset.mem_filter.mp hv1).1) (Finset.mem_filter.mp hv2).1

private lemma tournament_cut_margin {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D]
    (hloop : ∀ v, ¬ D v v) (htourn : ∀ u v, u ≠ v → (D u v ↔ ¬ D v u))
    (hdeg : ∀ v, Fintype.card V + 2 < 4 * (Finset.univ.filter (fun w => D v w)).card ∧
      Fintype.card V + 2 < 4 * (Finset.univ.filter (fun w => D w v)).card)
    {S : Finset V} (hSne : S.Nonempty) (hScne : Sᶜ.Nonempty) :
    min S.card Sᶜ.card < ((S ×ˢ Sᶜ).filter (fun p => D p.1 p.2)).card := by
  set n := Fintype.card V
  set s := S.card
  set r := Sᶜ.card
  set ecut := ((S ×ˢ Sᶜ).filter (fun p => D p.1 p.2)).card
  have hsr : s + r = n := Finset.card_add_card_compl S
  have hspos : 1 ≤ s := Finset.card_pos.mpr hSne
  have hrpos : 1 ≤ r := Finset.card_pos.mpr hScne
  by_cases hle : s ≤ r
  · rw [min_eq_left hle]
    have hsum : s * (n + 3) ≤ 4 * (∑ v ∈ S, (Finset.univ.filter (fun w => D v w)).card) := by
      rw [Finset.mul_sum]
      have hterm : ∀ v ∈ S, n + 3 ≤ 4 * (Finset.univ.filter (fun w => D v w)).card :=
        fun v _ => (hdeg v).1
      calc s * (n + 3) = ∑ _v ∈ S, (n + 3) := by simp [s]
        _ ≤ ∑ v ∈ S, 4 * (Finset.univ.filter (fun w => D v w)).card := Finset.sum_le_sum hterm
    have hsplit := sum_outDeg_eq_internal_add_cut (D := D) S
    have hint := tournament_two_mul_internal_arcs hloop htourn S
    set ein := ((S ×ˢ S).filter (fun p => D p.1 p.2)).card
    have hsum' : s * (n + 3) ≤ 4 * (ein + ecut) := by simpa [hsplit, ein, ecut] using hsum
    have hint' : 2 * ein + s = s * s := by simpa [ein, s] using hint
    nlinarith
  · have hrle : r ≤ s := Nat.le_of_not_le hle
    rw [min_eq_right hrle]
    have hsum : r * (n + 3) ≤ 4 * (∑ w ∈ Sᶜ, (Finset.univ.filter (fun v => D v w)).card) := by
      rw [Finset.mul_sum]
      have hterm : ∀ w ∈ Sᶜ, n + 3 ≤ 4 * (Finset.univ.filter (fun v => D v w)).card :=
        fun w _ => (hdeg w).2
      calc r * (n + 3) = ∑ _w ∈ Sᶜ, (n + 3) := by simp [r]
        _ ≤ ∑ w ∈ Sᶜ, 4 * (Finset.univ.filter (fun v => D v w)).card := Finset.sum_le_sum hterm
    have hsplit := sum_inDeg_eq_internal_add_cut (D := D) S
    have hint := tournament_two_mul_internal_arcs hloop htourn Sᶜ
    set ein := ((Sᶜ ×ˢ Sᶜ).filter (fun p => D p.1 p.2)).card
    have hsum' : r * (n + 3) ≤ 4 * (ein + ecut) := by simpa [hsplit, ein, ecut] using hsum
    have hint' : 2 * ein + r = r * r := by simpa [ein, r] using hint
    nlinarith

private lemma tournament_card_ge_five {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D]
    (hloop : ∀ v, ¬ D v v) (htourn : ∀ u v, u ≠ v → (D u v ↔ ¬ D v u))
    (hdeg : ∀ v, Fintype.card V + 2 < 4 * (Finset.univ.filter (fun w => D v w)).card ∧
      Fintype.card V + 2 < 4 * (Finset.univ.filter (fun w => D w v)).card)
    (v : V) : 5 ≤ Fintype.card V := by
  let A := Finset.univ.filter (fun w => D v w)
  let B := Finset.univ.filter (fun w => D w v)
  have hdAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    have h1 := (Finset.mem_filter.mp hwA).2
    have h2 := (Finset.mem_filter.mp hwB).2
    have hne : v ≠ w := fun heq => hloop v (heq ▸ h1)
    exact ((htourn v w hne).mp h1) h2
  have hvnot : v ∉ A ∪ B := by
    simp [A, B, hloop v]
  have hunion : insert v (A ∪ B) = Finset.univ := by
    ext w
    simp only [A, B, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    by_cases h : w = v
    · exact Or.inl h
    · by_cases hvw : D v w
      · exact Or.inr (Or.inl hvw)
      · exact Or.inr (Or.inr ((htourn w v h).mpr hvw))
  have hcard : A.card + B.card + 1 = Fintype.card V := by
    have := congrArg Finset.card hunion
    rw [Finset.card_insert_of_notMem hvnot, Finset.card_union_of_disjoint hdAB,
      Finset.card_univ] at this
    omega
  have h1 : Fintype.card V + 2 < 4 * A.card := (hdeg v).1
  have h2 : Fintype.card V + 2 < 4 * B.card := (hdeg v).2
  omega

private def IsDirectedCycle {V : Type*} (D : V → V → Prop) (L : List V) : Prop :=
  L.Nodup ∧ 3 ≤ L.length ∧
    ∀ (i : Fin L.length), D L[i.1]
      (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)))

private lemma exists_three_cycle {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop}
    (hloop : ∀ v, ¬ D v v) (htourn : ∀ u v, u ≠ v → (D u v ↔ ¬ D v u))
    (hstrong : IsStrong D) (h3 : 3 ≤ Fintype.card V) :
    ∃ L : List V, IsDirectedCycle D L := by
  classical
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
  let Nout : Finset V := Finset.univ.filter (fun w => D v w)
  let Nin : Finset V := Finset.univ.filter (fun w => D w v)
  have hNin : Nin.Nonempty := by
    let S := (Finset.univ : Finset V).erase v
    have hSne : S.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      omega
    obtain ⟨w₀, hw₀⟩ := hSne
    obtain ⟨a, ha, b, hb, hab⟩ := exists_cut_edge_of_isStrong hstrong hw₀ (Finset.notMem_erase v _)
    have hbv : b = v := by
      by_contra hne
      exact hb (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩)
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hbv ▸ hab⟩⟩
  obtain ⟨b₀, hb₀⟩ := hNin
  let S : Finset V := insert v Nout
  have hvS : v ∈ S := Finset.mem_insert_self v Nout
  have hb₀not : b₀ ∉ S := by
    have hb₀v : D b₀ v := (Finset.mem_filter.mp hb₀).2
    have hne : b₀ ≠ v := fun heq => hloop v (heq ▸ hb₀v)
    intro hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact hne rfl
    · exact ((htourn b₀ v hne).mp hb₀v) (Finset.mem_filter.mp hmem').2
  obtain ⟨a, haS, b, hbS, hab⟩ := exists_cut_edge_of_isStrong hstrong hvS hb₀not
  have hbv_ne : b ≠ v := fun heq => hbS (heq ▸ hvS)
  have hnot_vb : ¬ D v b := fun hvb => hbS (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hvb⟩))
  have hbv : D b v := (htourn b v hbv_ne).mpr hnot_vb
  have hav_ne : a ≠ v := fun heq => hnot_vb (heq ▸ hab)
  have hva : D v a := by
    rcases Finset.mem_insert.mp haS with rfl | ha'
    · exact False.elim (hav_ne rfl)
    · exact (Finset.mem_filter.mp ha').2
  have hab_ne : a ≠ b := fun heq => hloop a (heq ▸ hab)
  refine ⟨[v, a, b], ?_, by simp, ?_⟩
  · simp [hav_ne.symm, hbv_ne.symm, hab_ne]
  · rintro ⟨i, hi⟩
    match i with
    | 0 => exact hva
    | 1 => exact hab
    | 2 => simpa using hbv
    | n + 3 => simp at hi

private lemma extend_directed_cycle {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop}
    (hloop : ∀ v, ¬ D v v) (htourn : ∀ u v, u ≠ v → (D u v ↔ ¬ D v u))
    (hstrong : IsStrong D) {L : List V} (hL : IsDirectedCycle D L)
    (hlt : L.length < Fintype.card V) :
    ∃ L' : List V, IsDirectedCycle D L' ∧ L.length < L'.length := by
  classical
  rcases hL with ⟨hnodup, h3, hcyc⟩
  set k := L.length with hk_def
  have hkpos : 0 < k := by omega
  by_cases hcase : ∃ x, x ∉ L ∧ (∃ u ∈ L, D u x) ∧ (∃ w ∈ L, D x w)
  · obtain ⟨x, hxL, ⟨u, huL, hux⟩, ⟨w, hwL, hxw⟩⟩ := hcase
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem huL
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hwL
    have hex_step : ∃ i : Fin k, D L[i.1] x ∧ ¬ D (L[(i.1 + 1) % k]'(Nat.mod_lt _ hkpos)) x := by
      by_contra hno
      push Not at hno
      have hall : ∀ d : ℕ, D (L[(i₁ + d) % k]'(Nat.mod_lt _ hkpos)) x := by
        intro d
        induction d with
        | zero =>
          have hi₁k : i₁ < k := hi₁
          simpa [Nat.mod_eq_of_lt hi₁k] using hux
        | succ d ih =>
          have hnext := hno ⟨(i₁ + d) % k, Nat.mod_lt _ hkpos⟩ ih
          have hmod : ((i₁ + d) % k + 1) % k = (i₁ + (d + 1)) % k := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          simpa [hmod] using hnext
      have hreach : D L[i₂] x := by
        let d := (i₂ + k - i₁) % k
        have hmod : (i₁ + d) % k = i₂ := by
          have h1 : (i₁ + (i₂ + k - i₁) % k) % k = (i₁ + (i₂ + k - i₁)) % k := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1]
          have h2 : i₁ + (i₂ + k - i₁) = i₂ + k := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi₂]
        simpa [hmod] using hall d
      have hne : x ≠ L[i₂] := fun heq => hxL (heq ▸ List.getElem_mem hi₂)
      exact ((htourn x L[i₂] hne).mp hxw) hreach
    obtain ⟨i, hi_in, hi_not⟩ := hex_step
    have hne_next : x ≠ (L[(i.1 + 1) % k]'(Nat.mod_lt _ hkpos)) :=
      fun heq => hxL (heq ▸ List.getElem_mem (Nat.mod_lt _ hkpos))
    have hxi : D x (L[(i.1 + 1) % k]'(Nat.mod_lt _ hkpos)) :=
      (htourn x _ hne_next).mpr hi_not
    let R := L.rotate (i.1 + 1)
    have hRlen : R.length = k := List.length_rotate L (i.1 + 1)
    let L' := x :: R
    have hL'len : L'.length = k + 1 := by simp [L', hRlen]
    refine ⟨L', ⟨?_, by omega, ?_⟩, by omega⟩
    · rw [List.nodup_cons]
      exact ⟨by simpa [R, List.mem_rotate] using hxL, List.nodup_rotate.mpr hnodup⟩
    · rintro ⟨j, hj⟩
      dsimp only
      by_cases hj0 : j = 0
      · have hnext : (j + 1) % L'.length = 1 := by
          rw [hL'len, hj0]
          exact Nat.mod_eq_of_lt (by omega)
        have h1 : L'[j]'hj = x := by simp [L', hj0]
        have h2 : L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) =
            L[(i.1 + 1) % k]'(Nat.mod_lt _ hkpos) := by
          have h2a : L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = L'[1]'(by omega) := by
            congr 1
          rw [h2a]
          change R[0]'(by omega) = _
          rw [List.getElem_rotate]
          simp [hk_def]
        rw [h1, h2]
        exact hxi
      · by_cases hjk : j = k
        · have hnext : (j + 1) % L'.length = 0 := by
            rw [hL'len, hjk, Nat.mod_self]
          have h1 : L'[j]'hj = L[i.1]'i.2 := by
            have h1a : L'[j]'hj = R[k - 1]'(by omega) := by
              have hsub : j = (k - 1) + 1 := by omega
              have h1b : L'[j]'hj = L'[(k - 1) + 1]'(by omega) := by congr 1
              rw [h1b]
              rfl
            rw [h1a, List.getElem_rotate]
            congr 1
            have hsum : k - 1 + (i.1 + 1) = i.1 + L.length := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          have h2 : L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = x := by
            have h2a : L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = L'[0]'(by omega) := by
              congr 1
            rw [h2a]
            rfl
          rw [h1, h2]
          exact hi_in
        · have hnext : (j + 1) % L'.length = j + 1 :=
            Nat.mod_eq_of_lt (by omega)
          let t := j - 1
          have hjt : j = t + 1 := by omega
          have htk : t + 1 < k := by omega
          let idx : Fin L.length := ⟨(t + (i.1 + 1)) % L.length, Nat.mod_lt _ hkpos⟩
          have h1 : L'[j]'hj = L[idx.1]'idx.2 := by
            have h1a : L'[j]'hj = R[t]'(by omega) := by
              have h1b : L'[j]'hj = L'[t + 1]'(by omega) := by congr 1
              rw [h1b]
              rfl
            rw [h1a, List.getElem_rotate]
          have h2 : L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) =
              L[(idx.1 + 1) % L.length]'(Nat.mod_lt _ hkpos) := by
            have h2a : L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = R[t + 1]'(by omega) := by
              have h2b : L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) =
                  L'[(t + 1) + 1]'(by omega) := by
                congr 1
                omega
              rw [h2b]
              rfl
            rw [h2a, List.getElem_rotate]
            congr 1
            simp only [idx]
            rw [Nat.add_mod ((t + (i.1 + 1)) % L.length) 1, Nat.mod_mod, ← Nat.add_mod]
            congr 1
            omega
          rw [h1, h2]
          exact hcyc idx
  · have hall_dom : ∀ x, x ∉ L → (∀ u ∈ L, D u x) ∨ (∀ u ∈ L, D x u) := by
      intro x hxL
      by_cases h1 : ∃ u ∈ L, D u x
      · left
        intro w hwL
        have hnot : ¬ D x w := fun hxw => hcase ⟨x, hxL, h1, ⟨w, hwL, hxw⟩⟩
        have hne : w ≠ x := fun heq => hxL (heq ▸ hwL)
        exact (htourn w x hne).mpr hnot
      · right
        intro u huL
        have hnot : ¬ D u x := fun hux => h1 ⟨u, huL, hux⟩
        have hne : x ≠ u := fun heq => hxL (heq ▸ huL)
        exact (htourn x u hne).mpr hnot
    let S := L.toFinset
    have hScard : S.card = k := List.toFinset_card_of_nodup hnodup
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hScne : Sᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, hScard]
      omega
    let A := Finset.univ.filter (fun x => x ∉ L ∧ ∀ u ∈ L, D u x)
    let B := Finset.univ.filter (fun x => x ∉ L ∧ ∀ u ∈ L, D x u)
    have hAne : A.Nonempty := by
      obtain ⟨u₀, hu₀⟩ := hSne
      obtain ⟨w₀, hw₀⟩ := hScne
      obtain ⟨u, huS, a, haS, hua⟩ :=
        exists_cut_edge_of_isStrong hstrong hu₀ (Finset.mem_compl.mp hw₀)
      have huL : u ∈ L := List.mem_toFinset.mp huS
      have haL : a ∉ L := fun h => haS (List.mem_toFinset.mpr h)
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, haL, ?_⟩⟩
      rcases hall_dom a haL with hA | hB
      · exact hA
      · have hne : u ≠ a := fun heq => haL (heq ▸ huL)
        exact False.elim (((htourn u a hne).mp hua) (hB u huL))
    have hBne : B.Nonempty := by
      obtain ⟨u₀, hu₀⟩ := hSne
      obtain ⟨w₀, hw₀⟩ := hScne
      have hu₀notSc : u₀ ∉ Sᶜ := fun h => Finset.mem_compl.mp h hu₀
      obtain ⟨b, hbSc, w, hwSc, hbw⟩ :=
        exists_cut_edge_of_isStrong hstrong hw₀ hu₀notSc
      have hbL : b ∉ L := fun h => (Finset.mem_compl.mp hbSc) (List.mem_toFinset.mpr h)
      have hwS : w ∈ S := by
        by_contra h
        exact hwSc (Finset.mem_compl.mpr h)
      have hwL : w ∈ L := List.mem_toFinset.mp hwS
      refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbL, ?_⟩⟩
      rcases hall_dom b hbL with hA | hB
      · have hne : b ≠ w := fun heq => hbL (heq ▸ hwL)
        exact False.elim (((htourn b w hne).mp hbw) (hA w hwL))
      · exact hB
    let U := S ∪ A
    have hL0mem : L[0]'hkpos ∈ L := List.getElem_mem hkpos
    have hUne : U.Nonempty := ⟨L[0]'hkpos, Finset.mem_union_left A (List.mem_toFinset.mpr hL0mem)⟩
    obtain ⟨b₀, hb₀⟩ := hBne
    have hb₀notU : b₀ ∉ U := by
      obtain ⟨hb₀L, hb₀dom⟩ := (Finset.mem_filter.mp hb₀).2
      intro hmem
      rcases Finset.mem_union.mp hmem with hS | hA
      · exact hb₀L (List.mem_toFinset.mp hS)
      · have hAdom := (Finset.mem_filter.mp hA).2.2
        have hne : b₀ ≠ L[0]'hkpos := fun heq => hb₀L (heq ▸ hL0mem)
        exact ((htourn b₀ (L[0]'hkpos) hne).mp (hb₀dom _ hL0mem)) (hAdom _ hL0mem)
    obtain ⟨x₀, hx₀⟩ := hUne
    obtain ⟨a, haU, b, hbU, hab⟩ := exists_cut_edge_of_isStrong hstrong hx₀ hb₀notU
    have hbL : b ∉ L := fun h => hbU (Finset.mem_union_left A (List.mem_toFinset.mpr h))
    have hbB : ∀ u ∈ L, D b u := by
      rcases hall_dom b hbL with hA | hB
      · exact False.elim (hbU (Finset.mem_union_right S
          (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbL, hA⟩)))
      · exact hB
    have haL : a ∉ L := by
      intro h
      have hba := hbB a h
      have hne : a ≠ b := fun heq => hbL (heq ▸ h)
      exact ((htourn a b hne).mp hab) hba
    have haA : ∀ u ∈ L, D u a := by
      rcases Finset.mem_union.mp haU with hS | hA
      · exact False.elim (haL (List.mem_toFinset.mp hS))
      · exact (Finset.mem_filter.mp hA).2.2
    have hab_ne : a ≠ b := fun heq => hloop a (heq ▸ hab)
    let L' := L ++ [a, b]
    have hL'len : L'.length = k + 2 := by simp [L', hk_def]
    refine ⟨L', ⟨?_, by omega, ?_⟩, by omega⟩
    · rw [List.nodup_append]
      refine ⟨hnodup, by simp [hab_ne], ?_⟩
      intro z hzL z' hz' hzz'
      subst hzz'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
      rcases hz' with rfl | rfl
      · exact haL hzL
      · exact hbL hzL
    · rintro ⟨j, hj⟩
      dsimp only
      by_cases h1 : j + 1 < k
      · have hnext : (j + 1) % L'.length = j + 1 := Nat.mod_eq_of_lt (by omega)
        have ha1 : L'[j]'hj = L[j]'(by omega) := List.getElem_append_left (by omega)
        have ha2 : L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) =
            L[(j + 1) % L.length]'(Nat.mod_lt _ hkpos) := by
          have h2a : L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = L'[j + 1]'(by omega) := by
            congr 1
          rw [h2a, List.getElem_append_left (by omega)]
          congr 1
          exact (Nat.mod_eq_of_lt (by omega)).symm
        rw [ha1, ha2]
        exact hcyc ⟨j, by omega⟩
      · by_cases h2 : j + 1 = k
        · have hnext : (j + 1) % L'.length = k := by
            rw [h2]
            exact Nat.mod_eq_of_lt (by omega)
          have ha1 : L'[j]'hj = L[j]'(by omega) := List.getElem_append_left (by omega)
          have ha2 : L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = a := by
            have h2a : L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = L'[k]'(by omega) := by
              congr 1
            rw [h2a, List.getElem_append_right (by omega)]
            have hsub : k - L.length = 0 := by omega
            simp [hsub]
          rw [ha1, ha2]
          exact haA _ (List.getElem_mem (by omega))
        · by_cases h3' : j = k
          · have hnext : (j + 1) % L'.length = k + 1 := by
              rw [h3']
              exact Nat.mod_eq_of_lt (by omega)
            have ha1 : L'[j]'hj = a := by
              have h1a : L'[j]'hj = L'[k]'(by omega) := by congr 1
              rw [h1a, List.getElem_append_right (by omega)]
              have hs0 : k - L.length = 0 := by omega
              simp [hs0]
            have ha2 : L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = b := by
              have h2a : L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) =
                  L'[k + 1]'(by omega) := by congr 1
              rw [h2a, List.getElem_append_right (by omega)]
              have hs1 : k + 1 - L.length = 1 := by omega
              simp [hs1]
            rw [ha1, ha2]
            exact hab
          · have h4 : j = k + 1 := by omega
            have hnext : (j + 1) % L'.length = 0 := by
              rw [hL'len, h4, Nat.mod_self]
            have ha1 : L'[j]'hj = b := by
              have h1a : L'[j]'hj = L'[k + 1]'(by omega) := by congr 1
              rw [h1a, List.getElem_append_right (by omega)]
              have hs1 : k + 1 - L.length = 1 := by omega
              simp [hs1]
            have ha2 : L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = L[0]'hkpos := by
              have h2a : L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) =
                  L'[0]'(by omega) := by congr 1
              rw [h2a, List.getElem_append_left hkpos]
            rw [ha1, ha2]
            exact hbB _ hL0mem

private theorem camion_hamilton_cycle {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop}
    (hloop : ∀ v, ¬ D v v) (htourn : ∀ u v, u ≠ v → (D u v ↔ ¬ D v u))
    (hstrong : IsStrong D) (h3 : 3 ≤ Fintype.card V) :
    ∃ f : Equiv.Perm V, (∀ v, D v (f v)) ∧ IsStrong fun a b => b = f a := by
  have hrec : ∀ d : ℕ, ∀ L : List V,
      Fintype.card V - L.length = d → IsDirectedCycle D L →
      ∃ H : List V, IsDirectedCycle D H ∧ H.length = Fintype.card V := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro L hd hL
      have hle : L.length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hL.1]
        exact Finset.card_le_univ _
      by_cases hlt : L.length < Fintype.card V
      · obtain ⟨L', hL', hgt⟩ := extend_directed_cycle hloop htourn hstrong hL hlt
        have hle' : L'.length ≤ Fintype.card V := by
          rw [← List.toFinset_card_of_nodup hL'.1]
          exact Finset.card_le_univ _
        exact ih (Fintype.card V - L'.length) (by omega) L' rfl hL'
      · exact ⟨L, hL, by omega⟩
  obtain ⟨L₀, hL₀⟩ := exists_three_cycle hloop htourn hstrong h3
  obtain ⟨H, ⟨hnodup, hH3, hHcyc⟩, hHlen⟩ := hrec (Fintype.card V - L₀.length) L₀ rfl hL₀
  have hHpos : 0 < H.length := by omega
  let getH : Fin H.length → V := fun i => H[i.1]
  have hget_inj : Function.Injective getH := List.nodup_iff_injective_getElem.mp hnodup
  have hcard_eq : Fintype.card (Fin H.length) = Fintype.card V := by
    rw [Fintype.card_fin, hHlen]
  have hget_bij : Function.Bijective getH :=
    (Fintype.bijective_iff_injective_and_card getH).mpr ⟨hget_inj, hcard_eq⟩
  let e : Fin H.length ≃ V := Equiv.ofBijective getH hget_bij
  let rot : Equiv.Perm (Fin H.length) :=
    { toFun := fun i => ⟨(i.1 + 1) % H.length, Nat.mod_lt _ hHpos⟩
      invFun := fun i => ⟨(i.1 + H.length - 1) % H.length, Nat.mod_lt _ hHpos⟩
      left_inv := fun i => by
        ext
        dsimp
        have hi := i.2
        have : ((i.1 + 1) % H.length + H.length - 1) % H.length = i.1 := by
          by_cases hlast : i.1 + 1 < H.length
          · rw [Nat.mod_eq_of_lt hlast]
            have h1 : i.1 + 1 + H.length - 1 = i.1 + H.length := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          · have hlast' : i.1 + 1 = H.length := by omega
            rw [hlast', Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
        exact this
      right_inv := fun i => by
        ext
        dsimp
        have hi := i.2
        have : ((i.1 + H.length - 1) % H.length + 1) % H.length = i.1 := by
          by_cases hi0 : i.1 = 0
          · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (a := H.length - 1) (by omega)]
            have h1 : H.length - 1 + 1 = H.length := by omega
            rw [h1, Nat.mod_self]
          · have h1 : i.1 + H.length - 1 = (i.1 - 1) + H.length := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (a := i.1 - 1) (by omega)]
            have h2 : i.1 - 1 + 1 = i.1 := by omega
            rw [h2, Nat.mod_eq_of_lt hi]
        exact this }
  let f : Equiv.Perm V := e.symm.trans (rot.trans e)
  refine ⟨f, ?_, ?_⟩
  · intro v
    have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
    conv_lhs => rw [hv]
    exact hHcyc (e.symm v)
  · intro x y
    let ix := e.symm x
    let iy := e.symm y
    have hiter : ∀ d : ℕ, f^[d] (e ix) = e ⟨(ix.1 + d) % H.length, Nat.mod_lt _ hHpos⟩ := by
      intro d
      induction d with
      | zero =>
        simp [Nat.mod_eq_of_lt ix.2]
      | succ d ih =>
        rw [Function.iterate_succ_apply', ih]
        change e (rot (e.symm (e ⟨(ix.1 + d) % H.length, Nat.mod_lt _ hHpos⟩))) = _
        rw [e.symm_apply_apply]
        congr 1
        ext
        dsimp [rot]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    let d := (iy.1 + H.length - ix.1) % H.length
    have htarget : f^[d] x = y := by
      have h1 : x = e ix := (e.apply_symm_apply x).symm
      rw [h1, hiter d]
      have hmod : (ix.1 + d) % H.length = iy.1 := by
        have h2 : (ix.1 + (iy.1 + H.length - ix.1) % H.length) % H.length =
            (ix.1 + (iy.1 + H.length - ix.1)) % H.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h2]
        have h3' : ix.1 + (iy.1 + H.length - ix.1) = iy.1 + H.length := by omega
        rw [h3', Nat.add_mod_right, Nat.mod_eq_of_lt iy.2]
      have hfin : (⟨(ix.1 + d) % H.length, Nat.mod_lt _ hHpos⟩ : Fin H.length) = iy := by
        ext
        exact hmod
      rw [hfin]
      exact e.apply_symm_apply y
    rw [← htarget]
    exact reflTransGen_iterate f x d

private lemma solve_high_deg_tournament {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop}
    (hloop : ∀ v, ¬ D v v)
    (htourn : ∀ u v, u ≠ v → (D u v ↔ ¬ D v u))
    (hdeg_nat : ∀ v, Fintype.card V + 2 < 4 * Nat.card {w : V // D v w} ∧
      Fintype.card V + 2 < 4 * Nat.card {w : V // D w v}) :
    ∃ c : V → V → Fin 2, ∀ i : Fin 2, IsStrong fun a b => D a b ∧ c a b = i := by
  classical
  by_cases hne : Nonempty V
  · have hdeg : ∀ v, Fintype.card V + 2 < 4 * (Finset.univ.filter (fun w => D v w)).card ∧
        Fintype.card V + 2 < 4 * (Finset.univ.filter (fun w => D w v)).card := by
      intro v
      have h1 : Nat.card {w : V // D v w} = (Finset.univ.filter (fun w => D v w)).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have h2 : Nat.card {w : V // D w v} = (Finset.univ.filter (fun w => D w v)).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact ⟨by rw [← h1]; exact (hdeg_nat v).1, by rw [← h2]; exact (hdeg_nat v).2⟩
    obtain ⟨v₀⟩ := hne
    have h5 : 5 ≤ Fintype.card V := tournament_card_ge_five hloop htourn hdeg v₀
    have hstrongD : IsStrong D := by
      refine isStrong_of_cut fun S hSne ⟨y, hy⟩ => ?_
      have hScne : Sᶜ.Nonempty := ⟨y, Finset.mem_compl.mpr hy⟩
      have hpos : 0 < ((S ×ˢ Sᶜ).filter (fun p => D p.1 p.2)).card := by
        have hm := tournament_cut_margin hloop htourn hdeg hSne hScne
        have hmin : 0 < min S.card Sᶜ.card :=
          lt_min (Finset.card_pos.mpr hSne) (Finset.card_pos.mpr hScne)
        omega
      obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hab
      exact ⟨a, hab.1.1, b, hab.1.2, hab.2⟩
    obtain ⟨f, hfD, hfstrong⟩ := camion_hamilton_cycle hloop htourn hstrongD (by omega)
    refine ⟨fun a b => if b = f a then 0 else 1, fun i => ?_⟩
    fin_cases i
    · exact isStrong_mono (fun a b (h : b = f a) => ⟨h ▸ hfD a, if_pos h⟩) hfstrong
    · refine isStrong_of_cut fun S hSne ⟨y, hy⟩ => ?_
      have hScne : Sᶜ.Nonempty := ⟨y, Finset.mem_compl.mpr hy⟩
      let ED := (S ×ˢ Sᶜ).filter (fun p => D p.1 p.2)
      let EC := (S ×ˢ Sᶜ).filter (fun p => p.2 = f p.1)
      have hEC_sub : EC ⊆ ED := by
        intro p hp
        simp only [EC, ED, Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, hp.2 ▸ hfD p.1⟩
      have hEC_le_S : EC.card ≤ S.card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro p hp q hq hpq
          have hp2 := (Finset.mem_filter.mp hp).2
          have hq2 := (Finset.mem_filter.mp hq).2
          ext
          · exact hpq
          · rw [hp2, hq2, hpq]
      have hEC_le_Sc : EC.card ≤ Sᶜ.card := by
        refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
        · intro p hp
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        · intro p hp q hq hpq
          have hp2 := (Finset.mem_filter.mp hp).2
          have hq2 := (Finset.mem_filter.mp hq).2
          have h1 : p.1 = q.1 := f.injective (by rw [← hp2, ← hq2, hpq])
          ext
          · exact h1
          · exact hpq
      have hmargin : EC.card < ED.card :=
        lt_of_le_of_lt (le_min hEC_le_S hEC_le_Sc)
          (tournament_cut_margin hloop htourn hdeg hSne hScne)
      have hsdiff : (ED \ EC).Nonempty :=
        Finset.sdiff_nonempty.mpr fun hsub => by
          have := Finset.card_le_card hsub
          omega
      obtain ⟨⟨a, b⟩, hab⟩ := hsdiff
      rw [Finset.mem_sdiff] at hab
      have hDab := Finset.mem_filter.mp hab.1
      have hnotC : b ≠ f a := fun heq => hab.2 (Finset.mem_filter.mpr ⟨hDab.1, heq⟩)
      have hprod := Finset.mem_product.mp hDab.1
      exact ⟨a, hprod.1, b, Finset.mem_compl.mp hprod.2, hDab.2, if_neg hnotC⟩
  · exact ⟨fun _ _ => 0, fun _ x _ => False.elim (hne ⟨x⟩)⟩

/-! ### Section 4: Directed square tori `C_m □ C_m` (`m ≥ 3`) -/

private def torusF0 (m : ℕ) (p : ZMod m × ZMod m) : ZMod m × ZMod m :=
  if p.1 + p.2 = (-1 : ZMod m) then (p.1, p.2 + 1) else (p.1 + 1, p.2)

private def torusF1 (m : ℕ) (p : ZMod m × ZMod m) : ZMod m × ZMod m :=
  if p.1 + p.2 = (-1 : ZMod m) then (p.1 + 1, p.2) else (p.1, p.2 + 1)

private lemma torusF0_iterate_row {m : ℕ} (hm : 3 ≤ m) (y : ZMod m) :
    ∀ b : ℕ, b < m →
      (torusF0 m)^[b] (-y, y) = (-y + (b : ZMod m), y)
  | 0, _ => by simp
  | b + 1, hb => by
    have : NeZero m := ⟨by omega⟩
    rw [Function.iterate_succ_apply', torusF0_iterate_row hm y b (by omega)]
    unfold torusF0
    have hsum : -y + (b : ZMod m) + y = (b : ZMod m) := by ring
    have hne : (b : ZMod m) ≠ (-1 : ZMod m) := by
      intro heq
      have h0 : ((b + 1 : ℕ) : ZMod m) = 0 := by
        push_cast
        rw [heq]
        ring
      have hdvd : m ∣ (b + 1) := (ZMod.natCast_eq_zero_iff (b + 1) m).mp h0
      have hle : m ≤ b + 1 := Nat.le_of_dvd (Nat.succ_pos b) hdvd
      omega
    rw [hsum, if_neg hne]
    ext
    · push_cast
      ring
    · rfl

private lemma torusF0_iterate_m {m : ℕ} (hm : 3 ≤ m) (y : ZMod m) :
    (torusF0 m)^[m] (-y, y) = (-(y + 1), y + 1) := by
  have hiter : (torusF0 m)^[m] (-y, y) = (torusF0 m)^[(m - 1) + 1] (-y, y) := by
    congr 1
    omega
  rw [hiter, Function.iterate_succ_apply', torusF0_iterate_row hm y (m - 1) (by omega)]
  unfold torusF0
  have hcast : ((m - 1 : ℕ) : ZMod m) = (-1 : ZMod m) := by
    have h1 : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
      have : ((m - 1 : ℕ) : ZMod m) + 1 = ((m : ℕ) : ZMod m) := by
        have hnat : ((m - 1 + 1 : ℕ) : ZMod m) = ((m : ℕ) : ZMod m) := by
          congr 1
          omega
        simpa [Nat.cast_add, Nat.cast_one] using hnat
      rw [this, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left h1
  have hsum : -y + ((m - 1 : ℕ) : ZMod m) + y = (-1 : ZMod m) := by
    rw [hcast]
    ring
  rw [hsum, if_pos rfl]
  ext
  · rw [hcast]
    ring
  · rfl

private lemma torusF0_iterate_mul_m {m : ℕ} (hm : 3 ≤ m) :
    ∀ a : ℕ, (torusF0 m)^[a * m] (0, 0) = (-(a : ZMod m), (a : ZMod m))
  | 0 => by simp
  | a + 1 => by
    have hmul : (a + 1) * m = m + a * m := by ring
    rw [hmul, Function.iterate_add_apply, torusF0_iterate_mul_m hm a, torusF0_iterate_m hm]
    simp

private lemma torusF0_strong {m : ℕ} (hm : 3 ≤ m) :
    IsStrong fun p q : ZMod m × ZMod m => q = torusF0 m p := by
  have : NeZero m := ⟨by omega⟩
  have hreach : ∀ p : ZMod m × ZMod m,
      ∃ k : ℕ, k < m * m ∧ (torusF0 m)^[k] (0, 0) = p := by
    intro ⟨x, y⟩
    let a := y.val
    let b := (x + y).val
    have ha : a < m := ZMod.val_lt y
    have hb : b < m := ZMod.val_lt (x + y)
    refine ⟨b + a * m, by nlinarith, ?_⟩
    rw [Function.iterate_add_apply, torusF0_iterate_mul_m hm a, torusF0_iterate_row hm _ b hb]
    ext
    · dsimp [a, b]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    · dsimp [a]
      exact ZMod.natCast_zmod_val y
  have hperiod : (torusF0 m)^[m * m] (0, 0) = (0, 0) := by
    rw [torusF0_iterate_mul_m hm m, ZMod.natCast_self, neg_zero]
  intro p q
  obtain ⟨kp, hkp, hp⟩ := hreach p
  obtain ⟨kq, _, hq⟩ := hreach q
  have hp0 : Relation.ReflTransGen (fun u v => v = torusF0 m u) p (0, 0) := by
    have hback : (torusF0 m)^[m * m - kp] p = (0, 0) := by
      rw [← hp, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hkp), hperiod]
    rw [← hback]
    exact reflTransGen_iterate (torusF0 m) p (m * m - kp)
  have h0q : Relation.ReflTransGen (fun u v => v = torusF0 m u) (0, 0) q := by
    rw [← hq]
    exact reflTransGen_iterate (torusF0 m) (0, 0) kq
  exact hp0.trans h0q

private lemma torusF1_strong {m : ℕ} (hm : 3 ≤ m) :
    IsStrong fun p q : ZMod m × ZMod m => q = torusF1 m p := by
  have hconj : ∀ p : ZMod m × ZMod m, torusF1 m (Prod.swap p) = Prod.swap (torusF0 m p) := by
    intro ⟨x, y⟩
    unfold torusF1 torusF0
    dsimp [Prod.swap]
    by_cases h : x + y = (-1 : ZMod m)
    · have h' : y + x = (-1 : ZMod m) := by rw [add_comm, h]
      simp [h, h']
    · have h' : y + x ≠ (-1 : ZMod m) := by rw [add_comm]; exact h
      simp [h, h']
  intro p q
  have h := torusF0_strong hm (Prod.swap p) (Prod.swap q)
  have hmap : ∀ u v : ZMod m × ZMod m,
      Relation.ReflTransGen (fun a b => b = torusF0 m a) u v →
      Relation.ReflTransGen (fun a b => b = torusF1 m a) (Prod.swap u) (Prod.swap v) := by
    intro u v huv
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      refine Relation.ReflTransGen.tail ih ?_
      rw [hbc, hconj]
  simpa using hmap (Prod.swap p) (Prod.swap q) h

private lemma solve_square_torus {V : Type}
    {D : V → V → Prop} {m : ℕ} (hm : 3 ≤ m) (e : V ≃ ZMod m × ZMod m)
    (hD : ∀ u v, D u v ↔
      ((e v).1 = (e u).1 + 1 ∧ (e v).2 = (e u).2) ∨
      ((e v).1 = (e u).1 ∧ (e v).2 = (e u).2 + 1)) :
    ∃ c : V → V → Fin 2, ∀ i : Fin 2, IsStrong fun a b => D a b ∧ c a b = i := by
  classical
  have : NeZero m := ⟨by omega⟩
  have h1ne0 : (1 : ZMod m) ≠ 0 := by
    intro h
    have hdvd : m ∣ 1 := by
      have h' : ((1 : ℕ) : ZMod m) = 0 := by simpa using h
      exact (ZMod.natCast_eq_zero_iff 1 m).mp h'
    have hle : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  have hf_ne : ∀ p : ZMod m × ZMod m, torusF1 m p ≠ torusF0 m p := by
    intro ⟨x, y⟩ heq
    unfold torusF1 torusF0 at heq
    split_ifs at heq
    · have h1 := congrArg Prod.fst heq
      dsimp at h1
      have h0 := congrArg (fun z => z - x) h1
      simp at h0
      exact h1ne0 h0
    · have h1 := congrArg Prod.fst heq
      dsimp at h1
      have h0 := congrArg (fun z => z - x) h1.symm
      simp at h0
      exact h1ne0 h0
  have hf0_D : ∀ u v, e v = torusF0 m (e u) → D u v := by
    intro u v huv
    rw [hD u v, huv]
    unfold torusF0
    split_ifs
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  have hf1_D : ∀ u v, e v = torusF1 m (e u) → D u v := by
    intro u v huv
    rw [hD u v, huv]
    unfold torusF1
    split_ifs
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  let c : V → V → Fin 2 := fun u v => if e v = torusF0 m (e u) then 0 else 1
  have htransport : ∀ {R : (ZMod m × ZMod m) → (ZMod m × ZMod m) → Prop},
      IsStrong R → IsStrong fun u v : V => R (e u) (e v) := by
    intro R hR x y
    have h := hR (e x) (e y)
    have hmap : ∀ a b, Relation.ReflTransGen R a b →
        Relation.ReflTransGen (fun u v : V => R (e u) (e v)) (e.symm a) (e.symm b) := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        refine Relation.ReflTransGen.tail ih ?_
        simpa using hbc
    simpa using hmap (e x) (e y) h
  refine ⟨c, fun i => ?_⟩
  fin_cases i
  · exact isStrong_mono
      (fun u v h => ⟨hf0_D u v h, by simp [c, h]⟩)
      (htransport (torusF0_strong hm))
  · exact isStrong_mono
      (fun u v h => ⟨hf1_D u v h, by simp [c, h, hf_ne]⟩)
      (htransport (torusF1_strong hm))

end OMAProof.BJYDigraphs

/-! ### Main theorem: `H1` at optimal `k = 2` -/

theorem OMA.solution :
    OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R1.H1 := by
  refine ⟨2, fun V _ _ D hloop hstrong hQ => ?_⟩
  rcases hQ with hcard | hsym | h2ec | ⟨htourn, hdeg⟩ | ⟨m, hm, e, hD⟩
  · refine ⟨fun _ _ => 0, fun _ x y => ?_⟩
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
    rw [Subsingleton.elim x y]
  · exact OMAProof.BJYDigraphs.solve_symTwoEdgeConnected hloop
      (OMAProof.BJYDigraphs.symTwoEdgeConnected_of_symm hstrong hsym)
  · exact OMAProof.BJYDigraphs.solve_symTwoEdgeConnected hloop h2ec
  · exact OMAProof.BJYDigraphs.solve_high_deg_tournament hloop htourn hdeg
  · exact OMAProof.BJYDigraphs.solve_square_torus hm e hD
