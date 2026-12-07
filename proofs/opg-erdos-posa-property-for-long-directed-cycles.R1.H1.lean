-- Credit: @dynamicwebpaige
import OMAReductions.R_opg_erdos_posa_property_for_long_directed_cycles_R1

/-!
# Proof of `H1` for `opg-erdos-posa-property-for-long-directed-cycles.R1`

Proves the Erdos-Posa property for directed cycles of length at least `ℓ` in all four regimes
of `OMA.R_opg_erdos_posa_property_for_long_directed_cycles_R1.H1`:

1. `n ≤ 1`: trivial (empty packing for `n = 0`; single cycle or empty hitting set for `n = 1`).
2. All semicomplete digraphs (`∀ u v, u ≠ v → D.Adj u v ∨ D.Adj v u`) for all `ℓ ≥ 2` and `n`:
   proved via Moon's 1966 Pancyclicity Theorem for strongly connected semicomplete digraphs
   together with greedy short-cycle packing (`t = (n - 1) * max 3 ℓ`).
3. All symmetric digraphs (`∀ u v, D.Adj u v → D.Adj v u`) at `ℓ = 2`:
   every cycle of length at least `2` yields a directed `2`-cycle, so greedy packing gives
   `t = 2 * (n - 1)`.
4. All symmetric digraphs at `ℓ = 3` (the classical 1965 Erdos-Posa theorem for all finite
   undirected graphs): proved via a maximum-edge `{0, 2, 3}`-degree subgraph `H`, a pigeonhole
   short-cycle bound on the cubic vertices `U` of `H`, Euler-excess pruning for packing in `H`,
   and maximality analysis of `H` (`t = 64 * 2 ^ n + 2 * n`).
-/

namespace OMAProof.ErdosPosaDir

open OMA.S_opg_erdos_posa_property_for_long_directed_cycles
open Classical

/-! ### Section 1: `finRotate` utilities and cycle rotation -/

private lemma finRotate_val_eq {m : ℕ} (i : Fin m) :
    (finRotate m i).val = (i.val + 1) % m := by
  cases m with
  | zero => exact i.elim0
  | succ k =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last k
    · subst h
      simp
    · rw [if_neg h]
      have hlt : i.val < k := Fin.val_lt_last h
      exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma finRotate_iterate_val {m : ℕ} (r : ℕ) (i : Fin m) :
    ((finRotate m)^[r] i).val = (i.val + r) % m := by
  induction r with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ r ih =>
    rw [Function.iterate_succ_apply', finRotate_val_eq, ih, Nat.mod_add_mod, Nat.add_assoc]

private lemma finRotate_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    finRotate m i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_val_eq] at hv
  by_cases hlt : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have heq : i.val + 1 = m := by omega
    rw [heq, Nat.mod_self] at hv
    omega

private lemma finRotate_ne_symm {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    finRotate m i ≠ (finRotate m).symm i := by
  intro h
  have h2 : (finRotate m)^[2] i = i := by
    change finRotate m (finRotate m i) = i
    rw [h, Equiv.apply_symm_apply]
  have hv := congrArg Fin.val h2
  rw [finRotate_iterate_val] at hv
  have hi := i.isLt
  by_cases hlt : i.val + 2 < m
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have hlt2 : i.val + 2 - m < m := by omega
    have hmod : (i.val + 2) % m = i.val + 2 - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
    rw [hmod] at hv
    omega

private lemma exists_transition_finRotate {m : ℕ} (P : Fin m → Prop)
    (h1 : ∃ i, P i) (h2 : ∃ j, ¬ P j) :
    ∃ i : Fin m, P i ∧ ¬ P (finRotate m i) := by
  by_contra hno
  push Not at hno
  obtain ⟨i₀, hi₀⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have hiter : ∀ r : ℕ, P ((finRotate m)^[r] i₀) := by
    intro r
    induction r with
    | zero => simpa using hi₀
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact hno _ ih
  have heq : (finRotate m)^[m - i₀.val + j.val] i₀ = j := by
    apply Fin.ext
    rw [finRotate_iterate_val]
    have hi := i₀.isLt
    have hjlt := j.isLt
    have hsum : i₀.val + (m - i₀.val + j.val) = m + j.val := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hjlt]
  exact hj (heq ▸ hiter (m - i₀.val + j.val))

private def rotCycle {V : Type} {m : ℕ} (c : Fin m → V) (r : ℕ) (i : Fin m) : V :=
  c ((finRotate m)^[r] i)

private lemma rotCycle_isDirectedCycle {V : Type} {D : Digraph V} {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle D c) (r : ℕ) :
    IsDirectedCycle D (rotCycle c r) := by
  refine ⟨hc.1.comp ((finRotate m).injective.iterate r), fun i => ?_⟩
  dsimp [rotCycle]
  have hcomm : (finRotate m)^[r] (finRotate m i) = finRotate m ((finRotate m)^[r] i) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  rw [hcomm]
  exact hc.2 _

private lemma rotCycle_range {V : Type} {m : ℕ} (c : Fin m → V) (r : ℕ) :
    Set.range (rotCycle c r) = Set.range c := by
  ext v
  simp only [Set.mem_range, rotCycle]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨((finRotate m).symm)^[r] i, ?_⟩
    have hinv : (finRotate m)^[r] (((finRotate m).symm)^[r] i) = i := by
      induction r generalizing i with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih,
            Equiv.apply_symm_apply]
    rw [hinv]

/-! ### Section 2: General greedy packing lemma, `n ≤ 1`, and symmetric `ℓ = 2` -/

private def CycleIn {V : Type} (D : Digraph V) (W : Finset V) {m : ℕ} (c : Fin m → V) : Prop :=
  IsDirectedCycle D c ∧ ∀ i, c i ∈ W

private lemma greedy_packing {V : Type} (D : Digraph V) (ℓ K : ℕ)
    (hshort : ∀ (W : Finset V) (m : ℕ) (c : Fin m → V), ℓ ≤ m → CycleIn D W c →
      ∃ (m' : ℕ) (c' : Fin m' → V), ℓ ≤ m' ∧ m' ≤ K ∧ CycleIn D W c') :
    ∀ (n : ℕ) (W : Finset V),
      (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
          (∀ j, ℓ ≤ len j ∧ CycleIn D W (C j)) ∧
          ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
      (∃ T : Finset V, T.card ≤ (n - 1) * K ∧
          ∀ (m : ℕ) (c : Fin m → V), ℓ ≤ m → CycleIn D W c → ∃ i, c i ∈ T) := by
  intro n
  induction n with
  | zero =>
    intro W
    exact Or.inl ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro W
    by_cases hcy : ∃ (m : ℕ) (c : Fin m → V), ℓ ≤ m ∧ CycleIn D W c
    · obtain ⟨m, c, hm, hc⟩ := hcy
      obtain ⟨m₀, c₀, hm₀, hm₀K, hc₀⟩ := hshort W m c hm hc
      cases n with
      | zero =>
        refine Or.inl ⟨fun _ => m₀, fun _ => c₀, fun _ => ⟨hm₀, hc₀⟩, ?_⟩
        intro i j hij
        exact (hij (Fin.ext (by omega))).elim
      | succ n' =>
        let S₀ : Finset V := Finset.univ.image c₀
        have hS₀_card : S₀.card ≤ K :=
          le_trans (Finset.card_image_le.trans (by simp)) hm₀K
        rcases ih (W \ S₀) with ⟨len, C, hC, hdisj⟩ | ⟨T', hT', hhit'⟩
        · let len' : Fin (n' + 1 + 1) → ℕ := Fin.cons m₀ len
          let C' : (j : Fin (n' + 1 + 1)) → Fin (len' j) → V :=
            Fin.cases (motive := fun j => Fin (len' j) → V) c₀ C
          refine Or.inl ⟨len', C', ?_, ?_⟩
          · intro j
            refine Fin.cases (motive := fun j => ℓ ≤ len' j ∧ CycleIn D W (C' j)) ?_ ?_ j
            · exact ⟨hm₀, hc₀⟩
            · intro j'
              exact ⟨(hC j').1, (hC j').2.1, fun k => (Finset.mem_sdiff.mp ((hC j').2.2 k)).1⟩
          · intro i j hij
            refine Fin.cases (motive := fun i => ∀ j, i ≠ j →
                Disjoint (Set.range (C' i)) (Set.range (C' j))) ?_ ?_ i j hij
            · intro j hij'
              refine Fin.cases (motive := fun j => (0 : Fin (n' + 1 + 1)) ≠ j →
                  Disjoint (Set.range (C' 0)) (Set.range (C' j))) ?_ ?_ j hij'
              · intro h0; exact (h0 rfl).elim
              · intro j' _
                rw [Set.disjoint_left]
                rintro v ⟨k₁, rfl⟩ ⟨k₂, hk₂⟩
                change C j' k₂ = c₀ k₁ at hk₂
                have hmemS₀ : c₀ k₁ ∈ S₀ := Finset.mem_image_of_mem c₀ (Finset.mem_univ k₁)
                have hnotS₀ : C j' k₂ ∉ S₀ := (Finset.mem_sdiff.mp ((hC j').2.2 k₂)).2
                exact hnotS₀ (hk₂.symm ▸ hmemS₀)
            · intro i' j hij'
              refine Fin.cases (motive := fun j => i'.succ ≠ j →
                  Disjoint (Set.range (C' i'.succ)) (Set.range (C' j))) ?_ ?_ j hij'
              · intro _
                rw [Set.disjoint_left]
                rintro v ⟨k₁, rfl⟩ ⟨k₂, hk₂⟩
                change c₀ k₂ = C i' k₁ at hk₂
                have hmemS₀ : c₀ k₂ ∈ S₀ := Finset.mem_image_of_mem c₀ (Finset.mem_univ k₂)
                have hnotS₀ : C i' k₁ ∉ S₀ := (Finset.mem_sdiff.mp ((hC i').2.2 k₁)).2
                exact hnotS₀ (hk₂ ▸ hmemS₀)
              · intro j' hij''
                exact hdisj i' j' (fun h => hij'' (by subst h; rfl))
        · refine Or.inr ⟨T' ∪ S₀, ?_, ?_⟩
          · calc (T' ∪ S₀).card
                ≤ T'.card + S₀.card := Finset.card_union_le T' S₀
              _ ≤ (n' + 1 - 1) * K + K := Nat.add_le_add hT' hS₀_card
              _ = (n' + 1 + 1 - 1) * K := by simp [Nat.succ_mul]
          · intro m₁ c₁ hm₁ hc₁
            by_cases hhit0 : ∃ i, c₁ i ∈ S₀
            · obtain ⟨i, hi⟩ := hhit0
              exact ⟨i, Finset.mem_union_right T' hi⟩
            · push Not at hhit0
              have hc₁' : CycleIn D (W \ S₀) c₁ :=
                ⟨hc₁.1, fun i => Finset.mem_sdiff.mpr ⟨hc₁.2 i, hhit0 i⟩⟩
              obtain ⟨i, hi⟩ := hhit' m₁ c₁ hm₁ hc₁'
              exact ⟨i, Finset.mem_union_left S₀ hi⟩
    · refine Or.inr ⟨∅, by simp, fun m c hm hc => (hcy ⟨m, c, hm, hc⟩).elim⟩

private lemma case_n_le_one {V : Type} [Fintype V] (D : Digraph V) {ℓ n t : ℕ} (hn : n ≤ 1) :
    (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
        (∀ j, ℓ ≤ len j ∧ IsDirectedCycle D (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ t ∧ ∀ (m : ℕ) (c : Fin m → V), ℓ ≤ m → IsDirectedCycle D c →
        ∃ i, c i ∈ T) := by
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · exact Or.inl ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  · by_cases h : ∃ (m : ℕ) (c : Fin m → V), ℓ ≤ m ∧ IsDirectedCycle D c
    · obtain ⟨m, c, hm, hc⟩ := h
      refine Or.inl ⟨fun _ => m, fun _ => c, fun _ => ⟨hm, hc⟩, ?_⟩
      intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
    · exact Or.inr ⟨∅, Nat.zero_le t, fun m c hm hc => (h ⟨m, c, hm, hc⟩).elim⟩

private lemma case_sym_two {V : Type} [Fintype V] (D : Digraph V) (n : ℕ)
    (hsym : ∀ u v : V, D.Adj u v → D.Adj v u) :
    (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
        (∀ j, 2 ≤ len j ∧ IsDirectedCycle D (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ (n - 1) * 2 ∧ ∀ (m : ℕ) (c : Fin m → V), 2 ≤ m →
        IsDirectedCycle D c → ∃ i, c i ∈ T) := by
  have hshort : ∀ (W : Finset V) (m : ℕ) (c : Fin m → V), 2 ≤ m → CycleIn D W c →
      ∃ (m' : ℕ) (c' : Fin m' → V), 2 ≤ m' ∧ m' ≤ 2 ∧ CycleIn D W c' := by
    intro W m c hm hc
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hrot0 : finRotate m i0 = i1 := by
      apply Fin.ext
      rw [finRotate_val_eq]
      dsimp [i0, i1]
      exact Nat.mod_eq_of_lt (by omega)
    have hadj01 : D.Adj (c i0) (c i1) := hrot0 ▸ hc.1.2 i0
    have hadj10 : D.Adj (c i1) (c i0) := hsym _ _ hadj01
    have hne : c i0 ≠ c i1 := fun h => by
      have := hc.1.1 h
      have := congrArg Fin.val this
      dsimp [i0, i1] at this
      omega
    let c' : Fin 2 → V := ![c i0, c i1]
    refine ⟨2, c', le_rfl, le_rfl, ⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hne hab).elim
      · exact (hne hab.symm).elim
      · rfl
    · intro a
      fin_cases a
      · simpa [c', finRotate_apply] using hadj01
      · simpa [c', finRotate_apply] using hadj10
    · intro a
      fin_cases a
      · exact hc.2 i0
      · exact hc.2 i1
  rcases greedy_packing D 2 2 hshort n Finset.univ with ⟨len, C, hC, hdisj⟩ | ⟨T, hT, hhit⟩
  · exact Or.inl ⟨len, C, fun j => ⟨(hC j).1, (hC j).2.1⟩, hdisj⟩
  · exact Or.inr ⟨T, hT, fun m c hm hc => hhit m c hm ⟨hc, fun _ => Finset.mem_univ _⟩⟩

/-! ### Section 3: Moon's 1966 Pancyclicity Theorem and semicomplete digraphs -/

private def ReachIn {V : Type} (D : Digraph V) (S : Finset V) : V → V → Prop :=
  Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.Adj x y)

private lemma reachIn_closed {V : Type} {D : Digraph V} {S C : Finset V}
    (hno : ∀ a ∈ C, ∀ b ∈ S, b ∉ C → ¬ D.Adj a b) {u v : V}
    (hr : ReachIn D S u v) (hu : u ∈ C) : v ∈ C := by
  induction hr with
  | refl => exact hu
  | tail _ hstep ih =>
    by_contra hnot
    exact hno _ ih _ hstep.2.1 hnot hstep.2.2

private lemma cycle_stronglyConnected {V : Type} {D : Digraph V} {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle D c) :
    ∀ u ∈ Finset.univ.image c, ∀ v ∈ Finset.univ.image c,
      ReachIn D (Finset.univ.image c) u v := by
  intro u hu v hv
  rcases Finset.mem_image.mp hu with ⟨i, -, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩
  have hiter : ∀ r : ℕ,
      ReachIn D (Finset.univ.image c) (c i) (c ((finRotate m)^[r] i)) := by
    intro r
    induction r with
    | zero => exact Relation.ReflTransGen.refl
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.ReflTransGen.tail ih
        ⟨Finset.mem_image_of_mem c (Finset.mem_univ _),
         Finset.mem_image_of_mem c (Finset.mem_univ _),
         hc.2 _⟩
  have heq : (finRotate m)^[m - i.val + j.val] i = j := by
    apply Fin.ext
    rw [finRotate_iterate_val]
    have hi := i.isLt
    have hj := j.isLt
    have hsum : i.val + (m - i.val + j.val) = m + j.val := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  exact heq ▸ hiter (m - i.val + j.val)

private lemma mkCycle3 {V : Type} {D : Digraph V} {S : Finset V} {x y z : V}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (h1 : D.Adj x y) (h2 : D.Adj y z) (h3 : D.Adj z x) :
    ∃ c : Fin 3 → V, CycleIn D S c := by
  refine ⟨![x, y, z], ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · intro i
    fin_cases i
    · simpa [finRotate_apply] using h1
    · simpa [finRotate_apply] using h2
    · simpa [finRotate_apply] using h3
  · intro i
    fin_cases i <;> assumption

private lemma moon_base_three {V : Type} {D : Digraph V}
    (hsemi : ∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u)
    {S : Finset V} (hcard : 3 ≤ S.card)
    (hsc : ∀ u ∈ S, ∀ v ∈ S, ReachIn D S u v) :
    ∃ c : Fin 3 → V, CycleIn D S c := by
  by_contra hno3
  have no3 : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      x ≠ y → y ≠ z → z ≠ x → D.Adj x y → D.Adj y z → ¬ D.Adj z x := by
    intro x hx y hy z hz hxy hyz hzx h1 h2 h3
    exact hno3 (mkCycle3 hx hy hz hxy hyz hzx h1 h2 h3)
  let Strict : V → V → Prop := fun a b => D.Adj a b ∧ ¬ D.Adj b a
  let outS : V → Finset V := fun a => S.filter (fun b => b ≠ a ∧ Strict a b)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, huS, humin⟩ := S.exists_min_image (fun a => (outS a).card) hS_ne
  have hstrict_trans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      x ≠ y → y ≠ z → z ≠ x → Strict x y → Strict y z → Strict x z := by
    intro x hx y hy z hz hxy hyz hzx h1 h2
    have hnzx : ¬ D.Adj z x := no3 x hx y hy z hz hxy hyz hzx h1.1 h2.1
    rcases hsemi x z hzx.symm with hxz | hzx'
    · exact ⟨hxz, hnzx⟩
    · exact (hnzx hzx').elim
  have hout_empty : ∀ v ∈ S, v ≠ u → ¬ Strict u v := by
    intro v hvS hvu hst
    have hsub : outS v ⊂ outS u := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro w hw
        simp only [outS, Finset.mem_filter] at hw ⊢
        obtain ⟨hwS, hwv, hvw⟩ := hw
        have hwu : w ≠ u := by
          intro heq
          subst heq
          exact hst.2 hvw.1
        exact ⟨hwS, hwu, hstrict_trans u huS v hvS w hwS hvu.symm hwv.symm hwu hst hvw⟩
      · intro heq
        have hv_in : v ∈ outS u := Finset.mem_filter.mpr ⟨hvS, hvu, hst⟩
        rw [← heq] at hv_in
        exact (Finset.mem_filter.mp hv_in).2.1 rfl
    have hlt := Finset.card_lt_card hsub
    have hle := humin v hvS
    omega
  let C : Finset V := S.filter (fun x => x = u ∨ (D.Adj u x ∧ D.Adj x u))
  have hC_card : C.card ≤ 2 := by
    let C' := C.erase u
    have hC'_sub : C'.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      have hx' := Finset.mem_erase.mp hx
      have hy' := Finset.mem_erase.mp hy
      have hxC := Finset.mem_filter.mp hx'.2
      have hyC := Finset.mem_filter.mp hy'.2
      have hsymx : D.Adj u x ∧ D.Adj x u := hxC.2.resolve_left hx'.1
      have hsymy : D.Adj u y ∧ D.Adj y u := hyC.2.resolve_left hy'.1
      by_contra hxy
      rcases hsemi x y hxy with h1 | h2
      · exact no3 u huS x hxC.1 y hyC.1 hx'.1.symm hxy hy'.1 hsymx.1 h1 hsymy.2
      · exact no3 u huS y hyC.1 x hxC.1 hy'.1.symm (Ne.symm hxy) hx'.1 hsymy.1 h2 hsymx.2
    have huC : u ∈ C := Finset.mem_filter.mpr ⟨huS, Or.inl rfl⟩
    have hcer : C'.card + 1 = C.card := Finset.card_erase_add_one huC
    omega
  have hex_out : ∃ z ∈ S, z ∉ C := by
    by_contra hall
    push Not at hall
    have hsub : S ⊆ C := fun z hz => hall z hz
    have := Finset.card_le_card hsub
    omega
  obtain ⟨z, hzS, hzC⟩ := hex_out
  have hno_leave : ∀ a ∈ C, ∀ b ∈ S, b ∉ C → ¬ D.Adj a b := by
    intro a haC b hbS hbC
    have hbu : b ≠ u := fun h => hbC (Finset.mem_filter.mpr ⟨hbS, Or.inl h⟩)
    have hnot_sym : ¬ (D.Adj u b ∧ D.Adj b u) := fun h =>
      hbC (Finset.mem_filter.mpr ⟨hbS, Or.inr h⟩)
    have hbu_strict : D.Adj b u ∧ ¬ D.Adj u b := by
      rcases hsemi u b hbu.symm with hub | hbu'
      · have hnbu : ¬ D.Adj b u := fun h => hnot_sym ⟨hub, h⟩
        exact (hout_empty b hbS hbu ⟨hub, hnbu⟩).elim
      · exact ⟨hbu', fun hub => hnot_sym ⟨hub, hbu'⟩⟩
    have haC' := Finset.mem_filter.mp haC
    rcases haC'.2 with rfl | hsym_a
    · exact hbu_strict.2
    · have hab : a ≠ b := fun h => hbC (h ▸ haC)
      by_cases hau' : a = u
      · subst hau'
        exact hbu_strict.2
      · intro hadj
        exact no3 u huS a haC'.1 b hbS (Ne.symm hau') hab hbu hsym_a.1 hadj hbu_strict.1
  have huC : u ∈ C := Finset.mem_filter.mpr ⟨huS, Or.inl rfl⟩
  exact hzC (reachIn_closed hno_leave (hsc u huS z hzS) huC)

private lemma moon_step {V : Type} {D : Digraph V}
    (hsemi : ∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u)
    {S : Finset V} (hsc : ∀ u ∈ S, ∀ v ∈ S, ReachIn D S u v)
    {k : ℕ} (hk : 3 ≤ k) (hlt : k < S.card)
    {c : Fin k → V} (hc : CycleIn D S c) :
    ∃ c' : Fin (k + 1) → V, CycleIn D S c' := by
  let VC : Finset V := Finset.univ.image c
  have hVC_sub : VC ⊆ S := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    exact hc.2 i
  have hVC_card : VC.card = k := by
    rw [Finset.card_image_of_injective _ hc.1.1, Finset.card_fin]
  let R : Finset V := S \ VC
  have hR_ne : R.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : S ⊆ VC := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  by_cases hboth : ∃ x ∈ R, (∃ i : Fin k, D.Adj (c i) x) ∧ (∃ j : Fin k, D.Adj x (c j))
  · obtain ⟨x, hxR, ⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hboth
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hxR).1
    have hxVC : x ∉ VC := (Finset.mem_sdiff.mp hxR).2
    have hx_ne : ∀ i : Fin k, c i ≠ x := fun i h =>
      hxVC (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
    have hpair : ∃ i : Fin k, D.Adj (c i) x ∧ D.Adj x (c (finRotate k i)) := by
      by_cases hall : ∀ i : Fin k, D.Adj (c i) x
      · refine ⟨(finRotate k).symm j₀, hall _, ?_⟩
        rw [Equiv.apply_symm_apply]
        exact hj₀
      · push Not at hall
        obtain ⟨i, hi1, hi2⟩ := exists_transition_finRotate
          (fun i => D.Adj (c i) x) ⟨i₀, hi₀⟩ hall
        rcases hsemi (c (finRotate k i)) x (hx_ne _) with h1 | h2
        · exact (hi2 h1).elim
        · exact ⟨i, hi1, h2⟩
    obtain ⟨i, hi_in, hi_out⟩ := hpair
    let cr : Fin k → V := rotCycle c (i.val + 1)
    have hcr : IsDirectedCycle D cr := rotCycle_isDirectedCycle hc.1 (i.val + 1)
    have hcr0 : cr ⟨0, by omega⟩ = c (finRotate k i) := by
      change c ((finRotate k)^[i.val + 1] ⟨0, by omega⟩) = c (finRotate k i)
      congr 1
      apply Fin.ext
      rw [finRotate_iterate_val, finRotate_val_eq]
      dsimp
      rw [Nat.zero_add]
    have hcr_last : cr ⟨k - 1, by omega⟩ = c i := by
      change c ((finRotate k)^[i.val + 1] ⟨k - 1, by omega⟩) = c i
      congr 1
      apply Fin.ext
      rw [finRotate_iterate_val]
      have hsum : (⟨k - 1, by omega⟩ : Fin k).val + (i.val + 1) = k + i.val := by dsimp; omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    let c' : Fin (k + 1) → V := fun a => if h : a.val < k then cr ⟨a.val, h⟩ else x
    refine ⟨c', ⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      by_cases ha : a.val < k <;> by_cases hb : b.val < k
      · have hca : c' a = cr ⟨a.val, ha⟩ := dif_pos ha
        have hcb : c' b = cr ⟨b.val, hb⟩ := dif_pos hb
        rw [hca, hcb] at hab
        have hfin : (⟨a.val, ha⟩ : Fin k) = ⟨b.val, hb⟩ := hcr.1 hab
        have hval : a.val = b.val := congrArg (fun u : Fin k => u.val) hfin
        exact Fin.ext hval
      · have hca : c' a = cr ⟨a.val, ha⟩ := dif_pos ha
        have hcb : c' b = x := dif_neg hb
        rw [hca, hcb] at hab
        have : cr ⟨a.val, ha⟩ ∈ VC := by
          dsimp [cr, rotCycle]
          exact Finset.mem_image_of_mem c (Finset.mem_univ _)
        exact (hxVC (hab ▸ this)).elim
      · have hca : c' a = x := dif_neg ha
        have hcb : c' b = cr ⟨b.val, hb⟩ := dif_pos hb
        rw [hca, hcb] at hab
        have : cr ⟨b.val, hb⟩ ∈ VC := by
          dsimp [cr, rotCycle]
          exact Finset.mem_image_of_mem c (Finset.mem_univ _)
        exact (hxVC (hab.symm ▸ this)).elim
      · exact Fin.ext (by omega)
    · intro a
      by_cases h1 : a.val < k - 1
      · have ha : a.val < k := by omega
        have hrot : finRotate (k + 1) a = ⟨a.val + 1, by omega⟩ := by
          apply Fin.ext
          rw [finRotate_val_eq]
          exact Nat.mod_eq_of_lt (by omega)
        have hca : c' a = cr ⟨a.val, ha⟩ := dif_pos ha
        have hcb : c' (finRotate (k + 1) a) = cr ⟨a.val + 1, by omega⟩ := by
          rw [hrot]; exact dif_pos (by dsimp; omega)
        have hrotk : finRotate k ⟨a.val, ha⟩ = ⟨a.val + 1, by omega⟩ := by
          apply Fin.ext
          rw [finRotate_val_eq]
          dsimp
          exact Nat.mod_eq_of_lt (by omega)
        rw [hca, hcb, ← hrotk]
        exact hcr.2 ⟨a.val, ha⟩
      · by_cases h2 : a.val = k - 1
        · have ha : a.val < k := by omega
          have hrot : finRotate (k + 1) a = ⟨k, by omega⟩ := by
            apply Fin.ext
            rw [finRotate_val_eq]
            have : a.val + 1 = k := by omega
            rw [this]
            exact Nat.mod_eq_of_lt (by omega)
          have hca : c' a = cr ⟨k - 1, by omega⟩ := by
            rw [show c' a = cr ⟨a.val, ha⟩ from dif_pos ha]
            congr 1
            exact Fin.ext h2
          have hcb : c' (finRotate (k + 1) a) = x := by
            rw [hrot]; exact dif_neg (by dsimp; omega)
          rw [hca, hcb, hcr_last]
          exact hi_in
        · have ha : a.val = k := by omega
          have hrot : finRotate (k + 1) a = ⟨0, by omega⟩ := by
            apply Fin.ext
            rw [finRotate_val_eq, ha, Nat.mod_self]
          have hca : c' a = x := dif_neg (by omega)
          have hcb : c' (finRotate (k + 1) a) = cr ⟨0, by omega⟩ := by
            rw [hrot]; exact dif_pos (by dsimp; omega)
          rw [hca, hcb, hcr0]
          exact hi_out
    · intro a
      by_cases ha : a.val < k
      · rw [show c' a = cr ⟨a.val, ha⟩ from dif_pos ha]
        exact hc.2 _
      · rw [show c' a = x from dif_neg ha]
        exact hxS
  · push Not at hboth
    let A : Finset V := R.filter (fun x => ∀ i : Fin k, D.Adj (c i) x)
    let B : Finset V := R.filter (fun x => ∀ i : Fin k, D.Adj x (c i))
    have hR_part : ∀ x ∈ R,
        (x ∈ A ∧ ∀ i : Fin k, ¬ D.Adj x (c i)) ∨ (x ∈ B ∧ ∀ i : Fin k, ¬ D.Adj (c i) x) := by
      intro x hxR
      have hxVC : x ∉ VC := (Finset.mem_sdiff.mp hxR).2
      have hx_ne : ∀ i : Fin k, c i ≠ x := fun i h =>
        hxVC (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
      by_cases hex : ∃ i : Fin k, D.Adj (c i) x
      · left
        have hno : ∀ j : Fin k, ¬ D.Adj x (c j) := hboth x hxR hex
        refine ⟨Finset.mem_filter.mpr ⟨hxR, fun i => ?_⟩, hno⟩
        rcases hsemi (c i) x (hx_ne i) with h1 | h2
        · exact h1
        · exact (hno i h2).elim
      · push Not at hex
        right
        refine ⟨Finset.mem_filter.mpr ⟨hxR, fun i => ?_⟩, hex⟩
        rcases hsemi (c i) x (hx_ne i) with h1 | h2
        · exact (hex i h1).elim
        · exact h2
    have hA_no : ∀ a ∈ A, ∀ i : Fin k, ¬ D.Adj a (c i) := by
      intro a ha i
      have haR : a ∈ R := (Finset.mem_filter.mp ha).1
      exact hboth a haR ⟨⟨0, by omega⟩, (Finset.mem_filter.mp ha).2 ⟨0, by omega⟩⟩ i
    have hB_no : ∀ b ∈ B, ∀ i : Fin k, ¬ D.Adj (c i) b := by
      intro b hb i hci
      have hbR : b ∈ R := (Finset.mem_filter.mp hb).1
      exact hboth b hbR ⟨i, hci⟩ ⟨0, by omega⟩ ((Finset.mem_filter.mp hb).2 ⟨0, by omega⟩)
    have hAB_disj : ∀ x, x ∈ A → x ∉ B := by
      intro x hxA hxB
      exact hA_no x hxA ⟨0, by omega⟩ ((Finset.mem_filter.mp hxB).2 ⟨0, by omega⟩)
    have hA_ne : A.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨r₀, hr₀R⟩ := hR_ne
      have hr₀S : r₀ ∈ S := (Finset.mem_sdiff.mp hr₀R).1
      have hr₀VC : r₀ ∉ VC := (Finset.mem_sdiff.mp hr₀R).2
      have hno_leave : ∀ u ∈ VC, ∀ v ∈ S, v ∉ VC → ¬ D.Adj u v := by
        intro u huVC v hvS hvVC
        rcases Finset.mem_image.mp huVC with ⟨i, -, rfl⟩
        have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨hvS, hvVC⟩
        rcases hR_part v hvR with ⟨hvA, -⟩ | ⟨hvB, -⟩
        · rw [hemp] at hvA
          exact (Finset.notMem_empty v hvA).elim
        · exact hB_no v hvB i
      have hc0S : c ⟨0, by omega⟩ ∈ S := hc.2 ⟨0, by omega⟩
      have hc0VC : c ⟨0, by omega⟩ ∈ VC := Finset.mem_image_of_mem c (Finset.mem_univ _)
      exact hr₀VC (reachIn_closed hno_leave (hsc _ hc0S r₀ hr₀S) hc0VC)
    have hcross : ∃ a ∈ A, ∃ b ∈ B, D.Adj a b := by
      by_contra hno
      push Not at hno
      obtain ⟨a₀, ha₀A⟩ := hA_ne
      have ha₀S : a₀ ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha₀A).1).1
      have hc0S : c ⟨0, by omega⟩ ∈ S := hc.2 ⟨0, by omega⟩
      have hc0A : c ⟨0, by omega⟩ ∉ A := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2
          (Finset.mem_image_of_mem c (Finset.mem_univ _))
      have hno_leave : ∀ u ∈ A, ∀ v ∈ S, v ∉ A → ¬ D.Adj u v := by
        intro u huA v hvS hvA
        by_cases hvVC : v ∈ VC
        · rcases Finset.mem_image.mp hvVC with ⟨i, -, rfl⟩
          exact hA_no u huA i
        · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨hvS, hvVC⟩
          rcases hR_part v hvR with ⟨hvA', -⟩ | ⟨hvB, -⟩
          · exact (hvA hvA').elim
          · exact hno u huA v hvB
      exact hc0A (reachIn_closed hno_leave (hsc a₀ ha₀S _ hc0S) ha₀A)
    obtain ⟨a, haA, b, hbB, hab⟩ := hcross
    have haR : a ∈ R := (Finset.mem_filter.mp haA).1
    have hbR : b ∈ R := (Finset.mem_filter.mp hbB).1
    have haS : a ∈ S := (Finset.mem_sdiff.mp haR).1
    have hbS : b ∈ S := (Finset.mem_sdiff.mp hbR).1
    have haVC : a ∉ VC := (Finset.mem_sdiff.mp haR).2
    have hbVC : b ∉ VC := (Finset.mem_sdiff.mp hbR).2
    have hane_b : a ≠ b := fun h => hAB_disj a haA (h ▸ hbB)
    let c' : Fin (k + 1) → V := fun j =>
      if j.val = 0 then c ⟨0, by omega⟩
      else if j.val = 1 then a
      else if j.val = 2 then b
      else c ⟨j.val - 1, by omega⟩
    have hc'_mem : ∀ j : Fin (k + 1), c' j ∈ S := by
      intro j
      dsimp [c']
      split_ifs <;> first | exact hc.2 _ | exact haS | exact hbS
    have hc'_notVC_a : ∀ i : Fin k, c i ≠ a := fun i h =>
      haVC (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
    have hc'_notVC_b : ∀ i : Fin k, c i ≠ b := fun i h =>
      hbVC (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
    refine ⟨c', ⟨?_, ?_⟩, hc'_mem⟩
    · intro x y hxy
      dsimp [c'] at hxy
      split_ifs at hxy with hx0 hy0 hy1 hy2 hx1 hy0' hy1' hy2' hx2 hy0'' hy1'' hy2''
      · exact Fin.ext (by omega)
      · exact (hc'_notVC_a _ hxy).elim
      · exact (hc'_notVC_b _ hxy).elim
      · have := congrArg Fin.val (hc.1.1 hxy)
        dsimp at this
        omega
      · exact (hc'_notVC_a _ hxy.symm).elim
      · exact Fin.ext (by omega)
      · exact (hane_b hxy).elim
      · exact (hc'_notVC_a _ hxy.symm).elim
      · exact (hc'_notVC_b _ hxy.symm).elim
      · exact (hane_b hxy.symm).elim
      · exact Fin.ext (by omega)
      · exact (hc'_notVC_b _ hxy.symm).elim
      · have := congrArg Fin.val (hc.1.1 hxy)
        dsimp at this
        omega
      · exact (hc'_notVC_a _ hxy).elim
      · exact (hc'_notVC_b _ hxy).elim
      · have := congrArg Fin.val (hc.1.1 hxy)
        dsimp at this
        exact Fin.ext (by omega)
    · intro j
      have hrot_val := finRotate_val_eq j
      by_cases hj0 : j.val = 0
      · have hrv : (finRotate (k + 1) j).val = 1 := by
          rw [hrot_val, hj0]
          exact Nat.mod_eq_of_lt (by omega)
        have h1 : c' j = c ⟨0, by omega⟩ := by dsimp [c']; rw [if_pos hj0]
        have h2 : c' (finRotate (k + 1) j) = a := by
          dsimp [c']; rw [if_neg (by omega), if_pos hrv]
        rw [h1, h2]
        exact (Finset.mem_filter.mp haA).2 ⟨0, by omega⟩
      · by_cases hj1 : j.val = 1
        · have hrv : (finRotate (k + 1) j).val = 2 := by
            rw [hrot_val, hj1]
            exact Nat.mod_eq_of_lt (by omega)
          have h1 : c' j = a := by dsimp [c']; rw [if_neg hj0, if_pos hj1]
          have h2 : c' (finRotate (k + 1) j) = b := by
            dsimp [c']; rw [if_neg (by omega), if_neg (by omega), if_pos hrv]
          rw [h1, h2]
          exact hab
        · by_cases hj2 : j.val = 2
          · have hrv : (finRotate (k + 1) j).val = 3 := by
              rw [hrot_val, hj2]
              exact Nat.mod_eq_of_lt (by omega)
            have h1 : c' j = b := by dsimp [c']; rw [if_neg hj0, if_neg hj1, if_pos hj2]
            have h2 : c' (finRotate (k + 1) j) = c ⟨2, by omega⟩ := by
              dsimp [c']
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              congr 1
              apply Fin.ext
              dsimp
              omega
            rw [h1, h2]
            exact (Finset.mem_filter.mp hbB).2 ⟨2, by omega⟩
          · by_cases hjk : j.val = k
            · have hrv : (finRotate (k + 1) j).val = 0 := by
                rw [hrot_val, hjk, Nat.mod_self]
              have h1 : c' j = c ⟨k - 1, by omega⟩ := by
                dsimp [c']
                rw [if_neg hj0, if_neg hj1, if_neg hj2]
                congr 1
                apply Fin.ext
                dsimp
                omega
              have h2 : c' (finRotate (k + 1) j) = c ⟨0, by omega⟩ := by
                dsimp [c']; rw [if_pos hrv]
              have hrotk : finRotate k ⟨k - 1, by omega⟩ = ⟨0, by omega⟩ := by
                apply Fin.ext
                rw [finRotate_val_eq]
                dsimp
                have : k - 1 + 1 = k := by omega
                rw [this, Nat.mod_self]
              rw [h1, h2, ← hrotk]
              exact hc.1.2 ⟨k - 1, by omega⟩
            · have hrv : (finRotate (k + 1) j).val = j.val + 1 := by
                rw [hrot_val]
                exact Nat.mod_eq_of_lt (by omega)
              have h1 : c' j = c ⟨j.val - 1, by omega⟩ := by
                dsimp [c']; rw [if_neg hj0, if_neg hj1, if_neg hj2]
              have h2 : c' (finRotate (k + 1) j) = c ⟨j.val, by omega⟩ := by
                dsimp [c']
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                congr 1
                apply Fin.ext
                dsimp
                omega
              have hrotk : finRotate k ⟨j.val - 1, by omega⟩ = ⟨j.val, by omega⟩ := by
                apply Fin.ext
                rw [finRotate_val_eq]
                dsimp
                have : j.val - 1 + 1 = j.val := by omega
                rw [this]
                exact Nat.mod_eq_of_lt (by omega)
              rw [h1, h2, ← hrotk]
              exact hc.1.2 ⟨j.val - 1, by omega⟩

private lemma moon_pancyclic {V : Type} {D : Digraph V}
    (hsemi : ∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u)
    {S : Finset V} (hsc : ∀ u ∈ S, ∀ v ∈ S, ReachIn D S u v) :
    ∀ k : ℕ, 3 ≤ k → k ≤ S.card → ∃ c : Fin k → V, CycleIn D S c := by
  intro k hk hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => exact moon_base_three hsemi hle hsc
  | succ d ih =>
    obtain ⟨c, hc⟩ := ih (Nat.le_add_right 3 d) (Nat.le_of_succ_le hle)
    exact moon_step hsemi hsc (Nat.le_add_right 3 d) (Nat.lt_of_succ_le hle) hc

private lemma case_semicomplete {V : Type} [Fintype V] (D : Digraph V) (ℓ n : ℕ)
    (hsemi : ∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u) :
    (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
        (∀ j, ℓ ≤ len j ∧ IsDirectedCycle D (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ (n - 1) * max 3 ℓ ∧ ∀ (m : ℕ) (c : Fin m → V), ℓ ≤ m →
        IsDirectedCycle D c → ∃ i, c i ∈ T) := by
  have hshort : ∀ (W : Finset V) (m : ℕ) (c : Fin m → V), ℓ ≤ m → CycleIn D W c →
      ∃ (m' : ℕ) (c' : Fin m' → V), ℓ ≤ m' ∧ m' ≤ max 3 ℓ ∧ CycleIn D W c' := by
    intro W m c hm hc
    by_cases hle : m ≤ max 3 ℓ
    · exact ⟨m, c, hm, hle, hc⟩
    · let S : Finset V := Finset.univ.image c
      have hS_sub : S ⊆ W := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
        exact hc.2 i
      have hS_card : S.card = m := by
        rw [Finset.card_image_of_injective _ hc.1.1, Finset.card_fin]
      have hsc := cycle_stronglyConnected hc.1
      have hmax_le : max 3 ℓ ≤ S.card := by
        rw [hS_card]
        omega
      obtain ⟨c', hc'⟩ := moon_pancyclic hsemi hsc (max 3 ℓ) (le_max_left 3 ℓ) hmax_le
      exact ⟨max 3 ℓ, c', le_max_right 3 ℓ, le_rfl, hc'.1, fun i => hS_sub (hc'.2 i)⟩
  rcases greedy_packing D ℓ (max 3 ℓ) hshort n Finset.univ with
      ⟨len, C, hC, hdisj⟩ | ⟨T, hT, hhit⟩
  · exact Or.inl ⟨len, C, fun j => ⟨(hC j).1, (hC j).2.1⟩, hdisj⟩
  · exact Or.inr ⟨T, hT, fun m c hm hc => hhit m c hm ⟨hc, fun _ => Finset.mem_univ _⟩⟩

/-! ### Section 4: Classical 1965 Erdos-Posa theorem for finite simple graphs -/

private def symToSimple {V : Type} (D : Digraph V)
    (hsym : ∀ u v : V, D.Adj u v → D.Adj v u) : SimpleGraph V where
  Adj u v := u ≠ v ∧ D.Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, hsym _ _ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def IsSimpleCycle {V : Type} (G : SimpleGraph V) {m : ℕ} (c : Fin m → V) : Prop :=
  3 ≤ m ∧ Function.Injective c ∧ ∀ i : Fin m, G.Adj (c i) (c (finRotate m i))

private lemma isSimpleCycle_iff_directed {V : Type} {D : Digraph V}
    (hsym : ∀ u v : V, D.Adj u v → D.Adj v u) {m : ℕ} (hm : 3 ≤ m) {c : Fin m → V} :
    IsDirectedCycle D c ↔ IsSimpleCycle (symToSimple D hsym) c := by
  constructor
  · intro hc
    refine ⟨hm, hc.1, fun i => ⟨fun heq => finRotate_ne_self (by omega) i (hc.1 heq).symm, hc.2 i⟩⟩
  · intro hc
    exact ⟨hc.2.1, fun i => (hc.2.2 i).2⟩

private lemma isSimpleCycle_mono {V : Type} {H G : SimpleGraph V} (hle : H ≤ G)
    {m : ℕ} {c : Fin m → V} (hc : IsSimpleCycle H c) : IsSimpleCycle G c :=
  ⟨hc.1, hc.2.1, fun i => hle (hc.2.2 i)⟩

private def IsSub23 {V : Type} [Fintype V] (H : SimpleGraph V) : Prop :=
  ∀ v : V, H.degree v = 0 ∨ H.degree v = 2 ∨ H.degree v = 3

private noncomputable def activeVerts {V : Type} [Fintype V] (H : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun v => 0 < H.degree v)

private noncomputable def cubicVerts {V : Type} [Fintype V] (H : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun v => H.degree v = 3)

private def restrictAdj {V : Type} (H : SimpleGraph V) (P : V → V → Prop)
    (hsym : ∀ a b, P a b → P b a) : SimpleGraph V where
  Adj a b := H.Adj a b ∧ P a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, hsym _ _ h.2⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩

private lemma degree_eq_of_eq {V : Type} [Fintype V] {H K : SimpleGraph V} {v : V}
    [inst1 : Fintype (H.neighborSet v)] [inst2 : Fintype (K.neighborSet v)] (h : H = K) :
    @SimpleGraph.degree V H v inst1 = @SimpleGraph.degree V K v inst2 := by
  subst h
  rw [Subsingleton.elim inst1 inst2]

private lemma card_edgeFinset_eq_of_eq {V : Type} {H K : SimpleGraph V}
    [inst1 : Fintype H.edgeSet] [inst2 : Fintype K.edgeSet] (h : H = K) :
    (@SimpleGraph.edgeFinset V H inst1).card = (@SimpleGraph.edgeFinset V K inst2).card := by
  subst h
  rw [Subsingleton.elim inst1 inst2]

private lemma disjoint_of_adj_disjoint {V : Type} {H K : SimpleGraph V}
    (h : ∀ a b : V, H.Adj a b → ¬ K.Adj a b) : Disjoint H K := by
  rw [disjoint_iff]
  ext a b
  simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
  exact h a b

private lemma degree_sup_of_disjoint {V : Type} [Fintype V] {H K : SimpleGraph V}
    (h : Disjoint H K) (v : V)
    [Fintype ((H ⊔ K).neighborSet v)] [Fintype (H.neighborSet v)] [Fintype (K.neighborSet v)] :
    (H ⊔ K).degree v = H.degree v + K.degree v := by
  unfold SimpleGraph.degree
  rw [SimpleGraph.neighborFinset_sup_of_disjoint v h, Finset.card_disjUnion]

private lemma card_edgeFinset_sup_of_disjoint {V : Type} [Fintype V] {H K : SimpleGraph V}
    [Fintype (H ⊔ K).edgeSet] [Fintype H.edgeSet] [Fintype K.edgeSet]
    (h : Disjoint H K) :
    (H ⊔ K).edgeFinset.card = H.edgeFinset.card + K.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset_sup,
      Finset.card_union_of_disjoint (SimpleGraph.disjoint_edgeFinset.mpr h)]

private lemma degree_mono {V : Type} [Fintype V] {H K : SimpleGraph V}
    (hle : H ≤ K) (v : V)
    [Fintype (H.neighborSet v)] [Fintype (K.neighborSet v)] :
    H.degree v ≤ K.degree v := by
  unfold SimpleGraph.degree
  apply Finset.card_le_card
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact hle hw

private lemma two_mul_edges_eq_sub23 {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) :
    2 * H.edgeFinset.card = 2 * (activeVerts H).card + (cubicVerts H).card := by
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hpoint : ∀ v : V,
      H.degree v = (if 0 < H.degree v then 2 else 0) + (if H.degree v = 3 then 1 else 0) := by
    intro v
    rcases h23 v with h | h | h <;> simp [h]
  calc 2 * H.edgeFinset.card
      = ∑ v : V, H.degree v := hsum.symm
    _ = ∑ v : V, ((if 0 < H.degree v then 2 else 0) + (if H.degree v = 3 then 1 else 0)) := by
          refine Finset.sum_congr rfl fun v _ => hpoint v
    _ = (∑ v : V, if 0 < H.degree v then 2 else 0) +
        (∑ v : V, if H.degree v = 3 then 1 else 0) := Finset.sum_add_distrib
    _ = 2 * (activeVerts H).card + (cubicVerts H).card := by
          simp [activeVerts, cubicVerts, Finset.sum_ite, mul_comm]

/-! #### Subsection 4B: Euler excess under cycle deletion and degree-1 pruning -/

private lemma deleteCycle_excess {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) {m : ℕ} {c : Fin m → V} (hc : IsSimpleCycle H c) :
    let S : Finset V := Finset.univ.image c
    let H₁ : SimpleGraph V := restrictAdj H (fun a b => a ∉ S ∧ b ∉ S) (fun _ _ h => ⟨h.2, h.1⟩)
    H₁ ≤ H ∧
    (∀ v, H₁.degree v ≤ 3) ∧
    (∀ v ∈ S, H₁.degree v = 0) ∧
    (cubicVerts H).card + 2 * (activeVerts H₁).card ≤
      2 * H₁.edgeFinset.card + 2 * (S ∩ cubicVerts H).card := by
  intro S H₁
  have hle : H₁ ≤ H := fun _ _ h => h.1
  have hdeg3 : ∀ v, H₁.degree v ≤ 3 := by
    intro v
    have h1 := degree_mono hle v
    rcases h23 v with h | h | h <;> omega
  have hzero : ∀ v ∈ S, H₁.degree v = 0 := by
    intro v hv
    rw [SimpleGraph.degree_eq_zero]
    intro w hw
    exact hw.2.1 hv
  refine ⟨hle, hdeg3, hzero, ?_⟩
  let H_in : SimpleGraph V := restrictAdj H (fun a b => a ∈ S ∧ b ∈ S) (fun _ _ h => ⟨h.2, h.1⟩)
  let H_cross : SimpleGraph V :=
    restrictAdj H (fun a b => (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S))
      (fun _ _ h => h.symm.imp (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩))
  have hdisj_ic : Disjoint H_in H_cross := disjoint_of_adj_disjoint fun a b h1 h2 => by
    rcases h2.2 with ⟨-, hb⟩ | ⟨ha, -⟩
    · exact hb h1.2.2
    · exact ha h1.2.1
  have hdisj_1ic : Disjoint H₁ (H_in ⊔ H_cross) := disjoint_of_adj_disjoint fun a b h1 h2 => by
    rcases h2 with h2 | h2
    · exact h1.2.1 h2.2.1
    · rcases h2.2 with ⟨ha, -⟩ | ⟨-, hb⟩
      · exact h1.2.1 ha
      · exact h1.2.2 hb
  have hH_eq : H = H₁ ⊔ (H_in ⊔ H_cross) := by
    ext a b
    simp only [SimpleGraph.sup_adj]
    constructor
    · intro hab
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · exact Or.inr (Or.inl ⟨hab, ha, hb⟩)
      · exact Or.inr (Or.inr ⟨hab, Or.inl ⟨ha, hb⟩⟩)
      · exact Or.inr (Or.inr ⟨hab, Or.inr ⟨ha, hb⟩⟩)
      · exact Or.inl ⟨hab, ha, hb⟩
    · rintro (h | h | h) <;> exact h.1
  have hedges : H.edgeFinset.card =
      H₁.edgeFinset.card + H_in.edgeFinset.card + H_cross.edgeFinset.card := by
    calc H.edgeFinset.card
        = (H₁ ⊔ (H_in ⊔ H_cross)).edgeFinset.card := card_edgeFinset_eq_of_eq hH_eq
      _ = H₁.edgeFinset.card + (H_in ⊔ H_cross).edgeFinset.card :=
            card_edgeFinset_sup_of_disjoint hdisj_1ic
      _ = H₁.edgeFinset.card + (H_in.edgeFinset.card + H_cross.edgeFinset.card) := by
            rw [card_edgeFinset_sup_of_disjoint hdisj_ic]
      _ = H₁.edgeFinset.card + H_in.edgeFinset.card + H_cross.edgeFinset.card :=
            (Nat.add_assoc _ _ _).symm
  have hsum_in : ∑ v ∈ S, H_in.degree v = 2 * H_in.edgeFinset.card := by
    rw [← H_in.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_subset (Finset.subset_univ S) fun v _ hv => ?_
    rw [SimpleGraph.degree_eq_zero]
    intro w hw
    exact hv hw.2.1
  have hsum_cross_eq : ∑ v ∈ S, H_cross.degree v = ∑ w ∈ Sᶜ, H_cross.degree w := by
    have hL : ∀ v ∈ S, H_cross.degree v =
        ∑ w ∈ Sᶜ, if H_cross.Adj v w then 1 else 0 := by
      intro v hv
      unfold SimpleGraph.degree
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_compl]
      constructor
      · intro h
        refine ⟨?_, h⟩
        rcases h.2 with ⟨-, hwb⟩ | ⟨hva, -⟩
        · exact hwb
        · exact (hva hv).elim
      · exact fun h => h.2
    have hR : ∀ w ∈ Sᶜ, H_cross.degree w =
        ∑ v ∈ S, if H_cross.Adj w v then 1 else 0 := by
      intro w hw
      have hw' : w ∉ S := Finset.mem_compl.mp hw
      unfold SimpleGraph.degree
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      constructor
      · intro h
        refine ⟨?_, h⟩
        rcases h.2 with ⟨hwS, -⟩ | ⟨-, hvS⟩
        · exact (hw' hwS).elim
        · exact hvS
      · exact fun h => h.2
    calc ∑ v ∈ S, H_cross.degree v
        = ∑ v ∈ S, ∑ w ∈ Sᶜ, if H_cross.Adj v w then 1 else 0 :=
            Finset.sum_congr rfl hL
      _ = ∑ w ∈ Sᶜ, ∑ v ∈ S, if H_cross.Adj v w then 1 else 0 := Finset.sum_comm
      _ = ∑ w ∈ Sᶜ, ∑ v ∈ S, if H_cross.Adj w v then 1 else 0 := by
            refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
            simp [H_cross.adj_comm]
      _ = ∑ w ∈ Sᶜ, H_cross.degree w := (Finset.sum_congr rfl hR).symm
  have hsum_cross : ∑ v ∈ S, H_cross.degree v = H_cross.edgeFinset.card := by
    have htot := H_cross.sum_degrees_eq_twice_card_edges
    have hsplit : ∑ v : V, H_cross.degree v =
        (∑ v ∈ S, H_cross.degree v) + ∑ w ∈ Sᶜ, H_cross.degree w := by
      rw [← Finset.sum_union (disjoint_compl_right : Disjoint S Sᶜ)]
      simp
    omega
  have hsum_H_S : ∑ v ∈ S, H.degree v = 2 * H_in.edgeFinset.card + H_cross.edgeFinset.card := by
    rw [← hsum_in, ← hsum_cross, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    calc H.degree v
        = (H₁ ⊔ (H_in ⊔ H_cross)).degree v := degree_eq_of_eq hH_eq
      _ = H₁.degree v + (H_in ⊔ H_cross).degree v := degree_sup_of_disjoint hdisj_1ic v
      _ = H₁.degree v + (H_in.degree v + H_cross.degree v) := by
            rw [degree_sup_of_disjoint hdisj_ic v]
      _ = H_in.degree v + H_cross.degree v := by rw [hzero v hv, Nat.zero_add]
  have hsum_H_S2 : ∑ v ∈ S, H.degree v = 2 * S.card + (S ∩ cubicVerts H).card := by
    have hpt : ∀ v ∈ S, H.degree v = 2 + if v ∈ cubicVerts H then 1 else 0 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
      have hpos : 0 < H.degree (c i) := (hc.2.2 i).degree_pos_left
      rcases h23 (c i) with h0 | h2 | h3
      · omega
      · simp [cubicVerts, h2]
      · simp [cubicVerts, h3]
    calc ∑ v ∈ S, H.degree v
        = ∑ v ∈ S, (2 + if v ∈ cubicVerts H then 1 else 0) := Finset.sum_congr rfl hpt
      _ = (∑ _v ∈ S, 2) + ∑ v ∈ S, if v ∈ cubicVerts H then 1 else 0 := Finset.sum_add_distrib
      _ = 2 * S.card + (S ∩ cubicVerts H).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_boole, Finset.filter_mem_eq_inter]
            simp
  have hS_le_in : S.card ≤ H_in.edgeFinset.card := by
    have hS_card : S.card = m := by
      rw [Finset.card_image_of_injective _ hc.2.1, Finset.card_fin]
    rw [hS_card]
    let f : Fin m → Sym2 V := fun i => s(c i, c (finRotate m i))
    have hf_mem : Finset.univ.image f ⊆ H_in.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, -, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact ⟨hc.2.2 i, Finset.mem_image_of_mem c (Finset.mem_univ _),
             Finset.mem_image_of_mem c (Finset.mem_univ _)⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact hc.2.1 h1
      · have hi : i = finRotate m j := hc.2.1 h1
        have hj : finRotate m i = j := hc.2.1 h2
        have hsym : finRotate m j = (finRotate m).symm j := by
          rw [← hi]
          exact ((finRotate m).eq_symm_apply.mpr hj)
        exact (finRotate_ne_symm hc.1 j hsym).elim
    calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ H_in.edgeFinset.card := Finset.card_le_card hf_mem
  have hact_sub : activeVerts H₁ ⊆ activeVerts H \ S := by
    intro v hv
    have hvpos : 0 < H₁.degree v := (Finset.mem_filter.mp hv).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩, ?_⟩
    · have := degree_mono hle v
      omega
    · intro hvS
      have := hzero v hvS
      omega
  have hS_sub_act : S ⊆ activeVerts H := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hc.2.2 i).degree_pos_left⟩
  have hact_card : (activeVerts H₁).card + S.card ≤ (activeVerts H).card := by
    have h1 := Finset.card_le_card hact_sub
    have h2 := Finset.card_sdiff_add_card_eq_card hS_sub_act
    omega
  have heuler := two_mul_edges_eq_sub23 h23
  omega

private lemma prune_deg1 {V : Type} [Fintype V] :
    ∀ (k : ℕ) (F : SimpleGraph V), F.edgeFinset.card = k → (∀ v, F.degree v ≤ 3) →
      ∃ H₂ : SimpleGraph V, H₂ ≤ F ∧ IsSub23 H₂ ∧
        2 * F.edgeFinset.card + 2 * (activeVerts H₂).card ≤
          2 * H₂.edgeFinset.card + 2 * (activeVerts F).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro F hcard hdeg3
    by_cases h1 : ∃ x : V, F.degree x = 1
    · obtain ⟨x, hx1⟩ := h1
      obtain ⟨y, hxy, hy_uniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hx1
      let F' : SimpleGraph V :=
        restrictAdj F (fun a b => a ≠ x ∧ b ≠ x) (fun _ _ h => ⟨h.2, h.1⟩)
      have hle' : F' ≤ F := fun _ _ h => h.1
      have hdeg3' : ∀ v, F'.degree v ≤ 3 := fun v => le_trans (degree_mono hle' v) (hdeg3 v)
      have hedge_eq : F.edgeFinset = insert s(x, y) F'.edgeFinset := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
              SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.eq_iff]
          change F.Adj a b ↔ (a = x ∧ b = y ∨ a = y ∧ b = x) ∨ (F.Adj a b ∧ a ≠ x ∧ b ≠ x)
          constructor
          · intro hab
            by_cases ha : a = x
            · subst ha
              exact Or.inl (Or.inl ⟨rfl, hy_uniq b hab⟩)
            · by_cases hb : b = x
              · subst hb
                exact Or.inl (Or.inr ⟨hy_uniq a hab.symm, rfl⟩)
              · exact Or.inr ⟨hab, ha, hb⟩
          · intro h
            rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h'
            · exact hxy
            · exact hxy.symm
            · exact h'.1
      have hnot_in : s(x, y) ∉ F'.edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset]
        intro h
        exact h.2.1 rfl
      have hcard' : F'.edgeFinset.card + 1 = F.edgeFinset.card := by
        rw [hedge_eq, Finset.card_insert_of_notMem hnot_in]
      have hact_sub : activeVerts F' ⊆ (activeVerts F).erase x := by
        intro v hv
        have hvpos : 0 < F'.degree v := (Finset.mem_filter.mp hv).2
        have hvx : v ≠ x := by
          intro heq
          subst heq
          have : F'.degree v = 0 := by
            rw [SimpleGraph.degree_eq_zero]
            intro w hw
            exact hw.2.1 rfl
          omega
        refine Finset.mem_erase.mpr ⟨hvx, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩
        have := degree_mono hle' v
        omega
      have hx_act : x ∈ activeVerts F := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
      have hact_le : (activeVerts F').card + 1 ≤ (activeVerts F).card := by
        have h1 := Finset.card_le_card hact_sub
        have h2 := Finset.card_erase_add_one hx_act
        omega
      obtain ⟨H₂, hH₂le, hH₂23, hH₂ex⟩ := ih F'.edgeFinset.card (by omega) F' rfl hdeg3'
      exact ⟨H₂, le_trans hH₂le hle', hH₂23, by omega⟩
    · push Not at h1
      refine ⟨F, le_rfl, ?_, le_rfl⟩
      intro v
      have hle3 := hdeg3 v
      have hne1 := h1 v
      omega

/-! #### Subsection 4C: Branch darts, pigeonhole short cycle, and packing in `{0, 2, 3}`-graphs -/

private noncomputable def nextStep {V : Type} (H : SimpleGraph V) (prev curr : V) : V :=
  if h : ∃ z : V, H.Adj curr z ∧ z ≠ prev then Classical.choose h else curr

private lemma nextStep_spec {V : Type} [Fintype V] {H : SimpleGraph V} {prev curr : V}
    (hdeg : H.degree curr = 2) (_hadj : H.Adj prev curr) :
    H.Adj curr (nextStep H prev curr) ∧ nextStep H prev curr ≠ prev := by
  have hex : ∃ z : V, H.Adj curr z ∧ z ≠ prev := by
    by_contra hno
    push Not at hno
    have hsub : H.neighborFinset curr ⊆ {prev} := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      rw [Finset.mem_singleton]
      exact hno z hz
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.card_singleton] at hle
    omega
  simpa [nextStep, dif_pos hex] using Classical.choose_spec hex

private lemma nextStep_unique {V : Type} [Fintype V] {H : SimpleGraph V} {prev curr z : V}
    (hdeg : H.degree curr = 2) (hadj : H.Adj prev curr)
    (hz : H.Adj curr z) (hne : z ≠ prev) :
    z = nextStep H prev curr := by
  obtain ⟨hn_adj, hn_ne⟩ := nextStep_spec hdeg hadj
  have hpair : ({prev, nextStep H prev curr} : Finset V) ⊆ H.neighborFinset curr := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hadj.symm
    · exact hn_adj
  have hcard : ({prev, nextStep H prev curr} : Finset V).card = 2 :=
    Finset.card_pair hn_ne.symm
  have heq : ({prev, nextStep H prev curr} : Finset V) = H.neighborFinset curr :=
    Finset.eq_of_subset_of_card_le hpair (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, hcard])
  have hz_mem : z ∈ ({prev, nextStep H prev curr} : Finset V) := by
    rw [heq, SimpleGraph.mem_neighborFinset]
    exact hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
  exact hz_mem.resolve_left hne

private lemma nextStep_rev {V : Type} [Fintype V] {H : SimpleGraph V} {prev curr : V}
    (hdeg : H.degree curr = 2) (hadj : H.Adj prev curr) :
    nextStep H (nextStep H prev curr) curr = prev := by
  obtain ⟨hn_adj, hn_ne⟩ := nextStep_spec hdeg hadj
  exact (nextStep_unique hdeg hn_adj.symm hadj.symm hn_ne.symm).symm

private noncomputable def stepSeq {V : Type} (H : SimpleGraph V) (u w : V) : ℕ → V
  | 0 => u
  | 1 => w
  | t + 2 => nextStep H (stepSeq H u w t) (stepSeq H u w (t + 1))

private lemma stepSeq_adj {V : Type} [Fintype V] {H : SimpleGraph V} {u w : V}
    (hadj : H.Adj u w) :
    ∀ t : ℕ, (∀ j : ℕ, 1 ≤ j → j ≤ t → H.degree (stepSeq H u w j) = 2) →
      H.Adj (stepSeq H u w t) (stepSeq H u w (t + 1)) ∧
      (1 ≤ t → stepSeq H u w (t + 1) ≠ stepSeq H u w (t - 1)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨hadj, fun h => by omega⟩
  | succ t ih =>
    intro hdeg
    have hprev := (ih (fun j hj1 hj2 => hdeg j hj1 (by omega))).1
    have hdt : H.degree (stepSeq H u w (t + 1)) = 2 := hdeg (t + 1) (by omega) le_rfl
    obtain ⟨h1, h2⟩ := nextStep_spec hdt hprev
    exact ⟨h1, fun _ => by simpa [stepSeq] using h2⟩

private lemma stepSeq_inj_internal {V : Type} [Fintype V] {H : SimpleGraph V}
    {u w : V} (hdeg_u : H.degree u = 3) (hadj : H.Adj u w) :
    ∀ (t : ℕ), (∀ k : ℕ, 1 ≤ k → k < t → H.degree (stepSeq H u w k) = 2) →
      ∀ (i j : ℕ), 1 ≤ i → i < j → j < t → stepSeq H u w i ≠ stepSeq H u w j := by
  intro t hdeg i j hi hij hjt
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    intro heq
    have hjm1_adj : H.Adj (stepSeq H u w (j - 1)) (stepSeq H u w j) := by
      have h := (stepSeq_adj hadj (j - 1) (fun k hk1 hk2 => hdeg k hk1 (by omega))).1
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using h
    have hi_adj_prev : H.Adj (stepSeq H u w (i - 1)) (stepSeq H u w i) := by
      have h := (stepSeq_adj hadj (i - 1) (fun k hk1 hk2 => hdeg k hk1 (by omega))).1
      simpa [Nat.sub_add_cancel hi] using h
    have hi_deg : H.degree (stepSeq H u w i) = 2 := hdeg i hi (by omega)
    have hnbr : stepSeq H u w (j - 1) = stepSeq H u w (i - 1) ∨
        stepSeq H u w (j - 1) = stepSeq H u w (i + 1) := by
      by_cases h1 : stepSeq H u w (j - 1) = stepSeq H u w (i - 1)
      · exact Or.inl h1
      · right
        have huniq := nextStep_unique hi_deg hi_adj_prev (heq ▸ hjm1_adj.symm) h1
        have hnext : nextStep H (stepSeq H u w (i - 1)) (stepSeq H u w i) =
            stepSeq H u w (i + 1) := by
          obtain ⟨i', hi'⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          subst hi'
          rfl
        rw [← hnext]
        exact huniq
    rcases hnbr with hcase1 | hcase2
    · by_cases hi1 : i = 1
      · subst hi1
        have hdeg_jm1 : H.degree (stepSeq H u w (j - 1)) = 2 := hdeg (j - 1) (by omega) (by omega)
        rw [hcase1] at hdeg_jm1
        change H.degree u = 2 at hdeg_jm1
        omega
      · exact ih (j - 1) (by omega) (i - 1) (by omega) (by omega) (by omega) hcase1.symm
    · by_cases hji1 : j = i + 1
      · subst hji1
        have := (stepSeq_adj hadj i (fun k hk1 hk2 => hdeg k hk1 (by omega))).1
        exact H.loopless.irrefl _ (heq ▸ this)
      · by_cases hji2 : j = i + 2
        · subst hji2
          have := (stepSeq_adj hadj (i + 1) (fun k hk1 hk2 => hdeg k hk1 (by omega))).2 (by omega)
          exact this heq.symm
        · exact ih (j - 1) (by omega) (i + 1) (by omega) (by omega) (by omega) hcase2.symm

private lemma exists_hit_cubic {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) {u w : V} (hdeg_u : H.degree u = 3) (hadj : H.Adj u w) :
    ∃ t : ℕ, 1 ≤ t ∧ H.degree (stepSeq H u w t) = 3 := by
  by_contra hno
  push Not at hno
  have hall2 : ∀ k : ℕ, 1 ≤ k → H.degree (stepSeq H u w k) = 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hadj_k : H.Adj (stepSeq H u w (k - 1)) (stepSeq H u w k) := by
        have h := (stepSeq_adj hadj (k - 1) (fun j hj1 hj2 => ih j (by omega) hj1)).1
        simpa [Nat.sub_add_cancel hk] using h
      have hpos : 0 < H.degree (stepSeq H u w k) := hadj_k.degree_pos_right
      have hne3 := hno k hk
      rcases h23 (stepSeq H u w k) with h0 | h2 | h3 <;> omega
  let f : Fin (Fintype.card V + 1) → V := fun i => stepSeq H u w (i.val + 1)
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hne_val : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact stepSeq_inj_internal hdeg_u hadj (b.val + 2)
        (fun k hk _ => hall2 k hk) (a.val + 1) (b.val + 1) (by omega) (by omega) (by omega) hab
    · exact stepSeq_inj_internal hdeg_u hadj (a.val + 2)
        (fun k hk _ => hall2 k hk) (b.val + 1) (a.val + 1) (by omega) (by omega) (by omega) hab.symm
  have hle := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin] at hle
  omega

private structure UDart {V : Type} [Fintype V] (H : SimpleGraph V) where
  src : V
  nbr : V
  hsrc : H.degree src = 3
  hadj : H.Adj src nbr

private lemma UDart.ext_iff {V : Type} [Fintype V] {H : SimpleGraph V} {d₁ d₂ : UDart H} :
    d₁ = d₂ ↔ d₁.src = d₂.src ∧ d₁.nbr = d₂.nbr := by
  cases d₁; cases d₂; simp

private noncomputable def dartSeq {V : Type} [Fintype V] {H : SimpleGraph V}
    (d : UDart H) (k : ℕ) : V :=
  stepSeq H d.src d.nbr k

private noncomputable def dartLen {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) (d : UDart H) : ℕ :=
  Nat.find (exists_hit_cubic h23 d.hsrc d.hadj)

private lemma dartLen_pos {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) (d : UDart H) : 1 ≤ dartLen h23 d :=
  (Nat.find_spec (exists_hit_cubic h23 d.hsrc d.hadj)).1

private lemma dartDst_deg {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) (d : UDart H) : H.degree (dartSeq d (dartLen h23 d)) = 3 :=
  (Nat.find_spec (exists_hit_cubic h23 d.hsrc d.hadj)).2

private lemma dartSeq_deg_internal {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) (d : UDart H) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < dartLen h23 d) :
    H.degree (dartSeq d k) = 2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hadj_k : H.Adj (dartSeq d (k - 1)) (dartSeq d k) := by
      have h := (stepSeq_adj d.hadj (k - 1) (fun j hj1 hj2 => ih j (by omega) hj1 (by omega))).1
      simpa [dartSeq, Nat.sub_add_cancel hk1] using h
    have hpos : 0 < H.degree (dartSeq d k) := hadj_k.degree_pos_right
    have hne3 : H.degree (dartSeq d k) ≠ 3 := fun h3 =>
      Nat.find_min (exists_hit_cubic h23 d.hsrc d.hadj) hk2 ⟨hk1, h3⟩
    rcases h23 (dartSeq d k) with h0 | h2 | h3 <;> omega

private lemma dartSeq_adj {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) (d : UDart H) {k : ℕ} (hk : k < dartLen h23 d) :
    H.Adj (dartSeq d k) (dartSeq d (k + 1)) :=
  (stepSeq_adj d.hadj k (fun j hj1 hj2 => dartSeq_deg_internal h23 d hj1 (by omega))).1

private noncomputable def dartDst {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) (d : UDart H) : V :=
  dartSeq d (dartLen h23 d)

private noncomputable def dartRev {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) (d : UDart H) : UDart H where
  src := dartDst h23 d
  nbr := dartSeq d (dartLen h23 d - 1)
  hsrc := dartDst_deg h23 d
  hadj := by
    have hpos := dartLen_pos h23 d
    have h := dartSeq_adj h23 d (k := dartLen h23 d - 1) (by omega)
    rw [Nat.sub_add_cancel hpos] at h
    exact h.symm

private lemma dartSeq_rev {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) (d : UDart H) :
    ∀ k : ℕ, k ≤ dartLen h23 d → dartSeq (dartRev h23 d) k = dartSeq d (dartLen h23 d - k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simp [dartSeq, dartRev, dartDst, stepSeq]
    | succ k' =>
      cases k' with
      | zero => simp [dartSeq, dartRev, stepSeq]
      | succ k'' =>
        change nextStep H (dartSeq (dartRev h23 d) k'') (dartSeq (dartRev h23 d) (k'' + 1)) =
          dartSeq d (dartLen h23 d - (k'' + 2))
        rw [ih k'' (by omega) (by omega), ih (k'' + 1) (by omega) (by omega)]
        set m := dartLen h23 d - (k'' + 2) with hm_def
        have hm1 : dartLen h23 d - (k'' + 1) = m + 1 := by omega
        have hm2 : dartLen h23 d - k'' = m + 2 := by omega
        rw [hm1, hm2]
        have hdeg : H.degree (dartSeq d (m + 1)) = 2 :=
          dartSeq_deg_internal h23 d (by omega) (by omega)
        have hadj : H.Adj (dartSeq d m) (dartSeq d (m + 1)) :=
          dartSeq_adj h23 d (by omega)
        have hstep : dartSeq d (m + 2) = nextStep H (dartSeq d m) (dartSeq d (m + 1)) := rfl
        rw [hstep]
        exact nextStep_rev hdeg hadj

private lemma dartLen_rev {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) (d : UDart H) :
    dartLen h23 (dartRev h23 d) = dartLen h23 d := by
  apply le_antisymm
  · apply Nat.find_min'
    refine ⟨dartLen_pos h23 d, ?_⟩
    change H.degree (dartSeq (dartRev h23 d) (dartLen h23 d)) = 3
    rw [dartSeq_rev h23 d (dartLen h23 d) le_rfl, Nat.sub_self]
    exact d.hsrc
  · by_contra hlt
    push Not at hlt
    have hpos := dartLen_pos h23 (dartRev h23 d)
    have hdeg3 := dartDst_deg h23 (dartRev h23 d)
    rw [dartSeq_rev h23 d _ (le_of_lt hlt)] at hdeg3
    have hdeg2 := dartSeq_deg_internal h23 d (k := dartLen h23 d - dartLen h23 (dartRev h23 d))
      (by omega) (by omega)
    omega

private lemma dartRev_rev {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) (d : UDart H) :
    dartRev h23 (dartRev h23 d) = d := by
  rw [UDart.ext_iff]
  have hlen := dartLen_rev h23 d
  have hpos := dartLen_pos h23 d
  constructor
  · change dartSeq (dartRev h23 d) (dartLen h23 (dartRev h23 d)) = d.src
    rw [hlen, dartSeq_rev h23 d _ le_rfl, Nat.sub_self]
    rfl
  · change dartSeq (dartRev h23 d) (dartLen h23 (dartRev h23 d) - 1) = d.nbr
    rw [hlen, dartSeq_rev h23 d _ (by omega)]
    have hsub : dartLen h23 d - (dartLen h23 d - 1) = 1 := by omega
    rw [hsub]
    rfl

private lemma dartRev_ne {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) (d : UDart H) :
    dartRev h23 d ≠ d := by
  intro heq
  have h1 : dartDst h23 d = d.src := (UDart.ext_iff.mp heq).1
  have h2 : dartSeq d (dartLen h23 d - 1) = d.nbr := (UDart.ext_iff.mp heq).2
  have hpos := dartLen_pos h23 d
  by_cases hlen1 : dartLen h23 d = 1
  · have hdst : dartDst h23 d = d.nbr := by simp [dartDst, dartSeq, hlen1, stepSeq]
    exact H.loopless.irrefl _ (h1 ▸ hdst ▸ d.hadj)
  · by_cases hlen2 : dartLen h23 d = 2
    · have hne := (stepSeq_adj d.hadj 1 (fun j hj1 hj2 => by
        have : j = 1 := by omega
        subst this
        exact dartSeq_deg_internal h23 d (by omega) (by omega))).2 le_rfl
      have hdst : dartSeq d 2 = d.src := by simpa [dartDst, hlen2] using h1
      exact hne hdst
    · exact stepSeq_inj_internal d.hsrc d.hadj (dartLen h23 d)
        (fun k hk1 hk2 => dartSeq_deg_internal h23 d hk1 hk2)
        1 (dartLen h23 d - 1) le_rfl (by omega) (by omega) h2.symm

private lemma dartSeq_eq_of_pair {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) {d₁ d₂ : UDart H} :
    ∀ (i j : ℕ), 1 ≤ i → i < dartLen h23 d₁ → 1 ≤ j → j < dartLen h23 d₂ →
      dartSeq d₁ i = dartSeq d₂ j →
      dartSeq d₁ (i - 1) = dartSeq d₂ (j - 1) →
      i = j ∧ d₁ = d₂ := by
  intro i
  induction i with
  | zero => intro _ hi; omega
  | succ i' ih =>
    intro j _ hi hj1 hj2 hcur hprev
    cases i' with
    | zero =>
      have hj1_eq : j = 1 := by
        by_contra hne
        have hdeg2 := dartSeq_deg_internal h23 d₂ (k := j - 1) (by omega) (by omega)
        rw [← hprev] at hdeg2
        change H.degree d₁.src = 2 at hdeg2
        have := d₁.hsrc
        omega
      subst hj1_eq
      exact ⟨rfl, UDart.ext_iff.mpr ⟨hprev, hcur⟩⟩
    | succ i'' =>
      have hjm1_pos : 1 ≤ j - 1 := by
        by_contra h0
        have hj1_eq : j = 1 := by omega
        subst hj1_eq
        have hdeg2 := dartSeq_deg_internal h23 d₁ (k := i'' + 1) (by omega) (by omega)
        have hprev' : dartSeq d₁ (i'' + 1) = d₂.src := by simpa [dartSeq, stepSeq] using hprev
        rw [hprev'] at hdeg2
        have := d₂.hsrc
        omega
      have hdeg_p : H.degree (dartSeq d₁ (i'' + 1)) = 2 :=
        dartSeq_deg_internal h23 d₁ (by omega) (by omega)
      have hadj_1 : H.Adj (dartSeq d₁ (i'' + 2)) (dartSeq d₁ (i'' + 1)) :=
        (dartSeq_adj h23 d₁ (by omega)).symm
      have hadj_1p : H.Adj (dartSeq d₁ (i'' + 1)) (dartSeq d₁ i'') :=
        (dartSeq_adj h23 d₁ (by omega)).symm
      have hne_1 : dartSeq d₁ i'' ≠ dartSeq d₁ (i'' + 2) := by
        have h := (stepSeq_adj d₁.hadj (i'' + 1)
          (fun k hk1 hk2 => dartSeq_deg_internal h23 d₁ hk1 (by omega))).2 (by omega)
        exact h.symm
      have h2_adj_p : H.Adj (dartSeq d₂ (j - 1)) (dartSeq d₂ (j - 2)) := by
        have h := dartSeq_adj h23 d₂ (k := j - 2) (by omega)
        have hadd : j - 2 + 1 = j - 1 := by omega
        rw [hadd] at h
        exact h.symm
      have hne_2 : dartSeq d₂ (j - 2) ≠ dartSeq d₂ j := by
        have h := (stepSeq_adj d₂.hadj (j - 1)
          (fun k hk1 hk2 => dartSeq_deg_internal h23 d₂ hk1 (by omega))).2 hjm1_pos
        have h1 : j - 1 + 1 = j := by omega
        have h2 : j - 1 - 1 = j - 2 := by omega
        rw [h1, h2] at h
        exact h.symm
      have hprev2 : dartSeq d₁ i'' = dartSeq d₂ (j - 2) := by
        have hu1 := nextStep_unique hdeg_p hadj_1 hadj_1p hne_1
        have hprev' : dartSeq d₁ (i'' + 1) = dartSeq d₂ (j - 1) := hprev
        have hu2 := nextStep_unique hdeg_p hadj_1 (hprev' ▸ h2_adj_p) (hcur ▸ hne_2)
        rw [hu1, ← hu2]
      obtain ⟨heq_idx, heq_d⟩ := ih (j - 1) (by omega) (by omega) hjm1_pos (by omega) hprev hprev2
      exact ⟨by omega, heq_d⟩

private lemma dart_internal_eq {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) {d₁ d₂ : UDart H} {i j : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i < dartLen h23 d₁)
    (hj1 : 1 ≤ j) (hj2 : j < dartLen h23 d₂)
    (heq : dartSeq d₁ i = dartSeq d₂ j) :
    d₁ = d₂ ∨ d₁ = dartRev h23 d₂ := by
  have hdeg : H.degree (dartSeq d₂ j) = 2 := dartSeq_deg_internal h23 d₂ hj1 hj2
  have hadj_2p : H.Adj (dartSeq d₂ (j - 1)) (dartSeq d₂ j) := by
    have h := dartSeq_adj h23 d₂ (k := j - 1) (by omega)
    simpa [Nat.sub_add_cancel hj1] using h
  have hadj_1p : H.Adj (dartSeq d₁ (i - 1)) (dartSeq d₁ i) := by
    have h := dartSeq_adj h23 d₁ (k := i - 1) (by omega)
    simpa [Nat.sub_add_cancel hi1] using h
  by_cases hmatch : dartSeq d₁ (i - 1) = dartSeq d₂ (j - 1)
  · exact Or.inl (dartSeq_eq_of_pair h23 i j hi1 hi2 hj1 hj2 heq hmatch).2
  · right
    have hnext : nextStep H (dartSeq d₂ (j - 1)) (dartSeq d₂ j) = dartSeq d₂ (j + 1) := by
      obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      subst hj'
      rfl
    have hmatch2 : dartSeq d₁ (i - 1) = dartSeq d₂ (j + 1) := by
      rw [← hnext]
      exact nextStep_unique hdeg hadj_2p (heq ▸ hadj_1p.symm) hmatch
    have hrev_len := dartLen_rev h23 d₂
    let j' := dartLen h23 d₂ - j
    have hj'_1 : 1 ≤ j' := by omega
    have hj'_2 : j' < dartLen h23 (dartRev h23 d₂) := by omega
    have heq' : dartSeq d₁ i = dartSeq (dartRev h23 d₂) j' := by
      rw [dartSeq_rev h23 d₂ j' (by omega)]
      have hsub : dartLen h23 d₂ - j' = j := by omega
      rw [hsub]
      exact heq
    have hprev' : dartSeq d₁ (i - 1) = dartSeq (dartRev h23 d₂) (j' - 1) := by
      rw [dartSeq_rev h23 d₂ (j' - 1) (by omega)]
      have hsub : dartLen h23 d₂ - (j' - 1) = j + 1 := by omega
      rw [hsub]
      exact hmatch2
    exact (dartSeq_eq_of_pair h23 i j' hi1 hi2 hj'_1 hj'_2 heq' hprev').2

private def IsClosedNBWalk {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) {k : ℕ} (w : Fin k → UDart H) : Prop :=
  1 ≤ k ∧ ∀ i : Fin k,
    (w (finRotate k i)).src = dartDst h23 (w i) ∧ w (finRotate k i) ≠ dartRev h23 (w i)

private lemma exists_two_darts_from {V : Type} [Fintype V] {H : SimpleGraph V}
    {u : V} (hu : H.degree u = 3) :
    ∃ d₀ d₁ : UDart H, d₀.src = u ∧ d₁.src = u ∧ d₀ ≠ d₁ := by
  have hcard : 2 ≤ (H.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hu]; omega
  obtain ⟨w₀, hw₀, w₁, hw₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset u).card)
  rw [SimpleGraph.mem_neighborFinset] at hw₀ hw₁
  refine ⟨⟨u, w₀, hu, hw₀⟩, ⟨u, w₁, hu, hw₁⟩, rfl, rfl, fun h => hne (UDart.ext_iff.mp h).2⟩

private lemma exists_two_next_darts {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) (d : UDart H) :
    ∃ d₀ d₁ : UDart H,
      d₀.src = dartDst h23 d ∧ d₁.src = dartDst h23 d ∧
      d₀ ≠ dartRev h23 d ∧ d₁ ≠ dartRev h23 d ∧ d₀ ≠ d₁ := by
  let u := dartDst h23 d
  have hu : H.degree u = 3 := dartDst_deg h23 d
  let S := (H.neighborFinset u).erase (dartRev h23 d).nbr
  have hmem : (dartRev h23 d).nbr ∈ H.neighborFinset u := by
    rw [SimpleGraph.mem_neighborFinset]
    exact (dartRev h23 d).hadj
  have hcard : S.card = 2 := by
    have := Finset.card_erase_add_one hmem
    rw [SimpleGraph.card_neighborFinset_eq_degree, hu] at this
    change S.card + 1 = 3 at this
    omega
  obtain ⟨w₀, hw₀, w₁, hw₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hw₀' := Finset.mem_erase.mp hw₀
  have hw₁' := Finset.mem_erase.mp hw₁
  rw [SimpleGraph.mem_neighborFinset] at hw₀' hw₁'
  refine ⟨⟨u, w₀, hu, hw₀'.2⟩, ⟨u, w₁, hu, hw₁'.2⟩, rfl, rfl,
    fun h => hw₀'.1 (UDart.ext_iff.mp h).2,
    fun h => hw₁'.1 (UDart.ext_iff.mp h).2,
    fun h => hne (UDart.ext_iff.mp h).2⟩

private noncomputable def buildNBWalk {V : Type} [Fintype V] {H : SimpleGraph V}
    (initChoice : Bool → UDart H) (nextChoice : UDart H → Bool → UDart H)
    {r : ℕ} (b : Fin r → Bool) : (t : ℕ) → t < r → UDart H
  | 0, ht => initChoice (b ⟨0, ht⟩)
  | t + 1, ht => nextChoice (buildNBWalk initChoice nextChoice b t (by omega)) (b ⟨t + 1, ht⟩)

private lemma exists_short_closedNBWalk {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) (hne : (cubicVerts H).Nonempty) :
    ∃ (k : ℕ) (w : Fin k → UDart H),
      k ≤ 2 * (Nat.log 2 (cubicVerts H).card + 1) ∧ IsClosedNBWalk h23 w := by
  obtain ⟨u₀, hu₀_mem⟩ := hne
  have hu₀ : H.degree u₀ = 3 := (Finset.mem_filter.mp hu₀_mem).2
  let r : ℕ := Nat.log 2 (cubicVerts H).card + 1
  have hr_pos : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have hcard_lt : (cubicVerts H).card < 2 ^ r := by
    have hpos : (cubicVerts H).card ≠ 0 := (Finset.card_pos.mpr ⟨u₀, hu₀_mem⟩).ne'
    exact (Nat.log_lt_iff_lt_pow (by omega) hpos).mp (Nat.lt_succ_self _)
  let initChoice (b : Bool) : UDart H :=
    if b then Classical.choose (Classical.choose_spec (exists_two_darts_from hu₀))
    else Classical.choose (exists_two_darts_from hu₀)
  have hinit_src : ∀ b, (initChoice b).src = u₀ := by
    intro b
    have hs := Classical.choose_spec (Classical.choose_spec (exists_two_darts_from hu₀))
    cases b
    · exact hs.1
    · exact hs.2.1
  have hinit_inj : Function.Injective initChoice := by
    intro b₁ b₂ h
    have hs := Classical.choose_spec (Classical.choose_spec (exists_two_darts_from hu₀))
    cases b₁ <;> cases b₂
    · rfl
    · exact (hs.2.2 h).elim
    · exact (hs.2.2 h.symm).elim
    · rfl
  let nextChoice (d : UDart H) (b : Bool) : UDart H :=
    if b then Classical.choose (Classical.choose_spec (exists_two_next_darts h23 d))
    else Classical.choose (exists_two_next_darts h23 d)
  have hnext_spec : ∀ d b,
      (nextChoice d b).src = dartDst h23 d ∧ nextChoice d b ≠ dartRev h23 d := by
    intro d b
    have hs := Classical.choose_spec (Classical.choose_spec (exists_two_next_darts h23 d))
    cases b
    · exact ⟨hs.1, hs.2.2.1⟩
    · exact ⟨hs.2.1, hs.2.2.2.1⟩
  have hnext_inj : ∀ d, Function.Injective (nextChoice d) := by
    intro d b₁ b₂ h
    have hs := Classical.choose_spec (Classical.choose_spec (exists_two_next_darts h23 d))
    cases b₁ <;> cases b₂
    · rfl
    · exact (hs.2.2.2.2 h).elim
    · exact (hs.2.2.2.2 h.symm).elim
    · rfl
  let walkOf (b : Fin r → Bool) (t : Fin r) : UDart H :=
    buildNBWalk initChoice nextChoice b t.val t.isLt
  have hwalk_0 : ∀ b, (walkOf b ⟨0, by omega⟩).src = u₀ := fun b => hinit_src _
  have hwalk_step : ∀ (b : Fin r → Bool) (t : ℕ) (ht : t + 1 < r),
      (walkOf b ⟨t + 1, ht⟩).src = dartDst h23 (walkOf b ⟨t, by omega⟩) ∧
      walkOf b ⟨t + 1, ht⟩ ≠ dartRev h23 (walkOf b ⟨t, by omega⟩) :=
    fun b t ht => hnext_spec (buildNBWalk initChoice nextChoice b t (by omega)) (b ⟨t + 1, ht⟩)
  have hwalk_inj : Function.Injective walkOf := by
    intro b₁ b₂ heq
    funext ⟨t, ht⟩
    induction t with
    | zero =>
      have h0 : initChoice (b₁ ⟨0, ht⟩) = initChoice (b₂ ⟨0, ht⟩) := congrFun heq ⟨0, ht⟩
      exact hinit_inj h0
    | succ t _ =>
      have hprev : buildNBWalk initChoice nextChoice b₁ t (by omega) =
          buildNBWalk initChoice nextChoice b₂ t (by omega) :=
        congrFun heq ⟨t, by omega⟩
      have hcur : nextChoice (buildNBWalk initChoice nextChoice b₁ t (by omega)) (b₁ ⟨t + 1, ht⟩) =
          nextChoice (buildNBWalk initChoice nextChoice b₂ t (by omega)) (b₂ ⟨t + 1, ht⟩) :=
        congrFun heq ⟨t + 1, ht⟩
      rw [hprev] at hcur
      exact hnext_inj _ hcur
  let endMap : (Fin r → Bool) → { u : V // u ∈ cubicVerts H } := fun b =>
    ⟨dartDst h23 (walkOf b ⟨r - 1, by omega⟩),
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, dartDst_deg h23 _⟩⟩
  have hcard_dom : Fintype.card { u : V // u ∈ cubicVerts H } < Fintype.card (Fin r → Bool) := by
    simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact hcard_lt
  obtain ⟨b₁, b₂, hbne, hend⟩ := Fintype.exists_ne_map_eq_of_card_lt endMap hcard_dom
  have hWne : walkOf b₁ ≠ walkOf b₂ := fun h => hbne (hwalk_inj h)
  let Sdiff : Finset (Fin r) := Finset.univ.filter (fun t => walkOf b₁ t ≠ walkOf b₂ t)
  have hSdiff_ne : Sdiff.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hWne
    funext t
    by_contra hne_t
    have : t ∈ Sdiff := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne_t⟩
    rw [hemp] at this
    exact Finset.notMem_empty t this
  let i := Sdiff.min' hSdiff_ne
  let m := Sdiff.max' hSdiff_ne
  have hi_mem : i ∈ Sdiff := Finset.min'_mem Sdiff hSdiff_ne
  have hm_mem : m ∈ Sdiff := Finset.max'_mem Sdiff hSdiff_ne
  have hi_ne : walkOf b₁ i ≠ walkOf b₂ i := (Finset.mem_filter.mp hi_mem).2
  have hm_ne : walkOf b₁ m ≠ walkOf b₂ m := (Finset.mem_filter.mp hm_mem).2
  have him : i.val ≤ m.val := Finset.min'_le Sdiff m hm_mem
  have hsrc_i : (walkOf b₁ i).src = (walkOf b₂ i).src := by
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, hwalk_0, hwalk_0]
    · have hlt : (⟨i.val - 1, by omega⟩ : Fin r) < i := by
        change i.val - 1 < i.val; omega
      have hnot : (⟨i.val - 1, by omega⟩ : Fin r) ∉ Sdiff := fun hmem =>
        not_le_of_gt hlt (Finset.min'_le Sdiff _ hmem)
      have heq_prev : walkOf b₁ ⟨i.val - 1, by omega⟩ = walkOf b₂ ⟨i.val - 1, by omega⟩ := by
        by_contra hne_p
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_p⟩)
      have h1 := (hwalk_step b₁ (i.val - 1) (by omega)).1
      have h2 := (hwalk_step b₂ (i.val - 1) (by omega)).1
      have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
      rw [hi_eq] at h1 h2
      rw [h1, h2, heq_prev]
  have hdst_m : dartDst h23 (walkOf b₁ m) = dartDst h23 (walkOf b₂ m) := by
    by_cases hmr : m.val = r - 1
    · have hm_eq : m = ⟨r - 1, by omega⟩ := Fin.ext hmr
      rw [hm_eq]
      exact congrArg Subtype.val hend
    · have hgt : m < (⟨m.val + 1, by omega⟩ : Fin r) := by
        change m.val < m.val + 1; omega
      have hnot : (⟨m.val + 1, by omega⟩ : Fin r) ∉ Sdiff := fun hmem =>
        not_le_of_gt hgt (Finset.le_max' Sdiff _ hmem)
      have heq_next : walkOf b₁ ⟨m.val + 1, by omega⟩ = walkOf b₂ ⟨m.val + 1, by omega⟩ := by
        by_contra hne_n
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_n⟩)
      have h1 := (hwalk_step b₁ m.val (by omega)).1
      have h2 := (hwalk_step b₂ m.val (by omega)).1
      have hm_eq : (⟨m.val, by omega⟩ : Fin r) = m := Fin.ext rfl
      rw [hm_eq] at h1 h2
      rw [← h1, ← h2, heq_next]
  let L : ℕ := m.val - i.val + 1
  have hL_pos : 1 ≤ L := by omega
  have hL_le : L ≤ r := by omega
  let Z : Fin (2 * L) → UDart H := fun t =>
    if h : t.val < L then
      walkOf b₁ ⟨i.val + t.val, by omega⟩
    else
      dartRev h23 (walkOf b₂ ⟨i.val + (2 * L - 1 - t.val), by omega⟩)
  refine ⟨2 * L, Z, by omega, by omega, ?_⟩
  intro t
  have hrot_val := finRotate_val_eq t
  by_cases h1 : t.val + 1 < L
  · have hrv : (finRotate (2 * L) t).val = t.val + 1 := by
      rw [hrot_val]; exact Nat.mod_eq_of_lt (by omega)
    have hZt : Z t = walkOf b₁ ⟨i.val + t.val, by omega⟩ := dif_pos (by omega)
    have hZnext : Z (finRotate (2 * L) t) = walkOf b₁ ⟨i.val + t.val + 1, by omega⟩ := by
      have hlt' : (finRotate (2 * L) t).val < L := by omega
      rw [show Z (finRotate (2 * L) t) =
        walkOf b₁ ⟨i.val + (finRotate (2 * L) t).val, by omega⟩ from dif_pos hlt']
      congr 1
      apply Fin.ext
      dsimp
      omega
    rw [hZt, hZnext]
    exact hwalk_step b₁ (i.val + t.val) (by omega)
  · by_cases h2 : t.val + 1 = L
    · have hrv : (finRotate (2 * L) t).val = L := by
        rw [hrot_val, h2]; exact Nat.mod_eq_of_lt (by omega)
      have hZt : Z t = walkOf b₁ m := by
        rw [show Z t = walkOf b₁ ⟨i.val + t.val, by omega⟩ from dif_pos (by omega)]
        congr 1; apply Fin.ext; dsimp; omega
      have hZnext : Z (finRotate (2 * L) t) = dartRev h23 (walkOf b₂ m) := by
        have hnot : ¬ (finRotate (2 * L) t).val < L := by omega
        rw [show Z (finRotate (2 * L) t) =
          dartRev h23 (walkOf b₂ ⟨i.val + (2 * L - 1 - (finRotate (2 * L) t).val), by omega⟩)
          from dif_neg hnot]
        congr 2; apply Fin.ext; dsimp; omega
      rw [hZt, hZnext]
      refine ⟨?_, ?_⟩
      · change dartDst h23 (walkOf b₂ m) = dartDst h23 (walkOf b₁ m)
        exact hdst_m.symm
      · intro hrev
        have h' := congrArg (dartRev h23) hrev
        rw [dartRev_rev, dartRev_rev] at h'
        exact hm_ne h'.symm
    · by_cases h3 : t.val + 1 < 2 * L
      · have hrv : (finRotate (2 * L) t).val = t.val + 1 := by
          rw [hrot_val]; exact Nat.mod_eq_of_lt h3
        set p : ℕ := i.val + (2 * L - 1 - (t.val + 1)) with hp_def
        have hZt : Z t = dartRev h23 (walkOf b₂ ⟨p + 1, by omega⟩) := by
          rw [show Z t = dartRev h23 (walkOf b₂ ⟨i.val + (2 * L - 1 - t.val), by omega⟩)
            from dif_neg (by omega)]
          congr 2; apply Fin.ext; dsimp; omega
        have hZnext : Z (finRotate (2 * L) t) = dartRev h23 (walkOf b₂ ⟨p, by omega⟩) := by
          rw [show Z (finRotate (2 * L) t) =
            dartRev h23 (walkOf b₂ ⟨i.val + (2 * L - 1 - (finRotate (2 * L) t).val), by omega⟩)
            from dif_neg (by omega)]
          congr 2; apply Fin.ext; dsimp; omega
        rw [hZt, hZnext]
        have hstep2 := hwalk_step b₂ p (by omega)
        have hdst_rev : dartDst h23 (dartRev h23 (walkOf b₂ ⟨p + 1, by omega⟩)) =
            (walkOf b₂ ⟨p + 1, by omega⟩).src := by
          change dartSeq (dartRev h23 _) (dartLen h23 (dartRev h23 _)) = _
          rw [dartLen_rev, dartSeq_rev _ _ _ le_rfl, Nat.sub_self]; rfl
        refine ⟨?_, ?_⟩
        · rw [hdst_rev]
          change dartDst h23 (walkOf b₂ ⟨p, by omega⟩) = (walkOf b₂ ⟨p + 1, by omega⟩).src
          exact hstep2.1.symm
        · rw [dartRev_rev]
          exact hstep2.2.symm
      · have htlast : t.val = 2 * L - 1 := by omega
        have hrv : (finRotate (2 * L) t).val = 0 := by
          rw [hrot_val]
          have : t.val + 1 = 2 * L := by omega
          rw [this, Nat.mod_self]
        have hZt : Z t = dartRev h23 (walkOf b₂ i) := by
          rw [show Z t = dartRev h23 (walkOf b₂ ⟨i.val + (2 * L - 1 - t.val), by omega⟩)
            from dif_neg (by omega)]
          congr 2; apply Fin.ext; dsimp; omega
        have hZnext : Z (finRotate (2 * L) t) = walkOf b₁ i := by
          rw [show Z (finRotate (2 * L) t) =
            walkOf b₁ ⟨i.val + (finRotate (2 * L) t).val, by omega⟩ from dif_pos (by omega)]
          congr 1; apply Fin.ext; dsimp; omega
        rw [hZt, hZnext]
        have hdst_rev : dartDst h23 (dartRev h23 (walkOf b₂ i)) = (walkOf b₂ i).src := by
          change dartSeq (dartRev h23 _) (dartLen h23 (dartRev h23 _)) = _
          rw [dartLen_rev, dartSeq_rev _ _ _ le_rfl, Nat.sub_self]; rfl
        refine ⟨?_, ?_⟩
        · rw [hdst_rev]
          exact hsrc_i
        · rw [dartRev_rev]
          exact hi_ne

private lemma exists_closedNBWalk_of_open {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) :
    ∀ (m : ℕ) (w : Fin m → UDart H), 1 ≤ m →
      (∀ t : Fin m, (w (finRotate m t)).src = dartDst h23 (w t)) →
      (∀ t : Fin m, ∀ ht : t.val + 1 < m, w ⟨t.val + 1, ht⟩ ≠ dartRev h23 (w t)) →
      ∃ (k : ℕ) (w' : Fin k → UDart H), k ≤ m ∧ IsClosedNBWalk h23 w' := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro w hm hcl hnb
    by_cases hwrap : w ⟨0, by omega⟩ = dartRev h23 (w ⟨m - 1, by omega⟩)
    · by_cases hm1 : m = 1
      · subst hm1
        exact (dartRev_ne h23 (w ⟨0, by omega⟩) hwrap.symm).elim
      · by_cases hm2 : m = 2
        · subst hm2
          have h01 := hnb ⟨0, by omega⟩ (by dsimp; omega)
          have hrev := congrArg (dartRev h23) hwrap
          rw [dartRev_rev] at hrev
          exact (h01 hrev.symm).elim
        · let w₁ : Fin (m - 2) → UDart H := fun t => w ⟨t.val + 1, by omega⟩
          have hcl₁ : ∀ t : Fin (m - 2), (w₁ (finRotate (m - 2) t)).src = dartDst h23 (w₁ t) := by
            intro t
            have hrv := finRotate_val_eq t
            by_cases hlt : t.val + 1 < m - 2
            · have hr : finRotate (m - 2) t = ⟨t.val + 1, hlt⟩ := by
                apply Fin.ext; rw [hrv]; exact Nat.mod_eq_of_lt hlt
              rw [hr]
              have hrm : finRotate m ⟨t.val + 1, by omega⟩ = ⟨t.val + 2, by omega⟩ := by
                apply Fin.ext; rw [finRotate_val_eq]; dsimp; exact Nat.mod_eq_of_lt (by omega)
              simpa [w₁, hrm] using hcl ⟨t.val + 1, by omega⟩
            · have hlast : t.val = m - 3 := by omega
              have hr : finRotate (m - 2) t = ⟨0, by omega⟩ := by
                apply Fin.ext; rw [hrv]
                have : t.val + 1 = m - 2 := by omega
                rw [this, Nat.mod_self]
              rw [hr]
              dsimp [w₁]
              have hrm0 : finRotate m ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
                apply Fin.ext; rw [finRotate_val_eq]; dsimp; exact Nat.mod_eq_of_lt (by omega)
              have h0 := hcl ⟨0, by omega⟩
              rw [hrm0] at h0
              have hdst_wrap : dartDst h23 (w ⟨0, by omega⟩) = (w ⟨m - 1, by omega⟩).src := by
                rw [hwrap]
                change dartSeq (dartRev h23 _) (dartLen h23 (dartRev h23 _)) = _
                rw [dartLen_rev, dartSeq_rev _ _ _ le_rfl, Nat.sub_self]; rfl
              have hrm2 : finRotate m ⟨m - 2, by omega⟩ = ⟨m - 1, by omega⟩ := by
                apply Fin.ext; rw [finRotate_val_eq]; dsimp
                have : m - 2 + 1 = m - 1 := by omega
                rw [this]; exact Nat.mod_eq_of_lt (by omega)
              have h2 := hcl ⟨m - 2, by omega⟩
              rw [hrm2] at h2
              have heq_t : (⟨t.val + 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [heq_t, h0, hdst_wrap, h2]
          have hnb₁ : ∀ t : Fin (m - 2), ∀ ht : t.val + 1 < m - 2,
              w₁ ⟨t.val + 1, ht⟩ ≠ dartRev h23 (w₁ t) := by
            intro t ht
            simpa [w₁] using hnb ⟨t.val + 1, by omega⟩ (by dsimp; omega)
          obtain ⟨k, w', hk, hw'⟩ := ih (m - 2) (by omega) w₁ (by omega) hcl₁ hnb₁
          exact ⟨k, w', by omega, hw'⟩
    · refine ⟨m, w, le_rfl, hm, fun t => ⟨hcl t, ?_⟩⟩
      by_cases hlt : t.val + 1 < m
      · have hr : finRotate m t = ⟨t.val + 1, hlt⟩ := by
          apply Fin.ext; rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt hlt
        rw [hr]
        exact hnb t hlt
      · have hlast : t = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hlast]
        have hr : finRotate m ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := by
          apply Fin.ext; rw [finRotate_val_eq]; dsimp
          have : m - 1 + 1 = m := by omega
          rw [this, Nat.mod_self]
        rw [hr]
        exact hwrap

private lemma isChain_flatten_blocks {V : Type} {H : SimpleGraph V} :
    ∀ (ls : List (List V)), (hne : ls ≠ []) →
      (hall : ∀ l ∈ ls, l ≠ []) →
      (∀ l ∈ ls, List.IsChain H.Adj l) →
      (∀ (j : ℕ) (hj : j + 1 < ls.length),
        H.Adj ((ls[j]'(by omega)).getLast (hall _ (List.getElem_mem _)))
          ((ls[j + 1]'hj).head (hall _ (List.getElem_mem _)))) →
      ∃ (hf_ne : ls.flatten ≠ []),
        List.IsChain H.Adj ls.flatten ∧
        ls.flatten.head hf_ne = (ls.head hne).head (hall _ (List.head_mem hne)) ∧
        ls.flatten.getLast hf_ne = (ls.getLast hne).getLast (hall _ (List.getLast_mem hne)) := by
  intro ls
  induction ls with
  | nil => intro hne; exact (hne rfl).elim
  | cons a rest ih =>
    intro _ hall_ne hall_ch hlinks
    cases rest with
    | nil =>
      have ha_ne : a ≠ [] := hall_ne a (by simp)
      refine ⟨by simpa using ha_ne, ?_, ?_, ?_⟩
      · simpa using hall_ch a (by simp)
      · simp [List.head_eq_getElem]
      · simp [List.getLast_eq_getElem]
    | cons b rest' =>
      have ha_ne : a ≠ [] := hall_ne a (by simp)
      have hb_ne : b ≠ [] := hall_ne b (by simp)
      have hrest_ne : b :: rest' ≠ [] := List.cons_ne_nil b rest'
      obtain ⟨hr_ne, hr_ch, hr_hd, hr_last⟩ := ih hrest_ne
        (fun l hl => hall_ne l (List.mem_cons_of_mem a hl))
        (fun l hl => hall_ch l (List.mem_cons_of_mem a hl))
        (fun j hj => hlinks (j + 1) (by simpa using hj))
      have hjoin : H.Adj (a.getLast ha_ne) ((b :: rest').flatten.head hr_ne) := by
        rw [hr_hd]
        exact hlinks 0 (by simp)
      have hflat : (a :: b :: rest').flatten = a ++ (b :: rest').flatten := rfl
      refine ⟨by rw [hflat]; exact List.append_ne_nil_of_left_ne_nil ha_ne _, ?_, ?_, ?_⟩
      · rw [hflat]
        exact List.IsChain.append (hall_ch a (by simp)) hr_ch (fun x hx y hy => by
          have hx' : x = a.getLast ha_ne :=
            Option.some.inj (by rw [← List.getLast?_eq_some_getLast ha_ne]; exact hx.symm)
          have hy' : y = (b :: rest').flatten.head hr_ne :=
            Option.some.inj (by rw [← List.head?_eq_some_head hr_ne]; exact hy.symm)
          rw [hx', hy']
          exact hjoin)
      · simp only [hflat, List.head_append_of_ne_nil ha_ne, List.head_cons]
      · simp only [hflat, List.getLast_append_of_ne_nil _ hr_ne, List.getLast_cons hrest_ne]
        exact hr_last

private lemma list_cycle_adj_of_blocks {V : Type} {H : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (seg : Fin k → List V)
    (hne : ∀ t : Fin k, seg t ≠ [])
    (hinner : ∀ t : Fin k, ∀ (j : ℕ) (hj : j + 1 < (seg t).length),
      H.Adj ((seg t)[j]'(by omega)) ((seg t)[j + 1]'hj))
    (hbridge : ∀ t : Fin k,
      H.Adj ((seg t).getLast (hne t)) ((seg (finRotate k t)).head (hne _))) :
    let L := (List.finRange k).flatMap seg
    ∀ i : Fin L.length, H.Adj L[i.val] L[(finRotate L.length i).val] := by
  intro L
  let ls : List (List V) := (List.finRange k).map seg
  have hL_eq : L = ls.flatten := by
    simp [L, ls, List.flatMap_def]
  have hls_len : ls.length = k := by simp [ls]
  have hls_ne : ls ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [hls_len, List.length_nil] at this
    omega
  have hall_ne : ∀ l ∈ ls, l ≠ [] := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨t, -, rfl⟩
    exact hne t
  have hall_ch : ∀ l ∈ ls, List.IsChain H.Adj l := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨t, -, rfl⟩
    rw [List.isChain_iff_getElem]
    exact hinner t
  have hlinks : ∀ (j : ℕ) (hj : j + 1 < ls.length),
      H.Adj ((ls[j]'(by omega)).getLast (hall_ne _ (List.getElem_mem _)))
        ((ls[j + 1]'hj).head (hall_ne _ (List.getElem_mem _))) := by
    intro j hj
    have hjk : j + 1 < k := by omega
    have hrot : finRotate k ⟨j, by omega⟩ = ⟨j + 1, hjk⟩ := by
      apply Fin.ext; rw [finRotate_val_eq]; dsimp; exact Nat.mod_eq_of_lt hjk
    have hb := hbridge ⟨j, by omega⟩
    rw [hrot] at hb
    simpa [ls] using hb
  obtain ⟨hL_ne', hch, hhd, hlast⟩ := isChain_flatten_blocks ls hls_ne hall_ne hall_ch hlinks
  have hL_ne : L ≠ [] := hL_eq.symm ▸ hL_ne'
  have hL_ch : List.IsChain H.Adj L := hL_eq.symm ▸ hch
  have hwrap : H.Adj (L.getLast hL_ne) (L.head hL_ne) := by
    have hhd' : L.head hL_ne = (seg ⟨0, by omega⟩).head (hne _) := by
      have h1 : L.head hL_ne = ls.flatten.head hL_ne' := by simp [hL_eq, List.head_eq_getElem]
      rw [h1, hhd]
      simp [ls, List.head_eq_getElem]
    have hlast' : L.getLast hL_ne = (seg ⟨k - 1, by omega⟩).getLast (hne _) := by
      have h1 : L.getLast hL_ne = ls.flatten.getLast hL_ne' := by simp [hL_eq, List.getLast_eq_getElem]
      rw [h1, hlast]
      simp [ls, List.getLast_eq_getElem]
    have hrotk : finRotate k ⟨k - 1, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext; rw [finRotate_val_eq]; dsimp
      have : k - 1 + 1 = k := by omega
      rw [this, Nat.mod_self]
    rw [hlast', hhd', ← hrotk]
    exact hbridge ⟨k - 1, by omega⟩
  intro i
  have hrv := finRotate_val_eq i
  by_cases hlt : i.val + 1 < L.length
  · have hval : (finRotate L.length i).val = i.val + 1 := by
      rw [hrv]; exact Nat.mod_eq_of_lt hlt
    simp only [hval]
    exact (List.isChain_iff_getElem.mp hL_ch) i.val hlt
  · have hlast_i : i.val = L.length - 1 := by omega
    have hval : (finRotate L.length i).val = 0 := by
      rw [hrv]
      have : i.val + 1 = L.length := by omega
      rw [this, Nat.mod_self]
    simp only [hval]
    have h1 : L[i.val] = L.getLast hL_ne := by
      rw [List.getLast_eq_getElem]
      congr 1
    have h2 : L[0]'(by omega) = L.head hL_ne := (List.head_eq_getElem hL_ne).symm
    rw [h1, h2]
    exact hwrap

private lemma exists_short_cubic_cycle {V : Type} [Fintype V] {H : SimpleGraph V}
    (h23 : IsSub23 H) (hne : (cubicVerts H).Nonempty) :
    ∃ (m : ℕ) (c : Fin m → V), IsSimpleCycle H c ∧
      (Finset.univ.image c ∩ cubicVerts H).card ≤ 2 * (Nat.log 2 (cubicVerts H).card + 1) := by
  have hex : ∃ k : ℕ, ∃ w : Fin k → UDart H, IsClosedNBWalk h23 w := by
    obtain ⟨k, w, -, hw⟩ := exists_short_closedNBWalk h23 hne
    exact ⟨k, w, hw⟩
  obtain ⟨k, hk_def⟩ : ∃ k, k = Nat.find hex := ⟨Nat.find hex, rfl⟩
  have hk_spec : ∃ w : Fin k → UDart H, IsClosedNBWalk h23 w := hk_def ▸ Nat.find_spec hex
  have hk_min : ∀ k' < k, ¬ ∃ w' : Fin k' → UDart H, IsClosedNBWalk h23 w' := by
    intro k' hk'
    rw [hk_def] at hk'
    exact Nat.find_min hex hk'
  obtain ⟨w, hw⟩ := hk_spec
  have hk_le : k ≤ 2 * (Nat.log 2 (cubicVerts H).card + 1) := by
    rw [hk_def]
    obtain ⟨k', w', hk', hw'⟩ := exists_short_closedNBWalk h23 hne
    exact le_trans (Nat.find_min' hex ⟨w', hw'⟩) hk'
  have hsrc_lt : ∀ (a b : Fin k), a.val < b.val → (w a).src ≠ (w b).src := by
    intro a b hlt hab
    let m' := b.val - a.val
    let sub : Fin m' → UDart H := fun t => w ⟨a.val + t.val, by omega⟩
    have hcl : ∀ t : Fin m', (sub (finRotate m' t)).src = dartDst h23 (sub t) := by
      intro t
      have hrv := finRotate_val_eq t
      by_cases ht : t.val + 1 < m'
      · have hr : finRotate m' t = ⟨t.val + 1, ht⟩ := by
          apply Fin.ext; rw [hrv]; exact Nat.mod_eq_of_lt ht
        rw [hr]
        have hrk : finRotate k ⟨a.val + t.val, by omega⟩ = ⟨a.val + (t.val + 1), by omega⟩ := by
          apply Fin.ext; rw [finRotate_val_eq]; dsimp
          have : a.val + t.val + 1 = a.val + (t.val + 1) := by omega
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        have hstep := (hw.2 ⟨a.val + t.val, by omega⟩).1
        rw [hrk] at hstep
        exact hstep
      · have hlast : t.val = m' - 1 := by omega
        have hr : finRotate m' t = ⟨0, by omega⟩ := by
          apply Fin.ext; rw [hrv]
          have : t.val + 1 = m' := by omega
          rw [this, Nat.mod_self]
        rw [hr]
        have hsub0 : (sub ⟨0, by omega⟩).src = (w b).src := by
          have heq_a : (⟨a.val + 0, by omega⟩ : Fin k) = a := Fin.ext (Nat.add_zero a.val)
          change (w ⟨a.val + 0, by omega⟩).src = (w b).src
          rw [heq_a]
          exact hab
        have hrk : finRotate k ⟨a.val + t.val, by omega⟩ = b := by
          apply Fin.ext; rw [finRotate_val_eq]; dsimp
          have : a.val + t.val + 1 = b.val := by omega
          rw [this]; exact Nat.mod_eq_of_lt b.isLt
        rw [hsub0, ← hrk]
        exact (hw.2 ⟨a.val + t.val, by omega⟩).1
    have hnb : ∀ t : Fin m', ∀ ht : t.val + 1 < m',
        sub ⟨t.val + 1, ht⟩ ≠ dartRev h23 (sub t) := by
      intro t ht
      have hrk : finRotate k ⟨a.val + t.val, by omega⟩ = ⟨a.val + (t.val + 1), by omega⟩ := by
        apply Fin.ext; rw [finRotate_val_eq]; dsimp
        have : a.val + t.val + 1 = a.val + (t.val + 1) := by omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      have hstep := (hw.2 ⟨a.val + t.val, by omega⟩).2
      rw [hrk] at hstep
      exact hstep
    obtain ⟨k₁, w₁, hk₁, hw₁⟩ := exists_closedNBWalk_of_open h23 m' sub (by omega) hcl hnb
    exact hk_min k₁ (by omega) ⟨w₁, hw₁⟩
  have hsrc_inj : Function.Injective (fun t : Fin k => (w t).src) := by
    intro a b hab
    by_contra hne_ab
    rcases lt_or_gt_of_ne (fun h => hne_ab (Fin.ext h)) with hlt | hgt
    · exact hsrc_lt a b hlt hab
    · exact hsrc_lt b a hgt hab.symm
  have hno_rev : ∀ a b : Fin k, w a ≠ dartRev h23 (w b) := by
    intro a b heq
    have hsrc_eq : (w a).src = (w (finRotate k b)).src := by
      rw [heq]
      change dartDst h23 (w b) = (w (finRotate k b)).src
      exact (hw.2 b).1.symm
    have ha : a = finRotate k b := hsrc_inj hsrc_eq
    subst ha
    exact (hw.2 b).2 heq
  let seg : Fin k → List V := fun t =>
    List.ofFn (fun j : Fin (dartLen h23 (w t)) => dartSeq (w t) j.val)
  let L : List V := (List.finRange k).flatMap seg
  have hseg_len : ∀ t, (seg t).length = dartLen h23 (w t) := fun t => List.length_ofFn
  have hseg_ne : ∀ t, seg t ≠ [] := by
    intro t hemp
    have := congrArg List.length hemp
    rw [hseg_len, List.length_nil] at this
    have := dartLen_pos h23 (w t)
    omega
  have hseg_nodup : ∀ t, (seg t).Nodup := by
    intro t
    rw [List.nodup_ofFn]
    have hlt_ne : ∀ (a b : Fin (dartLen h23 (w t))), a.val < b.val →
        dartSeq (w t) a.val ≠ dartSeq (w t) b.val := by
      intro a b hlt hab
      by_cases ha0 : a.val = 0
      · have h3 : H.degree (dartSeq (w t) a.val) = 3 := by
          rw [ha0]; exact (w t).hsrc
        have h2 : H.degree (dartSeq (w t) b.val) = 2 :=
          dartSeq_deg_internal h23 (w t) (by omega) b.isLt
        rw [hab] at h3
        omega
      · exact stepSeq_inj_internal (w t).hsrc (w t).hadj (dartLen h23 (w t))
          (fun j hj1 hj2 => dartSeq_deg_internal h23 (w t) hj1 hj2)
          a.val b.val (by omega) hlt b.isLt hab
    intro a b hab
    by_contra hne_ab
    rcases lt_or_gt_of_ne (fun h => hne_ab (Fin.ext h)) with hlt | hgt
    · exact hlt_ne a b hlt hab
    · exact hlt_ne b a hgt hab.symm
  have hseg_disj : ∀ t₁ t₂ : Fin k, t₁ ≠ t₂ → List.Disjoint (seg t₁) (seg t₂) := by
    intro t₁ t₂ hne_t v hv₁ hv₂
    rcases List.mem_ofFn.mp hv₁ with ⟨j₁, rfl⟩
    rcases List.mem_ofFn.mp hv₂ with ⟨j₂, hj₂⟩
    by_cases h1 : j₁.val = 0 <;> by_cases h2 : j₂.val = 0
    · have hsrc1 : dartSeq (w t₁) j₁.val = (w t₁).src := by rw [h1]; rfl
      have hsrc2 : dartSeq (w t₂) j₂.val = (w t₂).src := by rw [h2]; rfl
      rw [hsrc1, hsrc2] at hj₂
      exact hne_t (hsrc_inj hj₂.symm)
    · have h3 : H.degree (dartSeq (w t₁) j₁.val) = 3 := by rw [h1]; exact (w t₁).hsrc
      have hdeg2 : H.degree (dartSeq (w t₂) j₂.val) = 2 :=
        dartSeq_deg_internal h23 (w t₂) (by omega) j₂.isLt
      rw [hj₂] at hdeg2
      omega
    · have h3 : H.degree (dartSeq (w t₂) j₂.val) = 3 := by rw [h2]; exact (w t₂).hsrc
      have hdeg2 : H.degree (dartSeq (w t₁) j₁.val) = 2 :=
        dartSeq_deg_internal h23 (w t₁) (by omega) j₁.isLt
      rw [← hj₂] at hdeg2
      omega
    · rcases dart_internal_eq h23 (by omega) j₁.isLt (by omega) j₂.isLt hj₂.symm with hEq | hRev
      · exact hne_t (hsrc_inj (congrArg UDart.src hEq))
      · exact hno_rev t₁ t₂ hRev
  have hL_nodup : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => hseg_nodup t, ?_⟩
    exact (List.nodup_finRange k).imp fun hne_t => hseg_disj _ _ hne_t
  have hL_len : 3 ≤ L.length := by
    have hsum : L.length = ∑ t : Fin k, dartLen h23 (w t) := by
      dsimp [L]
      rw [List.length_flatMap, List.map_congr_left (fun t _ => hseg_len t), Fin.sum_univ_def]
    by_cases hk3 : 3 ≤ k
    · have hge : k ≤ ∑ t : Fin k, dartLen h23 (w t) := by
        calc k = ∑ _t : Fin k, 1 := by simp
          _ ≤ ∑ t : Fin k, dartLen h23 (w t) := Finset.sum_le_sum fun t _ => dartLen_pos h23 (w t)
      omega
    · have hk12 : k = 1 ∨ k = 2 := by have := hw.1; omega
      rcases hk12 with rfl | rfl
      · have hlen3 : 3 ≤ dartLen h23 (w 0) := by
          have hdst0 : dartDst h23 (w 0) = (w 0).src := by
            have h := (hw.2 0).1
            simpa [finRotate_one] using h.symm
          by_contra hlt3
          have hl12 : dartLen h23 (w 0) = 1 ∨ dartLen h23 (w 0) = 2 := by
            have := dartLen_pos h23 (w 0); omega
          rcases hl12 with hl1 | hl2
          · have hdst1 : dartDst h23 (w 0) = (w 0).nbr := by
              change stepSeq H (w 0).src (w 0).nbr (dartLen h23 (w 0)) = (w 0).nbr
              rw [hl1]; rfl
            exact H.loopless.irrefl _ (hdst0 ▸ hdst1 ▸ (w 0).hadj)
          · have hne2 := (stepSeq_adj (w 0).hadj 1 (fun j hj1 hj2 => by
              have : j = 1 := by omega
              subst this
              exact dartSeq_deg_internal h23 (w 0) le_rfl (by omega))).2 le_rfl
            have h2eq : dartSeq (w 0) 2 = (w 0).src := by
              rw [← hl2]
              exact hdst0
            exact hne2 h2eq
        rw [hsum, Fin.sum_univ_one]
        exact hlen3
      · have h01 : dartLen h23 (w 0) + dartLen h23 (w 1) ≥ 3 := by
          by_contra hlt3
          have h1 : dartLen h23 (w 0) = 1 := by
            have := dartLen_pos h23 (w 0)
            have := dartLen_pos h23 (w 1)
            omega
          have h2 : dartLen h23 (w 1) = 1 := by
            have := dartLen_pos h23 (w 0)
            have := dartLen_pos h23 (w 1)
            omega
          have hd0 : dartDst h23 (w 0) = (w 0).nbr := by
            change stepSeq H (w 0).src (w 0).nbr (dartLen h23 (w 0)) = (w 0).nbr
            rw [h1]; rfl
          have hd1 : dartDst h23 (w 1) = (w 1).nbr := by
            change stepSeq H (w 1).src (w 1).nbr (dartLen h23 (w 1)) = (w 1).nbr
            rw [h2]; rfl
          have hcl0 : (w 1).src = dartDst h23 (w 0) := by
            simpa [finRotate_apply] using (hw.2 0).1
          have hcl1 : (w 0).src = dartDst h23 (w 1) := by
            simpa [finRotate_apply] using (hw.2 1).1
          have hrev_eq : w 1 = dartRev h23 (w 0) := by
            rw [UDart.ext_iff]
            refine ⟨hcl0, ?_⟩
            change (w 1).nbr = dartSeq (w 0) (dartLen h23 (w 0) - 1)
            rw [h1, Nat.sub_self]
            exact hd1.symm.trans hcl1.symm
          exact hno_rev 1 0 hrev_eq
        rw [hsum, Fin.sum_univ_two]
        exact h01
  have hadj_L : ∀ i : Fin L.length, H.Adj L[i.val] L[(finRotate L.length i).val] := by
    refine list_cycle_adj_of_blocks hw.1 seg hseg_ne ?_ ?_
    · intro t j hj
      rw [hseg_len] at hj
      simp only [seg, List.getElem_ofFn]
      exact dartSeq_adj h23 (w t) (by omega)
    · intro t
      have hlast : (seg t).getLast (hseg_ne t) = dartSeq (w t) (dartLen h23 (w t) - 1) := by
        rw [List.getLast_eq_getElem]
        simp only [seg, List.getElem_ofFn, List.length_ofFn]
      have hhd : (seg (finRotate k t)).head (hseg_ne _) = (w (finRotate k t)).src := by
        rw [List.head_eq_getElem]
        simp only [seg, List.getElem_ofFn]
        rfl
      rw [hlast, hhd, (hw.2 t).1]
      have hpos := dartLen_pos h23 (w t)
      have h := dartSeq_adj h23 (w t) (k := dartLen h23 (w t) - 1) (by omega)
      rw [Nat.sub_add_cancel hpos] at h
      exact h
  let c : Fin L.length → V := fun i => L[i.val]
  refine ⟨L.length, c, ⟨hL_len, ?_, hadj_L⟩, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hij)
  · have hsub : Finset.univ.image c ∩ cubicVerts H ⊆
        Finset.univ.image (fun t : Fin k => (w t).src) := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hv_im, hv_cu⟩
      have hdeg3 : H.degree v = 3 := (Finset.mem_filter.mp hv_cu).2
      rcases Finset.mem_image.mp hv_im with ⟨i, -, rfl⟩
      have hmemL : c i ∈ L := List.getElem_mem i.isLt
      rcases List.mem_flatMap.mp hmemL with ⟨t, -, hvt⟩
      rcases List.mem_ofFn.mp hvt with ⟨j, hj⟩
      by_cases hj0 : j.val = 0
      · refine Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ?_⟩
        rw [← hj, hj0]
        rfl
      · have hdeg2 := dartSeq_deg_internal h23 (w t) (by omega) j.isLt
        rw [hj] at hdeg2
        omega
    calc (Finset.univ.image c ∩ cubicVerts H).card
        ≤ (Finset.univ.image (fun t : Fin k => (w t).src)).card := Finset.card_le_card hsub
      _ ≤ k := Finset.card_image_le.trans (by simp)
      _ ≤ 2 * (Nat.log 2 (cubicVerts H).card + 1) := hk_le

private lemma eight_log_le {u : ℕ} (hu : 64 ≤ u) :
    8 * (Nat.log 2 u + 1) ≤ u := by
  have h6 : 6 ≤ Nat.log 2 u := Nat.le_log_of_pow_le (by omega) (by norm_num; exact hu)
  have hpow : 2 ^ Nat.log 2 u ≤ u := Nat.pow_log_le_self 2 (by omega)
  have haux : ∀ d : ℕ, 8 * (6 + d + 1) ≤ 2 ^ (6 + d) := by
    intro d
    induction d with
    | zero => norm_num
    | succ d ih =>
      have hge8 : 8 ≤ 2 ^ (6 + d) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 3 ≤ 6 + d)
        norm_num at this
        omega
      calc 8 * (6 + (d + 1) + 1) = 8 * (6 + d + 1) + 8 := by ring
        _ ≤ 2 ^ (6 + d) + 2 ^ (6 + d) := Nat.add_le_add ih hge8
        _ = 2 ^ (6 + (d + 1)) := by rw [← Nat.add_assoc, pow_succ]; ring
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h6
  calc 8 * (Nat.log 2 u + 1) = 8 * (6 + d + 1) := by rw [hd]
    _ ≤ 2 ^ (6 + d) := haux d
    _ = 2 ^ Nat.log 2 u := by rw [hd]
    _ ≤ u := hpow

private def epThreshold : ℕ → ℕ
  | 0 => 0
  | n + 1 => 64 * 2 ^ n

private lemma packing_sub23 {V : Type} [Fintype V] :
    ∀ (n : ℕ) (H : SimpleGraph V), IsSub23 H → epThreshold n ≤ (cubicVerts H).card →
      ∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
        (∀ j, IsSimpleCycle H (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j)) := by
  intro n
  induction n with
  | zero =>
    intro H _ _
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro H h23 hcard
    have h64 : 64 ≤ (cubicVerts H).card := by
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      dsimp [epThreshold] at hcard
      omega
    have hne : (cubicVerts H).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m₀, c₀, hc₀, hk_le⟩ := exists_short_cubic_cycle h23 hne
    cases n with
    | zero =>
      refine ⟨fun _ => m₀, fun _ => c₀, fun _ => hc₀, ?_⟩
      intro i j hij
      exact (hij (Fin.ext (by omega))).elim
    | succ n' =>
      let S₀ : Finset V := Finset.univ.image c₀
      obtain ⟨hH₁le, hH₁deg, hH₁zero, hH₁ex⟩ := deleteCycle_excess h23 hc₀
      obtain ⟨H₂, hH₂le, hH₂23, hH₂ex⟩ := prune_deg1 _ _ rfl hH₁deg
      have heuler₂ := two_mul_edges_eq_sub23 hH₂23
      have hlog := eight_log_le h64
      have hcard₂ : epThreshold (n' + 1) ≤ (cubicVerts H₂).card := by
        dsimp [epThreshold] at hcard ⊢
        have hpow : 2 ^ (n' + 1) = 2 * 2 ^ n' := by rw [pow_succ]; ring
        omega
      obtain ⟨len, C, hC, hdisj⟩ := ih H₂ hH₂23 hcard₂
      let len' : Fin (n' + 1 + 1) → ℕ := Fin.cons m₀ len
      let C' : (j : Fin (n' + 1 + 1)) → Fin (len' j) → V :=
        Fin.cases (motive := fun j => Fin (len' j) → V) c₀ C
      refine ⟨len', C', ?_, ?_⟩
      · intro j
        refine Fin.cases (motive := fun j => IsSimpleCycle H (C' j)) ?_ ?_ j
        · exact hc₀
        · intro j'
          exact isSimpleCycle_mono (le_trans hH₂le hH₁le) (hC j')
      · intro i j hij
        have hnot_S₀ : ∀ (j' : Fin (n' + 1)) (a : Fin (len j')), C j' a ∉ S₀ := by
          intro j' a haS₀
          have hpos : 0 < H₂.degree (C j' a) := ((hC j').2.2 a).degree_pos_left
          have hle1 := degree_mono hH₂le (C j' a)
          have hz := hH₁zero (C j' a) haS₀
          omega
        refine Fin.cases (motive := fun i => ∀ j, i ≠ j →
            Disjoint (Set.range (C' i)) (Set.range (C' j))) ?_ ?_ i j hij
        · intro j hij'
          refine Fin.cases (motive := fun j => (0 : Fin (n' + 1 + 1)) ≠ j →
              Disjoint (Set.range (C' 0)) (Set.range (C' j))) ?_ ?_ j hij'
          · intro h0; exact (h0 rfl).elim
          · intro j' _
            rw [Set.disjoint_left]
            rintro v ⟨a, rfl⟩ ⟨b, hb⟩
            change C j' b = c₀ a at hb
            have hmS₀ : c₀ a ∈ S₀ := Finset.mem_image_of_mem c₀ (Finset.mem_univ a)
            exact hnot_S₀ j' b (hb.symm ▸ hmS₀)
        · intro i' j hij'
          refine Fin.cases (motive := fun j => i'.succ ≠ j →
              Disjoint (Set.range (C' i'.succ)) (Set.range (C' j))) ?_ ?_ j hij'
          · intro _
            rw [Set.disjoint_left]
            rintro v ⟨a, rfl⟩ ⟨b, hb⟩
            change c₀ b = C i' a at hb
            have hmS₀ : c₀ b ∈ S₀ := Finset.mem_image_of_mem c₀ (Finset.mem_univ b)
            exact hnot_S₀ i' a (hb ▸ hmS₀)
          · intro j' hij''
            exact hdisj i' j' (fun h => hij'' (by subst h; rfl))

/-! #### Subsection 4D: Maximum-edge `{0, 2, 3}`-subgraph and the full 1965 Erdos-Posa theorem -/

private def cycleGraph {V : Type} {m : ℕ} (c : Fin m → V) (hm : 3 ≤ m)
    (hinj : Function.Injective c) : SimpleGraph V where
  Adj a b := ∃ i : Fin m, (c i = a ∧ c (finRotate m i) = b) ∨ (c i = b ∧ c (finRotate m i) = a)
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  loopless := ⟨fun _ ⟨i, h⟩ => by
    rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact finRotate_ne_self (by omega) i (hinj h2)
    · exact finRotate_ne_self (by omega) i (hinj h2)⟩

private lemma cycleGraph_le {V : Type} {G : SimpleGraph V} {m : ℕ} {c : Fin m → V}
    (hc : IsSimpleCycle G c) : cycleGraph c hc.1 hc.2.1 ≤ G := by
  intro a b ⟨i, h⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hc.2.2 i
  · exact (hc.2.2 i).symm

private lemma cycleGraph_degree_mem {V : Type} [Fintype V] {m : ℕ} {c : Fin m → V}
    (hm : 3 ≤ m) (hinj : Function.Injective c) (i : Fin m) :
    (cycleGraph c hm hinj).degree (c i) = 2 := by
  have hnb : (cycleGraph c hm hinj).neighborFinset (c i) =
      {c (finRotate m i), c ((finRotate m).symm i)} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, ⟨h1, rfl⟩ | ⟨rfl, h2⟩⟩
      · have hij : j = i := hinj h1
        exact Or.inl (by subst hij; rfl)
      · have hij : finRotate m j = i := hinj h2
        have hj : j = (finRotate m).symm i := (finRotate m).eq_symm_apply.mpr hij
        exact Or.inr (by subst hj; rfl)
    · rintro (rfl | rfl)
      · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(finRotate m).symm i, Or.inr ⟨rfl, by rw [Equiv.apply_symm_apply]⟩⟩
  unfold SimpleGraph.degree
  rw [hnb, Finset.card_pair]
  intro heq
  exact finRotate_ne_symm hm i (hinj heq)

private lemma cycleGraph_degree_notMem {V : Type} [Fintype V] {m : ℕ} {c : Fin m → V}
    (hm : 3 ≤ m) (hinj : Function.Injective c) {v : V} (hv : v ∉ Set.range c) :
    (cycleGraph c hm hinj).degree v = 0 := by
  rw [SimpleGraph.degree_eq_zero]
  intro w ⟨i, h⟩
  rcases h with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact hv ⟨i, rfl⟩
  · exact hv ⟨finRotate m i, rfl⟩

private lemma cycleGraph_edges_pos {V : Type} [Fintype V] {m : ℕ} {c : Fin m → V}
    (hm : 3 ≤ m) (hinj : Function.Injective c) :
    0 < (cycleGraph c hm hinj).edgeFinset.card := by
  rw [Finset.card_pos]
  refine ⟨s(c ⟨0, by omega⟩, c (finRotate m ⟨0, by omega⟩)), ?_⟩
  rw [SimpleGraph.mem_edgeFinset]
  exact ⟨⟨0, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩

private def pathGraph {V : Type} {r : ℕ} (p : Fin (r + 1) → V)
    (hinj : Function.Injective p) : SimpleGraph V where
  Adj a b := ∃ i : Fin r, (p i.castSucc = a ∧ p i.succ = b) ∨ (p i.castSucc = b ∧ p i.succ = a)
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  loopless := ⟨fun _ ⟨i, h⟩ => by
    rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    · have hv := congrArg Fin.val (hinj h2)
      simp at hv⟩

private lemma pathGraph_le {V : Type} {G : SimpleGraph V} {r : ℕ} {p : Fin (r + 1) → V}
    (hinj : Function.Injective p) (hadj : ∀ i : Fin r, G.Adj (p i.castSucc) (p i.succ)) :
    pathGraph p hinj ≤ G := by
  intro a b ⟨i, h⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj i
  · exact (hadj i).symm

private lemma pathGraph_degree_zero {V : Type} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    {p : Fin (r + 1) → V} (hinj : Function.Injective p) :
    (pathGraph p hinj).degree (p ⟨0, by omega⟩) = 1 := by
  have hnb : (pathGraph p hinj).neighborFinset (p ⟨0, by omega⟩) = {p ⟨1, by omega⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨i, ⟨h1, rfl⟩ | ⟨rfl, h2⟩⟩
      · have hi0 : i.val = 0 := congrArg Fin.val (hinj h1)
        congr 1; exact Fin.ext (by simp [hi0])
      · have hval := congrArg Fin.val (hinj h2)
        simp at hval
    · rintro rfl
      refine ⟨⟨0, by omega⟩, Or.inl ⟨rfl, ?_⟩⟩
      rfl
  unfold SimpleGraph.degree
  rw [hnb, Finset.card_singleton]

private lemma pathGraph_degree_last {V : Type} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    {p : Fin (r + 1) → V} (hinj : Function.Injective p) :
    (pathGraph p hinj).degree (p ⟨r, by omega⟩) = 1 := by
  have hnb : (pathGraph p hinj).neighborFinset (p ⟨r, by omega⟩) = {p ⟨r - 1, by omega⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨i, ⟨h1, rfl⟩ | ⟨rfl, h2⟩⟩
      · have hval := congrArg Fin.val (hinj h1)
        have hi := i.isLt
        simp at hval
        omega
      · have hval := congrArg Fin.val (hinj h2)
        simp at hval
        congr 1; exact Fin.ext (by dsimp; omega)
    · rintro rfl
      refine ⟨⟨r - 1, by omega⟩, Or.inr ⟨rfl, ?_⟩⟩
      congr 1; exact Fin.ext (by dsimp; omega)
  unfold SimpleGraph.degree
  rw [hnb, Finset.card_singleton]

private lemma pathGraph_degree_internal {V : Type} [Fintype V] {r : ℕ}
    {p : Fin (r + 1) → V} (hinj : Function.Injective p)
    {j : Fin (r + 1)} (hj1 : 0 < j.val) (hj2 : j.val < r) :
    (pathGraph p hinj).degree (p j) = 2 := by
  have hnb : (pathGraph p hinj).neighborFinset (p j) =
      {p ⟨j.val - 1, by omega⟩, p ⟨j.val + 1, by omega⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, ⟨h1, rfl⟩ | ⟨rfl, h2⟩⟩
      · have hi : i.val = j.val := congrArg Fin.val (hinj h1)
        exact Or.inr (congrArg p (Fin.ext (by dsimp; omega)))
      · have hi : i.val + 1 = j.val := congrArg Fin.val (hinj h2)
        exact Or.inl (congrArg p (Fin.ext (by dsimp; omega)))
    · rintro (rfl | rfl)
      · refine ⟨⟨j.val - 1, by omega⟩, Or.inr ⟨rfl, ?_⟩⟩
        exact congrArg p (Fin.ext (by dsimp; omega))
      · refine ⟨⟨j.val, by omega⟩, Or.inl ⟨congrArg p (Fin.ext rfl), ?_⟩⟩
        rfl
  unfold SimpleGraph.degree
  rw [hnb, Finset.card_pair]
  intro heq
  have hv := congrArg Fin.val (hinj heq)
  dsimp at hv
  omega

private lemma pathGraph_degree_notMem {V : Type} [Fintype V] {r : ℕ}
    {p : Fin (r + 1) → V} (hinj : Function.Injective p) {v : V} (hv : v ∉ Set.range p) :
    (pathGraph p hinj).degree v = 0 := by
  rw [SimpleGraph.degree_eq_zero]
  intro w ⟨i, h⟩
  rcases h with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact hv ⟨i.castSucc, rfl⟩
  · exact hv ⟨i.succ, rfl⟩

private lemma pathGraph_edges_pos {V : Type} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    {p : Fin (r + 1) → V} (hinj : Function.Injective p) :
    0 < (pathGraph p hinj).edgeFinset.card := by
  rw [Finset.card_pos]
  refine ⟨s(p ⟨0, by omega⟩, p ⟨1, by omega⟩), ?_⟩
  rw [SimpleGraph.mem_edgeFinset]
  exact ⟨⟨0, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩

private lemma exists_cycle_in_deg2_component {V : Type} [Fintype V] {H : SimpleGraph V}
    {v : V} (hdeg : ∀ w : V, H.Reachable v w → H.degree w = 2) :
    ∃ (m : ℕ) (c : Fin m → V), IsSimpleCycle H c ∧ ∀ i : Fin m, H.Reachable v (c i) := by
  have hv2 : H.degree v = 2 := hdeg v SimpleGraph.Reachable.rfl
  have hex_w : ∃ w : V, H.Adj v w := (H.degree_pos_iff_exists_adj v).mp (by omega)
  obtain ⟨w, hvw⟩ := hex_w
  have hreach_and_deg : ∀ t : ℕ, H.Reachable v (stepSeq H v w t) ∧
      H.degree (stepSeq H v w t) = 2 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      cases t with
      | zero => exact ⟨SimpleGraph.Reachable.rfl, hv2⟩
      | succ t' =>
        have hadj_t : H.Adj (stepSeq H v w t') (stepSeq H v w (t' + 1)) :=
          (stepSeq_adj hvw t' (fun j _ hj2 => (ih j (by omega)).2)).1
        have hrt : H.Reachable v (stepSeq H v w (t' + 1)) :=
          (ih t' (by omega)).1.trans hadj_t.reachable
        exact ⟨hrt, hdeg _ hrt⟩
  have hrep : ∃ j : ℕ, 1 ≤ j ∧ ∃ i : ℕ, i < j ∧ stepSeq H v w i = stepSeq H v w j := by
    let f : Fin (Fintype.card V + 1) → V := fun t => stepSeq H v w t.val
    have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by
      simp
    obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt' | hgt'
    · exact ⟨b.val, by omega, a.val, hlt', hab⟩
    · exact ⟨a.val, by omega, b.val, hgt', hab.symm⟩
  let j := Nat.find hrep
  obtain ⟨hj1, i, hij, heq⟩ := Nat.find_spec hrep
  have hmin : ∀ j' < j, ∀ i' < j', stepSeq H v w i' ≠ stepSeq H v w j' := by
    intro j' hj' i' hi' h
    exact Nat.find_min hrep hj' ⟨by omega, i', hi', h⟩
  have hge3 : 3 ≤ j - i := by
    by_contra hlt3
    have h12 : j = i + 1 ∨ j = i + 2 := by omega
    rcases h12 with h1 | h2
    · have hadj := (stepSeq_adj hvw i (fun k _ _ => (hreach_and_deg k).2)).1
      exact H.loopless.irrefl _ (heq ▸ h1 ▸ hadj)
    · have hne2 := (stepSeq_adj hvw (i + 1) (fun k _ _ => (hreach_and_deg k).2)).2 (by omega)
      have h2' : stepSeq H v w (i + 2) = stepSeq H v w i := by rw [← h2]; exact heq.symm
      exact hne2 h2'
  let c : Fin (j - i) → V := fun t => stepSeq H v w (i + t.val)
  refine ⟨j - i, c, ⟨hge3, ?_, ?_⟩, fun t => (hreach_and_deg _).1⟩
  · intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt' | hgt'
    · exact hmin (i + b.val) (by omega) (i + a.val) (by omega) hab
    · exact hmin (i + a.val) (by omega) (i + b.val) (by omega) hab.symm
  · intro t
    have hrv := finRotate_val_eq t
    by_cases hlt : t.val + 1 < j - i
    · have hr : finRotate (j - i) t = ⟨t.val + 1, hlt⟩ := by
        apply Fin.ext; rw [hrv]; exact Nat.mod_eq_of_lt hlt
      rw [hr]
      change H.Adj (stepSeq H v w (i + t.val)) (stepSeq H v w (i + (t.val + 1)))
      rw [← Nat.add_assoc]
      exact (stepSeq_adj hvw (i + t.val) (fun k _ _ => (hreach_and_deg k).2)).1
    · have hlast : t.val = j - i - 1 := by omega
      have hr : finRotate (j - i) t = ⟨0, by omega⟩ := by
        apply Fin.ext; rw [hrv]
        have : t.val + 1 = j - i := by omega
        rw [this, Nat.mod_self]
      rw [hr]
      change H.Adj (stepSeq H v w (i + t.val)) (stepSeq H v w (i + 0))
      rw [Nat.add_zero, heq]
      have hsum : i + t.val + 1 = j := by omega
      have hadj_last := (stepSeq_adj hvw (i + t.val) (fun k _ _ => (hreach_and_deg k).2)).1
      rw [hsum] at hadj_last
      exact hadj_last

private lemma extract_path_from_cycle {V : Type} {G : SimpleGraph V} {m : ℕ} {c : Fin m → V}
    (hc : IsSimpleCycle G c) {i₀ j₀ : Fin m} (hne : i₀ ≠ j₀) :
    ∃ (k : ℕ) (p : Fin (k + 1) → V), 1 ≤ k ∧ Function.Injective p ∧
      (∀ t : Fin k, G.Adj (p t.castSucc) (p t.succ)) ∧
      p ⟨0, by omega⟩ = c i₀ ∧ p ⟨k, by omega⟩ = c j₀ ∧
      ∀ t : Fin (k + 1), p t ∈ Set.range c := by
  let cr : Fin m → V := rotCycle c i₀.val
  have hcr_inj : Function.Injective cr := hc.2.1.comp ((finRotate m).injective.iterate i₀.val)
  have hcr_adj : ∀ t : Fin m, G.Adj (cr t) (cr (finRotate m t)) := by
    intro t
    dsimp [cr, rotCycle]
    have hcomm : (finRotate m)^[i₀.val] (finRotate m t) = finRotate m ((finRotate m)^[i₀.val] t) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    rw [hcomm]
    exact hc.2.2 _
  have hcr0 : cr ⟨0, by omega⟩ = c i₀ := by
    change c ((finRotate m)^[i₀.val] ⟨0, by omega⟩) = c i₀
    congr 1
    apply Fin.ext
    rw [finRotate_iterate_val]
    dsimp
    rw [Nat.zero_add, Nat.mod_eq_of_lt i₀.isLt]
  let k : ℕ := (j₀.val + m - i₀.val) % m
  have hk_lt : k < m := Nat.mod_lt _ (by omega)
  have hcrk : cr ⟨k, hk_lt⟩ = c j₀ := by
    change c ((finRotate m)^[i₀.val] ⟨k, hk_lt⟩) = c j₀
    congr 1
    apply Fin.ext
    rw [finRotate_iterate_val]
    dsimp [k]
    rw [Nat.mod_add_mod]
    have hsum : j₀.val + m - i₀.val + i₀.val = m + j₀.val := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt j₀.isLt]
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hsame : c j₀ = c i₀ := by
      rw [← hcrk, ← hcr0]
      congr 1; exact Fin.ext hk0
    exact hne (hc.2.1 hsame).symm
  let p : Fin (k + 1) → V := fun t => cr ⟨t.val, by omega⟩
  refine ⟨k, p, hk_pos, ?_, ?_, hcr0, hcrk, fun t => ?_⟩
  · intro a b hab
    have hfin := hcr_inj hab
    exact Fin.ext (congrArg (fun u : Fin m => u.val) hfin)
  · intro t
    have hr : finRotate m ⟨t.val, by omega⟩ = ⟨t.val + 1, by omega⟩ := by
      apply Fin.ext; rw [finRotate_val_eq]; dsimp; exact Nat.mod_eq_of_lt (by omega)
    have h := hcr_adj ⟨t.val, by omega⟩
    rw [hr] at h
    exact h
  · exact ⟨(finRotate m)^[i₀.val] ⟨t.val, by omega⟩, rfl⟩

private lemma isSub23_sup_of_disjoint {V : Type} [Fintype V] {H K : SimpleGraph V}
    (hdisj : Disjoint H K)
    (hdeg : ∀ v : V, H.degree v + K.degree v = 0 ∨ H.degree v + K.degree v = 2 ∨
      H.degree v + K.degree v = 3) :
    IsSub23 (H ⊔ K) := by
  intro v
  have hd : ∀ (inst : Fintype ((H ⊔ K).neighborSet v)),
      @SimpleGraph.degree V (H ⊔ K) v inst = H.degree v + K.degree v := fun inst =>
    (degree_eq_of_eq (inst1 := inst) (rfl : (H ⊔ K) = (H ⊔ K))).trans
      (degree_sup_of_disjoint hdisj v)
  rw [hd]
  exact hdeg v

private lemma card_edgeFinset_sup_gt_of_disjoint {V : Type} [Fintype V] {H K : SimpleGraph V}
    {inst : Fintype (H ⊔ K).edgeSet}
    (hdisj : Disjoint H K) (hpos : 0 < K.edgeFinset.card)
    (hle : (@SimpleGraph.edgeFinset V (H ⊔ K) inst).card ≤ H.edgeFinset.card) : False := by
  have heq : (@SimpleGraph.edgeFinset V (H ⊔ K) inst).card =
      H.edgeFinset.card + K.edgeFinset.card :=
    (card_edgeFinset_eq_of_eq (inst1 := inst) (rfl : (H ⊔ K) = (H ⊔ K))).trans
      (card_edgeFinset_sup_of_disjoint hdisj)
  omega

private lemma erdos_posa_simple {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
        (∀ j, IsSimpleCycle G (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ 64 * 2 ^ n + 2 * n ∧
        ∀ (m : ℕ) (c : Fin m → V), IsSimpleCycle G c → ∃ i, c i ∈ T) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact Or.inl ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  let valid : Finset (SimpleGraph V) :=
    Finset.univ.filter (fun H' : SimpleGraph V => H' ≤ G ∧ IsSub23 H')
  have hbot_mem : (⊥ : SimpleGraph V) ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le, fun v => Or.inl ?_⟩
    simp
  obtain ⟨H, hH_mem, hH_max⟩ := valid.exists_max_image (fun H' => H'.edgeFinset.card) ⟨⊥, hbot_mem⟩
  have hH_le : H ≤ G := (Finset.mem_filter.mp hH_mem).2.1
  have hH_23 : IsSub23 H := (Finset.mem_filter.mp hH_mem).2.2
  have no_cycle_disjoint_VH : ∀ (m : ℕ) (c : Fin m → V),
      IsSimpleCycle G c → (∀ i : Fin m, H.degree (c i) = 0) → False := by
    intro m c hc hzero
    let K := cycleGraph c hc.1 hc.2.1
    have hK_le : K ≤ G := cycleGraph_le hc
    have hdisj : Disjoint H K := disjoint_of_adj_disjoint fun a b hab ⟨i, h⟩ => by
      have ha : 0 < H.degree a := hab.degree_pos_left
      have hb : 0 < H.degree b := hab.degree_pos_right
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := hzero i; omega
      · have := hzero i; omega
    have hH'_23 : IsSub23 (H ⊔ K) := isSub23_sup_of_disjoint hdisj fun v => by
      by_cases hv : v ∈ Set.range c
      · rcases hv with ⟨i, rfl⟩
        rw [hzero i, cycleGraph_degree_mem hc.1 hc.2.1 i]
        exact Or.inr (Or.inl rfl)
      · rw [cycleGraph_degree_notMem hc.1 hc.2.1 hv, Nat.add_zero]
        exact hH_23 v
    have hH'_mem : (H ⊔ K) ∈ valid :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, sup_le hH_le hK_le, hH'_23⟩
    exact card_edgeFinset_sup_gt_of_disjoint hdisj (cycleGraph_edges_pos hc.1 hc.2.1)
      (hH_max (H ⊔ K) hH'_mem)
  have no_path_between_deg2 : ∀ (r : ℕ) (hr : 1 ≤ r) (p : Fin (r + 1) → V),
      Function.Injective p →
      (∀ i : Fin r, G.Adj (p i.castSucc) (p i.succ)) →
      H.degree (p ⟨0, by omega⟩) = 2 →
      H.degree (p ⟨r, by omega⟩) = 2 →
      (∀ j : Fin (r + 1), 0 < j.val → j.val < r → H.degree (p j) = 0) →
      (r = 1 → ¬ H.Adj (p ⟨0, by omega⟩) (p ⟨1, by omega⟩)) →
      False := by
    intro r hr p hinj hadj hd0 hdr hmid hr1
    let K := pathGraph p hinj
    have hK_le : K ≤ G := pathGraph_le hinj hadj
    have hdisj : Disjoint H K := disjoint_of_adj_disjoint fun a b hab ⟨i, h⟩ => by
      have hedg : H.Adj (p i.castSucc) (p i.succ) := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hab.symm
      by_cases h1 : r = 1
      · subst h1
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi0
        exact hr1 rfl hedg
      · by_cases hi0 : i.val = 0
        · have hpos : 0 < H.degree (p i.succ) := hedg.degree_pos_right
          have h0 : H.degree (p i.succ) = 0 := hmid i.succ (by simp [hi0]) (by simp [hi0]; omega)
          omega
        · have hpos : 0 < H.degree (p i.castSucc) := hedg.degree_pos_left
          have h0 : H.degree (p i.castSucc) = 0 :=
            hmid i.castSucc (by simp; omega) (by simp [i.isLt])
          omega
    have hH'_23 : IsSub23 (H ⊔ K) := isSub23_sup_of_disjoint hdisj fun v => by
      by_cases hv : v ∈ Set.range p
      · rcases hv with ⟨j, rfl⟩
        by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj_eq, hd0, pathGraph_degree_zero hr hinj]
          exact Or.inr (Or.inr rfl)
        · by_cases hjr : j.val = r
          · have hj_eq : j = ⟨r, by omega⟩ := Fin.ext hjr
            rw [hj_eq, hdr, pathGraph_degree_last hr hinj]
            exact Or.inr (Or.inr rfl)
          · rw [hmid j (by omega) (by omega),
                pathGraph_degree_internal hinj (by omega) (by omega)]
            exact Or.inr (Or.inl rfl)
      · rw [pathGraph_degree_notMem hinj hv, Nat.add_zero]
        exact hH_23 v
    have hH'_mem : (H ⊔ K) ∈ valid :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, sup_le hH_le hK_le, hH'_23⟩
    exact card_edgeFinset_sup_gt_of_disjoint hdisj (pathGraph_edges_pos hr hinj)
      (hH_max (H ⊔ K) hH'_mem)
  by_cases hU : epThreshold n ≤ (cubicVerts H).card
  · obtain ⟨len, C, hC, hdisj⟩ := packing_sub23 n H hH_23 hU
    exact Or.inl ⟨len, C, fun j => isSimpleCycle_mono hH_le (hC j), hdisj⟩
  let S_iso : Finset V :=
    Finset.univ.filter (fun v => 0 < H.degree v ∧ ∀ w : V, H.Reachable v w → H.degree w ≠ 3)
  let C_iso : Finset H.ConnectedComponent := S_iso.image H.connectedComponentMk
  have hS_iso_deg2 : ∀ v ∈ S_iso, ∀ w : V, H.Reachable v w → H.degree w = 2 := by
    intro v hv w hr
    have hv' := Finset.mem_filter.mp hv
    have hpos : 0 < H.degree w := by
      rcases hr.symm with ⟨q⟩
      cases q with
      | nil => exact hv'.2.1
      | cons h' _ => exact h'.degree_pos_left
    have hne3 : H.degree w ≠ 3 := hv'.2.2 w hr
    rcases hH_23 w with h0 | h2 | h3 <;> omega
  by_cases hIso : n ≤ C_iso.card
  · let e : Fin C_iso.card ≃ C_iso := C_iso.equivFin.symm
    have hex_cyc : ∀ j : Fin n,
        ∃ (m : ℕ) (c : Fin m → V), IsSimpleCycle H c ∧
          ∀ i : Fin m, H.connectedComponentMk (c i) = (e ⟨j.val, by omega⟩).val := by
      intro j
      have hmem : (e ⟨j.val, by omega⟩).val ∈ C_iso := (e ⟨j.val, by omega⟩).2
      rcases Finset.mem_image.mp hmem with ⟨v, hvS, hvcomp⟩
      obtain ⟨m, c, hc, hreach⟩ := exists_cycle_in_deg2_component (hS_iso_deg2 v hvS)
      refine ⟨m, c, hc, fun i => ?_⟩
      rw [← hvcomp]
      exact (SimpleGraph.ConnectedComponent.eq.mpr (hreach i)).symm
    let len : Fin n → ℕ := fun j => Classical.choose (hex_cyc j)
    let C : (j : Fin n) → Fin (len j) → V := fun j => Classical.choose (Classical.choose_spec (hex_cyc j))
    refine Or.inl ⟨len, C, fun j => isSimpleCycle_mono hH_le
      (Classical.choose_spec (Classical.choose_spec (hex_cyc j))).1, ?_⟩
    intro i j hij
    rw [Set.disjoint_left]
    rintro v ⟨a, rfl⟩ ⟨b, hb⟩
    have h1 := (Classical.choose_spec (Classical.choose_spec (hex_cyc i))).2 a
    have h2 := (Classical.choose_spec (Classical.choose_spec (hex_cyc j))).2 b
    change C j b = C i a at hb
    dsimp [C] at hb
    rw [hb] at h2
    have hcomp_eq : e ⟨i.val, by omega⟩ = e ⟨j.val, by omega⟩ :=
      Subtype.ext (h1.symm.trans h2)
    have hfin := e.injective hcomp_eq
    exact hij (Fin.ext (congrArg (fun u : Fin C_iso.card => u.val) hfin))
  let X_bad : Finset V := Finset.univ.filter fun x =>
    H.degree x = 2 ∧ ∃ (m : ℕ) (c : Fin m → V), IsSimpleCycle G c ∧
      ∀ v : V, (v ∈ Set.range c ∧ 0 < H.degree v) ↔ v = x
  have hX_disj : ∀ x y : V, x ∈ X_bad → y ∈ X_bad → x ≠ y →
      ∀ (mx my : ℕ) (cx : Fin mx → V) (cy : Fin my → V),
        IsSimpleCycle G cx → IsSimpleCycle G cy →
        (∀ v, (v ∈ Set.range cx ∧ 0 < H.degree v) ↔ v = x) →
        (∀ v, (v ∈ Set.range cy ∧ 0 < H.degree v) ↔ v = y) →
        Disjoint (Set.range cx) (Set.range cy) := by
    intro x y hx hy hxy mx my cx cy hcx hcy hspecx hspecy
    have hdx : H.degree x = 2 := (Finset.mem_filter.mp hx).2.1
    have hdy : H.degree y = 2 := (Finset.mem_filter.mp hy).2.1
    rw [Set.disjoint_left]
    rintro z ⟨iz, rfl⟩ ⟨jz, hzj⟩
    have hzx : cx iz ≠ x := by
      intro heq
      have hx_in_y : x ∈ Set.range cy := ⟨jz, hzj.trans heq⟩
      have := (hspecy x).mp ⟨hx_in_y, by omega⟩
      exact hxy this
    have hzy : cy jz ≠ y := by
      intro heq
      have hy_in_x : y ∈ Set.range cx := ⟨iz, hzj.symm.trans heq⟩
      have := (hspecx y).mp ⟨hy_in_x, by omega⟩
      exact hxy this.symm
    obtain ⟨ix, hix⟩ : ∃ ix : Fin mx, cx ix = x := ((hspecx x).mpr rfl).1
    obtain ⟨iy, hiy⟩ : ∃ iy : Fin my, cy iy = y := ((hspecy y).mpr rfl).1
    have hix_ne : ix ≠ iz := fun h => hzx (h ▸ hix)
    have hiy_ne : iy ≠ jz := fun h => hzy (h ▸ hiy)
    obtain ⟨k₁, p₁, hk₁, hp₁_inj, hp₁_adj, hp₁_0, hp₁_k, hp₁_rng⟩ :=
      extract_path_from_cycle hcx hix_ne
    obtain ⟨k₂, p₂, hk₂, hp₂_inj, hp₂_adj, hp₂_0, hp₂_k, hp₂_rng⟩ :=
      extract_path_from_cycle hcy hiy_ne
    -- Reverse p₂ so it goes from z = cy jz to y = cy iy
    let q₂ : Fin (k₂ + 1) → V := fun t => p₂ ⟨k₂ - t.val, by omega⟩
    have hq₂_inj : Function.Injective q₂ := by
      intro a b hab
      have hv := congrArg Fin.val (hp₂_inj hab)
      dsimp at hv
      exact Fin.ext (by omega)
    have hq₂_adj : ∀ t : Fin k₂, G.Adj (q₂ t.castSucc) (q₂ t.succ) := by
      intro t
      have h := hp₂_adj ⟨k₂ - 1 - t.val, by omega⟩
      have h1 : (⟨k₂ - 1 - t.val, by omega⟩ : Fin k₂).castSucc = ⟨k₂ - (t.val + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨k₂ - 1 - t.val, by omega⟩ : Fin k₂).succ = ⟨k₂ - t.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2] at h
      exact h.symm
    have hq₂_0 : q₂ ⟨0, by omega⟩ = cx iz := by
      dsimp [q₂]
      rw [hp₂_k, hzj]
    have hq₂_k : q₂ ⟨k₂, by omega⟩ = y := by
      dsimp [q₂]
      rw [show (⟨k₂ - k₂, by omega⟩ : Fin (k₂ + 1)) = ⟨0, by omega⟩ from Fin.ext (Nat.sub_self k₂)]
      rw [hp₂_0, hiy]
    have hhit_ex : ∃ a : ℕ, ∃ ha : a ≤ k₁, p₁ ⟨a, by omega⟩ ∈ Set.range q₂ :=
      ⟨k₁, le_rfl, ⟨⟨0, by omega⟩, hq₂_0.trans hp₁_k.symm⟩⟩
    let a := Nat.find hhit_ex
    obtain ⟨ha_le, b, hb_eq⟩ := Nat.find_spec hhit_ex
    have ha_min : ∀ a' < a, ∀ ha' : a' ≤ k₁, p₁ ⟨a', by omega⟩ ∉ Set.range q₂ := by
      intro a' ha' hle' hmem
      exact Nat.find_min hhit_ex ha' ⟨hle', hmem⟩
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hx_in_q2 : x ∈ Set.range cy := by
        have h1 : q₂ b = x := by
          rw [hb_eq, show (⟨a, by omega⟩ : Fin (k₁ + 1)) = ⟨0, by omega⟩ from Fin.ext ha0,
              hp₁_0, hix]
        rw [← h1]
        exact hp₂_rng _
      exact hxy ((hspecy x).mp ⟨hx_in_q2, by omega⟩)
    have hb_lt : b.val < k₂ := by
      by_contra hge
      have hblt := b.isLt
      have hbk : b = ⟨k₂, by omega⟩ := Fin.ext (by dsimp; omega)
      have hy_in_p1 : y ∈ Set.range cx := by
        rw [← hq₂_k, ← hbk, hb_eq]
        exact hp₁_rng _
      exact hxy ((hspecx y).mp ⟨hy_in_p1, by omega⟩).symm
    let r : ℕ := a + (k₂ - b.val)
    have hr_ge2 : 2 ≤ r := by omega
    let p : Fin (r + 1) → V := fun t =>
      if h : t.val ≤ a then p₁ ⟨t.val, by omega⟩
      else q₂ ⟨b.val + (t.val - a), by omega⟩
    have hp_inj : Function.Injective p := by
      intro s t hst
      by_cases hs : s.val ≤ a <;> by_cases ht : t.val ≤ a
      · rw [show p s = p₁ ⟨s.val, by omega⟩ from dif_pos hs,
            show p t = p₁ ⟨t.val, by omega⟩ from dif_pos ht] at hst
        exact Fin.ext (congrArg (fun u : Fin (k₁ + 1) => u.val) (hp₁_inj hst))
      · rw [show p s = p₁ ⟨s.val, by omega⟩ from dif_pos hs,
            show p t = q₂ ⟨b.val + (t.val - a), by omega⟩ from dif_neg ht] at hst
        by_cases hsa : s.val = a
        · have h1 : q₂ b = q₂ ⟨b.val + (t.val - a), by omega⟩ := by
            rw [hb_eq, ← hst]
            congr 1; exact Fin.ext hsa.symm
          have hv := congrArg Fin.val (hq₂_inj h1)
          dsimp at hv; omega
        · exact (ha_min s.val (by omega) (by omega) ⟨_, hst.symm⟩).elim
      · rw [show p s = q₂ ⟨b.val + (s.val - a), by omega⟩ from dif_neg hs,
            show p t = p₁ ⟨t.val, by omega⟩ from dif_pos ht] at hst
        by_cases hta : t.val = a
        · have h1 : q₂ b = q₂ ⟨b.val + (s.val - a), by omega⟩ := by
            rw [hb_eq, hst]
            congr 1; exact Fin.ext hta.symm
          have hv := congrArg Fin.val (hq₂_inj h1)
          dsimp at hv; omega
        · exact (ha_min t.val (by omega) (by omega) ⟨_, hst⟩).elim
      · rw [show p s = q₂ ⟨b.val + (s.val - a), by omega⟩ from dif_neg hs,
            show p t = q₂ ⟨b.val + (t.val - a), by omega⟩ from dif_neg ht] at hst
        have hv := congrArg Fin.val (hq₂_inj hst)
        dsimp at hv
        exact Fin.ext (by omega)
    have hp_adj : ∀ t : Fin r, G.Adj (p t.castSucc) (p t.succ) := by
      intro t
      by_cases h1 : t.val < a
      · rw [show p t.castSucc = p₁ ⟨t.val, by omega⟩ from dif_pos (by dsimp; omega),
            show p t.succ = p₁ ⟨t.val + 1, by omega⟩ from dif_pos (by dsimp; omega)]
        exact hp₁_adj ⟨t.val, by omega⟩
      · by_cases h2 : t.val = a
        · rw [show p t.castSucc = q₂ b from by
                dsimp [p]
                rw [dif_pos (by omega), hb_eq]
                congr 1; exact Fin.ext h2,
              show p t.succ = q₂ ⟨b.val + 1, by omega⟩ from by
                dsimp [p]
                rw [dif_neg (by omega)]
                congr 1; exact Fin.ext (by dsimp; omega)]
          exact hq₂_adj ⟨b.val, hb_lt⟩
        · rw [show p t.castSucc = q₂ ⟨b.val + (t.val - a), by omega⟩ from dif_neg (by dsimp; omega),
              show p t.succ = q₂ ⟨b.val + (t.val - a) + 1, by omega⟩ from by
                dsimp [p]
                rw [dif_neg (by omega)]
                congr 1; exact Fin.ext (by dsimp; omega)]
          exact hq₂_adj ⟨b.val + (t.val - a), by omega⟩
    have hp_0 : p ⟨0, by omega⟩ = x := by
      rw [show p ⟨0, by omega⟩ = p₁ ⟨0, by omega⟩ from dif_pos (Nat.zero_le a), hp₁_0, hix]
    have hp_r : p ⟨r, by omega⟩ = y := by
      rw [show p ⟨r, by omega⟩ = q₂ ⟨b.val + (r - a), by omega⟩ from dif_neg (by dsimp; omega)]
      rw [show (⟨b.val + (r - a), by omega⟩ : Fin (k₂ + 1)) = ⟨k₂, by omega⟩ from
            Fin.ext (by dsimp; omega)]
      exact hq₂_k
    have hp_mid : ∀ t : Fin (r + 1), 0 < t.val → t.val < r → H.degree (p t) = 0 := by
      intro t ht1 ht2
      by_contra hpos
      have hpos' : 0 < H.degree (p t) := Nat.pos_of_ne_zero hpos
      by_cases hta : t.val ≤ a
      · have hpt : p t = p₁ ⟨t.val, by omega⟩ := dif_pos hta
        have hmem : p t ∈ Set.range cx := hpt ▸ hp₁_rng _
        have hpx : p t = x := (hspecx (p t)).mp ⟨hmem, hpos'⟩
        have hv := congrArg Fin.val (hp_inj (hpx.trans hp_0.symm))
        dsimp at hv; omega
      · have hpt : p t = q₂ ⟨b.val + (t.val - a), by omega⟩ := dif_neg hta
        have hmem : p t ∈ Set.range cy := hpt ▸ hp₂_rng _
        have hpy : p t = y := (hspecy (p t)).mp ⟨hmem, hpos'⟩
        have hv := congrArg Fin.val (hp_inj (hpy.trans hp_r.symm))
        dsimp at hv; omega
    exact no_path_between_deg2 r (by omega) p hp_inj hp_adj (hp_0.symm ▸ hdx) (hp_r.symm ▸ hdy)
      hp_mid (fun h => by omega)
  by_cases hX : n ≤ X_bad.card
  · let e : Fin X_bad.card ≃ X_bad := X_bad.equivFin.symm
    have hex_x : ∀ j : Fin n,
        ∃ (m : ℕ) (c : Fin m → V), IsSimpleCycle G c ∧
          ∀ v : V, (v ∈ Set.range c ∧ 0 < H.degree v) ↔ v = (e ⟨j.val, by omega⟩).val :=
      fun j => (Finset.mem_filter.mp (e ⟨j.val, by omega⟩).2).2.2
    let len : Fin n → ℕ := fun j => Classical.choose (hex_x j)
    let C : (j : Fin n) → Fin (len j) → V := fun j => Classical.choose (Classical.choose_spec (hex_x j))
    refine Or.inl ⟨len, C, fun j => (Classical.choose_spec (Classical.choose_spec (hex_x j))).1, ?_⟩
    intro i j hij
    have hne : (e ⟨i.val, by omega⟩).val ≠ (e ⟨j.val, by omega⟩).val := by
      intro heq
      have hfin := e.injective (Subtype.ext heq)
      exact hij (Fin.ext (congrArg (fun u : Fin X_bad.card => u.val) hfin))
    exact hX_disj _ _ (e ⟨i.val, by omega⟩).2 (e ⟨j.val, by omega⟩).2 hne _ _ _ _
      (Classical.choose_spec (Classical.choose_spec (hex_x i))).1
      (Classical.choose_spec (Classical.choose_spec (hex_x j))).1
      (Classical.choose_spec (Classical.choose_spec (hex_x i))).2
      (Classical.choose_spec (Classical.choose_spec (hex_x j))).2
  -- Hitting set branch: T = cubicVerts H ∪ Rep_Iso ∪ X_bad
  have hcomp_rep : ∀ comp ∈ C_iso, ∃ v ∈ S_iso, H.connectedComponentMk v = comp := fun comp hc =>
    Finset.mem_image.mp hc
  let repOf (comp : { c : H.ConnectedComponent // c ∈ C_iso }) : V :=
    Classical.choose (hcomp_rep comp.1 comp.2)
  let Rep_Iso : Finset V := C_iso.attach.image repOf
  let T : Finset V := cubicVerts H ∪ Rep_Iso ∪ X_bad
  refine Or.inr ⟨T, ?_, ?_⟩
  · have h1 : (cubicVerts H).card < epThreshold n := Nat.lt_of_not_ge hU
    have h2 : Rep_Iso.card ≤ C_iso.card := by
      calc Rep_Iso.card ≤ C_iso.attach.card := Finset.card_image_le
        _ = C_iso.card := Finset.card_attach
    have h3 : C_iso.card < n := Nat.lt_of_not_ge hIso
    have h4 : X_bad.card < n := Nat.lt_of_not_ge hX
    have hep : epThreshold n ≤ 64 * 2 ^ n := by
      cases n with
      | zero => exact (hn0 rfl).elim
      | succ n' =>
        dsimp [epThreshold]
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_succ n')
        omega
    calc T.card
        ≤ (cubicVerts H ∪ Rep_Iso).card + X_bad.card := Finset.card_union_le _ _
      _ ≤ (cubicVerts H).card + Rep_Iso.card + X_bad.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 64 * 2 ^ n + 2 * n := by omega
  · intro m c hc
    have hm3 : 3 ≤ m := hc.1
    by_contra hmiss
    push Not at hmiss
    have hnot_cu : ∀ i : Fin m, H.degree (c i) ≠ 3 := fun i h3 =>
      hmiss i (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)))
    have hnot_rep : ∀ i : Fin m, c i ∉ Rep_Iso := fun i hmem =>
      hmiss i (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
    have hnot_xbad : ∀ i : Fin m, c i ∉ X_bad := fun i hmem =>
      hmiss i (Finset.mem_union_right _ hmem)
    let A : Finset (Fin m) := Finset.univ.filter (fun i => 0 < H.degree (c i))
    by_cases hA0 : A.card = 0
    · apply no_cycle_disjoint_VH m c hc
      intro i
      by_contra hne0
      have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hne0⟩
      have := Finset.card_pos.mpr ⟨i, hiA⟩
      omega
    · by_cases hA1 : A.card = 1
      · obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hA1
        have hi₀A : i₀ ∈ A := hi₀_eq ▸ Finset.mem_singleton_self i₀
        have hi₀_pos : 0 < H.degree (c i₀) := (Finset.mem_filter.mp hi₀A).2
        have hi₀_deg2 : H.degree (c i₀) = 2 := by
          have := hnot_cu i₀
          rcases hH_23 (c i₀) with h0 | h2 | h3 <;> omega
        have hxmem : c i₀ ∈ X_bad := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_deg2, m, c, hc, fun v => ?_⟩
          constructor
          · rintro ⟨⟨i, rfl⟩, hpos⟩
            have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
            rw [hi₀_eq, Finset.mem_singleton] at hiA
            rw [hiA]
          · rintro rfl
            exact ⟨⟨i₀, rfl⟩, hi₀_pos⟩
        exact hnot_xbad i₀ hxmem
      · have hA2 : 2 ≤ A.card := by omega
        -- Step 1: Every vertex of c has H.degree = 2
        have hall_pos : ∀ i : Fin m, 0 < H.degree (c i) := by
          by_contra hnotall
          push Not at hnotall
          obtain ⟨j₀, hj₀⟩ := hnotall
          have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨i₀, hi₀⟩ := hA_ne
          have hi₀_pos : 0 < H.degree (c i₀) := (Finset.mem_filter.mp hi₀).2
          obtain ⟨i_tr, hi_tr1, hi_tr2⟩ := exists_transition_finRotate
            (fun i : Fin m => 0 < H.degree (c i)) ⟨i₀, hi₀_pos⟩ ⟨j₀, by omega⟩
          let cr : Fin m → V := rotCycle c i_tr.val
          have hcr_cyc : IsSimpleCycle G cr := by
            refine ⟨hc.1, hc.2.1.comp ((finRotate m).injective.iterate i_tr.val), fun t => ?_⟩
            dsimp [cr, rotCycle]
            have hcomm : (finRotate m)^[i_tr.val] (finRotate m t) =
                finRotate m ((finRotate m)^[i_tr.val] t) := by
              rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
            rw [hcomm]
            exact hc.2.2 _
          have hcr0 : cr ⟨0, by omega⟩ = c i_tr := by
            change c ((finRotate m)^[i_tr.val] ⟨0, by omega⟩) = c i_tr
            congr 1; apply Fin.ext; rw [finRotate_iterate_val]; dsimp
            rw [Nat.zero_add, Nat.mod_eq_of_lt i_tr.isLt]
          have hcr1 : cr ⟨1, by omega⟩ = c (finRotate m i_tr) := by
            change c ((finRotate m)^[i_tr.val] ⟨1, by omega⟩) = c (finRotate m i_tr)
            congr 1; apply Fin.ext; rw [finRotate_iterate_val, finRotate_val_eq]; dsimp
            rw [Nat.add_comm]
          have hex_next : ∃ k : ℕ, 1 ≤ k ∧ ∃ hkm : k < m, 0 < H.degree (cr ⟨k, hkm⟩) := by
            obtain ⟨i₁, hi₁A, i₂, hi₂A, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
            have hex_other : ∃ i' ∈ A, i' ≠ i_tr := by
              by_cases h1 : i₁ = i_tr
              · exact ⟨i₂, hi₂A, fun h => hne12 (h1.trans h.symm)⟩
              · exact ⟨i₁, hi₁A, h1⟩
            obtain ⟨i', hi'A, hi'ne⟩ := hex_other
            let k := (i'.val + m - i_tr.val) % m
            have hk_lt : k < m := Nat.mod_lt _ (by omega)
            have hcrk : cr ⟨k, hk_lt⟩ = c i' := by
              change c ((finRotate m)^[i_tr.val] ⟨k, hk_lt⟩) = c i'
              congr 1; apply Fin.ext; rw [finRotate_iterate_val]; dsimp [k]
              rw [Nat.mod_add_mod]
              have hsum : i'.val + m - i_tr.val + i_tr.val = m + i'.val := by omega
              rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt i'.isLt]
            have hk_pos : 1 ≤ k := by
              by_contra h0
              have hk0 : k = 0 := by omega
              have : c i' = c i_tr := by
                rw [← hcrk, ← hcr0]; congr 1; exact Fin.ext hk0
              exact hi'ne (hc.2.1 this)
            exact ⟨k, hk_pos, hk_lt, hcrk.symm ▸ (Finset.mem_filter.mp hi'A).2⟩
          let k := Nat.find hex_next
          obtain ⟨hk1, hkm, hk_pos⟩ := Nat.find_spec hex_next
          have hk_ge2 : 2 ≤ k := by
            by_contra hlt2
            have hk1' : k = 1 := by omega
            have hcrk1 : cr ⟨k, hkm⟩ = cr ⟨1, by omega⟩ := congrArg cr (Fin.ext hk1')
            rw [hcrk1, hcr1] at hk_pos
            exact hi_tr2 hk_pos
          have hk_min : ∀ (t : ℕ), 0 < t → ∀ (ht2 : t < k),
              H.degree (cr ⟨t, lt_trans ht2 hkm⟩) = 0 := by
            intro t ht1 ht2
            by_contra hne0
            exact Nat.find_min hex_next ht2 ⟨ht1, lt_trans ht2 hkm, Nat.pos_of_ne_zero hne0⟩
          have hd0 : H.degree (cr ⟨0, by omega⟩) = 2 := by
            rw [hcr0]
            have := hnot_cu i_tr
            rcases hH_23 (c i_tr) with h0 | h2 | h3 <;> omega
          have hdk : H.degree (cr ⟨k, hkm⟩) = 2 := by
            have hk_pos' : 0 < H.degree (cr ⟨k, hkm⟩) := hk_pos
            have hne3 : H.degree (cr ⟨k, hkm⟩) ≠ 3 := hnot_cu _
            rcases hH_23 (cr ⟨k, hkm⟩) with h0 | h2 | h3 <;> omega
          let p : Fin (k + 1) → V := fun t => cr ⟨t.val, by omega⟩
          have hp_inj : Function.Injective p := fun a b hab =>
            Fin.ext (congrArg (fun u : Fin m => u.val) (hcr_cyc.2.1 hab))
          have hp_adj : ∀ t : Fin k, G.Adj (p t.castSucc) (p t.succ) := by
            intro t
            have hr : finRotate m ⟨t.val, by omega⟩ = ⟨t.val + 1, by omega⟩ := by
              apply Fin.ext; rw [finRotate_val_eq]; dsimp; exact Nat.mod_eq_of_lt (by omega)
            have h := hcr_cyc.2.2 ⟨t.val, by omega⟩
            rw [hr] at h
            exact h
          exact no_path_between_deg2 k (by omega) p hp_inj hp_adj hd0 hdk
            (fun j hj1 hj2 => hk_min j.val hj1 hj2) (fun h => by omega)
        have hall_deg2 : ∀ i : Fin m, H.degree (c i) = 2 := by
          intro i
          have hpos := hall_pos i
          have hne3 := hnot_cu i
          rcases hH_23 (c i) with h0 | h2 | h3 <;> omega
        -- Step 2: Every edge of c belongs to H
        have hall_edge_H : ∀ i : Fin m, H.Adj (c i) (c (finRotate m i)) := by
          intro i
          by_contra hnotH
          let p : Fin 2 → V := ![c i, c (finRotate m i)]
          have hp_inj : Function.Injective p := by
            intro a b hab
            fin_cases a <;> fin_cases b
            · rfl
            · exact (finRotate_ne_self (by omega) i (hc.2.1 hab).symm).elim
            · exact (finRotate_ne_self (by omega) i (hc.2.1 hab)).elim
            · rfl
          have hp_adj : ∀ t : Fin 1, G.Adj (p t.castSucc) (p t.succ) := by
            intro t
            fin_cases t
            exact hc.2.2 i
          exact no_path_between_deg2 1 le_rfl p hp_inj hp_adj
            (hall_deg2 i) (hall_deg2 (finRotate m i))
            (fun j hj1 hj2 => by omega) (fun _ => hnotH)
        -- Step 3: Connected component of c 0 in H is contained in Set.range c
        have hcomp_sub : ∀ w : V, H.Reachable (c ⟨0, by omega⟩) w → w ∈ Set.range c := by
          intro w hr
          rw [SimpleGraph.reachable_iff_reflTransGen] at hr
          induction hr with
          | refl => exact ⟨⟨0, by omega⟩, rfl⟩
          | @tail _ y _ hstep ih =>
            rcases ih with ⟨i, rfl⟩
            have hnb : ({c (finRotate m i), c ((finRotate m).symm i)} : Finset V) ⊆
                H.neighborFinset (c i) := by
              intro z hz
              rw [SimpleGraph.mem_neighborFinset]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hall_edge_H i
              · have h := hall_edge_H ((finRotate m).symm i)
                rw [Equiv.apply_symm_apply] at h
                exact h.symm
            have hcard_pair : ({c (finRotate m i), c ((finRotate m).symm i)} : Finset V).card = 2 :=
              Finset.card_pair (fun h => finRotate_ne_symm hc.1 i (hc.2.1 h))
            have heq_nb : ({c (finRotate m i), c ((finRotate m).symm i)} : Finset V) =
                H.neighborFinset (c i) :=
              Finset.eq_of_subset_of_card_le hnb
                (by rw [SimpleGraph.card_neighborFinset_eq_degree, hall_deg2 i, hcard_pair])
            have hmem : y ∈ ({c (finRotate m i), c ((finRotate m).symm i)} : Finset V) := by
              rw [heq_nb, SimpleGraph.mem_neighborFinset]
              exact hstep
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact ⟨finRotate m i, rfl⟩
            · exact ⟨(finRotate m).symm i, rfl⟩
        have hc0_Siso : c ⟨0, by omega⟩ ∈ S_iso := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_pos _, fun w hr => ?_⟩
          rcases hcomp_sub w hr with ⟨i, rfl⟩
          exact hnot_cu i
        have hcomp_in : H.connectedComponentMk (c ⟨0, by omega⟩) ∈ C_iso :=
          Finset.mem_image_of_mem _ hc0_Siso
        have hrep_in : repOf ⟨H.connectedComponentMk (c ⟨0, by omega⟩), hcomp_in⟩ ∈ Rep_Iso :=
          Finset.mem_image_of_mem repOf (Finset.mem_attach C_iso _)
        have hrep_eq : H.connectedComponentMk
            (repOf ⟨H.connectedComponentMk (c ⟨0, by omega⟩), hcomp_in⟩) =
            H.connectedComponentMk (c ⟨0, by omega⟩) :=
          (Classical.choose_spec (hcomp_rep _ hcomp_in)).2
        have hreach_rep : H.Reachable (c ⟨0, by omega⟩)
            (repOf ⟨H.connectedComponentMk (c ⟨0, by omega⟩), hcomp_in⟩) :=
          SimpleGraph.ConnectedComponent.eq.mp hrep_eq.symm
        rcases hcomp_sub _ hreach_rep with ⟨i, hi_eq⟩
        exact hnot_rep i (hi_eq.symm ▸ hrep_in)

private lemma case_sym_three {V : Type} [Fintype V] (D : Digraph V) (n : ℕ)
    (hsym : ∀ u v : V, D.Adj u v → D.Adj v u) :
    (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
        (∀ j, 3 ≤ len j ∧ IsDirectedCycle D (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ 64 * 2 ^ n + 2 * n ∧ ∀ (m : ℕ) (c : Fin m → V), 3 ≤ m →
        IsDirectedCycle D c → ∃ i, c i ∈ T) := by
  let G := symToSimple D hsym
  rcases erdos_posa_simple G n with ⟨len, C, hC, hdisj⟩ | ⟨T, hT, hhit⟩
  · refine Or.inl ⟨len, C, fun j => ⟨(hC j).1, ?_⟩, hdisj⟩
    exact (isSimpleCycle_iff_directed hsym (hC j).1).mpr (hC j)
  · refine Or.inr ⟨T, hT, fun m c hm hc => ?_⟩
    exact hhit m c ((isSimpleCycle_iff_directed hsym hm).mp hc)

end OMAProof.ErdosPosaDir

/-! ### Section 5: Proof of `H1` -/

theorem OMA.solution : OMA.R_opg_erdos_posa_property_for_long_directed_cycles_R1.H1 := by
  intro ℓ hℓ n
  refine ⟨(n - 1) * max 3 ℓ + 64 * 2 ^ n + 2 * n, fun V _ D hQ => ?_⟩
  rcases hQ with hn | hsemi | ⟨rfl, hsym⟩ | ⟨rfl, hsym⟩
  · exact OMAProof.ErdosPosaDir.case_n_le_one D hn
  · rcases OMAProof.ErdosPosaDir.case_semicomplete D ℓ n hsemi with hpack | ⟨T, hT, hhit⟩
    · exact Or.inl hpack
    · exact Or.inr ⟨T, by omega, hhit⟩
  · rcases OMAProof.ErdosPosaDir.case_sym_two D n hsym with hpack | ⟨T, hT, hhit⟩
    · exact Or.inl hpack
    · have hle : (n - 1) * 2 ≤ (n - 1) * max 3 2 :=
        Nat.mul_le_mul_left (n - 1) (by omega)
      exact Or.inr ⟨T, by omega, hhit⟩
  · rcases OMAProof.ErdosPosaDir.case_sym_three D n hsym with hpack | ⟨T, hT, hhit⟩
    · exact Or.inl hpack
    · exact Or.inr ⟨T, by omega, hhit⟩
