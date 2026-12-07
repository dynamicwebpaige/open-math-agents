-- Credit: @dynamicwebpaige

import OMAReductions.R_alspach_hamilton_decomposition_abelian_cayley_R1

namespace OMA.P_alspach_hamilton_decomposition_abelian_cayley_R1_H1

open OMA.S_alspach_hamilton_decomposition_abelian_cayley
open OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1

/-! ### Basic Cayley graph adjacency and reachability -/

private lemma cayley_adj_iff {A : Type} [AddCommGroup A] {S : Finset A}
    (h0 : (0 : A) ∉ S) (hneg : ∀ s ∈ S, -s ∈ S) (x y : A) :
    (cayley S).Adj x y ↔ y - x ∈ S := by
  simp only [cayley, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, hxy | hyx⟩
    · exact hxy
    · have h := hneg _ hyx
      rwa [neg_sub] at h
  · intro hxy
    refine ⟨?_, Or.inl hxy⟩
    intro heq
    subst heq
    rw [sub_self] at hxy
    exact h0 hxy

private lemma mem_of_walk_closed {A : Type} [AddCommGroup A] {S : Finset A}
    (h0 : (0 : A) ∉ S) (hneg : ∀ s ∈ S, -s ∈ S)
    {P : A → Prop} (hstep : ∀ u s, P u → s ∈ S → P (u + s))
    {u v : A} (w : (cayley S).Walk u v) (hu : P u) : P v := by
  induction w with
  | nil => exact hu
  | @cons a b c hab _ ih =>
    have hba : b - a ∈ S := (cayley_adj_iff h0 hneg a b).mp hab
    have hb : P b := by
      have := hstep a (b - a) hu hba
      rwa [add_sub_cancel] at this
    exact ih hb

/-! ### General Hamiltonian cycle builder from a cyclic bijection -/

private lemma adj_step {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (a b : Fin n) (hab : b.val = (a.val + 1) % n) :
    G.Adj (f a) (f b) := by
  have heq : b = ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hab
  rw [heq]
  exact hadj a

private def walkFrom {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    (t : ℕ) → (ht : t < n) → G.Walk (f ⟨n - 1 - t, by omega⟩) (f ⟨0, by omega⟩)
  | 0, _ =>
      SimpleGraph.Walk.cons
        (adj_step hn f hadj ⟨n - 1, by omega⟩ ⟨0, by omega⟩ (by
          have h : n - 1 + 1 = n := by omega
          rw [h, Nat.mod_self]))
        SimpleGraph.Walk.nil
  | t + 1, ht =>
      SimpleGraph.Walk.cons
        (adj_step hn f hadj ⟨n - 1 - (t + 1), by omega⟩ ⟨n - 1 - t, by omega⟩ (by
          have h : n - 1 - (t + 1) + 1 = n - 1 - t := by omega
          rw [h, Nat.mod_eq_of_lt (by omega)]))
        (walkFrom hn f hadj t (by omega))

private lemma walkFrom_length {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (t : ℕ) (ht : t < n) :
    (walkFrom hn f hadj t ht).length = t + 1 := by
  induction t with
  | zero => simp [walkFrom]
  | succ t ih => simp [walkFrom, ih (by omega)]

private lemma mem_support_walkFrom {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (t : ℕ) (ht : t < n) (x : V) :
    x ∈ (walkFrom hn f hadj t ht).support ↔
      x = f ⟨0, by omega⟩ ∨ ∃ j : Fin n, n - 1 - t ≤ j.val ∧ x = f j := by
  induction t with
  | zero =>
    simp only [walkFrom, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false, Nat.sub_zero]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr ⟨⟨n - 1, by omega⟩, le_refl _, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inr rfl
      · left
        congr 1
        exact Fin.ext (by dsimp; omega)
  | succ t ih =>
    simp only [walkFrom, SimpleGraph.Walk.support_cons, List.mem_cons]
    rw [ih (by omega)]
    constructor
    · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨⟨n - 1 - (t + 1), by omega⟩, le_refl _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, by omega, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · by_cases hjeq : j.val = n - 1 - (t + 1)
        · left
          congr 1
          exact Fin.ext hjeq
        · exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)

private lemma walkFrom_isPath {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hf : Function.Injective f)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (t : ℕ) (ht : t ≤ n - 2) :
    (walkFrom hn f hadj t (by omega)).IsPath := by
  induction t with
  | zero =>
    simp only [walkFrom, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil,
      SimpleGraph.Walk.support_nil, List.mem_singleton, true_and]
    intro heq
    have hval := congrArg Fin.val (hf heq)
    dsimp at hval
    omega
  | succ t ih =>
    simp only [walkFrom, SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨ih (by omega), ?_⟩
    rw [mem_support_walkFrom]
    rintro (heq | ⟨j, hj, heq⟩)
    · have hval := congrArg Fin.val (hf heq)
      dsimp at hval
      omega
    · have hval := congrArg Fin.val (hf heq)
      dsimp at hval
      omega

private lemma mem_edges_walkFrom {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (t : ℕ) (ht : t < n) (e : Sym2 V) :
    e ∈ (walkFrom hn f hadj t ht).edges ↔
      ∃ j : Fin n, n - 1 - t ≤ j.val ∧
        e = s(f j, f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  induction t with
  | zero =>
    simp only [walkFrom, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_singleton, Nat.sub_zero]
    constructor
    · rintro rfl
      refine ⟨⟨n - 1, by omega⟩, le_refl _, ?_⟩
      congr 2
      exact Fin.ext (by
        dsimp
        have h : n - 1 + 1 = n := by omega
        rw [h, Nat.mod_self])
    · rintro ⟨j, hj, rfl⟩
      have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hnext : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
        Fin.ext (by
          dsimp
          have h1 : j.val + 1 = n := by omega
          rw [h1, Nat.mod_self])
      rw [hnext, hjeq]
  | succ t ih =>
    simp only [walkFrom, SimpleGraph.Walk.edges_cons, List.mem_cons]
    rw [ih (by omega)]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · refine ⟨⟨n - 1 - (t + 1), by omega⟩, le_refl _, ?_⟩
        congr 2
        exact Fin.ext (by
          dsimp
          have h : n - 1 - (t + 1) + 1 = n - 1 - t := by omega
          rw [h, Nat.mod_eq_of_lt (by omega)])
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hjeq : j.val = n - 1 - (t + 1)
      · left
        have hj' : j = ⟨n - 1 - (t + 1), by omega⟩ := Fin.ext hjeq
        have hnext : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            ⟨n - 1 - t, by omega⟩ := Fin.ext (by
          dsimp
          have h : j.val + 1 = n - 1 - t := by omega
          rw [h, Nat.mod_eq_of_lt (by omega)])
        rw [hnext]
        exact congrArg (fun a => s(f a, f ⟨n - 1 - t, by omega⟩)) hj'
      · exact Or.inr ⟨j, by omega, rfl⟩

private def cycleOfBijection {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    G.Walk (f ⟨0, by omega⟩) (f ⟨0, by omega⟩) :=
  SimpleGraph.Walk.cons
    (adj_step hn f hadj ⟨0, by omega⟩ ⟨1, by omega⟩ (by
      dsimp
      rw [Nat.mod_eq_of_lt (by omega)]))
    ((walkFrom hn f hadj (n - 2) (by omega)).copy
      (by congr 1; exact Fin.ext (by dsimp; omega)) rfl)

private lemma mem_edges_cycleOfBijection {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (e : Sym2 V) :
    e ∈ (cycleOfBijection hn f hadj).edges ↔
      ∃ j : Fin n, e = s(f j, f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  simp only [cycleOfBijection, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy,
    List.mem_cons]
  rw [mem_edges_walkFrom]
  constructor
  · rintro (rfl | ⟨j, _, rfl⟩)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      congr 2
      exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hj0 : j.val = 0
    · left
      have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0
      have hnext : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1, by omega⟩ :=
        Fin.ext (by
          dsimp
          rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hnext, hj']
    · exact Or.inr ⟨j, by omega, rfl⟩

private lemma cycleOfBijection_isHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card V = n)
    (f : Fin n → V) (hf : Function.Injective f)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    (cycleOfBijection hn f hadj).IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  constructor
  · rw [cycleOfBijection, SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_copy]
      exact walkFrom_isPath hn f hf hadj (n - 2) (le_refl _)
    · rw [SimpleGraph.Walk.edges_copy, mem_edges_walkFrom]
      rintro ⟨j, hj, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hv := congrArg Fin.val (hf h1)
        dsimp at hv
        omega
      · have hv1 := congrArg Fin.val (hf h1)
        have hv2 := congrArg Fin.val (hf h2)
        dsimp at hv1 hv2
        have hmod : (j.val + 1) % n = 2 := by
          rw [← hv2, Nat.mod_eq_of_lt (by omega)]
        omega
  · simp only [cycleOfBijection, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy,
      walkFrom_length, hcard]
    omega

/-! ### Regime 1: Non-involution generator sets -/

private lemma exists_inverse_pairs {A : Type} [AddCommGroup A] [DecidableEq A] :
    ∀ (m : ℕ) (T : Finset A),
      (∀ s ∈ T, -s ∈ T) → (∀ s ∈ T, s ≠ -s) → T.card = 2 * m →
        ∃ g : Fin m → A,
          (∀ i, g i ∈ T) ∧
          (∀ i j, i ≠ j → g i ≠ g j ∧ g i ≠ -g j) ∧
          (∀ s ∈ T, ∃ i, s = g i ∨ s = -g i)
  | 0, T, _, _, hcard => by
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun s hs => ?_⟩
    have hempty : T = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty] at hs
    exact absurd hs (Finset.notMem_empty s)
  | m + 1, T, hneg, hnoinv, hcard => by
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    have hna : -a ∈ T := hneg a ha
    have hane : -a ≠ a := (hnoinv a ha).symm
    let T' : Finset A := (T.erase a).erase (-a)
    have hna' : -a ∈ T.erase a := Finset.mem_erase.mpr ⟨hane, hna⟩
    have hcard' : T'.card = 2 * m := by
      have h1 : (T.erase a).card = T.card - 1 := Finset.card_erase_of_mem ha
      have h2 : T'.card = (T.erase a).card - 1 := Finset.card_erase_of_mem hna'
      omega
    have hsub : T' ⊆ T := fun s hs =>
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
    have hneg' : ∀ s ∈ T', -s ∈ T' := by
      intro s hs
      have hs1 : s ≠ -a := (Finset.mem_erase.mp hs).1
      have hs2 : s ∈ T.erase a := (Finset.mem_erase.mp hs).2
      have hs3 : s ≠ a := (Finset.mem_erase.mp hs2).1
      have hsT : s ∈ T := (Finset.mem_erase.mp hs2).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hneg s hsT⟩⟩
      · intro h
        exact hs3 (neg_inj.mp h)
      · intro h
        apply hs1
        have := congrArg Neg.neg h
        simpa using this
    have hnoinv' : ∀ s ∈ T', s ≠ -s := fun s hs => hnoinv s (hsub hs)
    obtain ⟨g', hg'_mem, hg'_disj, hg'_cov⟩ := exists_inverse_pairs m T' hneg' hnoinv' hcard'
    refine ⟨Fin.cons a g', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ha (fun j => hsub (hg'_mem j)) i
    · intro i j hij
      revert hij
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
        have hj' : g' j' ∈ T' := hg'_mem j'
        have h1 : g' j' ≠ -a := (Finset.mem_erase.mp hj').1
        have h2 : g' j' ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj').2).1
        refine ⟨h2.symm, ?_⟩
        intro h
        apply h1
        have := congrArg Neg.neg h
        simpa using this.symm
      · intro i'
        refine Fin.cases ?_ ?_ j
        · intro _
          have hi' : g' i' ∈ T' := hg'_mem i'
          have h1 : g' i' ≠ -a := (Finset.mem_erase.mp hi').1
          have h2 : g' i' ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi').2).1
          exact ⟨h2, h1⟩
        · intro j' hij'
          exact hg'_disj i' j' (fun h => hij' (congrArg Fin.succ h))
    · intro s hs
      by_cases hsa : s = a
      · exact ⟨0, Or.inl hsa⟩
      · by_cases hsna : s = -a
        · exact ⟨0, Or.inr hsna⟩
        · have hs' : s ∈ T' := Finset.mem_erase.mpr ⟨hsna, Finset.mem_erase.mpr ⟨hsa, hs⟩⟩
          obtain ⟨j, hj⟩ := hg'_cov s hs'
          exact ⟨j.succ, hj⟩

private lemma regime1_noninv_generators
    (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ)
    (hk : 1 ≤ k) (h0 : (0 : A) ∉ S) (hneg : ∀ s ∈ S, -s ∈ S) (hcard : S.card = 2 * k)
    (hgen : ∀ s ∈ S, s ≠ -s ∧ AddSubgroup.zmultiples s = ⊤) :
    ∃ (u : Fin k → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
      (∀ i, (c i).IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
      (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges) := by
  obtain ⟨g, hg_mem, hg_disj, hg_cov⟩ :=
    exists_inverse_pairs k S hneg (fun s hs => (hgen s hs).1) hcard
  let n : ℕ := Fintype.card A
  have hord : ∀ i : Fin k, addOrderOf (g i) = n := by
    intro i
    have h1 : Fintype.card (AddSubgroup.zmultiples (g i)) = addOrderOf (g i) :=
      Fintype.card_zmultiples
    have htop : AddSubgroup.zmultiples (g i) = ⊤ := (hgen (g i) (hg_mem i)).2
    have h2 : Fintype.card (AddSubgroup.zmultiples (g i)) = n :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x => by rw [htop]; trivial))
    omega
  have hn3 : 3 ≤ n := by
    have hi0 : Fin k := ⟨0, by omega⟩
    have hpos : 0 < addOrderOf (g hi0) :=
      addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite (g hi0))
    have hne1 : addOrderOf (g hi0) ≠ 1 := by
      intro h1
      have hzero : (1 : ℕ) • g hi0 = 0 := h1 ▸ addOrderOf_nsmul_eq_zero (g hi0)
      rw [one_nsmul] at hzero
      exact h0 (hzero ▸ hg_mem hi0)
    have hne2 : addOrderOf (g hi0) ≠ 2 := by
      intro h2
      have hzero : (2 : ℕ) • g hi0 = 0 := h2 ▸ addOrderOf_nsmul_eq_zero (g hi0)
      rw [two_nsmul] at hzero
      have heq : g hi0 = -g hi0 := eq_neg_of_add_eq_zero_left hzero
      exact (hgen (g hi0) (hg_mem hi0)).1 heq
    have := hord hi0
    omega
  let f : Fin k → Fin n → A := fun i j => j.val • g i
  have hf_inj : ∀ i : Fin k, Function.Injective (f i) := by
    intro i j₁ j₂ heq
    have haux : ∀ a b : Fin n, a.val ≤ b.val → a.val • g i = b.val • g i → a = b := by
      intro a b hle hab
      have hsub : (b.val - a.val) • g i = 0 := by
        have hadd : a.val • g i + (b.val - a.val) • g i = b.val • g i := by
          rw [← add_nsmul, Nat.add_sub_of_le hle]
        rw [hab] at hadd
        exact add_left_cancel (hadd.trans (add_zero _).symm)
      have hdvd : addOrderOf (g i) ∣ b.val - a.val := addOrderOf_dvd_of_nsmul_eq_zero hsub
      rw [hord i] at hdvd
      have hlt : b.val - a.val < n := by omega
      have hzero : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact Fin.ext (by omega)
    rcases le_total j₁.val j₂.val with hle | hle
    · exact haux j₁ j₂ hle heq
    · exact (haux j₂ j₁ hle heq.symm).symm
  have hf_step : ∀ (i : Fin k) (j : Fin n),
      f i ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = f i j + g i := by
    intro i j
    dsimp only [f]
    by_cases hlt : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt, add_nsmul, one_nsmul]
    · have heq : j.val + 1 = n := by omega
      rw [heq, Nat.mod_self, zero_nsmul]
      have hzero : n • g i = 0 := (hord i) ▸ addOrderOf_nsmul_eq_zero (g i)
      have hstep : (j.val + 1) • g i = 0 := by rw [heq]; exact hzero
      rw [← hstep, add_nsmul, one_nsmul]
  have hf_adj : ∀ (i : Fin k) (j : Fin n),
      (cayley S).Adj (f i j) (f i ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i j
    rw [cayley_adj_iff h0 hneg, hf_step i j, add_sub_cancel_left]
    exact hg_mem i
  let c : ∀ i : Fin k, (cayley S).Walk (f i ⟨0, by omega⟩) (f i ⟨0, by omega⟩) :=
    fun i => cycleOfBijection hn3 (f i) (hf_adj i)
  refine ⟨fun i => f i ⟨0, by omega⟩, c, ?_, ?_, ?_⟩
  · intro i
    exact cycleOfBijection_isHamiltonianCycle hn3 rfl (f i) (hf_inj i) (hf_adj i)
  · intro i j hij e hei hej
    rw [mem_edges_cycleOfBijection] at hei hej
    obtain ⟨a, ha⟩ := hei
    obtain ⟨b, hb⟩ := hej
    rw [hf_step i a] at ha
    rw [hf_step j b] at hb
    have heq : s(f i a, f i a + g i) = s(f j b, f j b + g j) := ha.symm.trans hb
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at h2
      exact (hg_disj i j hij).1 (add_left_cancel h2)
    · have hsum : g i + g j = 0 := by
        have h3 : f j b + g j + g i = f j b + 0 := by
          rw [← h1, h2, add_zero]
        have h4 : f j b + (g j + g i) = f j b + 0 := by
          rwa [add_assoc] at h3
        have h5 := add_left_cancel h4
        rwa [add_comm] at h5
      exact (hg_disj i j hij).2 (eq_neg_of_add_eq_zero_left hsum)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, cayley_adj_iff h0 hneg] at he
      obtain ⟨i, hi | hi⟩ := hg_cov (y - x) he
      · have hsurj : Function.Surjective (f i) :=
          (Fintype.bijective_iff_injective_and_card (f i)).mpr
            ⟨hf_inj i, by simp [n]⟩ |>.2
        obtain ⟨a, ha⟩ := hsurj x
        refine ⟨i, (mem_edges_cycleOfBijection hn3 (f i) (hf_adj i) _).mpr ⟨a, ?_⟩⟩
        rw [hf_step i a, ha]
        have hy : y = x + g i := by rw [← hi, add_sub_cancel]
        rw [hy]
      · have hsurj : Function.Surjective (f i) :=
          (Fintype.bijective_iff_injective_and_card (f i)).mpr
            ⟨hf_inj i, by simp [n]⟩ |>.2
        obtain ⟨a, ha⟩ := hsurj y
        refine ⟨i, (mem_edges_cycleOfBijection hn3 (f i) (hf_adj i) _).mpr ⟨a, ?_⟩⟩
        rw [hf_step i a, ha]
        have hx : x = y + g i := by
          have : x - y = g i := by
            have := congrArg Neg.neg hi
            simpa [neg_sub] using this
          rw [← this, add_sub_cancel]
        rw [hx, Sym2.eq_swap]

/-! ### Regime 2: All k = 1 (including Z/2Z x Z/2Z) -/

private lemma regime2_k_one
    (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A)
    (h0 : (0 : A) ∉ S) (hneg : ∀ s ∈ S, -s ∈ S) (hcard : S.card = 2 * 1)
    (hconn : (cayley S).Connected) :
    ∃ (u : Fin 1 → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
      (∀ i, (c i).IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
      (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges) := by
  have hcard2 : S.card = 2 := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  by_cases hxinv : x ≠ -x
  · have hpair : S = {x, -x} := by
      have hsub : ({x, -x} : Finset A) ⊆ S := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact hx
        · exact hneg x hx
      have hpair_card : ({x, -x} : Finset A).card = 2 := Finset.card_pair hxinv
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hzmul_x : AddSubgroup.zmultiples x = ⊤ := by
      rw [eq_top_iff]
      intro a _
      obtain ⟨w⟩ := hconn 0 a
      exact mem_of_walk_closed h0 hneg
        (P := fun v => v ∈ AddSubgroup.zmultiples x)
        (fun u s hu hs => by
          rw [hpair] at hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with hs | hs <;> rw [hs]
          · exact AddSubgroup.add_mem _ hu (AddSubgroup.mem_zmultiples x)
          · exact AddSubgroup.add_mem _ hu (AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples x)))
        w (AddSubgroup.zero_mem _)
    have hzmul_nx : AddSubgroup.zmultiples (-x) = ⊤ := by
      rw [eq_top_iff]
      intro a _
      have ha : a ∈ AddSubgroup.zmultiples x := by rw [hzmul_x]; trivial
      obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-m, by simp⟩
    have hgen : ∀ s ∈ S, s ≠ -s ∧ AddSubgroup.zmultiples s = ⊤ := by
      intro s hs
      rw [hpair] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact ⟨hxinv, hzmul_x⟩
      · exact ⟨by simpa using hxinv.symm, hzmul_nx⟩
    exact regime1_noninv_generators A S 1 (le_refl 1) h0 hneg hcard hgen
  · have hxeq : x = -x := not_not.mp hxinv
    have hxx : x + x = 0 := by
      conv_rhs => rw [← add_neg_cancel x]
      rw [← hxeq]
    have herase_card : (S.erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hx, hcard2]
    obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase x).card)
    have hyx : y ≠ x := (Finset.mem_erase.mp hy_mem).1
    have hy : y ∈ S := (Finset.mem_erase.mp hy_mem).2
    have hS : S = {x, y} := by
      have hsub : ({x, y} : Finset A) ⊆ S := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact hx
        · exact hy
      have hp : ({x, y} : Finset A).card = 2 := Finset.card_pair hyx.symm
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hyeq : y = -y := by
      have hny : -y ∈ S := hneg y hy
      rw [hS] at hny
      simp only [Finset.mem_insert, Finset.mem_singleton] at hny
      rcases hny with h1 | h2
      · exfalso
        have h3 : y = -x := by
          have := congrArg Neg.neg h1
          simpa using this
        rw [← hxeq] at h3
        exact hyx h3
      · exact h2.symm
    have hyy : y + y = 0 := by
      conv_rhs => rw [← add_neg_cancel y]
      rw [← hyeq]
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    have hy0 : y ≠ 0 := fun h => h0 (h ▸ hy)
    have hxy0 : x + y ≠ 0 := by
      intro h
      have h1 : y = -x := eq_neg_of_add_eq_zero_right h
      rw [← hxeq] at h1
      exact hyx h1
    have hxx_y : x ≠ x + y := by
      intro h
      have h1 : x + 0 = x + y := by rwa [add_zero]
      exact hy0 (add_left_cancel h1).symm
    have hyx_y : y ≠ x + y := by
      intro h
      have h1 : 0 + y = x + y := by rwa [zero_add]
      exact hx0 (add_right_cancel h1).symm
    let T : Finset A := {0, x, y, x + y}
    have hT_all : ∀ a : A, a ∈ T := by
      intro a
      obtain ⟨w⟩ := hconn 0 a
      exact mem_of_walk_closed h0 hneg (P := fun v => v ∈ T)
        (fun u s hu hs => by
          rw [hS] at hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          rcases hu with hu | hu | hu | hu <;> rcases hs with hs | hs <;> rw [hu, hs]
          · exact Or.inr (Or.inl (zero_add x))
          · exact Or.inr (Or.inr (Or.inl (zero_add y)))
          · exact Or.inl hxx
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inr (add_comm y x)))
          · exact Or.inl hyy
          · right; right; left
            rw [add_comm x y, add_assoc, hxx, add_zero]
          · right; left
            rw [add_assoc, hyy, add_zero])
        w (by simp [T])
    have hT_univ : T = Finset.univ := Finset.eq_univ_iff_forall.mpr hT_all
    have hcardA : Fintype.card A = 4 := by
      rw [← Finset.card_univ, ← hT_univ]
      simp only [T]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hyx_y]
      · simp [hyx.symm, hxx_y]
      · simp [hx0.symm, hy0.symm, hxy0.symm]
    let f : Fin 4 → A := fun j =>
      match j.val with
      | 0 => 0
      | 1 => x
      | 2 => x + y
      | _ => y
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f] at hij
      all_goals try rfl
      · exact absurd hij hx0.symm
      · exact absurd hij hxy0.symm
      · exact absurd hij hy0.symm
      · exact absurd hij hx0
      · exact absurd hij hxx_y
      · exact absurd hij hyx.symm
      · exact absurd hij hxy0
      · exact absurd hij hxx_y.symm
      · exact absurd hij hyx_y.symm
      · exact absurd hij hy0
      · exact absurd hij hyx
      · exact absurd hij hyx_y
    have hf_adj : ∀ j : Fin 4,
        (cayley S).Adj (f j) (f ⟨(j.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
      intro j
      rw [cayley_adj_iff h0 hneg]
      fin_cases j
      · show x - 0 ∈ S
        rw [sub_zero]; exact hx
      · show (x + y) - x ∈ S
        rw [add_sub_cancel_left]; exact hy
      · show y - (x + y) ∈ S
        have hsub : y - (x + y) = x := by
          rw [sub_eq_add_neg, neg_add, ← hxeq, ← hyeq, add_comm x y, ← add_assoc, hyy, zero_add]
        rw [hsub]; exact hx
      · show 0 - y ∈ S
        have hsub : 0 - y = y := by rw [zero_sub, ← hyeq]
        rw [hsub]; exact hy
    have hn4 : 3 ≤ 4 := by omega
    let c0 : (cayley S).Walk (f ⟨0, Nat.zero_lt_succ 3⟩) (f ⟨0, Nat.zero_lt_succ 3⟩) :=
      cycleOfBijection hn4 f hf_adj
    refine ⟨fun _ => f ⟨0, Nat.zero_lt_succ 3⟩, fun _ => c0, ?_, ?_, ?_⟩
    · intro _
      exact cycleOfBijection_isHamiltonianCycle hn4 hcardA f hf_inj hf_adj
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, cayley_adj_iff h0 hneg] at he
        have ha : a ∈ T := hT_all a
        have hs : b - a ∈ S := he
        have hb : b = a + (b - a) := (add_sub_cancel a b).symm
        rw [hS] at hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
        refine ⟨0, (mem_edges_cycleOfBijection hn4 f hf_adj _).mpr ?_⟩
        rcases ha with ha | ha | ha | ha <;> rcases hs with hba | hba
        · refine ⟨⟨0, by omega⟩, ?_⟩
          rw [hb, hba, ha, zero_add]; rfl
        · refine ⟨⟨3, by omega⟩, ?_⟩
          rw [hb, hba, ha, zero_add, Sym2.eq_swap]; simp only [f]
        · refine ⟨⟨0, by omega⟩, ?_⟩
          rw [hb, hba, ha, hxx, Sym2.eq_swap]; rfl
        · refine ⟨⟨1, by omega⟩, ?_⟩
          rw [hb, hba, ha]; rfl
        · refine ⟨⟨2, by omega⟩, ?_⟩
          rw [hb, hba, ha, add_comm y x, Sym2.eq_swap]; rfl
        · refine ⟨⟨3, by omega⟩, ?_⟩
          rw [hb, hba, ha, hyy]; simp only [f]
        · refine ⟨⟨2, by omega⟩, ?_⟩
          have hb' : b = y := by
            rw [hb, hba, ha, add_comm x y, add_assoc, hxx, add_zero]
          rw [ha, hb']; rfl
        · refine ⟨⟨1, by omega⟩, ?_⟩
          have hb' : b = x := by
            rw [hb, hba, ha, add_assoc, hyy, add_zero]
          rw [ha, hb', Sym2.eq_swap]; rfl

/-! ### Regime 3: Complete odd-order Cayley graphs (Walecki 1892) -/

private def waleckiRim (k : ℕ) (j : Fin (2 * k)) : ZMod (2 * k) :=
  if j.val % 2 = 0 then -((j.val / 2 : ℕ) : ZMod (2 * k))
  else (((j.val + 1) / 2 : ℕ) : ZMod (2 * k))

private lemma zmod_neg_natCast_eq {N m : ℕ} (hm : m ≤ N) :
    -((m : ℕ) : ZMod N) = ((N - m : ℕ) : ZMod N) := by
  symm
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_add, Nat.sub_add_cancel hm, ZMod.natCast_self]

private lemma waleckiRim_val_zero {k : ℕ} (hk : 1 ≤ k) :
    waleckiRim k ⟨0, by omega⟩ = 0 := by
  simp [waleckiRim]

private lemma waleckiRim_val_last {k : ℕ} (hk : 1 ≤ k) :
    waleckiRim k ⟨2 * k - 1, by omega⟩ = (k : ZMod (2 * k)) := by
  simp only [waleckiRim]
  have hodd : (2 * k - 1) % 2 ≠ 0 := by omega
  rw [if_neg hodd]
  have hdiv : (2 * k - 1 + 1) / 2 = k := by omega
  rw [hdiv]

private lemma waleckiRim_val_nat {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k)) :
    (j.val = 0 → (waleckiRim k j).val = 0) ∧
    (j.val % 2 = 0 → 0 < j.val → (waleckiRim k j).val = 2 * k - j.val / 2) ∧
    (j.val % 2 = 1 → (waleckiRim k j).val = (j.val + 1) / 2) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hj0
    have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj, waleckiRim_val_zero hk, ZMod.val_zero]
  · intro heven hpos
    simp only [waleckiRim, if_pos heven]
    rw [zmod_neg_natCast_eq (by omega : j.val / 2 ≤ 2 * k)]
    exact ZMod.val_natCast_of_lt (by omega)
  · intro hodd
    have hne : j.val % 2 ≠ 0 := by omega
    simp only [waleckiRim, if_neg hne]
    exact ZMod.val_natCast_of_lt (by omega)

private lemma waleckiRim_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (waleckiRim k) := by
  intro j₁ j₂ heq
  have hval : (waleckiRim k j₁).val = (waleckiRim k j₂).val := congrArg ZMod.val heq
  have h1 := waleckiRim_val_nat hk j₁
  have h2 := waleckiRim_val_nat hk j₂
  by_cases hz1 : j₁.val = 0
  · rw [h1.1 hz1] at hval
    by_cases hz2 : j₂.val = 0
    · exact Fin.ext (by omega)
    · by_cases he2 : j₂.val % 2 = 0
      · rw [h2.2.1 he2 (by omega)] at hval; omega
      · rw [h2.2.2 (by omega)] at hval; omega
  · by_cases he1 : j₁.val % 2 = 0
    · rw [h1.2.1 he1 (by omega)] at hval
      by_cases hz2 : j₂.val = 0
      · rw [h2.1 hz2] at hval; omega
      · by_cases he2 : j₂.val % 2 = 0
        · rw [h2.2.1 he2 (by omega)] at hval; exact Fin.ext (by omega)
        · rw [h2.2.2 (by omega)] at hval; omega
    · rw [h1.2.2 (by omega)] at hval
      by_cases hz2 : j₂.val = 0
      · rw [h2.1 hz2] at hval; omega
      · by_cases he2 : j₂.val % 2 = 0
        · rw [h2.2.1 he2 (by omega)] at hval; omega
        · rw [h2.2.2 (by omega)] at hval; exact Fin.ext (by omega)

private lemma waleckiRim_adj_sum {k : ℕ} (j : ℕ) (hj : j + 1 < 2 * k) :
    waleckiRim k ⟨j, by omega⟩ + waleckiRim k ⟨j + 1, hj⟩ = 0 ∨
    waleckiRim k ⟨j, by omega⟩ + waleckiRim k ⟨j + 1, hj⟩ = 1 := by
  by_cases heven : j % 2 = 0
  · right
    have hodd : (j + 1) % 2 ≠ 0 := by omega
    simp only [waleckiRim, if_pos heven, if_neg hodd]
    have hdiv : (j + 1 + 1) / 2 = j / 2 + 1 := by omega
    rw [hdiv, Nat.cast_add, Nat.cast_one]
    ring
  · left
    have heven' : (j + 1) % 2 = 0 := by omega
    simp only [waleckiRim, if_neg heven, if_pos heven']
    ring

private lemma waleckiRim_exists_pair {k : ℕ} (hk : 1 ≤ k) (a b : ZMod (2 * k))
    (hab : a ≠ b) (hsum : a + b = 0 ∨ a + b = 1) :
    ∃ (j : ℕ) (hj : j + 1 < 2 * k),
      s(a, b) = s(waleckiRim k ⟨j, by omega⟩, waleckiRim k ⟨j + 1, hj⟩) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have ha_lt : a.val < 2 * k := a.val_lt
  have hb_lt : b.val < 2 * k := b.val_lt
  rcases hsum with hsum0 | hsum1
  · have haux : ∀ x y : ZMod (2 * k), x + y = 0 → 1 ≤ x.val → x.val ≤ k - 1 →
        ∃ (j : ℕ) (hj : j + 1 < 2 * k),
          s(x, y) = s(waleckiRim k ⟨j, by omega⟩, waleckiRim k ⟨j + 1, hj⟩) := by
      intro x y hxy hx1 hxk
      refine ⟨2 * x.val - 1, by omega, ?_⟩
      have hodd : (2 * x.val - 1) % 2 ≠ 0 := by omega
      have heven : (2 * x.val - 1 + 1) % 2 = 0 := by omega
      have hx_eq : waleckiRim k ⟨2 * x.val - 1, by omega⟩ = x := by
        simp only [waleckiRim, if_neg hodd]
        have hdiv : (2 * x.val - 1 + 1) / 2 = x.val := by omega
        rw [hdiv, ZMod.natCast_zmod_val]
      have hy_eq : waleckiRim k ⟨2 * x.val - 1 + 1, by omega⟩ = y := by
        simp only [waleckiRim, if_pos heven]
        have hdiv : (2 * x.val - 1 + 1) / 2 = x.val := by omega
        rw [hdiv, ZMod.natCast_zmod_val]
        exact (eq_neg_of_add_eq_zero_right hxy).symm
      rw [hx_eq, hy_eq]
    by_cases ha0 : a.val = 0
    · exfalso
      have ha' : a = 0 := by rw [← ZMod.natCast_zmod_val a, ha0, Nat.cast_zero]
      rw [ha', zero_add] at hsum0
      exact hab (ha'.trans hsum0.symm)
    · by_cases hak : a.val = k
      · exfalso
        have h2a : a + a = 0 := by
          rw [← ZMod.natCast_zmod_val a, hak, ← Nat.cast_add]
          have : k + k = 2 * k := by omega
          rw [this, ZMod.natCast_self]
        have hb' : b = a := add_left_cancel (hsum0.trans h2a.symm)
        exact hab hb'.symm
      · by_cases hal : a.val ≤ k - 1
        · exact haux a b hsum0 (by omega) hal
        · have hb_eq : b = ((2 * k - a.val : ℕ) : ZMod (2 * k)) := by
            have ha_cast : (a.val : ZMod (2 * k)) = a := ZMod.natCast_zmod_val a
            rw [eq_neg_of_add_eq_zero_right hsum0]
            conv_lhs => rw [← ha_cast]
            exact zmod_neg_natCast_eq (by omega)
          have hb_val : b.val = 2 * k - a.val := by
            rw [hb_eq, ZMod.val_natCast_of_lt (by omega)]
          obtain ⟨j, hj, heq⟩ := haux b a (by rwa [add_comm]) (by omega) (by omega)
          exact ⟨j, hj, by rw [Sym2.eq_swap]; exact heq⟩
  · have haux : ∀ x y : ZMod (2 * k), x + y = 1 → 1 ≤ x.val → x.val ≤ k →
        ∃ (j : ℕ) (hj : j + 1 < 2 * k),
          s(x, y) = s(waleckiRim k ⟨j, by omega⟩, waleckiRim k ⟨j + 1, hj⟩) := by
      intro x y hxy hx1 hxk
      refine ⟨2 * (x.val - 1), by omega, ?_⟩
      have heven : (2 * (x.val - 1)) % 2 = 0 := by omega
      have hodd : (2 * (x.val - 1) + 1) % 2 ≠ 0 := by omega
      have hx_eq : waleckiRim k ⟨2 * (x.val - 1) + 1, by omega⟩ = x := by
        simp only [waleckiRim, if_neg hodd]
        have hdiv : (2 * (x.val - 1) + 1 + 1) / 2 = x.val := by omega
        rw [hdiv, ZMod.natCast_zmod_val]
      have hy_eq : waleckiRim k ⟨2 * (x.val - 1), by omega⟩ = y := by
        simp only [waleckiRim, if_pos heven]
        have hdiv : 2 * (x.val - 1) / 2 = x.val - 1 := by omega
        rw [hdiv]
        let m : ℕ := x.val - 1
        have hcast : (m : ZMod (2 * k)) + 1 = x := by
          have h1 : (m : ZMod (2 * k)) + ((1 : ℕ) : ZMod (2 * k)) =
              ((m + 1 : ℕ) : ZMod (2 * k)) := (Nat.cast_add _ _).symm
          rw [Nat.cast_one] at h1
          rw [h1]
          have hm1 : m + 1 = x.val := by dsimp [m]; omega
          rw [hm1, ZMod.natCast_zmod_val]
        have h1 : y = 1 - x := eq_sub_of_add_eq' hxy
        rw [h1]
        have hsub : 1 - x = -(m : ZMod (2 * k)) := by
          rw [← hcast]
          ring
        exact hsub.symm
      rw [hx_eq, hy_eq, Sym2.eq_swap]
    by_cases ha0 : a.val = 0
    · refine ⟨0, by omega, ?_⟩
      have ha' : a = 0 := by rw [← ZMod.natCast_zmod_val a, ha0, Nat.cast_zero]
      have hb' : b = 1 := by rwa [ha', zero_add] at hsum1
      rw [ha', hb', waleckiRim_val_zero hk]
      congr 1
      simp [waleckiRim]
    · by_cases hal : a.val ≤ k
      · exact haux a b hsum1 (by omega) hal
      · have hb_eq : b = ((2 * k + 1 - a.val : ℕ) : ZMod (2 * k)) := by
          have h1 : ((2 * k + 1 - a.val : ℕ) : ZMod (2 * k)) + a = 1 := by
            have ha_cast : (a.val : ZMod (2 * k)) = a := ZMod.natCast_zmod_val a
            calc ((2 * k + 1 - a.val : ℕ) : ZMod (2 * k)) + a
                = ((2 * k + 1 - a.val : ℕ) : ZMod (2 * k)) + (a.val : ZMod (2 * k)) := by rw [ha_cast]
              _ = (((2 * k + 1 - a.val) + a.val : ℕ) : ZMod (2 * k)) := (Nat.cast_add _ _).symm
              _ = ((2 * k + 1 : ℕ) : ZMod (2 * k)) := by rw [Nat.sub_add_cancel (by omega)]
              _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
          exact add_left_cancel (hsum1.trans (by rw [add_comm]; exact h1.symm))
        have hb_val : b.val = 2 * k + 1 - a.val := by
          rw [hb_eq, ZMod.val_natCast_of_lt (by omega)]
        obtain ⟨j, hj, heq⟩ := haux b a (by rwa [add_comm]) (by omega) (by omega)
        exact ⟨j, hj, by rw [Sym2.eq_swap]; exact heq⟩

private lemma regime3_complete_odd
    (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ)
    (hk : 1 ≤ k) (h0 : (0 : A) ∉ S) (hneg : ∀ s ∈ S, -s ∈ S) (hcard : S.card = 2 * k)
    (hfull : S = Finset.univ.erase 0) :
    ∃ (u : Fin k → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
      (∀ i, (c i).IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
      (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hcardA : Fintype.card A = 2 * k + 1 := by
    have h1 : S.card = Fintype.card A - 1 := by
      rw [hfull, Finset.card_erase_of_mem (Finset.mem_univ (0 : A)), Finset.card_univ]
    have hpos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨0⟩
    omega
  have hadj_ne : ∀ x y : A, (cayley S).Adj x y ↔ x ≠ y := by
    intro x y
    rw [cayley_adj_iff h0 hneg, hfull, Finset.mem_erase]
    simp [sub_ne_zero, ne_comm]
  have hcard_eq : Fintype.card (ZMod (2 * k) ⊕ Unit) = Fintype.card A := by
    simp [Fintype.card_sum, ZMod.card, hcardA]
  let e : ZMod (2 * k) ⊕ Unit ≃ A := Fintype.equivOfCardEq hcard_eq
  let v : Fin k → Fin (2 * k + 1) → ZMod (2 * k) ⊕ Unit := fun i t =>
    if ht : t.val = 0 then Sum.inr ()
    else Sum.inl (waleckiRim k ⟨t.val - 1, by omega⟩ + (i.val : ZMod (2 * k)))
  let f : Fin k → Fin (2 * k + 1) → A := fun i t => e (v i t)
  have hv_inj : ∀ i : Fin k, Function.Injective (v i) := by
    intro i t₁ t₂ heq
    dsimp only [v] at heq
    by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0
    · exact Fin.ext (by omega)
    · simp only [h1, h2, dite_true, dite_false] at heq
      exact absurd heq (by simp)
    · simp only [h1, h2, dite_true, dite_false] at heq
      exact absurd heq (by simp)
    · simp only [h1, h2, dite_false] at heq
      have hsum : waleckiRim k ⟨t₁.val - 1, by omega⟩ + (i.val : ZMod (2 * k)) =
          waleckiRim k ⟨t₂.val - 1, by omega⟩ + (i.val : ZMod (2 * k)) :=
        Sum.inl.inj heq
      have hrim := waleckiRim_injective hk (add_right_cancel hsum)
      have hv := congrArg Fin.val hrim
      dsimp at hv
      exact Fin.ext (by omega)
  have hf_inj : ∀ i : Fin k, Function.Injective (f i) :=
    fun i => e.injective.comp (hv_inj i)
  have hf_adj : ∀ (i : Fin k) (t : Fin (2 * k + 1)),
      (cayley S).Adj (f i t) (f i ⟨(t.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro i t
    rw [hadj_ne]
    intro heq
    have htv := congrArg Fin.val (hf_inj i heq)
    dsimp at htv
    by_cases hlt : t.val + 1 < 2 * k + 1
    · rw [Nat.mod_eq_of_lt hlt] at htv; omega
    · have hEq : t.val + 1 = 2 * k + 1 := by omega
      rw [hEq, Nat.mod_self] at htv; omega
  let c : ∀ i : Fin k, (cayley S).Walk (f i ⟨0, by omega⟩) (f i ⟨0, by omega⟩) :=
    fun i => cycleOfBijection (by omega : 3 ≤ 2 * k + 1) (f i) (hf_adj i)
  have hspoke_key : ∀ (i : Fin k) (x : ZMod (2 * k)),
      s(e (Sum.inr ()), e (Sum.inl x)) ∈ (c i).edges → x.val % k = i.val := by
    intro i x hx
    rw [mem_edges_cycleOfBijection] at hx
    obtain ⟨t, ht⟩ := hx
    have ht' : s(Sum.inr (), Sum.inl x) =
        s(v i t, v i ⟨(t.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩) := by
      rw [Sym2.eq_iff] at ht ⊢
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨e.injective h1, e.injective h2⟩
      · exact Or.inr ⟨e.injective h1, e.injective h2⟩
    by_cases ht0 : t.val = 0
    · have hv1 : v i t = Sum.inr () := by simp only [v, ht0, dite_true]
      have hnext : (t.val + 1) % (2 * k + 1) = 1 := by
        rw [ht0, zero_add, Nat.mod_eq_of_lt (by omega)]
      have hv2 : v i ⟨(t.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ =
          Sum.inl (i.val : ZMod (2 * k)) := by
        simp only [v, hnext, show (1 : ℕ) ≠ 0 by omega, dite_false]
        have hzero : (⟨1 - 1, by omega⟩ : Fin (2 * k)) = ⟨0, by omega⟩ := Fin.ext rfl
        rw [hzero, waleckiRim_val_zero hk, zero_add]
      rw [hv1, hv2, Sym2.eq_iff] at ht'
      rcases ht' with ⟨_, h2⟩ | ⟨h1, _⟩
      · have hx_eq : x = (i.val : ZMod (2 * k)) := Sum.inl.inj h2
        rw [hx_eq, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt i.isLt]
      · exact absurd h1 (by simp)
    · by_cases htlast : t.val = 2 * k
      · have hnext : (t.val + 1) % (2 * k + 1) = 0 := by
          rw [htlast, Nat.mod_self]
        have hv2 : v i ⟨(t.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ = Sum.inr () := by
          simp [v, hnext]
        have hv1 : v i t = Sum.inl ((k + i.val : ℕ) : ZMod (2 * k)) := by
          simp only [v, ht0, dite_false]
          have hlast : (⟨t.val - 1, by omega⟩ : Fin (2 * k)) = ⟨2 * k - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hlast, waleckiRim_val_last hk, Nat.cast_add]
        rw [hv1, hv2, Sym2.eq_iff] at ht'
        rcases ht' with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 (by simp)
        · have hx_eq : x = ((k + i.val : ℕ) : ZMod (2 * k)) := Sum.inl.inj h2
          rw [hx_eq, ZMod.val_natCast_of_lt (by omega)]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
      · exfalso
        have hnext : (t.val + 1) % (2 * k + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hnext0 : (t.val + 1) % (2 * k + 1) ≠ 0 := by omega
        have hv1 : ∃ a, v i t = Sum.inl a := ⟨_, by simp only [v, ht0, dite_false]; rfl⟩
        have hv2 : ∃ b, v i ⟨(t.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ = Sum.inl b :=
          ⟨_, by simp only [v, hnext0, dite_false]; rfl⟩
        obtain ⟨a, ha⟩ := hv1
        obtain ⟨b, hb⟩ := hv2
        rw [ha, hb, Sym2.eq_iff] at ht'
        rcases ht' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by simp)
  have hrim_key : ∀ (i : Fin k) (x y : ZMod (2 * k)),
      s(e (Sum.inl x), e (Sum.inl y)) ∈ (c i).edges → (x + y).val / 2 = i.val := by
    intro i x y hxy
    rw [mem_edges_cycleOfBijection] at hxy
    obtain ⟨t, ht⟩ := hxy
    have ht' : s(Sum.inl x, Sum.inl y) =
        s(v i t, v i ⟨(t.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩) := by
      rw [Sym2.eq_iff] at ht ⊢
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨e.injective h1, e.injective h2⟩
      · exact Or.inr ⟨e.injective h1, e.injective h2⟩
    by_cases ht0 : t.val = 0
    · exfalso
      have hv1 : v i t = Sum.inr () := by simp only [v, ht0, dite_true]
      rw [hv1, Sym2.eq_iff] at ht'
      rcases ht' with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp at h1
      · simp at h2
    · by_cases htlast : t.val = 2 * k
      · exfalso
        have hnext : (t.val + 1) % (2 * k + 1) = 0 := by rw [htlast, Nat.mod_self]
        have hv2 : v i ⟨(t.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ = Sum.inr () := by
          simp only [v, hnext, dite_true]
        rw [hv2, Sym2.eq_iff] at ht'
        rcases ht' with ⟨_, h2⟩ | ⟨h1, _⟩
        · simp at h2
        · simp at h1
      · have hnext : (t.val + 1) % (2 * k + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hnext0 : (t.val + 1) % (2 * k + 1) ≠ 0 := by omega
        have hv1 : v i t =
            Sum.inl (waleckiRim k ⟨t.val - 1, by omega⟩ + (i.val : ZMod (2 * k))) := by
          simp only [v, ht0, dite_false]
        have hv2 : v i ⟨(t.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ =
            Sum.inl (waleckiRim k ⟨t.val - 1 + 1, by omega⟩ + (i.val : ZMod (2 * k))) := by
          simp only [v, hnext0, dite_false]
          have hidx : (⟨(t.val + 1) % (2 * k + 1) - 1, by omega⟩ : Fin (2 * k)) =
              ⟨t.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
        rw [hv1, hv2, Sym2.eq_iff] at ht'
        have hsum_xy : x + y =
            (waleckiRim k ⟨t.val - 1, by omega⟩ + waleckiRim k ⟨t.val - 1 + 1, by omega⟩) +
              ((2 * i.val : ℕ) : ZMod (2 * k)) := by
          rcases ht' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hx' := Sum.inl.inj h1
            have hy' := Sum.inl.inj h2
            rw [hx', hy', Nat.cast_mul, Nat.cast_ofNat]
            ring
          · have hx' := Sum.inl.inj h1
            have hy' := Sum.inl.inj h2
            rw [hx', hy', Nat.cast_mul, Nat.cast_ofNat]
            ring
        rcases waleckiRim_adj_sum (k := k) (t.val - 1) (by omega) with h0sum | h1sum
        · rw [h0sum, zero_add] at hsum_xy
          rw [hsum_xy, ZMod.val_natCast_of_lt (by omega)]
          omega
        · rw [h1sum] at hsum_xy
          have hcast : (1 : ZMod (2 * k)) + ((2 * i.val : ℕ) : ZMod (2 * k)) =
              ((2 * i.val + 1 : ℕ) : ZMod (2 * k)) := by
            rw [Nat.cast_add, Nat.cast_one, add_comm]
          rw [hcast] at hsum_xy
          rw [hsum_xy, ZMod.val_natCast_of_lt (by omega)]
          omega
  refine ⟨fun i => f i ⟨0, by omega⟩, c, ?_, ?_, ?_⟩
  · intro i
    exact cycleOfBijection_isHamiltonianCycle (by omega : 3 ≤ 2 * k + 1) hcardA (f i)
      (hf_inj i) (hf_adj i)
  · intro i j hij edge hi hj
    induction edge using Sym2.ind with
    | _ a b =>
      have ha : a = e (e.symm a) := (e.apply_symm_apply a).symm
      have hb : b = e (e.symm b) := (e.apply_symm_apply b).symm
      rw [ha, hb] at hi hj
      cases hu : e.symm a with
      | inr ua =>
        cases hw : e.symm b with
        | inr ub =>
          have hmem := SimpleGraph.Walk.edges_subset_edgeSet (c i) hi
          rw [SimpleGraph.mem_edgeSet, hadj_ne] at hmem
          rw [hu, hw] at hmem
          exact hmem rfl
        | inl y =>
          rw [hu, hw] at hi hj
          have h1 := hspoke_key i y hi
          have h2 := hspoke_key j y hj
          exact hij (Fin.ext (h1.symm.trans h2))
      | inl x =>
        cases hw : e.symm b with
        | inr ub =>
          rw [hu, hw, Sym2.eq_swap] at hi hj
          have h1 := hspoke_key i x hi
          have h2 := hspoke_key j x hj
          exact hij (Fin.ext (h1.symm.trans h2))
        | inl y =>
          rw [hu, hw] at hi hj
          have h1 := hrim_key i x y hi
          have h2 := hrim_key j x y hj
          exact hij (Fin.ext (h1.symm.trans h2))
  · intro edge hedge
    induction edge using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, hadj_ne] at hedge
      have ha : a = e (e.symm a) := (e.apply_symm_apply a).symm
      have hb : b = e (e.symm b) := (e.apply_symm_apply b).symm
      have hne_symm : e.symm a ≠ e.symm b := fun h => hedge (e.symm.injective h)
      have hspoke_cov : ∀ x : ZMod (2 * k),
          ∃ i : Fin k, s(e (Sum.inr ()), e (Sum.inl x)) ∈ (c i).edges := by
        intro x
        let i : Fin k := ⟨x.val % k, Nat.mod_lt _ (by omega)⟩
        refine ⟨i, (mem_edges_cycleOfBijection (by omega : 3 ≤ 2 * k + 1) (f i) (hf_adj i) _).mpr ?_⟩
        by_cases hxk : x.val < k
        · refine ⟨⟨0, by omega⟩, ?_⟩
          have hv0 : v i ⟨0, by omega⟩ = Sum.inr () := by simp [v]
          have hnext : ((0 : ℕ) + 1) % (2 * k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
          have hv1 : v i ⟨(0 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ = Sum.inl x := by
            simp only [v, hnext, show (1 : ℕ) ≠ 0 by omega, dite_false]
            have hzero : (⟨1 - 1, by omega⟩ : Fin (2 * k)) = ⟨0, by omega⟩ := Fin.ext rfl
            rw [hzero, waleckiRim_val_zero hk, zero_add]
            congr 1
            dsimp only [i]
            rw [Nat.mod_eq_of_lt hxk, ZMod.natCast_zmod_val]
          simp only [f, hv0, hv1]
        · refine ⟨⟨2 * k, by omega⟩, ?_⟩
          have h2k0 : 2 * k ≠ 0 := by omega
          have hnext : (2 * k + 1) % (2 * k + 1) = 0 := Nat.mod_self _
          have hv1 : v i ⟨(2 * k + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ = Sum.inr () := by
            simp [v, hnext]
          have hv0 : v i ⟨2 * k, by omega⟩ = Sum.inl x := by
            simp only [v, h2k0, dite_false]
            rw [waleckiRim_val_last hk]
            congr 1
            dsimp only [i]
            have hlt : x.val < 2 * k := x.val_lt
            have hmod : k + x.val % k = x.val := by
              have hsplit : x.val = k + (x.val - k) := by omega
              have hrem : x.val % k = x.val - k := by
                conv_lhs => rw [hsplit]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              omega
            rw [← Nat.cast_add, hmod, ZMod.natCast_zmod_val]
          simp only [f, hv0, hv1, Sym2.eq_swap]
      rw [ha, hb]
      cases hu : e.symm a with
      | inr ua =>
        cases hw : e.symm b with
        | inr ub =>
          exact absurd (hu.trans hw.symm) hne_symm
        | inl y =>
          exact hspoke_cov y
      | inl x =>
        cases hw : e.symm b with
        | inr ub =>
          rw [Sym2.eq_swap]
          exact hspoke_cov x
        | inl y =>
          have hxy : x ≠ y := fun h => hne_symm (by rw [hu, hw, h])
          have hlt : (x + y).val < 2 * k := (x + y).val_lt
          let i : Fin k := ⟨(x + y).val / 2, by omega⟩
          let a' : ZMod (2 * k) := x - (i.val : ZMod (2 * k))
          let b' : ZMod (2 * k) := y - (i.val : ZMod (2 * k))
          have hab' : a' ≠ b' := by
            intro h
            exact hxy (sub_left_inj.mp h)
          have hsum' : a' + b' = 0 ∨ a' + b' = 1 := by
            have heq : a' + b' = (x + y) - ((2 * i.val : ℕ) : ZMod (2 * k)) := by
              dsimp only [a', b']
              rw [Nat.cast_mul, Nat.cast_ofNat]
              ring
            rw [heq, ← ZMod.natCast_zmod_val (x + y)]
            by_cases heven : (x + y).val % 2 = 0
            · left
              have hval : (x + y).val = 2 * i.val := by dsimp [i]; omega
              rw [hval, sub_self]
            · right
              have hval : (x + y).val = 2 * i.val + 1 := by dsimp [i]; omega
              rw [hval, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
          obtain ⟨j, hj, hpair⟩ := waleckiRim_exists_pair hk a' b' hab' hsum'
          refine ⟨i, (mem_edges_cycleOfBijection (by omega : 3 ≤ 2 * k + 1) (f i) (hf_adj i) _).mpr ?_⟩
          refine ⟨⟨j + 1, by omega⟩, ?_⟩
          have h1 : j + 1 ≠ 0 := by omega
          have hnext : (j + 1 + 1) % (2 * k + 1) = j + 2 := Nat.mod_eq_of_lt (by omega)
          have h2 : (j + 1 + 1) % (2 * k + 1) ≠ 0 := by omega
          have hv1 : v i ⟨j + 1, by omega⟩ =
              Sum.inl (waleckiRim k ⟨j, by omega⟩ + (i.val : ZMod (2 * k))) := by
            simp only [v, h1, dite_false]
            have hidx : (⟨j + 1 - 1, by omega⟩ : Fin (2 * k)) = ⟨j, by omega⟩ := Fin.ext rfl
            rw [hidx]
          have hv2 : v i ⟨(j + 1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ =
              Sum.inl (waleckiRim k ⟨j + 1, hj⟩ + (i.val : ZMod (2 * k))) := by
            simp only [v, h2, dite_false]
            have hidx : (⟨(j + 1 + 1) % (2 * k + 1) - 1, by omega⟩ : Fin (2 * k)) =
                ⟨j + 1, hj⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]
          simp only [f, hv1, hv2]
          rw [Sym2.eq_iff] at hpair ⊢
          rcases hpair with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
          · left
            refine ⟨congrArg (fun z => e (Sum.inl z)) ?_, congrArg (fun z => e (Sum.inl z)) ?_⟩
            · rw [← hp1]; dsimp [a']; ring
            · rw [← hp2]; dsimp [b']; ring
          · right
            refine ⟨congrArg (fun z => e (Sum.inl z)) ?_, congrArg (fun z => e (Sum.inl z)) ?_⟩
            · rw [← hp1]; dsimp [a']; ring
            · rw [← hp2]; dsimp [b']; ring

/-! ### Assembly of H1 -/

private lemma h1_proof : OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.H1 := by
  intro A _ _ _ S k hk h0 hneg hcard hconn hcase
  rcases hcase with rfl | hgen | hfull
  · exact regime2_k_one A S h0 hneg hcard hconn
  · exact regime1_noninv_generators A S k hk h0 hneg hcard hgen
  · exact regime3_complete_odd A S k hk h0 hneg hcard hfull

end OMA.P_alspach_hamilton_decomposition_abelian_cayley_R1_H1

theorem OMA.solution : OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.H1 :=
  OMA.P_alspach_hamilton_decomposition_abelian_cayley_R1_H1.h1_proof
