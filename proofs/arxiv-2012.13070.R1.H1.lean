import OMAReductions.R_arxiv_2012_13070_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for minor-ubiquity (`arxiv-2012.13070.R1.H1`)

We completely prove `OMA.R_arxiv_2012_13070_R1.H1`: every finite connected graph `G`
is minor-ubiquitous in every host graph `H` (in fact we prove this for every finite
graph `G`, without needing connectivity).

Proof outline:
1. **Disjoint finite-model extension (`exists_finite_minor_model_disjoint`)**:
   Given any finite subset `U ⊆ W` of size `m = hU.toFinset.card`, take a family
   `B : Fin (m + 1) → V → Set W` of `m + 1` pairwise-disjoint minor models of `G` in `H`.
   If every model `B i` met `U`, choosing a witness point in `(⋃ x, B i x) ∩ U` for each
   `i : Fin (m + 1)` would define an injection `Fin (m + 1) → hU.toFinset` (by
   pairwise disjointness across `i ≠ j`), contradicting `m + 1 > m`.
   Hence some `B i` is completely disjoint from `U`; applying
   `OMA.R_arxiv_2012_13070_R1.shrink_single_minor_model` yields a finite minor model
   `M : V → Set W` disjoint from `U`.
2. **Greedy inductive construction (`minor_ubiquitous_of_finite`)**:
   Build by recursion on `k : ℕ` an increasing sequence of finite occupied vertex sets
   `U_k ⊆ W` with `U_0 = ∅` and `U_{k+1} = U_k ∪ ⋃ x : V, M_k x`, where each `M_k` is a
   finite minor model disjoint from `U_k`. For `i < j`, `M_i x ⊆ U_{i+1} ⊆ U_j`, so
   `Disjoint (M_i x) (M_j y)`. Thus `M : ℕ → V → Set W` witnesses
   `HasDisjointMinorModels G H ℕ`.
-/

namespace OMA.Proof_arxiv_2012_13070_R1_H1

open OMA.S_arxiv_2012_13070
open OMA.R_arxiv_2012_13070_R1

/-- Given finitely many forbidden vertices `U ⊆ W`, any finite graph `G` admitting
arbitrarily many pairwise-disjoint minor models in `H` admits a finite minor model
completely disjoint from `U`. -/
lemma exists_finite_minor_model_disjoint {V : Type*} [Finite V] {W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hmodels : ∀ n : ℕ, HasDisjointMinorModels G H (Fin n))
    {U : Set W} (hU : U.Finite) :
    ∃ M : V → Set W,
      (∀ x, (M x).Finite) ∧
      (∀ x, Disjoint (M x) U) ∧
      (∀ x, (M x).Nonempty ∧ (H.induce (M x)).Preconnected) ∧
      (∀ ⦃x y : V⦄, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ ⦃x y : V⦄, G.Adj x y → ∃ a ∈ M x, ∃ b ∈ M y, H.Adj a b) := by
  classical
  let Ufs : Finset W := hU.toFinset
  let m : ℕ := Ufs.card
  rcases hmodels (m + 1) with ⟨B, hconn, hdisj_v, hadj, hdisj_i⟩
  have hdisj_ex : ∃ i : Fin (m + 1), ∀ x : V, Disjoint (B i x) U := by
    by_contra hall
    have hmeet : ∀ i : Fin (m + 1), ∃ x : V, ∃ w : W, w ∈ B i x ∧ w ∈ U := by
      intro i
      have hni : ¬ ∀ x : V, Disjoint (B i x) U := fun hi => hall ⟨i, hi⟩
      rcases Classical.not_forall.mp hni with ⟨x, hnd⟩
      rcases Set.not_disjoint_iff.mp hnd with ⟨w, hwB, hwU⟩
      exact ⟨x, w, hwB, hwU⟩
    choose x_of w_of hwB hwU using hmeet
    let f : Fin (m + 1) → Ufs := fun i => ⟨w_of i, hU.mem_toFinset.mpr (hwU i)⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hweq : w_of i = w_of j := congrArg Subtype.val hij
      have hdisj := hdisj_i hne (x_of i) (x_of j)
      exact Set.disjoint_left.mp hdisj (hwB i) (hweq ▸ hwB j)
    have hcard : Fintype.card (Fin (m + 1)) ≤ Fintype.card Ufs :=
      Fintype.card_le_of_injective f hf_inj
    simp [m] at hcard
  rcases hdisj_ex with ⟨i, hi_disj⟩
  have hG_fin : ∀ x : V, (G.neighborSet x).Finite := fun x => Set.toFinite _
  rcases shrink_single_minor_model hG_fin (B i) (hconn i) (hdisj_v i) (hadj i) with
    ⟨M, hsub, hM_fin, hM_conn, hM_disj_v, hM_adj⟩
  exact ⟨M, hM_fin, fun x => (hi_disj x).mono_left (hsub x), hM_conn, hM_disj_v, hM_adj⟩

/-- Every finite graph `G` is minor-ubiquitous in every host graph `H`. -/
theorem minor_ubiquitous_of_finite {V : Type*} [Finite V] {W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hmodels : ∀ n : ℕ, HasDisjointMinorModels G H (Fin n)) :
    HasDisjointMinorModels G H ℕ := by
  classical
  let nextModel : (U : { S : Set W // S.Finite }) → V → Set W :=
    fun U => (exists_finite_minor_model_disjoint hmodels U.2).choose
  have hnext_spec : ∀ U : { S : Set W // S.Finite },
      (∀ x, (nextModel U x).Finite) ∧
      (∀ x, Disjoint (nextModel U x) U.1) ∧
      (∀ x, (nextModel U x).Nonempty ∧ (H.induce (nextModel U x)).Preconnected) ∧
      (∀ ⦃x y : V⦄, x ≠ y → Disjoint (nextModel U x) (nextModel U y)) ∧
      (∀ ⦃x y : V⦄, G.Adj x y → ∃ a ∈ nextModel U x, ∃ b ∈ nextModel U y, H.Adj a b) :=
    fun U => (exists_finite_minor_model_disjoint hmodels U.2).choose_spec
  let U_seq : ℕ → { S : Set W // S.Finite } :=
    Nat.rec ⟨∅, Set.finite_empty⟩ fun _ U =>
      ⟨U.1 ∪ ⋃ x : V, nextModel U x,
        U.2.union (Set.finite_iUnion fun x => (hnext_spec U).1 x)⟩
  let M : ℕ → V → Set W := fun k => nextModel (U_seq k)
  have hU_mono : ∀ {a b : ℕ}, a ≤ b → (U_seq a).1 ⊆ (U_seq b).1 := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact ih.trans Set.subset_union_left
  have hM_sub : ∀ (i : ℕ) (x : V), M i x ⊆ (U_seq (i + 1)).1 := by
    intro i x
    exact (Set.subset_iUnion (M i) x).trans Set.subset_union_right
  have hdisj_lt : ∀ {i j : ℕ}, i < j → ∀ x y : V, Disjoint (M i x) (M j y) := by
    intro i j hij x y
    have hsub : M i x ⊆ (U_seq j).1 := (hM_sub i x).trans (hU_mono hij)
    exact ((hnext_spec (U_seq j)).2.1 y).symm.mono_left hsub
  refine ⟨M, fun k => (hnext_spec (U_seq k)).2.2.1,
    fun k => (hnext_spec (U_seq k)).2.2.2.1,
    fun k => (hnext_spec (U_seq k)).2.2.2.2, ?_⟩
  intro i j hij x y
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hdisj_lt hlt x y
  · exact (hdisj_lt hgt y x).symm

end OMA.Proof_arxiv_2012_13070_R1_H1

theorem OMA.solution : OMA.R_arxiv_2012_13070_R1.H1 := by
  intro V _ G _ W H hmodels
  exact OMA.Proof_arxiv_2012_13070_R1_H1.minor_ubiquitous_of_finite G H hmodels
