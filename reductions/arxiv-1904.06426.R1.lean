-- Credit: @dynamicwebpaige

import OMAStatements.S_arxiv_1904_06426

namespace OMA.R_arxiv_1904_06426_R1

open OMA.S_arxiv_1904_06426

def H1 : Prop :=
  ∀ (ι M N : Type) [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic]
    (z : N) (weight : M) (multiplicity : ι → ℕ),
    (∀ i, P.toLinearMap (P.root i) z ≠ 0) →
    (∀ i, 0 < P.toLinearMap (P.root i) z →
      P.toLinearMap weight (P.coroot i) = (multiplicity i : ℝ)) →
    ∀ (x : Fin 3 → N) (lift : ι → ℂ × ℂ),
      (∀ i, rootCoordinates P x i ≠ 0) →
      (∀ i, IsHopfLift (rootCoordinates P x i) (lift i)) →
      ((∃ (u : Fin 3 → ℝ) (w : N), ∀ k : Fin 3, x k = u k • w) ∨
        Fintype.card ι ≤ 2 ∨
        (∀ i, 0 < P.toLinearMap (P.root i) z → multiplicity i = 0)) →
      columnRank P z multiplicity (collinearLift P z) ≤ columnRank P z multiplicity lift

def H2 : Prop :=
  ∀ (ι M N : Type) [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic]
    (z : N) (weight : M) (multiplicity : ι → ℕ),
    (∀ i, P.toLinearMap (P.root i) z ≠ 0) →
    (∀ i, 0 < P.toLinearMap (P.root i) z →
      P.toLinearMap weight (P.coroot i) = (multiplicity i : ℝ)) →
    ∀ (x : Fin 3 → N) (lift : ι → ℂ × ℂ),
      (∀ i, rootCoordinates P x i ≠ 0) →
      (∀ i, IsHopfLift (rootCoordinates P x i) (lift i)) →
      (¬ (∃ (u : Fin 3 → ℝ) (w : N), ∀ k : Fin 3, x k = u k • w) ∧
        2 < Fintype.card ι ∧
        ∃ i, 0 < P.toLinearMap (P.root i) z ∧ 0 < multiplicity i) →
      columnRank P z multiplicity (collinearLift P z) ≤ columnRank P z multiplicity lift

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1904_06426.main := by
  intro h1 h2 ι M N _ _ _ _ _ P _ _ _ z weight multiplicity hz hwt x lift hx hlift
  by_cases hcol : ∃ (u : Fin 3 → ℝ) (w : N), ∀ k : Fin 3, x k = u k • w
  · exact h1 ι M N P z weight multiplicity hz hwt x lift hx hlift (Or.inl hcol)
  · by_cases hcard : Fintype.card ι ≤ 2
    · exact h1 ι M N P z weight multiplicity hz hwt x lift hx hlift (Or.inr (Or.inl hcard))
    · by_cases hzero : ∀ i, 0 < P.toLinearMap (P.root i) z → multiplicity i = 0
      · exact h1 ι M N P z weight multiplicity hz hwt x lift hx hlift (Or.inr (Or.inr hzero))
      · rcases Classical.not_forall.mp hzero with ⟨i, hi⟩
        rcases Classical.not_imp.mp hi with ⟨hpos, hne⟩
        exact h2 ι M N P z weight multiplicity hz hwt x lift hx hlift
          ⟨hcol, Nat.lt_of_not_ge hcard, ⟨i, hpos, Nat.pos_of_ne_zero hne⟩⟩

end OMA.R_arxiv_1904_06426_R1
