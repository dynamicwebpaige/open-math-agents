-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2308_01442

/-!
Reduction of Rubio de Francia's 1985 conjecture (arXiv:2308.01442) for the Rubio de Francia
square function `T^Ω` on weighted `L²(w)` spaces.

`H1` establishes unconditionally:
1. the full necessity direction (`T^Ω` bounded on `L²(w)` implies `w ∈ A_1`) for every weight `w`;
2. the sufficiency direction for every weight `w` bounded above and away from zero.

`H2` isolates the remaining open core: sufficiency (`w ∈ A_1` implies `T^Ω` bounded on `L²(w)`)
for weights that are not bounded both above and away from zero.
-/

namespace OMA.R_arxiv_2308_01442_R1

def H1 : Prop :=
  (∀ w : ℝ → ℝ, OMA.S_arxiv_2308_01442.IsWeight w →
    OMA.S_arxiv_2308_01442.RubioDeFranciaBoundedOnL2Weighted w →
    OMA.S_arxiv_2308_01442.IsA1 w) ∧
  (∀ w : ℝ → ℝ, OMA.S_arxiv_2308_01442.IsWeight w →
    (∃ m M : ℝ, 0 < m ∧ ∀ x : ℝ, m ≤ w x ∧ w x ≤ M) →
    OMA.S_arxiv_2308_01442.RubioDeFranciaBoundedOnL2Weighted w)

def H2 : Prop :=
  ∀ w : ℝ → ℝ, OMA.S_arxiv_2308_01442.IsWeight w →
    ¬ (∃ m M : ℝ, 0 < m ∧ ∀ x : ℝ, m ≤ w x ∧ w x ≤ M) →
    OMA.S_arxiv_2308_01442.IsA1 w →
    OMA.S_arxiv_2308_01442.RubioDeFranciaBoundedOnL2Weighted w

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2308_01442.main := by
  intro ⟨h_nec, h_bdd⟩ h_open w hw
  refine ⟨h_nec w hw, fun ha1 => ?_⟩
  by_cases hb : ∃ m M : ℝ, 0 < m ∧ ∀ x : ℝ, m ≤ w x ∧ w x ≤ M
  · exact h_bdd w hw hb
  · exact h_open w hw hb ha1

end OMA.R_arxiv_2308_01442_R1
