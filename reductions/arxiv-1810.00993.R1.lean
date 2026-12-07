-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_1810_00993

namespace OMA.R_arxiv_1810_00993_R1

def H1 : Prop :=
  ∀ n d : ℕ, d ≤ 1 ∨ n ≤ 2 * d + 1 →
    Set.ncard {π : Equiv.Perm (Fin n) |
      OMA.S_arxiv_1810_00993.IsBallot π ∧ OMA.S_arxiv_1810_00993.des π = d} =
    Set.ncard {π : Equiv.Perm (Fin n) |
      Odd (orderOf π) ∧ OMA.S_arxiv_1810_00993.M π = d}

def H2 : Prop :=
  ∀ n d : ℕ, 2 ≤ d → 2 * d + 2 ≤ n →
    Set.ncard {π : Equiv.Perm (Fin n) |
      OMA.S_arxiv_1810_00993.IsBallot π ∧ OMA.S_arxiv_1810_00993.des π = d} =
    Set.ncard {π : Equiv.Perm (Fin n) |
      Odd (orderOf π) ∧ OMA.S_arxiv_1810_00993.M π = d}

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1810_00993.main := by
  intro h1 h2 n d
  by_cases h : d ≤ 1 ∨ n ≤ 2 * d + 1
  · exact h1 n d h
  · exact h2 n d (by omega) (by omega)

end OMA.R_arxiv_1810_00993_R1
