import OMAStatements.S_aist_zieve_conjecture_three_branch_points

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for `aist-zieve-conjecture-three-branch-points`

Splits `OMA.S_aist_zieve_conjecture_three_branch_points.main` by exact case analysis (`by_cases`,
with zero strengthening of hypotheses) into two complementary regimes:

* `H1`: Realizability for all degrees `d ≤ 6`, all triples containing an almost-full cycle
  `{d - 1, 1}` at arbitrary genus `h ≥ 0`, and all low-ramification triples where one branch
  partition has `d - 2` parts (a 3-cycle or double transposition with two coprime 2-part
  partitions at genus `0`).
* `H2`: The exact complementary regime (`d ≥ 7`, no branch partition equal to `{d - 1, 1}`, and no
  branch partition of cardinality `d - 2`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1

open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Solved regime: degrees `d ≤ 6`, triples with an almost-full cycle `{d - 1, 1}` at any genus,
and triples with a branch partition of cardinality `d - 2`. -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    (∃ h : ℕ, (d - a.card) + (d - b.card) + (d - c.card) = 2 * (d + h - 1)) →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    (d ≤ 6 ∨
      a = {d - 1, 1} ∨ b = {d - 1, 1} ∨ c = {d - 1, 1} ∨
      a.card = d - 2 ∨ b.card = d - 2 ∨ c.card = d - 2) →
    ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

/-- Remaining open regime: exact negation of the `H1` case condition. -/
def H2 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    (∃ h : ℕ, (d - a.card) + (d - b.card) + (d - c.card) = 2 * (d + h - 1)) →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ¬ (d ≤ 6 ∨
      a = {d - 1, 1} ∨ b = {d - 1, 1} ∨ c = {d - 1, 1} ∨
      a.card = d - 2 ∨ b.card = d - 2 ∨ c.card = d - 2) →
    ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → type_of% @OMA.S_aist_zieve_conjecture_three_branch_points.main := by
  intro h1 h2 d hd a b c ha hb hc hrh hlcm
  by_cases hcase :
      d ≤ 6 ∨
        a = {d - 1, 1} ∨ b = {d - 1, 1} ∨ c = {d - 1, 1} ∨
        a.card = d - 2 ∨ b.card = d - 2 ∨ c.card = d - 2
  · exact h1 d hd a b c ha hb hc hrh hlcm hcase
  · exact h2 d hd a b c ha hb hc hrh hlcm hcase

end OMA.R_aist_zieve_conjecture_three_branch_points_R1
