-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2308_16794

namespace OMA.R_arxiv_2308_16794_R1

def H1 : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 2 →
    sInf {q : ℝ | ∃ f : ℝ → ℝ,
      OMA.S_arxiv_2308_16794.Admissible s f ∧ q = OMA.S_arxiv_2308_16794.quotient s f} ≤
    4 * s / (3 + 2 * s)

def H2 : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 2 →
    let localGap := 4 * s / (3 + 2 * s)
    localGap ≤ sInf {q : ℝ | ∃ f : ℝ → ℝ,
      OMA.S_arxiv_2308_16794.Admissible s f ∧ q = OMA.S_arxiv_2308_16794.quotient s f} ∧
    ∀ f : ℕ → ℝ → ℝ,
      (∀ n, OMA.S_arxiv_2308_16794.Admissible s (f n) ∧
        OMA.S_arxiv_2308_16794.energy s (f n) = 1) →
      Filter.Tendsto (fun n => OMA.S_arxiv_2308_16794.quotient s (f n))
        Filter.atTop (nhds localGap) →
      Filter.Tendsto (fun n => OMA.S_arxiv_2308_16794.distanceSquared s (f n))
        Filter.atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2308_16794.main :=
  fun h1 h2 s hs0 hs1 =>
    ⟨le_antisymm (h1 s hs0 hs1) (h2 s hs0 hs1).1, (h2 s hs0 hs1).2⟩

end OMA.R_arxiv_2308_16794_R1
