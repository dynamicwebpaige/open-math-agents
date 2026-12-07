import OMAStatements.S_arxiv_2606_06000

-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2606_06000_R1

def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    (CompactSpace G ∨ DiscreteTopology G ∨
      (LocallyCompactSpace G ∧ TopologicalSpace.SeparableSpace G)) →
    @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ ∨
      OMA.S_arxiv_2606_06000.Ambitable G

def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    ¬ (CompactSpace G ∨ DiscreteTopology G ∨
      (LocallyCompactSpace G ∧ TopologicalSpace.SeparableSpace G)) →
    @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ ∨
      OMA.S_arxiv_2606_06000.Ambitable G

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_06000.main := by
  intro h1 h2 G _ _ _ _
  by_cases h : CompactSpace G ∨ DiscreteTopology G ∨
      (LocallyCompactSpace G ∧ TopologicalSpace.SeparableSpace G)
  · exact h1 G h
  · exact h2 G h

end OMA.R_arxiv_2606_06000_R1
