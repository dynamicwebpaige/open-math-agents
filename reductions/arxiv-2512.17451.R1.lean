-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2512_17451

namespace OMA.R_arxiv_2512_17451_R1

def H1 : Prop :=
  OMA.S_arxiv_2512_17451.criticalBeta true ≤ OMA.S_arxiv_2512_17451.criticalBeta false

def H2 : Prop :=
  OMA.S_arxiv_2512_17451.criticalBeta false ≤ OMA.S_arxiv_2512_17451.criticalBeta true

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2512_17451.main :=
  fun h1 h2 => le_antisymm h2 h1

end OMA.R_arxiv_2512_17451_R1
