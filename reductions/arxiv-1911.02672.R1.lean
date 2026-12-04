import OMAStatements.S_arxiv_1911_02672
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction of `arxiv-1911.02672`

We reduce the local list-coloring version of Reed's conjecture (`OMA.S_arxiv_1911_02672.main`)
to two non-vacuous hypotheses and establish foundational bounds and coloring reductions:

- **Ceiling arithmetic**: exact natural-number form `⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2`.
- **Basic `localOmega` bounds**: `1 ≤ ω(v)`, `2 ≤ ω(v)` whenever `d(v) ≥ 1`, `ω(v) ≤ d(v) + 1`,
  simplicial vertex equality `ω(v) = d(v) + 1`, and monotonicity of both `degree` and `localOmega`
  under passing to induced subgraphs `G.induce S` (preserving the Reed list-size hypothesis).
- **Connected-component reduction**: `G` is `L`-colorable whenever each connected component
  `G.induce c.supp` is `L`-colorable.
- **Degree-peeling and strict-surplus greedy coloring**: deleting any vertex `v` with
  `d(v) < (L v).card` preserves `L`-colorability, immediately resolving all graphs of maximum
  degree at most `2`, all chordal graphs, and all complete graphs, together with the reverse-BFS
  strict-surplus subset coloring lemma.

The remaining connected graphs without peelable vertices split cleanly into:
- `H1`: connected finite graphs with `G.maxDegree ≤ 4`;
- `H2`: open core of connected finite graphs with `5 ≤ G.maxDegree` and `∀ v, (L v).card ≤ d(v)`.
-/

namespace OMA.R_arxiv_1911_02672_R1

/-- Local list-coloring Reed conjecture for all connected finite graphs of maximum degree at most 4. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ), G.Connected → G.maxDegree ≤ 4 →
    (∀ v, ⌈(((G.degree v + 1 + OMA.S_arxiv_1911_02672.localOmega G v : ℕ) : ℚ) / 2)⌉₊ ≤ (L v).card) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/-- Open core: connected finite graphs of maximum degree at least 5 with no greedily peelable
vertex. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ), G.Connected → 5 ≤ G.maxDegree →
    (∀ v, (L v).card ≤ G.degree v) →
    (∀ v, ⌈(((G.degree v + 1 + OMA.S_arxiv_1911_02672.localOmega G v : ℕ) : ℚ) / 2)⌉₊ ≤ (L v).card) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/-- Exact natural-number evaluation of `⌈(n : ℚ) / 2⌉₊`. -/
lemma natCeil_div_two (n : ℕ) : ⌈((n : ℚ) / 2)⌉₊ = (n + 1) / 2 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have hnat : n ≤ 2 * ((n + 1) / 2) := by omega
    have hq : (n : ℚ) ≤ (2 : ℚ) * (((n + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast hnat
    linarith
  · have hq : ((n : ℚ) / 2) ≤ (⌈((n : ℚ) / 2)⌉₊ : ℚ) := Nat.le_ceil _
    have hq2 : (n : ℚ) ≤ (2 * ⌈((n : ℚ) / 2)⌉₊ : ℕ) := by
      push_cast
      linarith
    have hnat : n ≤ 2 * ⌈((n : ℚ) / 2)⌉₊ := by exact_mod_cast hq2
    omega

/-- Exact natural-number form of the local Reed threshold. -/
lemma natCeil_reed_eq (d w : ℕ) :
    ⌈(((d + 1 + w : ℕ) : ℚ) / 2)⌉₊ = (d + w + 2) / 2 := by
  rw [natCeil_div_two]
  congr 1
  omega

/-- Every clique containing `v` is contained in `insert v (G.neighborFinset v)`, giving a finite
upper bound `G.degree v + 1` on the clique-size set defining `localOmega G v`. -/
lemma card_clique_le_degree_add_one {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {s : Finset V} (hv : v ∈ s) (hs : G.IsClique (s : Set V)) :
    s.card ≤ G.degree v + 1 := by
  classical
  have hsub : s ⊆ insert v (G.neighborFinset v) := by
    intro u hu
    by_cases huv : u = v
    · subst huv
      exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem
        ((G.mem_neighborFinset v u).mpr (hs hv hu (Ne.symm huv)))
  have hcard : (insert v (G.neighborFinset v)).card = G.degree v + 1 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree]
  exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)

/-- The set of clique sizes containing `v` is bounded above. -/
lemma localOmega_bddAbove {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    BddAbove {n | ∃ s : Finset V, v ∈ s ∧ G.IsClique (s : Set V) ∧ s.card = n} := by
  refine ⟨G.degree v + 1, ?_⟩
  rintro n ⟨s, hv, hs, rfl⟩
  exact card_clique_le_degree_add_one hv hs

/-- The cardinality of any clique containing `v` is at most `localOmega G v`. -/
lemma card_le_localOmega {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {s : Finset V} (hv : v ∈ s) (hs : G.IsClique (s : Set V)) :
    s.card ≤ OMA.S_arxiv_1911_02672.localOmega G v :=
  le_csSup (localOmega_bddAbove G v) ⟨s, hv, hs, rfl⟩

/-- Every vertex belongs to the 1-clique `{v}`, so `1 ≤ localOmega G v`. -/
lemma one_le_localOmega {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    1 ≤ OMA.S_arxiv_1911_02672.localOmega G v := by
  have hs : G.IsClique (({v} : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact absurd (ha.trans hb.symm) hab
  have hle := card_le_localOmega (G := G) (v := v) (s := {v}) (Finset.mem_singleton_self v) hs
  simpa using hle

/-- If `v` is adjacent to `u`, then `{v, u}` is a 2-clique, so `2 ≤ localOmega G v`. -/
lemma two_le_localOmega_of_adj {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v u : V} (hvu : G.Adj v u) :
    2 ≤ OMA.S_arxiv_1911_02672.localOmega G v := by
  classical
  let s : Finset V := {v, u}
  have hvu_ne : v ≠ u := G.ne_of_adj hvu
  have hs : G.IsClique (s : Set V) := by
    intro a ha b hb hab
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hvu
    · exact hvu.symm
    · exact absurd rfl hab
  have hcard : s.card = 2 := Finset.card_pair hvu_ne
  have hle := card_le_localOmega (G := G) (v := v) (s := s) (by simp [s]) hs
  omega

/-- If `1 ≤ G.degree v`, then `2 ≤ localOmega G v`. -/
lemma two_le_localOmega_of_degree_pos {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hd : 1 ≤ G.degree v) :
    2 ≤ OMA.S_arxiv_1911_02672.localOmega G v := by
  have hpos : (G.neighborFinset v).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨u, hu⟩ := hpos
  exact two_le_localOmega_of_adj ((G.mem_neighborFinset v u).mp hu)

/-- Upper bound: `localOmega G v ≤ G.degree v + 1`. -/
lemma localOmega_le_degree_add_one {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    OMA.S_arxiv_1911_02672.localOmega G v ≤ G.degree v + 1 := by
  apply csSup_le
  · refine ⟨1, {v}, Finset.mem_singleton_self v, ?_, Finset.card_singleton v⟩
    intro a ha b hb hab
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · rintro n ⟨s, hv, hs, rfl⟩
    exact card_clique_le_degree_add_one hv hs

/-- Simplicial vertex equality: if the neighborhood of `v` is a clique, then
`localOmega G v = G.degree v + 1`. -/
lemma localOmega_eq_degree_add_one_of_simplicial {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hsimp : G.IsClique (G.neighborSet v)) :
    OMA.S_arxiv_1911_02672.localOmega G v = G.degree v + 1 := by
  classical
  apply le_antisymm (localOmega_le_degree_add_one G v)
  let s : Finset V := insert v (G.neighborFinset v)
  have hs : G.IsClique (s : Set V) := by
    intro a ha b hb hab
    simp only [s, Finset.coe_insert, SimpleGraph.coe_neighborFinset, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hb
    · exact ha.symm
    · exact hsimp ha hb hab
  have hcard : s.card = G.degree v + 1 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree]
  rw [← hcard]
  exact card_le_localOmega (Finset.mem_insert_self v _) hs

/-- At a simplicial vertex under the local Reed hypothesis, `G.degree v < (L v).card`. -/
lemma degree_lt_list_of_simplicial {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset ℕ} {v : V} (hsimp : G.IsClique (G.neighborSet v))
    (hreed : ⌈(((G.degree v + 1 + OMA.S_arxiv_1911_02672.localOmega G v : ℕ) : ℚ) / 2)⌉₊ ≤ (L v).card) :
    G.degree v < (L v).card := by
  rw [localOmega_eq_degree_add_one_of_simplicial hsimp, natCeil_reed_eq] at hreed
  omega

/-- Induced subgraph degree monotonicity: `(G.induce S).degree u ≤ G.degree u.val`. -/
lemma degree_induce_le {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Set V) [Fintype S] (u : S) :
    (G.induce S).degree u ≤ G.degree u.val := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hinj : Function.Injective (Subtype.val : S → V) := Subtype.val_injective
  rw [← Finset.card_image_of_injective ((G.induce S).neighborFinset u) hinj]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
  exact (G.mem_neighborFinset u.val x.val).mpr (((G.induce S).mem_neighborFinset u x).mp hx)

/-- Induced subgraph maximum-degree monotonicity: `(G.induce S).maxDegree ≤ G.maxDegree`. -/
lemma maxDegree_induce_le {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Set V) [Fintype S] :
    (G.induce S).maxDegree ≤ G.maxDegree := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro u
  exact le_trans (degree_induce_le (G := G) S u) (G.degree_le_maxDegree u.val)

/-- Induced subgraph `localOmega` monotonicity:
`localOmega (G.induce S) u ≤ localOmega G u.val`. -/
lemma localOmega_induce_le {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Set V) [Fintype S] (u : S) :
    OMA.S_arxiv_1911_02672.localOmega (G.induce S) u ≤ OMA.S_arxiv_1911_02672.localOmega G u.val := by
  classical
  apply csSup_le
  · refine ⟨1, {u}, Finset.mem_singleton_self u, ?_, Finset.card_singleton u⟩
    intro a ha b hb hab
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · rintro n ⟨s, hu, hs, rfl⟩
    let s' : Finset V := s.image Subtype.val
    have hcard : s'.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hu' : u.val ∈ s' := Finset.mem_image.mpr ⟨u, hu, rfl⟩
    have hs' : G.IsClique (s' : Set V) := by
      intro a ha b hb hab
      simp only [s', Finset.coe_image, Set.mem_image] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      have hxy : x ≠ y := fun h => hab (congrArg Subtype.val h)
      exact hs hx hy hxy
    rw [← hcard]
    exact card_le_localOmega hu' hs'

/-- The local Reed list-size hypothesis is inherited by every induced subgraph `G.induce S`. -/
lemma reed_hyp_induce {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset ℕ}
    (hreed : ∀ v, ⌈(((G.degree v + 1 + OMA.S_arxiv_1911_02672.localOmega G v : ℕ) : ℚ) / 2)⌉₊ ≤ (L v).card)
    (S : Set V) [Fintype S] :
    ∀ u : S,
      ⌈((((G.induce S).degree u + 1 + OMA.S_arxiv_1911_02672.localOmega (G.induce S) u : ℕ) : ℚ) / 2)⌉₊ ≤
        (L u.val).card := by
  intro u
  have hd := degree_induce_le (G := G) S u
  have hw := localOmega_induce_le (G := G) S u
  have hu := hreed u.val
  rw [natCeil_reed_eq] at hu ⊢
  omega

/-- Every connected component `c` of `G` induces a connected graph `G.induce c.supp`. -/
lemma connected_induce_connectedComponent {V : Type} {G : SimpleGraph V}
    (c : G.ConnectedComponent) :
    (G.induce c.supp).Connected := by
  classical
  have : Nonempty c.supp := c.nonempty_supp.to_subtype
  refine ⟨fun x y => ?_⟩
  have hreach : G.Reachable x.val y.val := by
    have hx : G.connectedComponentMk x.val = c := x.property
    have hy : G.connectedComponentMk y.val = c := y.property
    exact SimpleGraph.ConnectedComponent.eq.mp (hx.trans hy.symm)
  obtain ⟨p⟩ := hreach
  have hmem : ∀ w ∈ p.support, w ∈ c.supp := by
    intro w hw
    have hxw : G.Reachable x.val w := (p.takeUntil w hw).reachable
    change G.connectedComponentMk w = c
    rw [← x.property]
    exact (SimpleGraph.ConnectedComponent.eq.mpr hxw).symm
  exact ⟨p.induce c.supp hmem⟩

/-- Connected-component reduction: if every connected component `G.induce c.supp` admits a proper
`L`-coloring, then `G` admits a proper `L`-coloring. -/
lemma listColorable_of_connectedComponents {V : Type} {G : SimpleGraph V} {L : V → Finset ℕ}
    (hcomp : ∀ c : G.ConnectedComponent,
      ∃ col : c.supp → ℕ, (∀ u : c.supp, col u ∈ L u.val) ∧
        ∀ u v : c.supp, (G.induce c.supp).Adj u v → col u ≠ col v) :
    ∃ col : V → ℕ, (∀ v, col v ∈ L v) ∧ ∀ u v, G.Adj u v → col u ≠ col v := by
  let colC : ∀ c : G.ConnectedComponent, c.supp → ℕ := fun c => Classical.choose (hcomp c)
  have hcolC : ∀ c : G.ConnectedComponent,
      (∀ u : c.supp, colC c u ∈ L u.val) ∧
      ∀ u v : c.supp, (G.induce c.supp).Adj u v → colC c u ≠ colC c v :=
    fun c => Classical.choose_spec (hcomp c)
  refine ⟨fun v => colC (G.connectedComponentMk v) ⟨v, rfl⟩, ?_, ?_⟩
  · intro v
    exact (hcolC (G.connectedComponentMk v)).1 ⟨v, rfl⟩
  · intro u v huv
    dsimp only
    have heq : G.connectedComponentMk v = G.connectedComponentMk u :=
      SimpleGraph.ConnectedComponent.eq.mpr huv.symm.reachable
    have hv_mem : v ∈ (G.connectedComponentMk u).supp := heq
    have hspec := (hcolC (G.connectedComponentMk u)).2 ⟨u, rfl⟩ ⟨v, hv_mem⟩ huv
    have htransport : ∀ (c₁ c₂ : G.ConnectedComponent) (h : c₁ = c₂) (hv₁ : v ∈ c₁.supp)
        (hv₂ : v ∈ c₂.supp), colC c₁ ⟨v, hv₁⟩ = colC c₂ ⟨v, hv₂⟩ := by
      intro c₁ c₂ h hv₁ hv₂
      subst h
      rfl
    rw [htransport (G.connectedComponentMk v) (G.connectedComponentMk u) heq rfl hv_mem]
    exact hspec

/-- Greedy vertex-peeling reduction: if `G.degree v < (L v).card` and `G.induce ({v}ᶜ : Set V)`
admits a proper `L`-coloring, then `G` admits a proper `L`-coloring. -/
lemma listColorable_of_peel {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset ℕ} (v : V) [Fintype ({v}ᶜ : Set V)]
    (hdeg : G.degree v < (L v).card)
    (hc : ∃ col : ({v}ᶜ : Set V) → ℕ, (∀ u : ({v}ᶜ : Set V), col u ∈ L u.val) ∧
      ∀ u w : ({v}ᶜ : Set V), (G.induce ({v}ᶜ : Set V)).Adj u w → col u ≠ col w) :
    ∃ col : V → ℕ, (∀ u, col u ∈ L u) ∧ ∀ u w, G.Adj u w → col u ≠ col w := by
  classical
  obtain ⟨col, hcol_mem, hcol_adj⟩ := hc
  let nbrs : Finset ({v}ᶜ : Set V) := Finset.univ.filter (fun u : ({v}ᶜ : Set V) => G.Adj v u.val)
  have hnbrs_le : nbrs.card ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective nbrs Subtype.val_injective]
    apply Finset.card_le_card
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact (G.mem_neighborFinset v u.val).mpr (Finset.mem_filter.mp hu).2
  let forb : Finset ℕ := nbrs.image col
  have hforb_lt : forb.card < (L v).card :=
    lt_of_le_of_lt (le_trans Finset.card_image_le hnbrs_le) hdeg
  obtain ⟨α, hα_mem, hα_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb_lt
  refine ⟨fun u => if h : u = v then α else col ⟨u, h⟩, ?_, ?_⟩
  · intro u
    by_cases huv : u = v
    · subst huv
      simpa using hα_mem
    · simp only [dif_neg huv]
      exact hcol_mem ⟨u, huv⟩
  · intro u w huw
    by_cases huv : u = v
    · subst huv
      have hwv : w ≠ u := (G.ne_of_adj huw).symm
      dsimp only
      rw [dif_pos rfl, dif_neg hwv]
      intro h_eq
      apply hα_not
      rw [h_eq]
      exact Finset.mem_image.mpr
        ⟨⟨w, hwv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩
    · by_cases hwv : w = v
      · subst hwv
        dsimp only
        rw [dif_neg huv, dif_pos rfl]
        intro h_eq
        apply hα_not
        rw [← h_eq]
        exact Finset.mem_image.mpr
          ⟨⟨u, huv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw.symm⟩, rfl⟩
      · dsimp only
        rw [dif_neg huv, dif_neg hwv]
        exact hcol_adj ⟨u, huv⟩ ⟨w, hwv⟩ huw

/-- Peeling a single vertex `v ∈ S`: if `S.erase v` admits a proper `L`-coloring and the number
of neighbors of `v` in `S` is strictly less than `(L v).card`, then `S` admits a proper
`L`-coloring. -/
lemma listColorable_subset_of_erase {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset ℕ} {S : Finset V} {v : V} (hv : v ∈ S)
    (hdeg : (S.filter (G.Adj v)).card < (L v).card)
    (hc : ∃ c : V → ℕ, (∀ u ∈ S.erase v, c u ∈ L u) ∧
      (∀ u ∈ S.erase v, ∀ w ∈ S.erase v, G.Adj u w → c u ≠ c w)) :
    ∃ c : V → ℕ, (∀ u ∈ S, c u ∈ L u) ∧
      (∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w) := by
  obtain ⟨c, hc_mem, hc_adj⟩ := hc
  let forbidden : Finset ℕ := (S.filter (G.Adj v)).image c
  have hforb : forbidden.card < (L v).card :=
    lt_of_le_of_lt Finset.card_image_le hdeg
  obtain ⟨α, hα_mem, hα_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb
  refine ⟨Function.update c v α, ?_, ?_⟩
  · intro u hu
    by_cases huv : u = v
    · subst huv
      simpa using hα_mem
    · rw [Function.update_of_ne huv]
      exact hc_mem u (Finset.mem_erase.mpr ⟨huv, hu⟩)
  · intro u hu w hw huw
    by_cases huv : u = v
    · subst huv
      have hwv : w ≠ u := (G.ne_of_adj huw).symm
      rw [Function.update_self, Function.update_of_ne hwv]
      intro h_eq
      apply hα_not
      rw [h_eq]
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, huw⟩, rfl⟩
    · by_cases hwv : w = v
      · subst hwv
        rw [Function.update_self, Function.update_of_ne huv]
        intro h_eq
        apply hα_not
        rw [← h_eq]
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huw.symm⟩, rfl⟩
      · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
        exact hc_adj u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) huw

/-- Walk-prefix lemma: any walk in `S` between two distinct vertices `u ≠ v` yields a neighbor
`z ∈ S.erase v` of `v` reachable from `u` by a walk staying entirely inside `S.erase v`. -/
lemma exists_adj_walk_avoiding {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {u v : V} (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ S) (huv : u ≠ v) :
    ∃ z ∈ S.erase v, G.Adj z v ∧ ∃ q : G.Walk u z, ∀ w ∈ q.support, w ∈ S.erase v := by
  induction p with
  | nil => exact absurd rfl huv
  | @cons a b c hab p ih =>
    have ha : a ∈ S.erase c := Finset.mem_erase.mpr ⟨huv, hp a (by simp)⟩
    by_cases hbc : b = c
    · subst hbc
      refine ⟨a, ha, hab, .nil, fun w hw => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      rwa [hw]
    · have hp' : ∀ w ∈ p.support, w ∈ S := fun w hw => hp w (by simp [hw])
      obtain ⟨z, hz, hzc, q, hq⟩ := ih hp' hbc
      refine ⟨z, hz, hzc, .cons hab q, fun w hw => ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ha
      · exact hq w hw

/-- Strict-surplus greedy coloring (reverse-BFS / cardinality induction): if every vertex in `S`
has `deg_S(v) ≤ (L v).card` and can reach inside `S` some vertex `r ∈ S` with strict surplus
`deg_S(r) < (L r).card`, then `S` admits a proper `L`-coloring. -/
lemma listColorable_subset_of_strict_surplus {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset ℕ} :
    ∀ (m : ℕ) (S : Finset V), S.card = m →
      (∀ v ∈ S, (S.filter (G.Adj v)).card ≤ (L v).card) →
      (∀ x ∈ S, ∃ r ∈ S, (∃ p : G.Walk x r, ∀ w ∈ p.support, w ∈ S) ∧
        (S.filter (G.Adj r)).card < (L r).card) →
      ∃ c : V → ℕ, (∀ v ∈ S, c v ∈ L v) ∧
        (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hcard hle hreach
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨fun _ => 0, by simp, by simp⟩
    · obtain ⟨r, hr_mem, -, hr_lt⟩ := hreach x₀ hx₀
      apply listColorable_subset_of_erase hr_mem hr_lt
      let S' : Finset V := S.erase r
      have hcard' : S'.card < m := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hr_mem
      apply ih S'.card hcard' S' rfl
      · intro v hv
        have hsub : S'.filter (G.Adj v) ⊆ S.filter (G.Adj v) :=
          Finset.filter_subset_filter _ (Finset.erase_subset r S)
        exact le_trans (Finset.card_le_card hsub) (hle v (Finset.mem_of_mem_erase hv))
      · intro x hx
        obtain ⟨r₀, hr₀_mem, ⟨p, hp⟩, hr₀_lt⟩ := hreach x (Finset.mem_of_mem_erase hx)
        by_cases hr_in : r ∈ p.support
        · let p₁ : G.Walk x r := p.takeUntil r hr_in
          have hp₁ : ∀ w ∈ p₁.support, w ∈ S := fun w hw =>
            hp w (SimpleGraph.Walk.support_takeUntil_subset_support p hr_in hw)
          have hxr : x ≠ r := (Finset.mem_erase.mp hx).1
          obtain ⟨z, hz_mem, hzr, q, hq⟩ := exists_adj_walk_avoiding p₁ hp₁ hxr
          refine ⟨z, hz_mem, ⟨q, hq⟩, ?_⟩
          have hssub : S'.filter (G.Adj z) ⊂ S.filter (G.Adj z) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset_filter _ (Finset.erase_subset r S), fun heq => ?_⟩
            have hrin : r ∈ S.filter (G.Adj z) := Finset.mem_filter.mpr ⟨hr_mem, hzr⟩
            rw [← heq] at hrin
            exact (Finset.mem_erase.mp (Finset.mem_filter.mp hrin).1).1 rfl
          exact lt_of_lt_of_le (Finset.card_lt_card hssub)
            (hle z (Finset.mem_of_mem_erase hz_mem))
        · have hr₀_ne : r₀ ≠ r := fun heq => hr_in (heq ▸ SimpleGraph.Walk.end_mem_support p)
          have hr₀_mem' : r₀ ∈ S' := Finset.mem_erase.mpr ⟨hr₀_ne, hr₀_mem⟩
          have hp' : ∀ w ∈ p.support, w ∈ S' := fun w hw =>
            Finset.mem_erase.mpr ⟨fun heq => hr_in (heq ▸ hw), hp w hw⟩
          have hsub : S'.filter (G.Adj r₀) ⊆ S.filter (G.Adj r₀) :=
            Finset.filter_subset_filter _ (Finset.erase_subset r S)
          exact ⟨r₀, hr₀_mem', ⟨p, hp'⟩, lt_of_le_of_lt (Finset.card_le_card hsub) hr₀_lt⟩

/-- Every vertex of degree at most `2` automatically satisfies `G.degree v < (L v).card` under the
local Reed hypothesis. -/
lemma degree_lt_list_of_degree_le_two {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset ℕ} {v : V} (hd : G.degree v ≤ 2)
    (hreed : ⌈(((G.degree v + 1 + OMA.S_arxiv_1911_02672.localOmega G v : ℕ) : ℚ) / 2)⌉₊ ≤ (L v).card) :
    G.degree v < (L v).card := by
  rw [natCeil_reed_eq] at hreed
  by_cases h0 : G.degree v = 0
  · have h1 := one_le_localOmega G v
    omega
  · have h2 := two_le_localOmega_of_degree_pos (G := G) (v := v) (by omega)
    omega

/-- Corollary: the local list-coloring Reed conjecture holds for all finite graphs with
`G.maxDegree ≤ 2`. -/
lemma listColorable_of_maxDegree_le_two :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (L : V → Finset ℕ), Fintype.card V = n → G.maxDegree ≤ 2 →
      (∀ v, ⌈(((G.degree v + 1 + OMA.S_arxiv_1911_02672.localOmega G v : ℕ) : ℚ) / 2)⌉₊ ≤ (L v).card) →
      ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G _ L hcard hmax hreed
    classical
    rcases isEmpty_or_nonempty V with hEmp | hNe
    · exact ⟨fun x => (hEmp.false x).elim, fun x => (hEmp.false x).elim,
        fun x => (hEmp.false x).elim⟩
    · obtain ⟨v⟩ := hNe
      have hdv : G.degree v < (L v).card :=
        degree_lt_list_of_degree_le_two (le_trans (G.degree_le_maxDegree v) hmax) (hreed v)
      apply listColorable_of_peel v hdv
      have hcard1 : Fintype.card ({v} : Set V) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨v, rfl⟩, fun ⟨u, hu⟩ => Subtype.ext hu⟩
      have hcard' : Fintype.card ({v}ᶜ : Set V) < n := by
        rw [← hcard, Fintype.card_compl_set, hcard1]
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
        omega
      exact ih _ hcard' ({v}ᶜ : Set V) (G.induce ({v}ᶜ : Set V)) (fun u => L u.val) rfl
        (le_trans (maxDegree_induce_le ({v}ᶜ : Set V)) hmax)
        (reed_hyp_induce hreed ({v}ᶜ : Set V))

/-- Corollary: the local list-coloring Reed conjecture holds for all chordal graphs (characterized
by every nonempty induced vertex subset admitting a simplicial vertex). -/
lemma listColorable_of_chordal :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (L : V → Finset ℕ), Fintype.card V = n →
      (∀ S : Set V, S.Nonempty → ∃ v ∈ S, ∀ x ∈ S, ∀ y ∈ S,
        G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y) →
      (∀ v, ⌈(((G.degree v + 1 + OMA.S_arxiv_1911_02672.localOmega G v : ℕ) : ℚ) / 2)⌉₊ ≤ (L v).card) →
      ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G _ L hcard hchord hreed
    classical
    rcases isEmpty_or_nonempty V with hEmp | hNe
    · exact ⟨fun x => (hEmp.false x).elim, fun x => (hEmp.false x).elim,
        fun x => (hEmp.false x).elim⟩
    · obtain ⟨v₀⟩ := hNe
      obtain ⟨v, -, hv_simp⟩ := hchord Set.univ ⟨v₀, trivial⟩
      have hsimp : G.IsClique (G.neighborSet v) := by
        intro x hx y hy hxy
        exact hv_simp x trivial y trivial hx hy hxy
      have hdv : G.degree v < (L v).card :=
        degree_lt_list_of_simplicial hsimp (hreed v)
      apply listColorable_of_peel v hdv
      have hcard1 : Fintype.card ({v} : Set V) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨v, rfl⟩, fun ⟨u, hu⟩ => Subtype.ext hu⟩
      have hcard' : Fintype.card ({v}ᶜ : Set V) < n := by
        rw [← hcard, Fintype.card_compl_set, hcard1]
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
        omega
      apply ih _ hcard' ({v}ᶜ : Set V) (G.induce ({v}ᶜ : Set V)) (fun u => L u.val) rfl
      · intro T hTne
        have himg : (Subtype.val '' T).Nonempty := hTne.image Subtype.val
        obtain ⟨w, hw_img, hw_simp⟩ := hchord (Subtype.val '' T) himg
        obtain ⟨u, huT, rfl⟩ := hw_img
        refine ⟨u, huT, fun x hxT y hyT hux huy hxy => ?_⟩
        exact hw_simp x.val ⟨x, hxT, rfl⟩ y.val ⟨y, hyT, rfl⟩ hux huy
          (fun h => hxy (Subtype.ext h))
      · exact reed_hyp_induce hreed ({v}ᶜ : Set V)

/-- Corollary: the local list-coloring Reed conjecture holds for all complete graphs. -/
lemma listColorable_of_complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (hcomp : ∀ u v : V, u ≠ v → G.Adj u v)
    (hreed : ∀ v, ⌈(((G.degree v + 1 + OMA.S_arxiv_1911_02672.localOmega G v : ℕ) : ℚ) / 2)⌉₊ ≤ (L v).card) :
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v :=
  listColorable_of_chordal (Fintype.card V) V G L rfl
    (fun _ ⟨v, hv⟩ => ⟨v, hv, fun x _ y _ _ _ hxy => hcomp x y hxy⟩) hreed

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1911_02672.main := by
  intro h1 h2
  have hstrong :
      ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (L : V → Finset ℕ), Fintype.card V = n →
        (∀ v, ⌈(((G.degree v + 1 + OMA.S_arxiv_1911_02672.localOmega G v : ℕ) : ℚ) / 2)⌉₊ ≤ (L v).card) →
        ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ G _ L hcard hreed
      classical
      apply listColorable_of_connectedComponents
      intro c
      have hconn : (G.induce c.supp).Connected := connected_induce_connectedComponent c
      have hreed_c := reed_hyp_induce hreed c.supp
      by_cases hpeel : ∃ v : c.supp, (G.induce c.supp).degree v < (L v.val).card
      · obtain ⟨v, hv⟩ := hpeel
        apply listColorable_of_peel (G := G.induce c.supp) (L := fun u : c.supp => L u.val) v hv
        have hle_n : Fintype.card c.supp ≤ n := by
          rw [← hcard]
          exact Fintype.card_subtype_le _
        have hcard1 : Fintype.card ({v} : Set c.supp) = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨v, rfl⟩, fun ⟨u, hu⟩ => Subtype.ext hu⟩
        have hcard' : Fintype.card ({v}ᶜ : Set c.supp) < n := by
          rw [Fintype.card_compl_set, hcard1]
          have hpos : 0 < Fintype.card c.supp := Fintype.card_pos_iff.mpr ⟨v⟩
          omega
        exact ih _ hcard' ({v}ᶜ : Set c.supp) ((G.induce c.supp).induce ({v}ᶜ : Set c.supp))
          (fun u => L u.val.val) rfl (reed_hyp_induce hreed_c ({v}ᶜ : Set c.supp))
      · push Not at hpeel
        by_cases hmax : (G.induce c.supp).maxDegree ≤ 4
        · exact h1 c.supp (G.induce c.supp) (fun u => L u.val) hconn hmax hreed_c
        · exact h2 c.supp (G.induce c.supp) (fun u => L u.val) hconn (by omega) hpeel hreed_c
  intro V _ G _ L hreed
  exact hstrong (Fintype.card V) V G L rfl hreed

end OMA.R_arxiv_1911_02672_R1
