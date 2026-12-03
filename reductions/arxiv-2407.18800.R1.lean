import OMAStatements.S_arxiv_2407_18800
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction of `arxiv-2407.18800`

We reduce the five-list-colorability problem for toroidal graphs (`OMA.S_arxiv_2407_18800.main`)
to two non-vacuous subproblems and establish reusable list-coloring infrastructure:

- **Forward direction**: `ListColorable G k → G.Colorable k` (via the constant list `Finset.range k`).
- **Vertex peeling**: removing a vertex `v` of degree strictly less than `(L v).card` preserves
  `L`-colorability, yielding 4-degeneracy and `n ≤ 5` five-list-colorability.
- **Strict-surplus greedy coloring** (reverse-BFS / induction on subset cardinality): any finite
  vertex subset `S` satisfying `deg_S(v) ≤ |L v|` everywhere and in which every vertex can reach
  a strict-surplus vertex (`deg_S(r) < |L r|`) inside `S` admits a proper `L`-coloring.
- **Componentwise reduction**: `ListColorable G k` holds if and only if every connected component
  of `G` is `L`-colorable for every `k`-list assignment `L`, which immediately resolves all graphs
  with `Δ(G) ≤ 5` having a vertex of degree at most `4` in every connected component.

The remaining reverse implication `Toroidal G → G.Colorable 5 → ListColorable G 5` is split into:
- `H1`: the Erdős–Rubin–Taylor / Vizing list-Brooks theorem for `Δ(G) ≤ 5` (for all finite graphs);
- `H2`: toroidal 5-colorable graphs having at least one vertex of degree at least `6`.
-/

namespace OMA.R_arxiv_2407_18800_R1

/-- Erdős–Rubin–Taylor / Vizing list-Brooks theorem for `Δ ≤ 5`: every finite 5-colorable graph
of maximum degree at most 5 is 5-list-colorable. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v : Fin n, G.degree v ≤ 5) → G.Colorable 5 →
      OMA.S_arxiv_2407_18800.ListColorable G 5

/-- Remaining open case for toroidal graphs: every toroidal 5-colorable graph with at least one
vertex of degree at least 6 is 5-list-colorable. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    OMA.S_arxiv_2407_18800.Toroidal G → (∃ v : Fin n, 6 ≤ G.degree v) →
      G.Colorable 5 → OMA.S_arxiv_2407_18800.ListColorable G 5

/-- Forward direction: every `k`-list-colorable graph is `k`-colorable, by taking the constant
list `Finset.range k` at every vertex. -/
lemma colorable_of_listColorable {n k : ℕ} {G : SimpleGraph (Fin n)}
    (h : OMA.S_arxiv_2407_18800.ListColorable G k) : G.Colorable k := by
  obtain ⟨c, hc_mem, hc_adj⟩ := h (fun _ => Finset.range k) (fun _ => Finset.card_range k)
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => ⟨c v, Finset.mem_range.mp (hc_mem v)⟩) ?_⟩
  intro u v huv h_eq
  exact hc_adj u v huv (congrArg Fin.val h_eq)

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

/-- Peeling reduction for 5-list-colorability: if `v` has degree at most `4` in `S`, then `S` is
`L`-colorable whenever `S.erase v` is `L`-colorable (for any 5-list assignment `L`). -/
lemma listColorable_five_peel {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset ℕ} (hL : ∀ u, (L u).card = 5)
    {S : Finset V} {v : V} (hv : v ∈ S) (hdeg : (S.filter (G.Adj v)).card ≤ 4)
    (hc : ∃ c : V → ℕ, (∀ u ∈ S.erase v, c u ∈ L u) ∧
      (∀ u ∈ S.erase v, ∀ w ∈ S.erase v, G.Adj u w → c u ≠ c w)) :
    ∃ c : V → ℕ, (∀ u ∈ S, c u ∈ L u) ∧
      (∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w) :=
  listColorable_subset_of_erase hv (by rw [hL v]; omega) hc

/-- Every 4-degenerate vertex subset (every nonempty subset `T ⊆ S` contains a vertex of degree
at most `4` inside `T`) is `L`-colorable for every 5-list assignment `L`. -/
lemma listColorable_five_of_four_degenerate {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset ℕ} (hL : ∀ u, (L u).card = 5) :
    ∀ (m : ℕ) (S : Finset V), S.card = m →
      (∀ T : Finset V, T ⊆ S → T.Nonempty → ∃ v ∈ T, (T.filter (G.Adj v)).card ≤ 4) →
      ∃ c : V → ℕ, (∀ u ∈ S, c u ∈ L u) ∧
        (∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w) := by
  intro m
  induction m with
  | zero =>
    intro S hcard _
    rw [Finset.card_eq_zero.mp hcard]
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ m ih =>
    intro S hcard hdeg
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv, hdv⟩ := hdeg S Finset.Subset.rfl hne
    apply listColorable_five_peel hL hv hdv
    apply ih (S.erase v)
    · rw [Finset.card_erase_of_mem hv, hcard]
      omega
    · intro T hT hTne
      exact hdeg T (hT.trans (Finset.erase_subset v S)) hTne

/-- Every finite graph on at most `5` vertices is 5-list-colorable. -/
lemma listColorable_five_of_le_five {n : ℕ} (hn : n ≤ 5) (G : SimpleGraph (Fin n)) :
    OMA.S_arxiv_2407_18800.ListColorable G 5 := by
  classical
  intro L hL
  obtain ⟨c, hc_mem, hc_adj⟩ :=
    listColorable_five_of_four_degenerate (G := G) hL (Finset.univ : Finset (Fin n)).card
      Finset.univ rfl (by
        intro T _ ⟨v, hv⟩
        refine ⟨v, hv, ?_⟩
        have hsub : T.filter (G.Adj v) ⊆ (Finset.univ : Finset (Fin n)).erase v := by
          intro u hu
          have huv := (Finset.mem_filter.mp hu).2
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, Finset.mem_univ u⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
        omega)
  exact ⟨c, fun v => hc_mem v (Finset.mem_univ v),
    fun u v huv => hc_adj u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩

/-- Componentwise reduction: `G` is `k`-list-colorable if and only if for every `k`-list
assignment `L` and every connected component `S` of `G`, `S` admits a proper `L`-coloring. -/
lemma listColorable_iff_components {n k : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.S_arxiv_2407_18800.ListColorable G k ↔
      ∀ L : Fin n → Finset ℕ, (∀ v, (L v).card = k) →
        ∀ (v₀ : Fin n) (S : Finset (Fin n)), (∀ u : Fin n, u ∈ S ↔ G.Reachable v₀ u) →
          ∃ c : Fin n → ℕ, (∀ v ∈ S, c v ∈ L v) ∧
            (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) := by
  classical
  constructor
  · intro h L hL v₀ S _
    obtain ⟨c, hc_mem, hc_adj⟩ := h L hL
    exact ⟨c, fun v _ => hc_mem v, fun u _ v _ huv => hc_adj u v huv⟩
  · intro h L hL
    have hcomp : ∀ S : Finset (Fin n),
        (∃ v₀ : Fin n, ∀ u : Fin n, u ∈ S ↔ G.Reachable v₀ u) →
        ∃ c : Fin n → ℕ, (∀ v ∈ S, c v ∈ L v) ∧
          (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) := by
      rintro S ⟨v₀, hS⟩
      exact h L hL v₀ S hS
    let comp : Fin n → Finset (Fin n) := fun v => Finset.univ.filter (G.Reachable v)
    have hcomp_iff : ∀ v u : Fin n, u ∈ comp v ↔ G.Reachable v u := fun v u => by
      simp [comp]
    have hmem_self : ∀ v : Fin n, v ∈ comp v := fun v =>
      (hcomp_iff v v).mpr (SimpleGraph.Reachable.refl v)
    have hcomp_eq : ∀ u v : Fin n, G.Adj u v → comp u = comp v := by
      intro u v huv
      ext w
      rw [hcomp_iff, hcomp_iff]
      exact ⟨fun hw => huv.symm.reachable.trans hw, fun hw => huv.reachable.trans hw⟩
    let colOf : Finset (Fin n) → Fin n → ℕ := fun S =>
      if hs : ∃ v₀ : Fin n, ∀ u : Fin n, u ∈ S ↔ G.Reachable v₀ u
      then Classical.choose (hcomp S hs)
      else fun _ => 0
    refine ⟨fun v => colOf (comp v) v, ?_, ?_⟩
    · intro v
      have hs : ∃ v₀ : Fin n, ∀ u : Fin n, u ∈ comp v ↔ G.Reachable v₀ u :=
        ⟨v, hcomp_iff v⟩
      have hspec := Classical.choose_spec (hcomp (comp v) hs)
      simpa only [colOf, dif_pos hs] using hspec.1 v (hmem_self v)
    · intro u v huv
      dsimp only
      have heq : comp u = comp v := hcomp_eq u v huv
      have hs : ∃ v₀ : Fin n, ∀ w : Fin n, w ∈ comp u ↔ G.Reachable v₀ w :=
        ⟨u, hcomp_iff u⟩
      have hspec := Classical.choose_spec (hcomp (comp u) hs)
      have hv_in : v ∈ comp u := heq ▸ hmem_self v
      rw [← heq]
      simpa only [colOf, dif_pos hs] using hspec.2 u (hmem_self u) v hv_in huv

/-- Non-5-regular bounded-degree case: every graph with `Δ(G) ≤ 5` in which every connected
component contains a vertex of degree at most `4` is 5-list-colorable. -/
lemma listColorable_five_of_maxDeg_le_five_nonregular {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin n, G.degree v ≤ 5)
    (hnonreg : ∀ v : Fin n, ∃ r : Fin n, G.Reachable v r ∧ G.degree r ≤ 4) :
    OMA.S_arxiv_2407_18800.ListColorable G 5 := by
  rw [listColorable_iff_components]
  intro L hL v₀ S hS
  have hdeg_eq : ∀ u ∈ S, (S.filter (G.Adj u)).card = G.degree u := by
    intro u hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, hS]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨((hS u).mp hu).trans h.reachable, h⟩⟩
  apply listColorable_subset_of_strict_surplus S.card S rfl
  · intro v hv
    rw [hdeg_eq v hv, hL v]
    exact hdeg v
  · intro x hx
    obtain ⟨r, hxr, hdr⟩ := hnonreg x
    have hr_mem : r ∈ S := (hS r).mpr (((hS x).mp hx).trans hxr)
    obtain ⟨p⟩ := hxr
    refine ⟨r, hr_mem, ⟨p, fun w hw => ?_⟩, ?_⟩
    · exact (hS w).mpr (((hS x).mp hx).trans (p.takeUntil w hw).reachable)
    · rw [hdeg_eq r hr_mem, hL r]
      omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2407_18800.main := by
  intro h1 h2 n G htor
  constructor
  · exact colorable_of_listColorable
  · intro hcol
    classical
    by_cases hdeg : ∀ v : Fin n, G.degree v ≤ 5
    · exact h1 n G hdeg hcol
    · push Not at hdeg
      obtain ⟨v, hv⟩ := hdeg
      exact h2 n G htor ⟨v, by omega⟩ hcol

end OMA.R_arxiv_2407_18800_R1
