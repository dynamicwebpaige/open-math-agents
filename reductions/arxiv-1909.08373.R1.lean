import OMAStatements.S_arxiv_1909_08373

-- Reduction R1 of arxiv-1909.08373 (The Infinite Lucchesi-Younger Conjecture)
-- Credit: @dynamicwebpaige
-- Unconditionally proves:
-- (1) fundamental dicut algebra (nonempty witnesses, triviality of empty dicuts in
--     weakly connected digraphs, closure under intersection and union, and exact
--     uncrossing identities for sets and edge indicators);
-- (2) existence of optimal pairs for digraphs with no nonempty finite dicut, and
--     in particular for all strongly connected digraphs;
-- (3) the complete Infinite Oriented-Forest Theorem: every loopless digraph (finite or
--     infinite, with arbitrary parallel edges) whose underlying simple graph is acyclic
--     admits an optimal pair.
-- Splits the remaining cases into H1 (the classical 1978 Lucchesi-Younger Min-Max
-- Theorem for all finite weakly connected loopless digraphs) and H2 (the remaining open
-- infinite cyclic case with at least one nonempty finite dicut).

namespace OMA.R_arxiv_1909_08373_R1

/-! ### Fundamental dicut algebra -/

lemma underlying_adj_iff {V E : Type} (tail head : E → V) (u v : V) :
    (OMA.S_arxiv_1909_08373.underlying tail head).Adj u v ↔
      u ≠ v ∧ ((∃ e, tail e = u ∧ head e = v) ∨ (∃ e, tail e = v ∧ head e = u)) := by
  simp [OMA.S_arxiv_1909_08373.underlying, SimpleGraph.fromRel_adj]

lemma isDicut_empty {V E : Type} (tail head : E → V) :
    OMA.S_arxiv_1909_08373.IsDicut tail head ∅ := by
  refine ⟨∅, ?_, ?_⟩
  · ext e
    simp
  · intro e
    simp

lemma dicut_witness_nonempty_and_compl_nonempty {V E : Type} (tail head : E → V)
    {X : Set V} (hne : ({e | tail e ∈ X ∧ head e ∉ X} : Set E).Nonempty) :
    X.Nonempty ∧ Xᶜ.Nonempty := by
  rcases hne with ⟨e, htail, hhead⟩
  exact ⟨⟨tail e, htail⟩, ⟨head e, hhead⟩⟩

lemma dicut_empty_witness_trivial {V E : Type} (tail head : E → V)
    (hconn : (OMA.S_arxiv_1909_08373.underlying tail head).Connected)
    {X : Set V}
    (hin : ∀ e, ¬ (tail e ∉ X ∧ head e ∈ X))
    (hout : {e | tail e ∈ X ∧ head e ∉ X} = ∅) :
    X = ∅ ∨ X = Set.univ := by
  by_contra h
  rw [not_or] at h
  rcases h with ⟨hne, hnu⟩
  have hX : X.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have hXc : Xᶜ.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hc
    exact hnu (Set.compl_empty_iff.mp hc)
  rcases hX with ⟨u, hu⟩
  rcases hXc with ⟨v, hv⟩
  obtain ⟨w⟩ := hconn u v
  have hcross : ∀ {a b : V} (p : (OMA.S_arxiv_1909_08373.underlying tail head).Walk a b),
      a ∈ X → b ∉ X → ∃ x y, (OMA.S_arxiv_1909_08373.underlying tail head).Adj x y ∧ x ∈ X ∧ y ∉ X := by
    intro a b p
    induction p with
    | nil =>
        intro ha hna
        exact False.elim (hna ha)
    | @cons x y z hxy rest ih =>
        intro hx hnz
        by_cases hy : y ∈ X
        · exact ih hy hnz
        · exact ⟨x, y, hxy, hx, hy⟩
  rcases hcross w hu hv with ⟨x, y, hxy, hx, hy⟩
  rw [underlying_adj_iff] at hxy
  rcases hxy.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · have he : e ∈ ({e | tail e ∈ X ∧ head e ∉ X} : Set E) := ⟨hx, hy⟩
    rw [hout] at he
    exact he
  · exact hin e ⟨hy, hx⟩

lemma dicut_inter_closed {V E : Type} (tail head : E → V) {X Y : Set V}
    (hX : ∀ e, ¬ (tail e ∉ X ∧ head e ∈ X))
    (hY : ∀ e, ¬ (tail e ∉ Y ∧ head e ∈ Y)) :
    ∀ e, ¬ (tail e ∉ X ∩ Y ∧ head e ∈ X ∩ Y) := by
  intro e ⟨hnt, hhd⟩
  have htX : tail e ∈ X := by
    by_contra h
    exact hX e ⟨h, hhd.1⟩
  have htY : tail e ∈ Y := by
    by_contra h
    exact hY e ⟨h, hhd.2⟩
  exact hnt ⟨htX, htY⟩

lemma dicut_union_closed {V E : Type} (tail head : E → V) {X Y : Set V}
    (hX : ∀ e, ¬ (tail e ∉ X ∧ head e ∈ X))
    (hY : ∀ e, ¬ (tail e ∉ Y ∧ head e ∈ Y)) :
    ∀ e, ¬ (tail e ∉ X ∪ Y ∧ head e ∈ X ∪ Y) := by
  intro e ⟨hnt, hhd⟩
  rcases hhd with hhdX | hhdY
  · exact hX e ⟨fun ht => hnt (Or.inl ht), hhdX⟩
  · exact hY e ⟨fun ht => hnt (Or.inr ht), hhdY⟩

lemma dicut_uncross_inter {V E : Type} (tail head : E → V) (X Y : Set V) (e : E) :
    e ∈ ({e | tail e ∈ X ∧ head e ∉ X} ∩ {e | tail e ∈ Y ∧ head e ∉ Y} : Set E) ↔
      e ∈ ({e | tail e ∈ X ∩ Y ∧ head e ∉ X ∩ Y} ∩ {e | tail e ∈ X ∪ Y ∧ head e ∉ X ∪ Y} : Set E) := by
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, not_or, not_and]
  constructor
  · rintro ⟨⟨htX, hhX⟩, ⟨htY, hhY⟩⟩
    exact ⟨⟨⟨htX, htY⟩, fun h => False.elim (hhX h)⟩, ⟨Or.inl htX, ⟨hhX, hhY⟩⟩⟩
  · rintro ⟨⟨⟨htX, htY⟩, _⟩, ⟨_, ⟨hhX, hhY⟩⟩⟩
    exact ⟨⟨htX, hhX⟩, ⟨htY, hhY⟩⟩

lemma dicut_uncross_union {V E : Type} (tail head : E → V) {X Y : Set V}
    (hX : ∀ e, ¬ (tail e ∉ X ∧ head e ∈ X))
    (hY : ∀ e, ¬ (tail e ∉ Y ∧ head e ∈ Y)) (e : E) :
    e ∈ ({e | tail e ∈ X ∧ head e ∉ X} ∪ {e | tail e ∈ Y ∧ head e ∉ Y} : Set E) ↔
      e ∈ ({e | tail e ∈ X ∩ Y ∧ head e ∉ X ∩ Y} ∪ {e | tail e ∈ X ∪ Y ∧ head e ∉ X ∪ Y} : Set E) := by
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff, not_and, not_or]
  constructor
  · rintro (⟨htX, hhX⟩ | ⟨htY, hhY⟩)
    · by_cases hhY : head e ∈ Y
      · have htY : tail e ∈ Y := by
          by_contra h
          exact hY e ⟨h, hhY⟩
        exact Or.inl ⟨⟨htX, htY⟩, fun h => False.elim (hhX h)⟩
      · exact Or.inr ⟨Or.inl htX, ⟨hhX, hhY⟩⟩
    · by_cases hhX : head e ∈ X
      · have htX : tail e ∈ X := by
          by_contra h
          exact hX e ⟨h, hhX⟩
        exact Or.inl ⟨⟨htX, htY⟩, fun _ h => hhY h⟩
      · exact Or.inr ⟨Or.inr htY, ⟨hhX, hhY⟩⟩
  · rintro (⟨⟨htX, htY⟩, hnh⟩ | ⟨htXY, ⟨hhX, hhY⟩⟩)
    · by_cases hhX : head e ∈ X
      · exact Or.inr ⟨htY, hnh hhX⟩
      · exact Or.inl ⟨htX, hhX⟩
    · rcases htXY with htX | htY
      · exact Or.inl ⟨htX, hhX⟩
      · exact Or.inr ⟨htY, hhY⟩

lemma dicut_uncross_disjoint {V E : Type} (tail head : E → V) {X Y : Set V}
    (hX : ∀ e, ¬ (tail e ∉ X ∧ head e ∈ X))
    (hY : ∀ e, ¬ (tail e ∉ Y ∧ head e ∈ Y))
    (hdisj : Disjoint ({e | tail e ∈ X ∧ head e ∉ X} : Set E) {e | tail e ∈ Y ∧ head e ∉ Y}) :
    Disjoint ({e | tail e ∈ X ∩ Y ∧ head e ∉ X ∩ Y} : Set E) {e | tail e ∈ X ∪ Y ∧ head e ∉ X ∪ Y} ∧
      ({e | tail e ∈ X ∩ Y ∧ head e ∉ X ∩ Y} ∪ {e | tail e ∈ X ∪ Y ∧ head e ∉ X ∪ Y} : Set E) =
        {e | tail e ∈ X ∧ head e ∉ X} ∪ {e | tail e ∈ Y ∧ head e ∉ Y} := by
  constructor
  · rw [Set.disjoint_iff]
    intro e he
    have he' := (dicut_uncross_inter tail head X Y e).mpr he
    exact Set.disjoint_iff.mp hdisj he'
  · ext e
    exact (dicut_uncross_union tail head hX hY e).symm

lemma dicut_uncross_indicator {V E : Type} (tail head : E → V) {X Y : Set V}
    (hX : ∀ e, ¬ (tail e ∉ X ∧ head e ∈ X))
    (hY : ∀ e, ¬ (tail e ∉ Y ∧ head e ∈ Y)) (e : E)
    [Decidable (tail e ∈ X)] [Decidable (head e ∈ X)]
    [Decidable (tail e ∈ Y)] [Decidable (head e ∈ Y)] :
    (if tail e ∈ X ∧ head e ∉ X then (1 : ℕ) else 0) +
        (if tail e ∈ Y ∧ head e ∉ Y then 1 else 0) =
      (if (tail e ∈ X ∧ tail e ∈ Y) ∧ ¬ (head e ∈ X ∧ head e ∈ Y) then (1 : ℕ) else 0) +
        (if (tail e ∈ X ∨ tail e ∈ Y) ∧ ¬ (head e ∈ X ∨ head e ∈ Y) then 1 else 0) := by
  have hXe := hX e
  have hYe := hY e
  by_cases htX : tail e ∈ X <;>
  by_cases hhX : head e ∈ X <;>
  by_cases htY : tail e ∈ Y <;>
  by_cases hhY : head e ∈ Y <;>
  simp_all

/-! ### Digraphs without nonempty finite dicuts and strongly connected digraphs -/

lemma isOptimalPair_empty_of_no_finite_nonempty_dicut {V E : Type} (tail head : E → V)
    (hno : ∀ B : Set E, OMA.S_arxiv_1909_08373.IsDicut tail head B → B.Finite → ¬ B.Nonempty) :
    OMA.S_arxiv_1909_08373.IsOptimalPair tail head ∅ ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    exact False.elim hB
  · simp [Set.PairwiseDisjoint]
  · intro B hB hfin hne
    exact False.elim (hno B hB hfin hne)
  · simp
  · intro B hB
    exact False.elim hB

lemma dicut_empty_of_strongly_connected {V E : Type} (tail head : E → V)
    (hstrong : ∀ u v : V, Relation.ReflTransGen (fun x y => ∃ e, tail e = x ∧ head e = y) u v)
    {B : Set E} (hB : OMA.S_arxiv_1909_08373.IsDicut tail head B) :
    B = ∅ := by
  rcases hB with ⟨X, rfl, hin⟩
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  intro htail
  by_contra hhead
  have hreach := hstrong (head e) (tail e)
  have hprop : ∀ {a b : V},
      Relation.ReflTransGen (fun x y => ∃ f, tail f = x ∧ head f = y) a b →
        a ∉ X → b ∉ X := by
    intro a b hr
    induction hr with
    | refl => exact id
    | @tail y z _ hyz ih =>
        intro ha
        have hy : y ∉ X := ih ha
        rcases hyz with ⟨f, rfl, rfl⟩
        intro hz
        exact hin f ⟨hy, hz⟩
  exact hprop hreach hhead htail

lemma isOptimalPair_of_strongly_connected {V E : Type} (tail head : E → V)
    (hstrong : ∀ u v : V, Relation.ReflTransGen (fun x y => ∃ e, tail e = x ∧ head e = y) u v) :
    OMA.S_arxiv_1909_08373.IsOptimalPair tail head ∅ ∅ := by
  apply isOptimalPair_empty_of_no_finite_nonempty_dicut
  intro B hB _ hne
  rw [dicut_empty_of_strongly_connected tail head hstrong hB] at hne
  exact Set.not_nonempty_empty hne

/-! ### Complete Infinite Oriented-Forest Theorem (arbitrary cardinality and parallel edges) -/

lemma not_reachable_deleteEdge_of_isAcyclic {V : Type} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {a b : V} (hab : G.Adj a b) :
    ¬ (G.deleteEdges {s(a, b)}).Reachable a b := by
  classical
  intro hreach
  obtain ⟨w⟩ := hreach
  let p := w.toPath
  have hp_mem : s(a, b) ∉ p.1.edges := by
    intro hmem
    have hadj := p.1.adj_of_mem_edges hmem
    simp [SimpleGraph.deleteEdges_adj] at hadj
  let hom : (G.deleteEdges {s(a, b)}) →g G := SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(a, b)})
  let q : G.Path a b := ⟨p.1.map hom,
    by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      simp [hom, p.2.support_nodup]⟩
  let r : G.Path a b := ⟨SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil,
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hab.ne])⟩
  have hqr : q = r := (hacyc.subsingleton_path a b).elim q r
  have hed : q.1.edges = r.1.edges := congrArg (fun x => x.1.edges) hqr
  have hq_edges : q.1.edges = p.1.edges := by
    change (p.1.map hom).edges = p.1.edges
    rw [SimpleGraph.Walk.edges_map]
    simp [hom]
  rw [hq_edges] at hed
  have hmem : s(a, b) ∈ p.1.edges := by
    rw [hed]
    simp [r]
  exact hp_mem hmem

lemma isDicut_bundle_of_isAcyclic {V E : Type} (tail head : E → V)
    (hloop : ∀ e, tail e ≠ head e)
    (hacyc : (OMA.S_arxiv_1909_08373.underlying tail head).IsAcyclic)
    {a b : V}
    (hne : ({e : E | tail e = a ∧ head e = b}).Nonempty)
    (hnorev : ∀ e : E, ¬ (tail e = b ∧ head e = a)) :
    OMA.S_arxiv_1909_08373.IsDicut tail head {e : E | tail e = a ∧ head e = b} := by
  let G := OMA.S_arxiv_1909_08373.underlying tail head
  let G' := G.deleteEdges {s(a, b)}
  let X : Set V := {v : V | G'.Reachable a v}
  rcases hne with ⟨e0, rfl, rfl⟩
  have hab : G.Adj (tail e0) (head e0) := by
    rw [underlying_adj_iff]
    exact ⟨hloop e0, Or.inl ⟨e0, rfl, rfl⟩⟩
  have haX : tail e0 ∈ X := SimpleGraph.Reachable.refl (tail e0)
  have hbX : head e0 ∉ X := not_reachable_deleteEdge_of_isAcyclic hacyc hab
  have hsame : ∀ e : E, s(tail e, head e) ≠ s(tail e0, head e0) →
      (tail e ∈ X ↔ head e ∈ X) := by
    intro e hne_edge
    have hedge : G'.Adj (tail e) (head e) := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨?_, ?_⟩
      · rw [underlying_adj_iff]
        exact ⟨hloop e, Or.inl ⟨e, rfl, rfl⟩⟩
      · simpa using hne_edge
    exact ⟨fun ht => ht.trans hedge.reachable, fun hh => hh.trans hedge.symm.reachable⟩
  refine ⟨X, ?_, ?_⟩
  · ext e
    simp only [Set.mem_ofPred_eq]
    by_cases hpair : s(tail e, head e) = s(tail e0, head e0)
    · rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · simp [ht, hh, haX, hbX]
      · exact False.elim (hnorev e ⟨ht, hh⟩)
    · have heq := hsame e hpair
      constructor
      · rintro ⟨ht, hh⟩
        exact False.elim (hpair (by rw [ht, hh]))
      · rintro ⟨ht, hh⟩
        exact False.elim (hh (heq.mp ht))
  · intro e ⟨hnt, hh⟩
    by_cases hpair : s(tail e, head e) = s(tail e0, head e0)
    · rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨ht, hh'⟩ | ⟨ht, hh'⟩
      · exact hnt (ht ▸ haX)
      · exact hnorev e ⟨ht, hh'⟩
    · exact hnt ((hsame e hpair).mpr hh)

/-- Complete Infinite Oriented-Forest Theorem: every loopless digraph (finite or infinite,
with arbitrary parallel edges) whose underlying simple graph is acyclic admits an optimal pair. -/
theorem isOptimalPair_of_isAcyclic {V E : Type} (tail head : E → V)
    (hloop : ∀ e, tail e ≠ head e)
    (hacyc : (OMA.S_arxiv_1909_08373.underlying tail head).IsAcyclic) :
    ∃ (F : Set E) (𝓑 : Set (Set E)), OMA.S_arxiv_1909_08373.IsOptimalPair tail head F 𝓑 := by
  let 𝓑 : Set (Set E) :=
    {B | ∃ a b : V, B = {e | tail e = a ∧ head e = b} ∧ B.Nonempty ∧ B.Finite ∧
      ∀ e, ¬ (tail e = b ∧ head e = a)}
  have h𝓑_nonempty : ∀ B ∈ 𝓑, B.Nonempty := by
    rintro B ⟨_, _, _, hne, _, _⟩
    exact hne
  have h𝓑_disj : 𝓑.PairwiseDisjoint id := by
    rintro B1 ⟨a1, b1, rfl, _, _, _⟩ B2 ⟨a2, b2, rfl, _, _, _⟩ hne
    rw [Function.onFun, id, id, Set.disjoint_iff]
    intro e ⟨⟨ht1, hh1⟩, ⟨ht2, hh2⟩⟩
    apply hne
    have ha : a1 = a2 := ht1.symm.trans ht2
    have hb : b1 = b2 := hh1.symm.trans hh2
    rw [ha, hb]
  let F : Set E := {e | ∃ (B : Set E) (hB : B ∈ 𝓑), e = (h𝓑_nonempty B hB).some}
  refine ⟨F, 𝓑, ?_, h𝓑_disj, ?_, ?_, ?_⟩
  · rintro B ⟨a, b, rfl, hne, hfin, hnorev⟩
    exact ⟨isDicut_bundle_of_isAcyclic tail head hloop hacyc hne hnorev, hfin⟩
  · intro D hD hDfin hDne
    rcases hD with ⟨X, rfl, hin⟩
    rcases hDne with ⟨e0, ht0, hh0⟩
    let B : Set E := {e | tail e = tail e0 ∧ head e = head e0}
    have hBsub : B ⊆ {e | tail e ∈ X ∧ head e ∉ X} := by
      rintro e ⟨ht, hh⟩
      exact ⟨ht.symm ▸ ht0, hh.symm ▸ hh0⟩
    have hBmem : B ∈ 𝓑 := by
      refine ⟨tail e0, head e0, rfl, ⟨e0, rfl, rfl⟩, hDfin.subset hBsub, ?_⟩
      rintro e ⟨ht, hh⟩
      exact hin e ⟨ht.symm ▸ hh0, hh.symm ▸ ht0⟩
    refine ⟨(h𝓑_nonempty B hBmem).some, ?_, hBsub (h𝓑_nonempty B hBmem).some_mem⟩
    exact ⟨B, hBmem, rfl⟩
  · rintro e ⟨B, hB, rfl⟩
    exact ⟨B, hB, (h𝓑_nonempty B hB).some_mem⟩
  · intro B hB
    have hEq : F ∩ B = {(h𝓑_nonempty B hB).some} := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨B', hB', rfl⟩, heB⟩
        have heB' : (h𝓑_nonempty B' hB').some ∈ B' := (h𝓑_nonempty B' hB').some_mem
        have hBB' : B' = B := by
          by_contra hne
          exact Set.disjoint_iff.mp (h𝓑_disj hB' hB hne) ⟨heB', heB⟩
        subst hBB'
        rfl
      · rintro rfl
        exact ⟨⟨B, hB, rfl⟩, (h𝓑_nonempty B hB).some_mem⟩
    rw [hEq, Set.ncard_singleton]

/-! ### Reduction split -/

/-- The classical 1978 Lucchesi-Younger Min-Max Theorem: every finite weakly connected
loopless digraph admits an optimal pair of a dijoin and a pairwise disjoint family of dicuts. -/
def H1 : Prop :=
  ∀ (V E : Type) (tail head : E → V),
    Finite V → Finite E →
    (∀ e, tail e ≠ head e) →
    (OMA.S_arxiv_1909_08373.underlying tail head).Connected →
    ∃ (F : Set E) (𝓑 : Set (Set E)), OMA.S_arxiv_1909_08373.IsOptimalPair tail head F 𝓑

/-- Remaining open infinite case of the Infinite Lucchesi-Younger Conjecture:
weakly connected loopless digraphs with infinite vertex or edge set, an underlying cycle,
and at least one nonempty finite dicut. -/
def H2 : Prop :=
  ∀ (V E : Type) (tail head : E → V),
    (Infinite V ∨ Infinite E) →
    ¬ (OMA.S_arxiv_1909_08373.underlying tail head).IsAcyclic →
    (∃ B : Set E, OMA.S_arxiv_1909_08373.IsDicut tail head B ∧ B.Finite ∧ B.Nonempty) →
    (∀ e, tail e ≠ head e) →
    (OMA.S_arxiv_1909_08373.underlying tail head).Connected →
    ∃ (F : Set E) (𝓑 : Set (Set E)), OMA.S_arxiv_1909_08373.IsOptimalPair tail head F 𝓑

/-- Main reduction theorem for arxiv-1909.08373. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1909_08373.main := by
  intro h1 h2 V E tail head hloop hconn
  by_cases hfin : Finite V ∧ Finite E
  · exact h1 V E tail head hfin.1 hfin.2 hloop hconn
  · by_cases hacyc : (OMA.S_arxiv_1909_08373.underlying tail head).IsAcyclic
    · exact isOptimalPair_of_isAcyclic tail head hloop hacyc
    · by_cases hdicut :
          ∃ B : Set E, OMA.S_arxiv_1909_08373.IsDicut tail head B ∧ B.Finite ∧ B.Nonempty
      · have hinf : Infinite V ∨ Infinite E := by
          by_cases hV : Finite V
          · right
            have hE : ¬ Finite E := fun hE => hfin ⟨hV, hE⟩
            exact not_finite_iff_infinite.mp hE
          · left
            exact not_finite_iff_infinite.mp hV
        exact h2 V E tail head hinf hacyc hdicut hloop hconn
      · exact ⟨∅, ∅, isOptimalPair_empty_of_no_finite_nonempty_dicut tail head
          (fun B hB hfin hne => hdicut ⟨B, hB, hfin, hne⟩)⟩

end OMA.R_arxiv_1909_08373_R1
