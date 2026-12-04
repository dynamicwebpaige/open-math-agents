import OMAStatements.S_arxiv_2012_13070

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for minor-ubiquity of locally finite graphs with finite blocks (`arxiv-2012.13070`)

We establish reusable minor-model and graph-theoretic infrastructure and unconditionally prove:
1. **Finite branch-set shrinking** (`exists_finite_preconnected_subset`,
   `shrink_single_minor_model`, `shrink_minor_models`): for any locally finite graph `G`
   and any family of vertex-disjoint minor models `B : I → V → Set W` of `G` in `H`,
   every branch set `B i x` can be shrunk to a finite nonempty preconnected subset
   `B' i x ⊆ B i x` preserving all adjacency witnesses and pairwise disjointness.
2. **Countability of connected locally finite graphs** (`countable_of_connected_locallyFinite`):
   stratifying vertices by BFS distance layers from a basepoint `v₀` shows `Countable V`.
3. **Isomorphism and induced-embedding transport** (`connected_of_iso`, `locallyFinite_of_iso`,
   `finite_blocks_of_iso`, `hasDisjointMinorModels_pullback`, `hasDisjointMinorModels_pushforward`):
   graph isomorphisms preserve connectivity, local finiteness, `HasNoCutVertex`, and `IsBlock`,
   and minor models transfer back and forth along induced embeddings `H₀ = H.comap g`.
4. **Universe descent `(Type u, Type v) → (Type 0, Type 0)`** (`main`):
   shrinking each `Fin n` witness family to finite branch sets produces a countable union
   `W_sub ⊆ W`; embedding `V` and `W_sub` into `Type 0` reduces `OMA.S_arxiv_2012_13070.main`
   completely to `(Type 0, Type 0)` and splits on `finite_or_infinite V₀` into:
   - `H1`: minor-ubiquity of every finite connected graph in `Type 0`
     (proved unconditionally in `proofs/arxiv-2012.13070.R1.H1.lean`), and
   - `H2`: minor-ubiquity of infinite countable connected locally finite graphs with finite
     blocks in countable host graphs in `Type 0` (Bowler et al., Conjecture 9.1).
-/

namespace OMA.R_arxiv_2012_13070_R1

open OMA.S_arxiv_2012_13070

section Helpers

universe u v u' v'

/-! ### Part 1: Finite branch-set shrinking -/

/-- If every vertex on a walk in `H.induce S` belongs to `T`, its endpoints are
reachable from one another in `H.induce T`. -/
lemma reachable_induce_of_walk_support_subset {W : Type v} {H : SimpleGraph W}
    {S T : Set W} {a b : S} (q : (H.induce S).Walk a b)
    (hq : ∀ z ∈ q.support, z.1 ∈ T) :
    (H.induce T).Reachable ⟨a.1, hq a q.start_mem_support⟩
      ⟨b.1, hq b q.end_mem_support⟩ := by
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w hadj rest ih =>
    have hu : u.1 ∈ T := hq u (List.mem_cons_self ..)
    have hv : v.1 ∈ T := hq v (List.mem_cons_of_mem _ rest.start_mem_support)
    have hadjT : (H.induce T).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := hadj
    exact hadjT.reachable.trans (ih (fun z hz => hq z (List.mem_cons_of_mem _ hz)))

/-- Inside any preconnected induced subgraph `H.induce S`, every finite nonempty
subset `F ⊆ S` is contained in a finite preconnected subset `T ⊆ S`. -/
lemma exists_finite_preconnected_subset {W : Type v} (H : SimpleGraph W)
    {S F : Set W} (hS : (H.induce S).Preconnected)
    (hFS : F ⊆ S) (hF_fin : F.Finite) (hF_ne : F.Nonempty) :
    ∃ T : Set W, F ⊆ T ∧ T ⊆ S ∧ T.Finite ∧ (H.induce T).Preconnected := by
  classical
  rcases hF_ne with ⟨r, hrF⟩
  have hrS : r ∈ S := hFS hrF
  have hwalk_ex : ∀ w : F, Nonempty ((H.induce S).Walk ⟨r, hrS⟩ ⟨w.1, hFS w.2⟩) :=
    fun w => hS ⟨r, hrS⟩ ⟨w.1, hFS w.2⟩
  let p : (w : F) → (H.induce S).Walk ⟨r, hrS⟩ ⟨w.1, hFS w.2⟩ :=
    fun w => Classical.choice (hwalk_ex w)
  let T : Set W := ⋃ w : F, Subtype.val '' {u : S | u ∈ (p w).support}
  have hFT : F ⊆ T := by
    intro w hw
    exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, ⟨⟨w, hFS hw⟩, (p ⟨w, hw⟩).end_mem_support, rfl⟩⟩
  have hTS : T ⊆ S := by
    intro u hu
    rcases Set.mem_iUnion.mp hu with ⟨_, ⟨z, _, rfl⟩⟩
    exact z.2
  have hT_fin : T.Finite := by
    have : Finite F := hF_fin.to_subtype
    refine Set.finite_iUnion fun w => ?_
    exact ((p w).support.finite_toSet).image Subtype.val
  have hrT : r ∈ T := hFT hrF
  have hreach_r : ∀ u : T, (H.induce T).Reachable ⟨r, hrT⟩ u := by
    intro u
    rcases Set.mem_iUnion.mp u.2 with ⟨w, ⟨u', hu'_supp, hu'_eq⟩⟩
    let q : (H.induce S).Walk ⟨r, hrS⟩ u' := (p w).takeUntil u' hu'_supp
    have hq_sub : ∀ z ∈ q.support, z.1 ∈ T := by
      intro z hz
      have hz_p : z ∈ (p w).support :=
        SimpleGraph.Walk.support_takeUntil_subset_support (p w) hu'_supp hz
      exact Set.mem_iUnion.mpr ⟨w, ⟨z, hz_p, rfl⟩⟩
    have hreach := reachable_induce_of_walk_support_subset q hq_sub
    have heq_u : (⟨u'.1, hq_sub u' q.end_mem_support⟩ : T) = u := Subtype.ext hu'_eq
    simpa [heq_u] using hreach
  refine ⟨T, hFT, hTS, hT_fin, fun u v => (hreach_r u).symm.trans (hreach_r v)⟩

/-- Any single minor model of a locally finite graph `G` in `H` shrinks to a
sub-model whose branch sets are all finite. -/
lemma shrink_single_minor_model {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hfin : ∀ x : V, (G.neighborSet x).Finite)
    (M : V → Set W)
    (hconn : ∀ x, (M x).Nonempty ∧ (H.induce (M x)).Preconnected)
    (hdisj : ∀ ⦃x y : V⦄, x ≠ y → Disjoint (M x) (M y))
    (hadj : ∀ ⦃x y : V⦄, G.Adj x y → ∃ a ∈ M x, ∃ b ∈ M y, H.Adj a b) :
    ∃ M' : V → Set W,
      (∀ x, M' x ⊆ M x) ∧
      (∀ x, (M' x).Finite) ∧
      (∀ x, (M' x).Nonempty ∧ (H.induce (M' x)).Preconnected) ∧
      (∀ ⦃x y : V⦄, x ≠ y → Disjoint (M' x) (M' y)) ∧
      (∀ ⦃x y : V⦄, G.Adj x y → ∃ a ∈ M' x, ∃ b ∈ M' y, H.Adj a b) := by
  classical
  let r : V → W := fun x => (hconn x).1.some
  have hr : ∀ x, r x ∈ M x := fun x => (hconn x).1.some_mem
  let witA : ∀ x y : V, G.Adj x y → W := fun x y h => (hadj h).choose
  let witB : ∀ x y : V, G.Adj x y → W := fun x y h => (hadj h).choose_spec.2.choose
  have hwitA_mem : ∀ x y (h : G.Adj x y), witA x y h ∈ M x :=
    fun x y h => (hadj h).choose_spec.1
  have hwitB_mem : ∀ x y (h : G.Adj x y), witB x y h ∈ M y :=
    fun x y h => (hadj h).choose_spec.2.choose_spec.1
  have hwit_adj : ∀ x y (h : G.Adj x y), H.Adj (witA x y h) (witB x y h) :=
    fun x y h => (hadj h).choose_spec.2.choose_spec.2
  let F : V → Set W := fun x =>
    {r x} ∪
      Set.range (fun y : G.neighborSet x => witA x y.1 y.2) ∪
      Set.range (fun y : G.neighborSet x => witB y.1 x (G.symm.symm _ _ y.2))
  have hFM : ∀ x, F x ⊆ M x := by
    intro x w hw
    rcases hw with (rfl | ⟨y, rfl⟩) | ⟨y, rfl⟩
    · exact hr x
    · exact hwitA_mem x y.1 y.2
    · exact hwitB_mem y.1 x (G.symm.symm _ _ y.2)
  have hF_fin : ∀ x, (F x).Finite := by
    intro x
    have : Finite (G.neighborSet x) := (hfin x).to_subtype
    exact ((Set.finite_singleton (r x)).union (Set.finite_range _)).union (Set.finite_range _)
  have hF_ne : ∀ x, (F x).Nonempty := fun x => ⟨r x, Or.inl (Or.inl rfl)⟩
  have hT_ex : ∀ x, ∃ T : Set W, F x ⊆ T ∧ T ⊆ M x ∧ T.Finite ∧ (H.induce T).Preconnected :=
    fun x => exists_finite_preconnected_subset H (hconn x).2 (hFM x) (hF_fin x) (hF_ne x)
  choose M' hFM' hM'M hM'_fin hM'_conn using hT_ex
  refine ⟨M', hM'M, hM'_fin, fun x => ⟨(hF_ne x).mono (hFM' x), hM'_conn x⟩, ?_, ?_⟩
  · intro x y hxy
    exact (hdisj hxy).mono (hM'M x) (hM'M y)
  · intro x y hxy
    refine ⟨witA x y hxy, hFM' x ?_, witB x y hxy, hFM' y ?_, hwit_adj x y hxy⟩
    · exact Or.inl (Or.inr ⟨⟨y, hxy⟩, rfl⟩)
    · exact Or.inr ⟨⟨x, G.symm.symm _ _ hxy⟩, rfl⟩

/-- Any family of vertex-disjoint minor models of a locally finite graph `G` in `H`
shrinks to a sub-family whose branch sets are all finite. -/
lemma shrink_minor_models {V : Type u} {W : Type v} {I : Type}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hfin : ∀ x : V, (G.neighborSet x).Finite)
    (B : I → V → Set W)
    (hconn : ∀ i x, (B i x).Nonempty ∧ (H.induce (B i x)).Preconnected)
    (hdisj_v : ∀ i, ∀ ⦃x y : V⦄, x ≠ y → Disjoint (B i x) (B i y))
    (hadj : ∀ i, ∀ ⦃x y : V⦄, G.Adj x y → ∃ a ∈ B i x, ∃ b ∈ B i y, H.Adj a b)
    (hdisj_i : ∀ ⦃i j : I⦄, i ≠ j → ∀ x y, Disjoint (B i x) (B j y)) :
    ∃ B' : I → V → Set W,
      (∀ i x, B' i x ⊆ B i x) ∧
      (∀ i x, (B' i x).Finite) ∧
      (∀ i x, (B' i x).Nonempty ∧ (H.induce (B' i x)).Preconnected) ∧
      (∀ i, ∀ ⦃x y : V⦄, x ≠ y → Disjoint (B' i x) (B' i y)) ∧
      (∀ i, ∀ ⦃x y : V⦄, G.Adj x y → ∃ a ∈ B' i x, ∃ b ∈ B' i y, H.Adj a b) ∧
      (∀ ⦃i j : I⦄, i ≠ j → ∀ x y, Disjoint (B' i x) (B' j y)) := by
  have hex : ∀ i : I, ∃ M' : V → Set W,
      (∀ x, M' x ⊆ B i x) ∧
      (∀ x, (M' x).Finite) ∧
      (∀ x, (M' x).Nonempty ∧ (H.induce (M' x)).Preconnected) ∧
      (∀ ⦃x y : V⦄, x ≠ y → Disjoint (M' x) (M' y)) ∧
      (∀ ⦃x y : V⦄, G.Adj x y → ∃ a ∈ M' x, ∃ b ∈ M' y, H.Adj a b) :=
    fun i => shrink_single_minor_model hfin (B i) (hconn i) (hdisj_v i) (hadj i)
  choose B' hsub hB'_fin hB'_conn hB'_disj_v hB'_adj using hex
  refine ⟨B', hsub, hB'_fin, hB'_conn, hB'_disj_v, hB'_adj, ?_⟩
  intro i j hij x y
  exact (hdisj_i hij x y).mono (hsub i x) (hsub j y)

/-- `HasDisjointMinorModels G H I` for locally finite `G` always has a witness
with finite branch sets. -/
lemma exists_finite_minor_models {V : Type u} {W : Type v} {I : Type}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hfin : ∀ x : V, (G.neighborSet x).Finite)
    (hmod : HasDisjointMinorModels G H I) :
    ∃ B' : I → V → Set W,
      (∀ i x, (B' i x).Finite) ∧
      (∀ i x, (B' i x).Nonempty ∧ (H.induce (B' i x)).Preconnected) ∧
      (∀ i, ∀ ⦃x y : V⦄, x ≠ y → Disjoint (B' i x) (B' i y)) ∧
      (∀ i, ∀ ⦃x y : V⦄, G.Adj x y → ∃ a ∈ B' i x, ∃ b ∈ B' i y, H.Adj a b) ∧
      (∀ ⦃i j : I⦄, i ≠ j → ∀ x y, Disjoint (B' i x) (B' j y)) := by
  rcases hmod with ⟨B, hconn, hdisj_v, hadj, hdisj_i⟩
  rcases shrink_minor_models hfin B hconn hdisj_v hadj hdisj_i with
    ⟨B', _, hB'_fin, hB'_conn, hB'_disj_v, hB'_adj, hB'_disj_i⟩
  exact ⟨B', hB'_fin, hB'_conn, hB'_disj_v, hB'_adj, hB'_disj_i⟩

/-! ### Part 2: Countability of connected locally finite graphs -/

/-- Every connected locally finite graph has a countable vertex set. -/
lemma countable_of_connected_locallyFinite {V : Type u} (G : SimpleGraph V)
    (hconn : G.Connected) (hfin : ∀ x : V, (G.neighborSet x).Finite) :
    Countable V := by
  rcases hconn.nonempty with ⟨v₀⟩
  let layer : ℕ → Set V := Nat.rec {v₀} (fun _ S => ⋃ x ∈ S, G.neighborSet x)
  have hlayer_fin : ∀ k : ℕ, (layer k).Finite := by
    intro k
    induction k with
    | zero => exact Set.finite_singleton v₀
    | succ k ih => exact ih.biUnion (fun x _ => hfin x)
  have hwalk_layer : ∀ {a b : V} (p : G.Walk a b) (k : ℕ),
      a ∈ layer k → b ∈ layer (k + p.length) := by
    intro a b p
    induction p with
    | nil =>
      intro k ha
      simpa using ha
    | @cons x y z hadj rest ih =>
      intro k hx
      have hy : y ∈ layer (k + 1) := Set.mem_biUnion hx hadj
      have hz := ih (k + 1) hy
      have hlen : k + 1 + rest.length = k + (SimpleGraph.Walk.cons hadj rest).length := by
        simp [SimpleGraph.Walk.length_cons]
        omega
      rwa [hlen] at hz
  have huniv : (Set.univ : Set V) = ⋃ k : ℕ, layer k := by
    ext v
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    rcases hconn v₀ v with ⟨p⟩
    refine ⟨p.length, ?_⟩
    simpa using hwalk_layer p 0 (Set.mem_singleton v₀)
  have hcount_univ : (Set.univ : Set V).Countable := by
    rw [huniv]
    exact Set.countable_iUnion fun k => (hlayer_fin k).countable
  exact Set.countable_univ_iff.mp hcount_univ

/-! ### Part 3: Isomorphism and induced-embedding transport -/

lemma preconnected_of_iso {V : Type u} {V' : Type u'}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G')
    (hpre : G.Preconnected) : G'.Preconnected := by
  intro x' y'
  rcases hpre (φ.symm x') (φ.symm y') with ⟨p⟩
  have hreach : G'.Reachable (φ (φ.symm x')) (φ (φ.symm y')) := ⟨p.map φ.toHom⟩
  simpa using hreach

lemma connected_of_iso {V : Type u} {V' : Type u'}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G')
    (hconn : G.Connected) : G'.Connected := by
  have : Nonempty V' := ⟨φ hconn.nonempty.some⟩
  exact ⟨preconnected_of_iso φ hconn.preconnected⟩

lemma locallyFinite_of_iso {V : Type u} {V' : Type u'}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G')
    (hfin : ∀ x : V, (G.neighborSet x).Finite) :
    ∀ x' : V', (G'.neighborSet x').Finite := by
  intro x'
  have heq : G'.neighborSet x' = φ '' G.neighborSet (φ.symm x') := by
    ext y'
    constructor
    · intro hy'
      refine ⟨φ.symm y', ?_, φ.apply_symm_apply y'⟩
      show G.Adj (φ.symm x') (φ.symm y')
      exact (φ.symm.map_rel_iff).mpr hy'
    · rintro ⟨y, hy, rfl⟩
      show G'.Adj x' (φ y)
      rw [← φ.apply_symm_apply x']
      exact φ.map_rel_iff.mpr hy
  rw [heq]
  exact (hfin (φ.symm x')).image φ

lemma induce_preconnected_of_iso {V : Type u} {V' : Type u'}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G')
    {S : Set V} (hpre : (G.induce S).Preconnected) :
    (G'.induce (φ '' S)).Preconnected := by
  let ψ : G.induce S ≃g G'.induce (φ '' S) :=
    { toEquiv := Equiv.Set.image φ S φ.injective
      map_rel_iff' := by
        intro a b
        exact φ.map_rel_iff }
  exact preconnected_of_iso ψ hpre

lemma hasNoCutVertex_of_iso {V : Type u} {V' : Type u'}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G')
    {S : Set V} (h : HasNoCutVertex G S) : HasNoCutVertex G' (φ '' S) := by
  rcases h with ⟨hne, hpre, hcut⟩
  refine ⟨hne.image φ, induce_preconnected_of_iso φ hpre, ?_⟩
  intro x' hx'
  rcases hx' with ⟨x, hx, rfl⟩
  have hdiff : (φ '' S) \ {φ x} = φ '' (S \ {x}) := by
    rw [Set.image_sdiff φ.injective, Set.image_singleton]
  rw [hdiff]
  exact induce_preconnected_of_iso φ (hcut x hx)

lemma isBlock_of_iso {V : Type u} {V' : Type u'}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G')
    {S : Set V} (h : IsBlock G S) : IsBlock G' (φ '' S) := by
  refine ⟨hasNoCutVertex_of_iso φ h.1, ?_⟩
  intro T' hST' hT'
  have hsub : S ⊆ φ.symm '' T' := by
    intro x hx
    exact ⟨φ x, hST' ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩
  have hT : HasNoCutVertex G (φ.symm '' T') := hasNoCutVertex_of_iso φ.symm hT'
  have hback : φ.symm '' T' ⊆ S := h.2 (φ.symm '' T') hsub hT
  intro y' hy'
  have hyS : φ.symm y' ∈ S := hback ⟨y', hy', rfl⟩
  exact ⟨φ.symm y', hyS, φ.apply_symm_apply y'⟩

lemma finite_blocks_of_iso {V : Type u} {V' : Type u'}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G')
    (hblocks : ∀ S : Set V, IsBlock G S → S.Finite) :
    ∀ S' : Set V', IsBlock G' S' → S'.Finite := by
  intro S' hS'
  have hfin : (φ.symm '' S').Finite := hblocks (φ.symm '' S') (isBlock_of_iso φ.symm hS')
  have heq : S' = φ '' (φ.symm '' S') := by
    ext y'
    simp
  rw [heq]
  exact hfin.image φ

lemma induce_preconnected_comap_preimage {W₀ : Type v'} {W : Type v}
    {H : SimpleGraph W} {g : W₀ → W} (hg : Function.Injective g)
    {S : Set W} (hS_sub : S ⊆ Set.range g) (hpre : (H.induce S).Preconnected) :
    ((H.comap g).induce (g ⁻¹' S)).Preconnected := by
  have himg : g '' (g ⁻¹' S) = S := Set.image_preimage_eq_iff.mpr hS_sub
  let e : (g ⁻¹' S : Set W₀) ≃ S :=
    (Equiv.Set.image g (g ⁻¹' S) hg).trans (Equiv.setCongr himg)
  let ψ : (H.comap g).induce (g ⁻¹' S) ≃g H.induce S :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        rfl }
  exact preconnected_of_iso ψ.symm hpre

lemma induce_preconnected_comap_image {W₀ : Type v'} {W : Type v}
    {H : SimpleGraph W} {g : W₀ → W} (hg : Function.Injective g)
    {S₀ : Set W₀} (hpre : ((H.comap g).induce S₀).Preconnected) :
    (H.induce (g '' S₀)).Preconnected := by
  let ψ : (H.comap g).induce S₀ ≃g H.induce (g '' S₀) :=
    { toEquiv := Equiv.Set.image g S₀ hg
      map_rel_iff' := by
        intro a b
        rfl }
  exact preconnected_of_iso ψ hpre

/-- Pull back a family of disjoint minor models whose branch sets lie in `Set.range g`
along a graph isomorphism `φ : G ≃g G₀` and an injective map `g : W₀ → W`. -/
lemma hasDisjointMinorModels_pullback {V : Type u} {V₀ : Type u'}
    {W : Type v} {W₀ : Type v'} {I : Type}
    {G : SimpleGraph V} {G₀ : SimpleGraph V₀} (φ : G ≃g G₀)
    {H : SimpleGraph W} {g : W₀ → W} (hg : Function.Injective g)
    (B : I → V → Set W)
    (hsub : ∀ i x, B i x ⊆ Set.range g)
    (hconn : ∀ i x, (B i x).Nonempty ∧ (H.induce (B i x)).Preconnected)
    (hdisj_v : ∀ i, ∀ ⦃x y : V⦄, x ≠ y → Disjoint (B i x) (B i y))
    (hadj : ∀ i, ∀ ⦃x y : V⦄, G.Adj x y → ∃ a ∈ B i x, ∃ b ∈ B i y, H.Adj a b)
    (hdisj_i : ∀ ⦃i j : I⦄, i ≠ j → ∀ x y, Disjoint (B i x) (B j y)) :
    HasDisjointMinorModels G₀ (H.comap g) I := by
  refine ⟨fun i x₀ => g ⁻¹' B i (φ.symm x₀), ?_, ?_, ?_, ?_⟩
  · intro i x₀
    rcases hconn i (φ.symm x₀) with ⟨⟨w, hw⟩, hpre⟩
    rcases hsub i (φ.symm x₀) hw with ⟨w₀, rfl⟩
    exact ⟨⟨w₀, hw⟩, induce_preconnected_comap_preimage hg (hsub i (φ.symm x₀)) hpre⟩
  · intro i x₀ y₀ hxy
    exact (hdisj_v i (φ.symm.injective.ne hxy)).preimage g
  · intro i x₀ y₀ hxy
    have hxy' : G.Adj (φ.symm x₀) (φ.symm y₀) := φ.symm.map_rel_iff.mpr hxy
    rcases hadj i hxy' with ⟨a, ha, b, hb, hab⟩
    rcases hsub i (φ.symm x₀) ha with ⟨a₀, rfl⟩
    rcases hsub i (φ.symm y₀) hb with ⟨b₀, rfl⟩
    exact ⟨a₀, ha, b₀, hb, hab⟩
  · intro i j hij x₀ y₀
    exact (hdisj_i hij (φ.symm x₀) (φ.symm y₀)).preimage g

/-- Push forward a family of disjoint minor models along a graph isomorphism
`φ : G ≃g G₀` and an injective map `g : W₀ → W`. -/
lemma hasDisjointMinorModels_pushforward {V : Type u} {V₀ : Type u'}
    {W : Type v} {W₀ : Type v'} {I : Type}
    {G : SimpleGraph V} {G₀ : SimpleGraph V₀} (φ : G ≃g G₀)
    {H : SimpleGraph W} {g : W₀ → W} (hg : Function.Injective g)
    (hmod : HasDisjointMinorModels G₀ (H.comap g) I) :
    HasDisjointMinorModels G H I := by
  rcases hmod with ⟨B₀, hconn, hdisj_v, hadj, hdisj_i⟩
  refine ⟨fun i x => g '' B₀ i (φ x), ?_, ?_, ?_, ?_⟩
  · intro i x
    rcases hconn i (φ x) with ⟨hne, hpre⟩
    exact ⟨hne.image g, induce_preconnected_comap_image hg hpre⟩
  · intro i x y hxy
    exact Set.disjoint_image_of_injective hg (hdisj_v i (φ.injective.ne hxy))
  · intro i x y hxy
    have hxy₀ : G₀.Adj (φ x) (φ y) := φ.map_rel_iff.mpr hxy
    rcases hadj i hxy₀ with ⟨a₀, ha₀, b₀, hb₀, hab₀⟩
    exact ⟨g a₀, ⟨a₀, ha₀, rfl⟩, g b₀, ⟨b₀, hb₀, rfl⟩, hab₀⟩
  · intro i j hij x y
    exact Set.disjoint_image_of_injective hg (hdisj_i hij (φ x) (φ y))

end Helpers

/-! ### Part 4: Reduced hypotheses in `Type 0` and main reduction -/

/-- Every finite connected graph in `Type 0` is minor-ubiquitous in every host graph. -/
def H1 : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V), G.Connected →
    ∀ {W : Type} (H : SimpleGraph W),
      (∀ n : ℕ, OMA.S_arxiv_2012_13070.HasDisjointMinorModels G H (Fin n)) →
      OMA.S_arxiv_2012_13070.HasDisjointMinorModels G H ℕ

/-- Bowler et al. Conjecture 9.1 restricted to infinite countable connected locally finite
graphs with finite blocks and countable host graphs in `Type 0`. -/
def H2 : Prop :=
  ∀ {V : Type} [Infinite V] [Countable V] (G : SimpleGraph V), G.Connected →
    (∀ x, (G.neighborSet x).Finite) →
    (∀ S : Set V, OMA.S_arxiv_2012_13070.IsBlock G S → S.Finite) →
    ∀ {W : Type} [Countable W] (H : SimpleGraph W),
      (∀ n : ℕ, OMA.S_arxiv_2012_13070.HasDisjointMinorModels G H (Fin n)) →
      OMA.S_arxiv_2012_13070.HasDisjointMinorModels G H ℕ

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2012_13070.main := by
  intro h1 h2 V G hconn hfin hblocks W H hmodels
  have : Countable V := countable_of_connected_locallyFinite G hconn hfin
  obtain ⟨fV, hfV⟩ := exists_injective_nat V
  let V₀ : Type := Set.range fV
  let eV : V ≃ V₀ := Equiv.ofInjective fV hfV
  let G₀ : SimpleGraph V₀ := G.comap eV.symm
  let φ : G ≃g G₀ :=
    { toEquiv := eV
      map_rel_iff' := by
        intro a b
        simp [G₀] }
  have hex_fin : ∀ n : ℕ, ∃ B' : Fin n → V → Set W,
      (∀ i x, (B' i x).Finite) ∧
      (∀ i x, (B' i x).Nonempty ∧ (H.induce (B' i x)).Preconnected) ∧
      (∀ i, ∀ ⦃x y : V⦄, x ≠ y → Disjoint (B' i x) (B' i y)) ∧
      (∀ i, ∀ ⦃x y : V⦄, G.Adj x y → ∃ a ∈ B' i x, ∃ b ∈ B' i y, H.Adj a b) ∧
      (∀ ⦃i j : Fin n⦄, i ≠ j → ∀ x y, Disjoint (B' i x) (B' j y)) :=
    fun n => exists_finite_minor_models hfin (hmodels n)
  choose B_n hB_fin hB_conn hB_disj_v hB_adj hB_disj_i using hex_fin
  let W_sub : Set W := ⋃ (n : ℕ) (i : Fin n) (x : V), B_n n i x
  have hWsub_count : W_sub.Countable :=
    Set.countable_iUnion fun n =>
      Set.countable_iUnion fun i =>
        Set.countable_iUnion fun x => (hB_fin n i x).countable
  have : Countable W_sub := hWsub_count.to_subtype
  obtain ⟨fW, hfW⟩ := exists_injective_nat W_sub
  let W₀ : Type := Set.range fW
  let eW : W_sub ≃ W₀ := Equiv.ofInjective fW hfW
  let g : W₀ → W := fun w => (eW.symm w).1
  let H₀ : SimpleGraph W₀ := H.comap g
  have hg_inj : Function.Injective g := Subtype.val_injective.comp eW.symm.injective
  have hg_range : Set.range g = W_sub := by
    ext w
    constructor
    · rintro ⟨w₀, rfl⟩
      exact (eW.symm w₀).2
    · intro hw
      refine ⟨eW ⟨w, hw⟩, ?_⟩
      simp [g]
  have hB_sub : ∀ (n : ℕ) (i : Fin n) (x : V), B_n n i x ⊆ Set.range g := by
    intro n i x
    rw [hg_range]
    exact Set.subset_iUnion_of_subset n (Set.subset_iUnion_of_subset i (Set.subset_iUnion _ x))
  have hconn₀ : G₀.Connected := connected_of_iso φ hconn
  have hfin₀ : ∀ x : V₀, (G₀.neighborSet x).Finite := locallyFinite_of_iso φ hfin
  have hblocks₀ : ∀ S : Set V₀, IsBlock G₀ S → S.Finite := finite_blocks_of_iso φ hblocks
  have hmodels₀ : ∀ n : ℕ, HasDisjointMinorModels G₀ H₀ (Fin n) := fun n =>
    hasDisjointMinorModels_pullback φ hg_inj (B_n n) (hB_sub n)
      (hB_conn n) (hB_disj_v n) (hB_adj n) (hB_disj_i n)
  have hℕ₀ : HasDisjointMinorModels G₀ H₀ ℕ := by
    rcases finite_or_infinite V₀ with hVfin | hVinf
    · exact h1 G₀ hconn₀ H₀ hmodels₀
    · exact h2 G₀ hconn₀ hfin₀ hblocks₀ H₀ hmodels₀
  exact hasDisjointMinorModels_pushforward φ hg_inj hℕ₀

end OMA.R_arxiv_2012_13070_R1
