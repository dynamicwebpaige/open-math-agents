import OMAStatements.S_arxiv_2501_09455

-- Credit: @dynamicwebpaige

/-!
# Polish/Non-Polish Reduction of Conjecture 4.2 (arXiv:2501.09455)

Reduction of `OMA.S_arxiv_2501_09455.main` (Agostini, Medini and Zdomskyy, arXiv:2501.09455,
Conjecture 4.2): every separable metrizable Baire countable dense homogeneous topological group
with no isolated points contains a copy of the Cantor space `ℕ → Bool`.

This file performs two steps:
1. **Unconditional universe descent (`small_of_separable_metrizable`)**: every separable
   metrizable space `X : Type u` injects into `ℕ → ℝ : Type` via distances to a countable dense
   sequence, so `Small.{0} X`. Transporting the group structure, topology, metrizability,
   separability, Baire property, absence of isolated points, and countable dense homogeneity
   along `equivShrink G : G ≃ Shrink.{0} G` reduces the universe-polymorphic statement to `Type`.
2. **Exact literature boundary split (`PolishSpace G` vs `¬ PolishSpace G`)**:
   * `H1`: Polish spaces (`PolishSpace G`), unconditionally provable by the
     Alexandroff-Hausdorff Cantor-scheme embedding theorem for nonempty perfect Polish spaces.
   * `H2`: Non-Polish spaces (`¬ PolishSpace G`), the open core of Conjecture 4.2.
-/

namespace OMA.R_arxiv_2501_09455_R1

open TopologicalSpace

/-- Every separable metrizable topological space is `Small.{0}`: picking a compatible metric and
a dense sequence `d : ℕ → X`, the map `x ↦ (fun n => dist x (d n))` embeds `X` injectively into
`ℕ → ℝ : Type`. -/
theorem small_of_separable_metrizable {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] : Small.{0} X := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact inferInstance
  · let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    let d : ℕ → X := TopologicalSpace.denseSeq X
    have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq X
    let φ : X → (ℕ → ℝ) := fun x n => dist x (d n)
    have hφ : Function.Injective φ := by
      intro x y hxy
      by_contra hne
      have hpos : 0 < dist x y := dist_pos.mpr hne
      obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hd x (dist x y / 2) (half_pos hpos)
      have hdn : dist x (d n) = dist y (d n) := congrFun hxy n
      have htri : dist x y ≤ dist x (d n) + dist (d n) y := dist_triangle x (d n) y
      rw [dist_comm (d n) y, ← hdn] at htri
      linarith
    exact small_of_injective hφ

/-- Transport of the Baire space property along a homeomorphism. -/
private lemma baireSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [BaireSpace Y] (h : X ≃ₜ Y) : BaireSpace X := by
  refine ⟨fun f hf_open hf_dense => ?_⟩
  have himg_open : ∀ n : ℕ, IsOpen (h '' f n) := fun n => h.isOpenMap _ (hf_open n)
  have himg_dense : ∀ n : ℕ, Dense (h '' f n) := fun n =>
    h.surjective.denseRange.dense_image h.continuous (hf_dense n)
  have hinter_dense : Dense (⋂ n : ℕ, h '' f n) := dense_iInter_of_isOpen himg_open himg_dense
  have hinter_eq : h.symm '' (⋂ n : ℕ, h '' f n) = ⋂ n : ℕ, f n := by
    ext x
    simp only [Set.mem_image, Set.mem_iInter]
    constructor
    · rintro ⟨y, hy, rfl⟩ n
      obtain ⟨z, hz, hzy⟩ := hy n
      have hzx : z = h.symm y := by
        apply h.injective
        rw [hzy, h.apply_symm_apply]
      rwa [← hzx]
    · intro hx
      refine ⟨h x, fun n => ⟨x, hx n, rfl⟩, h.symm_apply_apply x⟩
  rw [← hinter_eq]
  exact h.symm.surjective.denseRange.dense_image h.symm.continuous hinter_dense

/-- Absence of isolated points is preserved along a homeomorphism. -/
private lemma no_isolated_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (hno : ∀ y : Y, ¬ IsOpen ({y} : Set Y)) :
    ∀ x : X, ¬ IsOpen ({x} : Set X) := by
  intro x hopen
  have himg : IsOpen (h '' ({x} : Set X)) := h.isOpenMap _ hopen
  rw [Set.image_singleton] at himg
  exact hno (h x) himg

/-- Countable dense homogeneity is preserved along a homeomorphism. -/
private lemma cdh_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y)
    (hcdh : ∀ D E : Set Y, D.Countable → E.Countable → Dense D → Dense E →
      ∃ g : Y ≃ₜ Y, g '' D = E) :
    ∀ D E : Set X, D.Countable → E.Countable → Dense D → Dense E →
      ∃ g : X ≃ₜ X, g '' D = E := by
  intro D E hDc hEc hDd hEd
  obtain ⟨g, hg⟩ := hcdh (h '' D) (h '' E) (hDc.image h) (hEc.image h)
    (h.surjective.denseRange.dense_image h.continuous hDd)
    (h.surjective.denseRange.dense_image h.continuous hEd)
  refine ⟨h.trans (g.trans h.symm), ?_⟩
  ext x
  simp only [Set.mem_image, Homeomorph.trans_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hmem : g (h z) ∈ h '' E := hg ▸ ⟨h z, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨w, hw, hgw⟩ := hmem
    rw [← hgw, h.symm_apply_apply]
    exact hw
  · intro hx
    have hmem : h x ∈ g '' (h '' D) := hg.symm ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, ⟨z, hz, rfl⟩, hgy⟩ := hmem
    refine ⟨z, hz, ?_⟩
    rw [hgy, h.symm_apply_apply]

/-- Polish regime: every Polish separable metrizable Baire countable dense homogeneous
topological group with no isolated points contains a copy of the Cantor space `ℕ → Bool`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MetrizableSpace G] [SeparableSpace G] [BaireSpace G],
    PolishSpace G →
    (∀ x : G, ¬ IsOpen ({x} : Set G)) →
    (∀ D E : Set G, D.Countable → E.Countable → Dense D → Dense E →
      ∃ h : G ≃ₜ G, h '' D = E) →
    ∃ f : (ℕ → Bool) → G, Topology.IsEmbedding f

/-- Non-Polish regime (open core of Conjecture 4.2): every non-Polish separable metrizable
Baire countable dense homogeneous topological group with no isolated points contains a copy
of the Cantor space `ℕ → Bool`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MetrizableSpace G] [SeparableSpace G] [BaireSpace G],
    ¬ PolishSpace G →
    (∀ x : G, ¬ IsOpen ({x} : Set G)) →
    (∀ D E : Set G, D.Countable → E.Countable → Dense D → Dense E →
      ∃ h : G ≃ₜ G, h '' D = E) →
    ∃ f : (ℕ → Bool) → G, Topology.IsEmbedding f

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_09455.main := by
  intro h1 h2 G _ _ _ _ _ _ hnoiso hcdh
  have : Small.{0} G := small_of_separable_metrizable
  let e : Shrink.{0} G ≃ G := (equivShrink G).symm
  let : Group (Shrink.{0} G) := e.group
  let : TopologicalSpace (Shrink.{0} G) := TopologicalSpace.induced e inferInstance
  let he : Shrink.{0} G ≃ₜ G := e.toHomeomorphOfIsInducing ⟨rfl⟩
  have hmul : ∀ x y : Shrink.{0} G, he (x * y) = he x * he y := fun x y => by
    show e (e.symm (e x * e y)) = e x * e y
    exact e.apply_symm_apply _
  have hinv : ∀ x : Shrink.{0} G, he x⁻¹ = (he x)⁻¹ := fun x => by
    show e (e.symm (e x)⁻¹) = (e x)⁻¹
    exact e.apply_symm_apply _
  have : IsTopologicalGroup (Shrink.{0} G) :=
    { continuous_mul := by
        rw [he.isInducing.continuous_iff]
        have hcomp : (⇑he ∘ fun p : Shrink.{0} G × Shrink.{0} G => p.1 * p.2) =
            fun p => he p.1 * he p.2 := funext fun p => hmul p.1 p.2
        rw [hcomp]
        exact (he.continuous.comp continuous_fst).mul (he.continuous.comp continuous_snd)
      continuous_inv := by
        rw [he.isInducing.continuous_iff]
        have hcomp : (⇑he ∘ fun x : Shrink.{0} G => x⁻¹) = fun x => (he x)⁻¹ :=
          funext hinv
        rw [hcomp]
        exact he.continuous.inv }
  have : MetrizableSpace (Shrink.{0} G) := he.isEmbedding.metrizableSpace
  have : SeparableSpace (Shrink.{0} G) := by
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense G
    exact ⟨⟨he.symm '' D, hD_cnt.image he.symm,
      he.symm.surjective.denseRange.dense_image he.symm.continuous hD_dense⟩⟩
  have : BaireSpace (Shrink.{0} G) := baireSpace_of_homeomorph he
  have hnoiso' : ∀ x : Shrink.{0} G, ¬ IsOpen ({x} : Set (Shrink.{0} G)) :=
    no_isolated_of_homeomorph he hnoiso
  have hcdh' : ∀ D E : Set (Shrink.{0} G), D.Countable → E.Countable → Dense D → Dense E →
      ∃ g : Shrink.{0} G ≃ₜ Shrink.{0} G, g '' D = E :=
    cdh_of_homeomorph he hcdh
  obtain ⟨f, hf⟩ : ∃ f : (ℕ → Bool) → Shrink.{0} G, Topology.IsEmbedding f := by
    rcases Classical.em (PolishSpace (Shrink.{0} G)) with hP | hNP
    · exact h1 (Shrink.{0} G) hP hnoiso' hcdh'
    · exact h2 (Shrink.{0} G) hNP hnoiso' hcdh'
  exact ⟨he ∘ f, he.isEmbedding.comp hf⟩

end OMA.R_arxiv_2501_09455_R1
