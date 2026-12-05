import OMAReductions.R_arxiv_2501_09455_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 (Polish Regime of Conjecture 4.2 via Alexandroff-Hausdorff)

Complete proof of `OMA.R_arxiv_2501_09455_R1.H1`: every Polish separable metrizable Baire
countable dense homogeneous topological group with no isolated points contains a topological
copy of the Cantor space `ℕ → Bool`.

More generally, we prove the Alexandroff-Hausdorff Cantor-scheme embedding theorem for any
nonempty Polish space `X` with no isolated points:
1. `perfect_univ_of_no_isolated`: absence of isolated points (`∀ x, ¬ IsOpen {x}`) implies
   that `Set.univ : Set X` is `Perfect`.
2. `exists_cantor_embedding_of_polish_no_isolated`: upgrading the Polish topology to a
   compatible complete metric via `TopologicalSpace.upgradeIsCompletelyMetrizable X`, Mathlib's
   Cantor-scheme theorem `Perfect.exists_nat_bool_injection` produces a continuous injection
   `f : (ℕ → Bool) → X`. Because `ℕ → Bool` is compact and `X` is Hausdorff,
   `Continuous.isClosedEmbedding` upgrades `f` to a closed embedding, hence a topological
   embedding `Topology.IsEmbedding f`.
3. Specializing to a Polish topological group `G` (nonempty via `1 : G`) proves `OMA.solution`.
-/

/-- A topological space with no isolated points has a perfect ambient set `Set.univ`. -/
private lemma perfect_univ_of_no_isolated {X : Type*} [TopologicalSpace X]
    (hnoiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    Perfect (Set.univ : Set X) := by
  refine ⟨isClosed_univ, preperfect_iff_nhds.mpr ?_⟩
  intro x _ U hU
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  by_contra hnone
  have hVeq : V = {x} := by
    ext y
    constructor
    · intro hyV
      rw [Set.mem_singleton_iff]
      by_contra hyne
      exact hnone ⟨y, ⟨hVU hyV, Set.mem_univ y⟩, hyne⟩
    · intro hyx
      rwa [Set.mem_singleton_iff.mp hyx]
  rw [hVeq] at hVopen
  exact hnoiso x hVopen

/-- Alexandroff-Hausdorff Cantor-scheme embedding theorem: every nonempty Polish space with no
isolated points contains a topological copy of the Cantor space `ℕ → Bool`. -/
private lemma exists_cantor_embedding_of_polish_no_isolated {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [Nonempty X] (hnoiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    ∃ f : (ℕ → Bool) → X, Topology.IsEmbedding f := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have hperf : Perfect (Set.univ : Set X) := perfect_univ_of_no_isolated hnoiso
  obtain ⟨f, -, hf_cont, hf_inj⟩ := hperf.exists_nat_bool_injection Set.univ_nonempty
  exact ⟨f, (hf_cont.isClosedEmbedding hf_inj).isEmbedding⟩

theorem OMA.solution : OMA.R_arxiv_2501_09455_R1.H1 := by
  intro G _ _ _ _ _ _ hpolish hnoiso _
  exact @exists_cantor_embedding_of_polish_no_isolated G _ hpolish ⟨1⟩ hnoiso
