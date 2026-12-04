import OMAReductions.R_arxiv_1909_08373_R1

-- Proof of step H1 of reduction R1 of arxiv-1909.08373 (The 1978 Lucchesi-Younger Min-Max Theorem)
-- Credit: @dynamicwebpaige
-- Proves H1 completely for every finite weakly connected loopless digraph:
-- (1) Fractional dual LP compactness and uncrossing via quadratic potential maximization,
--     producing a cross-free optimal fractional dicut packing;
-- (2) Laminar tree-potential representation and threshold rounding across sorted fractional
--     parts, proving exact dual integrality (every positive integer edge weighting admits an
--     integer dicut packing achieving the fractional dual optimum);
-- (3) Strong LP duality via Hahn-Banach separation on a compact image of the scaled simplex;
-- (4) Lexicographic face reduction to an extreme point of the primal dijoin polyhedron,
--     active-constraint kernel triviality, and unit-sphere compactness to prove total
--     integrality of the optimal primal vertex;
-- (5) Assembly of an optimal pair (F, B) from the integer primal and dual optima.

section LucchesiYoungerFinite

/-! ### Finite dicut representation and uncrossing -/

private def dicutEdges {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (X : Finset V) : Finset E :=
  Finset.univ.filter (fun e => tail e ∈ X ∧ head e ∉ X)

private def dicutSets {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) : Finset (Finset V) :=
  Finset.univ.filter (fun X => (∀ e : E, ¬ (tail e ∉ X ∧ head e ∈ X)) ∧
    ∃ e : E, tail e ∈ X ∧ head e ∉ X)

private lemma mem_dicutEdges {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (X : Finset V) (e : E) :
    e ∈ dicutEdges tail head X ↔ tail e ∈ X ∧ head e ∉ X := by
  simp [dicutEdges]

private lemma mem_dicutSets {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (X : Finset V) :
    X ∈ dicutSets tail head ↔
      (∀ e : E, ¬ (tail e ∉ X ∧ head e ∈ X)) ∧ (dicutEdges tail head X).Nonempty := by
  simp [dicutSets, Finset.Nonempty, mem_dicutEdges]

private lemma coe_dicutEdges {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (X : Finset V) :
    (dicutEdges tail head X : Set E) = {e | tail e ∈ (X : Set V) ∧ head e ∉ (X : Set V)} := by
  ext e
  simp [mem_dicutEdges]

private lemma isDicut_of_mem_dicutSets {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) {X : Finset V} (hX : X ∈ dicutSets tail head) :
    OMA.S_arxiv_1909_08373.IsDicut tail head (dicutEdges tail head X : Set E) := by
  rw [mem_dicutSets] at hX
  refine ⟨(X : Set V), coe_dicutEdges tail head X, ?_⟩
  intro e
  simpa using hX.1 e

private lemma dicut_to_mem_dicutSets {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) {B : Set E}
    (hB : OMA.S_arxiv_1909_08373.IsDicut tail head B) (hne : B.Nonempty) :
    ∃ X ∈ dicutSets tail head, (dicutEdges tail head X : Set E) = B := by
  rcases hB with ⟨X, rfl, hin⟩
  let Xf : Finset V := (Set.toFinite X).toFinset
  have hmem : ∀ v : V, v ∈ Xf ↔ v ∈ X := fun v => Set.Finite.mem_toFinset _
  have hXf : Xf ∈ dicutSets tail head := by
    rw [mem_dicutSets]
    refine ⟨?_, ?_⟩
    · intro e ⟨hnt, hh⟩
      exact hin e ⟨fun ht => hnt ((hmem _).mpr ht), (hmem _).mp hh⟩
    · rcases hne with ⟨e, ht, hh⟩
      exact ⟨e, (mem_dicutEdges tail head Xf e).mpr ⟨(hmem _).mpr ht, fun h => hh ((hmem _).mp h)⟩⟩
  refine ⟨Xf, hXf, ?_⟩
  ext e
  simp [mem_dicutEdges, hmem]

private lemma dicutSets_inter_union_mem {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V)
    (hconn : (OMA.S_arxiv_1909_08373.underlying tail head).Connected)
    {X Y : Finset V} (hX : X ∈ dicutSets tail head) (hY : Y ∈ dicutSets tail head)
    (hinter : (X ∩ Y).Nonempty) (hunion : X ∪ Y ≠ Finset.univ) :
    X ∩ Y ∈ dicutSets tail head ∧ X ∪ Y ∈ dicutSets tail head := by
  rw [mem_dicutSets] at hX hY
  have hXset : ∀ e : E, ¬ (tail e ∉ (X : Set V) ∧ head e ∈ (X : Set V)) := by
    intro e; simpa using hX.1 e
  have hYset : ∀ e : E, ¬ (tail e ∉ (Y : Set V) ∧ head e ∈ (Y : Set V)) := by
    intro e; simpa using hY.1 e
  have hin_inter_set := OMA.R_arxiv_1909_08373_R1.dicut_inter_closed tail head hXset hYset
  have hin_union_set := OMA.R_arxiv_1909_08373_R1.dicut_union_closed tail head hXset hYset
  have hin_inter : ∀ e : E, ¬ (tail e ∉ X ∩ Y ∧ head e ∈ X ∩ Y) := by
    intro e; simpa using hin_inter_set e
  have hin_union : ∀ e : E, ¬ (tail e ∉ X ∪ Y ∧ head e ∈ X ∪ Y) := by
    intro e; simpa using hin_union_set e
  have hX_ne_univ : X ≠ Finset.univ := by
    rcases hX.2 with ⟨e, he⟩
    rw [mem_dicutEdges] at he
    intro hu
    exact he.2 (hu ▸ Finset.mem_univ _)
  have hne_inter : (dicutEdges tail head (X ∩ Y)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hout : {e | tail e ∈ ((X ∩ Y : Finset V) : Set V) ∧
        head e ∉ ((X ∩ Y : Finset V) : Set V)} = ∅ := by
      rw [← coe_dicutEdges, h]
      simp
    have htriv := OMA.R_arxiv_1909_08373_R1.dicut_empty_witness_trivial tail head hconn
      (by simpa [Finset.coe_inter] using hin_inter_set) hout
    rcases htriv with hempty | huniv
    · have : X ∩ Y = ∅ := Finset.coe_eq_empty.mp (by simpa [Finset.coe_inter] using hempty)
      exact (Finset.nonempty_iff_ne_empty.mp hinter) this
    · have hXYu : X ∩ Y = Finset.univ := by
        ext v
        have : v ∈ ((X ∩ Y : Finset V) : Set V) := by rw [huniv]; trivial
        simpa using this
      apply hX_ne_univ
      ext v
      have : v ∈ X ∩ Y := hXYu ▸ Finset.mem_univ v
      simp [(Finset.mem_inter.mp this).1]
  have hne_union : (dicutEdges tail head (X ∪ Y)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hout : {e | tail e ∈ ((X ∪ Y : Finset V) : Set V) ∧
        head e ∉ ((X ∪ Y : Finset V) : Set V)} = ∅ := by
      rw [← coe_dicutEdges, h]
      simp
    have htriv := OMA.R_arxiv_1909_08373_R1.dicut_empty_witness_trivial tail head hconn
      (by simpa [Finset.coe_union] using hin_union_set) hout
    rcases htriv with hempty | huniv
    · have hXYe : X ∪ Y = ∅ := Finset.coe_eq_empty.mp (by simpa [Finset.coe_union] using hempty)
      rcases hX.2 with ⟨e, he⟩
      rw [mem_dicutEdges] at he
      have : tail e ∈ X ∪ Y := Finset.mem_union_left Y he.1
      rw [hXYe] at this
      exact Finset.notMem_empty _ this
    · apply hunion
      ext v
      have : v ∈ ((X ∪ Y : Finset V) : Set V) := by rw [huniv]; trivial
      simpa using this
  exact ⟨(mem_dicutSets tail head _).mpr ⟨hin_inter, hne_inter⟩,
    (mem_dicutSets tail head _).mpr ⟨hin_union, hne_union⟩⟩

private lemma dicutEdges_uncross_real {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V) {X Y : Finset V}
    (hX : X ∈ dicutSets tail head) (hY : Y ∈ dicutSets tail head) (e : E) :
    (if e ∈ dicutEdges tail head X then (1 : ℝ) else 0) +
        (if e ∈ dicutEdges tail head Y then (1 : ℝ) else 0) =
      (if e ∈ dicutEdges tail head (X ∩ Y) then (1 : ℝ) else 0) +
        (if e ∈ dicutEdges tail head (X ∪ Y) then (1 : ℝ) else 0) := by
  rw [mem_dicutSets] at hX hY
  have hXset : ∀ f : E, ¬ (tail f ∉ (X : Set V) ∧ head f ∈ (X : Set V)) := by
    intro f; simpa using hX.1 f
  have hYset : ∀ f : E, ¬ (tail f ∉ (Y : Set V) ∧ head f ∈ (Y : Set V)) := by
    intro f; simpa using hY.1 f
  have hnat := OMA.R_arxiv_1909_08373_R1.dicut_uncross_indicator tail head hXset hYset e
  have hreal : (((if tail e ∈ (X : Set V) ∧ head e ∉ (X : Set V) then (1 : ℕ) else 0) +
      (if tail e ∈ (Y : Set V) ∧ head e ∉ (Y : Set V) then 1 else 0) : ℕ) : ℝ) =
      (((if (tail e ∈ (X : Set V) ∧ tail e ∈ (Y : Set V)) ∧
          ¬ (head e ∈ (X : Set V) ∧ head e ∈ (Y : Set V)) then (1 : ℕ) else 0) +
        (if (tail e ∈ (X : Set V) ∨ tail e ∈ (Y : Set V)) ∧
          ¬ (head e ∈ (X : Set V) ∨ head e ∈ (Y : Set V)) then 1 else 0) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have h1 : (e ∈ dicutEdges tail head X) ↔ (tail e ∈ (X : Set V) ∧ head e ∉ (X : Set V)) := by
    simp [mem_dicutEdges]
  have h2 : (e ∈ dicutEdges tail head Y) ↔ (tail e ∈ (Y : Set V) ∧ head e ∉ (Y : Set V)) := by
    simp [mem_dicutEdges]
  have h3 : (e ∈ dicutEdges tail head (X ∩ Y)) ↔
      ((tail e ∈ (X : Set V) ∧ tail e ∈ (Y : Set V)) ∧
        ¬ (head e ∈ (X : Set V) ∧ head e ∈ (Y : Set V))) := by
    simp [mem_dicutEdges]
  have h4 : (e ∈ dicutEdges tail head (X ∪ Y)) ↔
      ((tail e ∈ (X : Set V) ∨ tail e ∈ (Y : Set V)) ∧
        ¬ (head e ∈ (X : Set V) ∨ head e ∈ (Y : Set V))) := by
    simp [mem_dicutEdges]
  push_cast at hreal
  simpa only [h1, h2, h3, h4, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] using hreal

private lemma card_sq_uncross_real {V : Type} [DecidableEq V] (X Y : Finset V) :
    ((X ∩ Y).card : ℝ) ^ 2 + ((X ∪ Y).card : ℝ) ^ 2 -
        (X.card : ℝ) ^ 2 - (Y.card : ℝ) ^ 2 =
      2 * ((X \ Y).card : ℝ) * ((Y \ X).card : ℝ) := by
  have hX : (X.card : ℝ) = ((X ∩ Y).card : ℝ) + ((X \ Y).card : ℝ) := by
    exact_mod_cast (Finset.card_inter_add_card_sdiff X Y).symm
  have hY : (Y.card : ℝ) = ((X ∩ Y).card : ℝ) + ((Y \ X).card : ℝ) := by
    have h := Finset.card_inter_add_card_sdiff Y X
    rw [Finset.inter_comm] at h
    exact_mod_cast h.symm
  have hU : ((X ∪ Y).card : ℝ) + ((X ∩ Y).card : ℝ) = (X.card : ℝ) + (Y.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter X Y
  nlinarith

/-! ### Fractional dual LP and uncrossing -/

private def DualFeasible {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (w : E → ℝ) : Set (↥(dicutSets tail head) → ℝ) :=
  {y | (∀ X, 0 ≤ y X) ∧
    ∀ e : E, ∑ X : ↥(dicutSets tail head),
      (if e ∈ dicutEdges tail head X.1 then y X else 0) ≤ w e}

private lemma dualFeasible_zero {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (0 : ↥(dicutSets tail head) → ℝ) ∈ DualFeasible tail head w := by
  refine ⟨fun _ => le_refl 0, fun e => ?_⟩
  simp [hw e]

private lemma dualFeasible_isCompact {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    IsCompact (DualFeasible tail head w) := by
  let B : ℝ := ∑ e : E, w e
  have hbox : IsCompact (Set.univ.pi (fun _ : ↥(dicutSets tail head) => Set.Icc (0 : ℝ) B)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : DualFeasible tail head w ⊆
      Set.univ.pi (fun _ : ↥(dicutSets tail head) => Set.Icc (0 : ℝ) B) := by
    intro y hy X _
    refine ⟨hy.1 X, ?_⟩
    have hX := (mem_dicutSets tail head X.1).mp X.2
    rcases hX.2 with ⟨e, he⟩
    have h1 : y X ≤ ∑ Z : ↥(dicutSets tail head),
        (if e ∈ dicutEdges tail head Z.1 then y Z else 0) := by
      have hterm : y X = (if e ∈ dicutEdges tail head X.1 then y X else 0) := by
        simp [he]
      rw [hterm]
      exact Finset.single_le_sum (f := fun Z : ↥(dicutSets tail head) =>
          if e ∈ dicutEdges tail head Z.1 then y Z else 0)
        (fun Z _ => by split_ifs <;> [exact hy.1 Z; exact le_refl 0]) (Finset.mem_univ X)
    have h2 : w e ≤ B :=
      Finset.single_le_sum (f := w) (fun f _ => hw f) (Finset.mem_univ e)
    exact le_trans h1 (le_trans (hy.2 e) h2)
  have hclosed : IsClosed (DualFeasible tail head w) := by
    have h1 : IsClosed {y : ↥(dicutSets tail head) → ℝ | ∀ X, 0 ≤ y X} := by
      have heq : {y : ↥(dicutSets tail head) → ℝ | ∀ X, 0 ≤ y X} =
          ⋂ X : ↥(dicutSets tail head), {y | 0 ≤ y X} := by
        ext y; simp
      rw [heq]
      exact isClosed_iInter (fun X => isClosed_le continuous_const (continuous_apply X))
    have h2 : IsClosed {y : ↥(dicutSets tail head) → ℝ |
        ∀ e : E, ∑ X : ↥(dicutSets tail head),
          (if e ∈ dicutEdges tail head X.1 then y X else 0) ≤ w e} := by
      have heq : {y : ↥(dicutSets tail head) → ℝ |
          ∀ e : E, ∑ X : ↥(dicutSets tail head),
            (if e ∈ dicutEdges tail head X.1 then y X else 0) ≤ w e} =
          ⋂ e : E, {y | ∑ X : ↥(dicutSets tail head),
            (if e ∈ dicutEdges tail head X.1 then y X else 0) ≤ w e} := by
        ext y; simp
      rw [heq]
      refine isClosed_iInter (fun e => isClosed_le ?_ continuous_const)
      refine continuous_finsetSum Finset.univ (fun X _ => ?_)
      by_cases hmem : e ∈ dicutEdges tail head X.1
      · simp only [hmem, ↓reduceIte]
        exact continuous_apply X
      · simp only [hmem, ↓reduceIte]
        exact continuous_const
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed hsub

private lemma dualFeasible_exists_crossFree_max {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V)
    (hconn : (OMA.S_arxiv_1909_08373.underlying tail head).Connected)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    ∃ yStar ∈ DualFeasible tail head w,
      (∀ y ∈ DualFeasible tail head w, ∑ X, y X ≤ ∑ X, yStar X) ∧
      (∀ X Y : ↥(dicutSets tail head), 0 < yStar X → 0 < yStar Y →
        X.1 ⊆ Y.1 ∨ Y.1 ⊆ X.1 ∨ Disjoint X.1 Y.1 ∨ X.1 ∪ Y.1 = Finset.univ) := by
  have hcomp := dualFeasible_isCompact tail head hw
  have hne : (DualFeasible tail head w).Nonempty := ⟨0, dualFeasible_zero tail head hw⟩
  have hcont_obj : Continuous (fun y : ↥(dicutSets tail head) → ℝ => ∑ X, y X) :=
    continuous_finsetSum Finset.univ (fun X _ => continuous_apply X)
  obtain ⟨y0, hy0, hy0_max⟩ := hcomp.exists_isMaxOn hne hcont_obj.continuousOn
  let M : ℝ := ∑ X, y0 X
  let Opt : Set (↥(dicutSets tail head) → ℝ) :=
    {y ∈ DualFeasible tail head w | ∑ X, y X = M}
  have hOpt_ne : Opt.Nonempty := ⟨y0, hy0, rfl⟩
  have hOpt_closed : IsClosed Opt :=
    hcomp.isClosed.inter (isClosed_eq hcont_obj continuous_const)
  have hOpt_comp : IsCompact Opt := hcomp.of_isClosed_subset hOpt_closed (fun _ hy => hy.1)
  let Phi : (↥(dicutSets tail head) → ℝ) → ℝ :=
    fun y => ∑ X : ↥(dicutSets tail head), y X * ((X.1.card : ℝ) ^ 2)
  have hcont_Phi : Continuous Phi :=
    continuous_finsetSum Finset.univ (fun X _ => (continuous_apply X).mul continuous_const)
  obtain ⟨yStar, hyStar_opt, hyStar_Phi⟩ := hOpt_comp.exists_isMaxOn hOpt_ne hcont_Phi.continuousOn
  refine ⟨yStar, hyStar_opt.1, ?_, ?_⟩
  · intro y hy
    rw [hyStar_opt.2]
    exact hy0_max hy
  · intro X Y hXpos hYpos
    by_contra hcross
    simp only [not_or] at hcross
    rcases hcross with ⟨hnXY, hnYX, hndisj, hnuniv⟩
    have hinter_ne : (X.1 ∩ Y.1).Nonempty := by
      rw [Finset.not_disjoint_iff] at hndisj
      rcases hndisj with ⟨v, hvX, hvY⟩
      exact ⟨v, Finset.mem_inter.mpr ⟨hvX, hvY⟩⟩
    have hmem := dicutSets_inter_union_mem tail head hconn X.2 Y.2 hinter_ne hnuniv
    let Xi : ↥(dicutSets tail head) := ⟨X.1 ∩ Y.1, hmem.1⟩
    let Xu : ↥(dicutSets tail head) := ⟨X.1 ∪ Y.1, hmem.2⟩
    have hXY : X ≠ Y := fun h => hnXY (by rw [h])
    have hXXi : X ≠ Xi := fun h => hnXY (by
      have h1 : X.1 = X.1 ∩ Y.1 := congrArg Subtype.val h
      intro v hv; exact (Finset.mem_inter.mp (h1 ▸ hv)).2)
    have hYXi : Y ≠ Xi := fun h => hnYX (by
      have h1 : Y.1 = X.1 ∩ Y.1 := congrArg Subtype.val h
      intro v hv; exact (Finset.mem_inter.mp (h1 ▸ hv)).1)
    have hXXu : X ≠ Xu := fun h => hnYX (by
      have h1 : X.1 = X.1 ∪ Y.1 := congrArg Subtype.val h
      intro v hv; rw [h1]; exact Finset.mem_union_right X.1 hv)
    have hYXu : Y ≠ Xu := fun h => hnXY (by
      have h1 : Y.1 = X.1 ∪ Y.1 := congrArg Subtype.val h
      intro v hv; rw [h1]; exact Finset.mem_union_left Y.1 hv)
    have hXiXu : Xi ≠ Xu := fun h => hnXY (by
      have h1 : X.1 ∩ Y.1 = X.1 ∪ Y.1 := congrArg Subtype.val h
      intro v hv
      have : v ∈ X.1 ∩ Y.1 := h1 ▸ Finset.mem_union_left Y.1 hv
      exact (Finset.mem_inter.mp this).2)
    let eps : ℝ := min (yStar X) (yStar Y)
    have heps_pos : 0 < eps := lt_min hXpos hYpos
    let y' : ↥(dicutSets tail head) → ℝ := fun Z =>
      yStar Z - (if Z = X then eps else 0) - (if Z = Y then eps else 0) +
        (if Z = Xi then eps else 0) + (if Z = Xu then eps else 0)
    have hy'_nonneg : ∀ Z, 0 ≤ y' Z := by
      intro Z
      dsimp only [y']
      by_cases h1 : Z = X
      · subst h1
        simp only [↓reduceIte, hXY, hXXi, hXXu]
        have : eps ≤ yStar Z := min_le_left _ _
        linarith
      · by_cases h2 : Z = Y
        · subst h2
          simp only [↓reduceIte, h1, hYXi, hYXu]
          have : eps ≤ yStar Z := min_le_right _ _
          linarith
        · simp only [h1, h2, ↓reduceIte]
          have hZ := hyStar_opt.1.1 Z
          split_ifs <;> linarith
    have hy'_cap : ∀ e : E, ∑ Z : ↥(dicutSets tail head),
        (if e ∈ dicutEdges tail head Z.1 then y' Z else 0) ≤ w e := by
      intro e
      have hsum_eq : ∑ Z : ↥(dicutSets tail head),
          (if e ∈ dicutEdges tail head Z.1 then y' Z else 0) =
          ∑ Z : ↥(dicutSets tail head),
            (if e ∈ dicutEdges tail head Z.1 then yStar Z else 0) := by
        have hsplit : ∀ Z : ↥(dicutSets tail head),
            (if e ∈ dicutEdges tail head Z.1 then y' Z else 0) =
            (if e ∈ dicutEdges tail head Z.1 then yStar Z else 0) -
              (if Z = X then (if e ∈ dicutEdges tail head X.1 then eps else 0) else 0) -
              (if Z = Y then (if e ∈ dicutEdges tail head Y.1 then eps else 0) else 0) +
              (if Z = Xi then (if e ∈ dicutEdges tail head Xi.1 then eps else 0) else 0) +
              (if Z = Xu then (if e ∈ dicutEdges tail head Xu.1 then eps else 0) else 0) := by
          intro Z
          dsimp only [y']
          by_cases hZ : e ∈ dicutEdges tail head Z.1
          · simp only [hZ, ↓reduceIte]
            by_cases h1 : Z = X <;> by_cases h2 : Z = Y <;>
            by_cases h3 : Z = Xi <;> by_cases h4 : Z = Xu <;> simp_all
          · simp only [hZ, ↓reduceIte]
            by_cases h1 : Z = X <;> by_cases h2 : Z = Y <;>
            by_cases h3 : Z = Xi <;> by_cases h4 : Z = Xu <;> simp_all
        simp_rw [hsplit]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hind := dicutEdges_uncross_real tail head X.2 Y.2 e
        have hmul : eps * ((if e ∈ dicutEdges tail head X.1 then (1 : ℝ) else 0) +
            (if e ∈ dicutEdges tail head Y.1 then (1 : ℝ) else 0)) =
            eps * ((if e ∈ dicutEdges tail head Xi.1 then (1 : ℝ) else 0) +
            (if e ∈ dicutEdges tail head Xu.1 then (1 : ℝ) else 0)) := by
          exact congrArg (eps * ·) hind
        have h1 : (if e ∈ dicutEdges tail head X.1 then eps else 0) =
            eps * (if e ∈ dicutEdges tail head X.1 then (1 : ℝ) else 0) := by split_ifs <;> ring
        have h2 : (if e ∈ dicutEdges tail head Y.1 then eps else 0) =
            eps * (if e ∈ dicutEdges tail head Y.1 then (1 : ℝ) else 0) := by split_ifs <;> ring
        have h3 : (if e ∈ dicutEdges tail head Xi.1 then eps else 0) =
            eps * (if e ∈ dicutEdges tail head Xi.1 then (1 : ℝ) else 0) := by split_ifs <;> ring
        have h4 : (if e ∈ dicutEdges tail head Xu.1 then eps else 0) =
            eps * (if e ∈ dicutEdges tail head Xu.1 then (1 : ℝ) else 0) := by split_ifs <;> ring
        linarith
      rw [hsum_eq]
      exact hyStar_opt.1.2 e
    have hy'_sum : ∑ Z, y' Z = M := by
      dsimp only [y']
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith [hyStar_opt.2]
    have hy'_opt : y' ∈ Opt := ⟨⟨hy'_nonneg, hy'_cap⟩, hy'_sum⟩
    have hPhi_le : Phi y' ≤ Phi yStar := hyStar_Phi hy'_opt
    have hPhi_diff : Phi y' = Phi yStar +
        eps * (((X.1 ∩ Y.1).card : ℝ) ^ 2 + ((X.1 ∪ Y.1).card : ℝ) ^ 2 -
          (X.1.card : ℝ) ^ 2 - (Y.1.card : ℝ) ^ 2) := by
      dsimp only [Phi, y']
      have hterm : ∀ Z : ↥(dicutSets tail head),
          (yStar Z - (if Z = X then eps else 0) - (if Z = Y then eps else 0) +
            (if Z = Xi then eps else 0) + (if Z = Xu then eps else 0)) * ((Z.1.card : ℝ) ^ 2) =
          yStar Z * ((Z.1.card : ℝ) ^ 2) -
            (if Z = X then eps * ((X.1.card : ℝ) ^ 2) else 0) -
            (if Z = Y then eps * ((Y.1.card : ℝ) ^ 2) else 0) +
            (if Z = Xi then eps * ((Xi.1.card : ℝ) ^ 2) else 0) +
            (if Z = Xu then eps * ((Xu.1.card : ℝ) ^ 2) else 0) := by
        intro Z
        by_cases h1 : Z = X <;> by_cases h2 : Z = Y <;>
        by_cases h3 : Z = Xi <;> by_cases h4 : Z = Xu <;> simp_all <;> ring
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [Xi, Xu]
      ring
    rw [card_sq_uncross_real X.1 Y.1] at hPhi_diff
    have hs1 : 0 < ((X.1 \ Y.1).card : ℝ) := by
      have hne1 : (X.1 \ Y.1).Nonempty := Finset.sdiff_nonempty.mpr hnXY
      exact_mod_cast Finset.card_pos.mpr hne1
    have hs2 : 0 < ((Y.1 \ X.1).card : ℝ) := by
      have hne2 : (Y.1 \ X.1).Nonempty := Finset.sdiff_nonempty.mpr hnYX
      exact_mod_cast Finset.card_pos.mpr hne2
    have hpos_gain : 0 < eps * (2 * ((X.1 \ Y.1).card : ℝ) * ((Y.1 \ X.1).card : ℝ)) := by
      positivity
    linarith

/-! ### Threshold rounding and sorted weighted sums -/

private noncomputable def roundAt (α x : ℝ) : ℤ :=
  ⌊x⌋ + if α ≤ Int.fract x then 1 else 0

private lemma roundAt_mono (α : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    roundAt α x ≤ roundAt α y := by
  dsimp only [roundAt]
  have hfl : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy
  rcases lt_or_eq_of_le hfl with hlt | heq
  · split_ifs <;> omega
  · have hfr : Int.fract x ≤ Int.fract y := by
      simp only [Int.fract, heq]
      linarith
    split_ifs with h1 h2
    · omega
    · exact False.elim (h2 (le_trans h1 hfr))
    · omega
    · omega

private lemma roundAt_add_int (α x : ℝ) (c : ℤ) :
    roundAt α (x + (c : ℝ)) = roundAt α x + c := by
  dsimp only [roundAt]
  rw [Int.floor_add_intCast, Int.fract_add_intCast]
  ring

private lemma roundAt_sub_le_int (α : ℝ) {x y : ℝ} {c : ℤ} (h : y - x ≤ (c : ℝ)) :
    roundAt α y - roundAt α x ≤ c := by
  have h1 : roundAt α y ≤ roundAt α (x + (c : ℝ)) := roundAt_mono α (by linarith)
  rw [roundAt_add_int] at h1
  linarith

private def weightedSum (g : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (b - a) * g b + weightedSum g (b :: t)

private lemma weightedSum_const (c : ℝ) :
    ∀ (l : List ℝ) (hne : l ≠ []),
      weightedSum (fun _ => c) l = (l.getLast hne - l.head hne) * c
  | [], hne => False.elim (hne rfl)
  | [a], _ => by simp [weightedSum]
  | a :: b :: t, _ => by
      have ih := weightedSum_const c (b :: t) (List.cons_ne_nil _ _)
      simp only [weightedSum, List.head_cons, List.getLast_cons (List.cons_ne_nil b t)] at ih ⊢
      linarith

private lemma weightedSum_add (g1 g2 : ℝ → ℝ) :
    ∀ l : List ℝ, weightedSum (fun β => g1 β + g2 β) l = weightedSum g1 l + weightedSum g2 l
  | [] => by simp [weightedSum]
  | [_] => by simp [weightedSum]
  | a :: b :: t => by
      simp only [weightedSum, weightedSum_add g1 g2 (b :: t)]
      ring

private lemma weightedSum_sub (g1 g2 : ℝ → ℝ) :
    ∀ l : List ℝ, weightedSum (fun β => g1 β - g2 β) l = weightedSum g1 l - weightedSum g2 l
  | [] => by simp [weightedSum]
  | [_] => by simp [weightedSum]
  | a :: b :: t => by
      simp only [weightedSum, weightedSum_sub g1 g2 (b :: t)]
      ring

private lemma weightedSum_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (l : List ℝ) :
    weightedSum (fun β => ∑ i ∈ s, g i β) l = ∑ i ∈ s, weightedSum (g i) l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hzero : ∀ l : List ℝ, weightedSum (fun _ => 0) l = 0 := by
        intro l
        cases l with
        | nil => rfl
        | cons a t =>
            rw [weightedSum_const 0 (a :: t) (List.cons_ne_nil _ _)]
            ring
      simpa using hzero l
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [weightedSum_add, ih]

private lemma weightedSum_indicator_le_zero (x : ℝ) :
    ∀ l : List ℝ, (∀ β ∈ l, x < β) →
      weightedSum (fun β => if β ≤ x then (1 : ℝ) else 0) l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, h => by
      have hb : x < b := h b (by simp)
      have hnot : ¬ b ≤ x := not_le.mpr hb
      have ht : ∀ β ∈ b :: t, x < β := fun β hβ => h β (by simp [hβ])
      simp [weightedSum, hnot, weightedSum_indicator_le_zero x (b :: t) ht]

private lemma weightedSum_indicator_le (x : ℝ) :
    ∀ (l : List ℝ) (hne : l ≠ []), l.Pairwise (· < ·) → x ∈ l →
      weightedSum (fun β => if β ≤ x then (1 : ℝ) else 0) l = x - l.head hne
  | [], hne, _, _ => False.elim (hne rfl)
  | [a], _, _, hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      simp [weightedSum]
  | a :: b :: t, _, hpw, hx => by
      have hpw1 := List.pairwise_cons.mp hpw
      rcases List.mem_cons.mp hx with rfl | hxt
      · have hgt : ∀ β ∈ b :: t, x < β := hpw1.1
        have hnot : ¬ b ≤ x := not_le.mpr (hgt b (by simp))
        have hrest := weightedSum_indicator_le_zero x (b :: t) hgt
        simp [weightedSum, hnot, hrest]
      · have hbx : b ≤ x := by
          rcases List.mem_cons.mp hxt with rfl | hmem
          · exact le_refl _
          · exact le_of_lt ((List.pairwise_cons.mp hpw1.2).1 x hmem)
        have ih := weightedSum_indicator_le x (b :: t) (List.cons_ne_nil _ _) hpw1.2 hxt
        simp only [weightedSum, hbx, ↓reduceIte, List.head_cons] at ih ⊢
        linarith

private lemma weightedSum_roundAt (x : ℝ) (l : List ℝ) (hne : l ≠ [])
    (hpw : l.Pairwise (· < ·)) (hhead : l.head hne = 0) (hlast : l.getLast hne = 1)
    (hmem : Int.fract x ∈ l) :
    weightedSum (fun β => (roundAt β x : ℝ)) l = x := by
  have hfun : (fun β => (roundAt β x : ℝ)) =
      fun β => (⌊x⌋ : ℝ) + (if β ≤ Int.fract x then (1 : ℝ) else 0) := by
    funext β
    dsimp only [roundAt]
    split_ifs <;> push_cast <;> ring
  rw [hfun, weightedSum_add, weightedSum_const (⌊x⌋ : ℝ) l hne,
    weightedSum_indicator_le (Int.fract x) l hne hpw hmem, hhead, hlast]
  have hfr : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
  linarith

private lemma weightedSum_lt_of_forall_lt (g : ℝ → ℝ) (M : ℝ) :
    ∀ (l : List ℝ) (hne : l ≠ []), l.Pairwise (· < ·) →
      l.head hne < l.getLast hne →
      (∀ β ∈ l.tail, g β < M) →
      weightedSum g l < (l.getLast hne - l.head hne) * M
  | [], hne, _, _, _ => False.elim (hne rfl)
  | [a], _, _, hlt, _ => by
      simp at hlt
  | [a, b], _, _, hlt, hbound => by
      have hab : a < b := by simpa using hlt
      have hb : g b < M := hbound b (by simp)
      simp only [weightedSum, List.head_cons, List.getLast_cons (List.cons_ne_nil b []),
        List.getLast_singleton, add_zero]
      nlinarith
  | a :: b :: c :: t, _, hpw, _, hbound => by
      have hpw1 := List.pairwise_cons.mp hpw
      have hpw2 := List.pairwise_cons.mp hpw1.2
      have hab : a < b := hpw1.1 b (by simp)
      have hb : g b < M := hbound b (by simp)
      have hbc_last : b < (b :: c :: t).getLast (List.cons_ne_nil _ _) := by
        have hmem_last : (c :: t).getLast (List.cons_ne_nil _ _) ∈ c :: t :=
          List.getLast_mem (List.cons_ne_nil _ _)
        simpa [List.getLast_cons (List.cons_ne_nil c t)] using hpw2.1 _ hmem_last
      have htail : ∀ β ∈ (b :: c :: t).tail, g β < M := fun β hβ =>
        hbound β (List.mem_cons_of_mem b hβ)
      have ih := weightedSum_lt_of_forall_lt g M (b :: c :: t) (List.cons_ne_nil _ _)
        hpw1.2 hbc_last htail
      simp only [weightedSum, List.head_cons,
        List.getLast_cons (List.cons_ne_nil b (c :: t))] at ih ⊢
      nlinarith

/-! ### Laminar tree potential and dual integrality -/

private def flipSet {V : Type} [Fintype V] [DecidableEq V] (r : V) (X : Finset V) : Finset V :=
  if r ∈ X then Xᶜ else X

private lemma flipSet_not_mem {V : Type} [Fintype V] [DecidableEq V] (r : V) (X : Finset V) :
    r ∉ flipSet r X := by
  dsimp only [flipSet]
  split_ifs with h
  · simp [h]
  · exact h

private lemma flipSet_nonempty {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (r : V) {X : Finset V} (hX : X ∈ dicutSets tail head) :
    (flipSet r X).Nonempty := by
  rw [mem_dicutSets] at hX
  rcases hX.2 with ⟨e, he⟩
  rw [mem_dicutEdges] at he
  dsimp only [flipSet]
  split_ifs
  · exact ⟨head e, Finset.mem_compl.mpr he.2⟩
  · exact ⟨tail e, he.1⟩

private lemma flipSet_inj {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (r : V) {X Y : Finset V}
    (hX : X ∈ dicutSets tail head) (hY : Y ∈ dicutSets tail head)
    (heq : flipSet r X = flipSet r Y) : X = Y := by
  dsimp only [flipSet] at heq
  split_ifs at heq with hrX hrY
  · exact compl_injective heq
  · rw [mem_dicutSets] at hX hY
    rcases hX.2 with ⟨e, he⟩
    rw [mem_dicutEdges] at he
    have htY : tail e ∉ Y := by
      rw [← heq, Finset.mem_compl]
      exact not_not.mpr he.1
    have hhY : head e ∈ Y := by
      rw [← heq, Finset.mem_compl]
      exact he.2
    exact False.elim (hY.1 e ⟨htY, hhY⟩)
  · rw [mem_dicutSets] at hX hY
    rcases hY.2 with ⟨e, he⟩
    rw [mem_dicutEdges] at he
    have htX : tail e ∉ X := by
      rw [heq, Finset.mem_compl]
      exact not_not.mpr he.1
    have hhX : head e ∈ X := by
      rw [heq, Finset.mem_compl]
      exact he.2
    exact False.elim (hX.1 e ⟨htX, hhX⟩)
  · exact heq

private lemma flipSet_laminar {V : Type} [Fintype V] [DecidableEq V] (r : V) {X Y : Finset V}
    (hcf : X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y ∨ X ∪ Y = Finset.univ) :
    flipSet r X ⊆ flipSet r Y ∨ flipSet r Y ⊆ flipSet r X ∨ Disjoint (flipSet r X) (flipSet r Y) := by
  dsimp only [flipSet]
  by_cases hrX : r ∈ X <;> by_cases hrY : r ∈ Y
  · simp only [hrX, hrY, ↓reduceIte]
    rcases hcf with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl (Finset.compl_subset_compl.mpr h1))
    · exact Or.inl (Finset.compl_subset_compl.mpr h2)
    · exact False.elim (Finset.disjoint_left.mp h3 hrX hrY)
    · right; right
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hmem : v ∈ X ∪ Y := h4 ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hmem with hX | hY
      · exact (Finset.mem_compl.mp hv1) hX
      · exact (Finset.mem_compl.mp hv2) hY
  · simp only [hrX, hrY, ↓reduceIte]
    rcases hcf with h1 | h2 | h3 | h4
    · exact False.elim (hrY (h1 hrX))
    · right; right
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_compl.mp hv1) (h2 hv2)
    · right; left
      intro v hv
      exact Finset.mem_compl.mpr (Finset.disjoint_right.mp h3 hv)
    · left
      intro v hv
      have hmem : v ∈ X ∪ Y := h4 ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hmem with hX | hY
      · exact False.elim ((Finset.mem_compl.mp hv) hX)
      · exact hY
  · simp only [hrX, hrY, ↓reduceIte]
    rcases hcf with h1 | h2 | h3 | h4
    · right; right
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_compl.mp hv2) (h1 hv1)
    · exact False.elim (hrX (h2 hrY))
    · left
      intro v hv
      exact Finset.mem_compl.mpr (Finset.disjoint_left.mp h3 hv)
    · right; left
      intro v hv
      have hmem : v ∈ X ∪ Y := h4 ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hmem with hX | hY
      · exact hX
      · exact False.elim ((Finset.mem_compl.mp hv) hY)
  · simp only [hrX, hrY, ↓reduceIte]
    rcases hcf with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
    · have : r ∈ X ∪ Y := h4 ▸ Finset.mem_univ r
      rcases Finset.mem_union.mp this with hX | hY
      · exact False.elim (hrX hX)
      · exact False.elim (hrY hY)

private lemma dual_exists_int_max {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V)
    (hconn : (OMA.S_arxiv_1909_08373.underlying tail head).Connected)
    (w : E → ℕ) :
    ∃ yInt : ↥(dicutSets tail head) → ℕ,
      (∀ e : E, ∑ X : ↥(dicutSets tail head),
        (if e ∈ dicutEdges tail head X.1 then yInt X else 0) ≤ w e) ∧
      (∀ y ∈ DualFeasible tail head (fun e => (w e : ℝ)),
        ∑ X, y X ≤ ((∑ X, yInt X : ℕ) : ℝ)) := by
  let wR : E → ℝ := fun e => (w e : ℝ)
  have hwR : ∀ e, 0 ≤ wR e := fun e => Nat.cast_nonneg _
  obtain ⟨yStar, hyStar_feas, hyStar_max, hcf⟩ :=
    dualFeasible_exists_crossFree_max tail head hconn hwR
  let r : V := hconn.nonempty.some
  let F : Finset ↥(dicutSets tail head) := Finset.univ.filter (fun X => 0 < yStar X)
  have hyStar_eq_F : ∑ X : ↥(dicutSets tail head), yStar X = ∑ X ∈ F, yStar X := by
    symm
    refine Finset.sum_subset (Finset.subset_univ F) (fun X _ hXF => ?_)
    have hnot : ¬ 0 < yStar X := by simpa [F] using hXF
    exact le_antisymm (not_lt.mp hnot) (hyStar_feas.1 X)
  let S : ↥(dicutSets tail head) → Finset V := fun X => flipSet r X.1
  let L : Finset (Finset V) := insert Finset.univ (F.image S)
  have hL_lam : ∀ A ∈ L, ∀ B ∈ L, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
    intro A hA B hB
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · exact Or.inr (Or.inl (Finset.subset_univ B))
    · rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact Or.inl (Finset.subset_univ A)
      · rcases Finset.mem_image.mp hA' with ⟨X, hXF, rfl⟩
        rcases Finset.mem_image.mp hB' with ⟨Y, hYF, rfl⟩
        have hXp : 0 < yStar X := (Finset.mem_filter.mp hXF).2
        have hYp : 0 < yStar Y := (Finset.mem_filter.mp hYF).2
        exact flipSet_laminar r (hcf X Y hXp hYp)
  have hS_ne_univ : ∀ X : ↥(dicutSets tail head), S X ≠ Finset.univ := by
    intro X h
    have : r ∈ S X := h ▸ Finset.mem_univ r
    exact flipSet_not_mem r X.1 this
  have hS_inj : ∀ X ∈ F, ∀ Y ∈ F, S X = S Y → X = Y := by
    intro X _ Y _ h
    exact Subtype.ext (flipSet_inj tail head r X.2 Y.2 h)
  -- Parent of any strict subset in L (unique minimum strict superset in L)
  have hex_par : ∀ A : Finset V, A ∈ L → A ≠ Finset.univ →
      ∃ P ∈ L, A ⊂ P ∧ ∀ B ∈ L, A ⊂ B → P ⊆ B := by
    intro A hAL hAne
    let C := L.filter (fun B => A ⊂ B)
    have hCne : C.Nonempty := by
      refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ?_⟩⟩
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A, hAne⟩
    obtain ⟨P, hPC, hPmin⟩ := C.exists_min_image Finset.card hCne
    have hPL : P ∈ L := (Finset.mem_filter.mp hPC).1
    have hAP : A ⊂ P := (Finset.mem_filter.mp hPC).2
    refine ⟨P, hPL, hAP, ?_⟩
    intro B hBL hAB
    have hAne_set : A.Nonempty := by
      rcases Finset.mem_insert.mp hAL with rfl | hA'
      · exact False.elim (hAne rfl)
      · rcases Finset.mem_image.mp hA' with ⟨X, _, rfl⟩
        exact flipSet_nonempty tail head r X.2
    rcases hL_lam P hPL B hBL with hPB | hBP | hdisj
    · exact hPB
    · have hcard : P.card ≤ B.card := hPmin B (Finset.mem_filter.mpr ⟨hBL, hAB⟩)
      have heq : B = P := Finset.eq_of_subset_of_card_le hBP hcard
      rw [heq]
    · rcases hAne_set with ⟨v, hvA⟩
      exact False.elim (Finset.disjoint_left.mp hdisj (hAP.1 hvA) (hAB.1 hvA))
  let par : Finset V → Finset V := fun A =>
    if h : A ∈ L ∧ A ≠ Finset.univ then (hex_par A h.1 h.2).choose else Finset.univ
  have hpar_spec : ∀ A ∈ L, A ≠ Finset.univ →
      par A ∈ L ∧ A ⊂ par A ∧ ∀ B ∈ L, A ⊂ B → par A ⊆ B := by
    intro A hAL hAne
    dsimp only [par]
    rw [dif_pos ⟨hAL, hAne⟩]
    exact (hex_par A hAL hAne).choose_spec
  -- Projection of each vertex to the smallest set in L containing it
  have hex_proj : ∀ v : V, ∃ P ∈ L, v ∈ P ∧ ∀ B ∈ L, v ∈ B → P ⊆ B := by
    intro v
    let C := L.filter (fun B => v ∈ B)
    have hCne : C.Nonempty :=
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_univ v⟩⟩
    obtain ⟨P, hPC, hPmin⟩ := C.exists_min_image Finset.card hCne
    have hPL : P ∈ L := (Finset.mem_filter.mp hPC).1
    have hvP : v ∈ P := (Finset.mem_filter.mp hPC).2
    refine ⟨P, hPL, hvP, ?_⟩
    intro B hBL hvB
    rcases hL_lam P hPL B hBL with hPB | hBP | hdisj
    · exact hPB
    · have hcard : P.card ≤ B.card := hPmin B (Finset.mem_filter.mpr ⟨hBL, hvB⟩)
      have heq : B = P := Finset.eq_of_subset_of_card_le hBP hcard
      rw [heq]
    · exact False.elim (Finset.disjoint_left.mp hdisj hvP hvB)
  let proj : V → Finset V := fun v => (hex_proj v).choose
  have hproj_mem_L : ∀ v : V, proj v ∈ L := fun v => (hex_proj v).choose_spec.1
  have hproj_iff : ∀ (v : V) (Z : ↥(dicutSets tail head)), Z ∈ F →
      (proj v ⊆ S Z ↔ v ∈ S Z) := by
    intro v Z hZF
    have hspec := (hex_proj v).choose_spec
    constructor
    · intro hsub
      exact hsub hspec.2.1
    · intro hv
      exact hspec.2.2 (S Z) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem S hZF)) hv
  -- Ancestor splitting for S X
  have hanc_split : ∀ X ∈ F, ∀ Z ∈ F,
      (S X ⊆ S Z ↔ Z = X ∨ par (S X) ⊆ S Z) := by
    intro X hXF Z hZF
    have hSXL : S X ∈ L := Finset.mem_insert_of_mem (Finset.mem_image_of_mem S hXF)
    have hSZL : S Z ∈ L := Finset.mem_insert_of_mem (Finset.mem_image_of_mem S hZF)
    have hps := hpar_spec (S X) hSXL (hS_ne_univ X)
    constructor
    · intro hsub
      by_cases heq : S X = S Z
      · left; exact (hS_inj X hXF Z hZF heq).symm
      · right
        exact hps.2.2 (S Z) hSZL (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)
    · rintro (rfl | hsub)
      · exact Finset.Subset.refl _
      · exact Finset.Subset.trans hps.2.1.1 hsub
  have hpar_not_sub : ∀ X ∈ F, ¬ par (S X) ⊆ S X := by
    intro X hXF hsub
    have hSXL : S X ∈ L := Finset.mem_insert_of_mem (Finset.mem_image_of_mem S hXF)
    have hps := hpar_spec (S X) hSXL (hS_ne_univ X)
    exact hps.2.1.2 hsub
  -- Real potential pi on L
  let pi : Finset V → ℝ := fun A =>
    ∑ Z ∈ F, (if A ⊆ S Z then (if r ∈ Z.1 then yStar Z else -yStar Z) else 0)
  have hpi_step : ∀ X ∈ F,
      pi (S X) - pi (par (S X)) = (if r ∈ X.1 then yStar X else -yStar X) := by
    intro X hXF
    have hdiff : ∀ Z ∈ F,
        (if S X ⊆ S Z then (if r ∈ Z.1 then yStar Z else -yStar Z) else 0) -
          (if par (S X) ⊆ S Z then (if r ∈ Z.1 then yStar Z else -yStar Z) else 0) =
        if Z = X then (if r ∈ X.1 then yStar X else -yStar X) else 0 := by
      intro Z hZF
      by_cases hZX : Z = X
      · subst hZX
        simp [hpar_not_sub Z hZF]
      · have hiff : S X ⊆ S Z ↔ par (S X) ⊆ S Z := by
          rw [hanc_split X hXF Z hZF]
          simp [hZX]
        simp [hZX, hiff]
    dsimp only [pi]
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ Z ∈ F, ((if S X ⊆ S Z then (if r ∈ Z.1 then yStar Z else -yStar Z) else 0) -
          (if par (S X) ⊆ S Z then (if r ∈ Z.1 then yStar Z else -yStar Z) else 0))
          = ∑ Z ∈ F, (if Z = X then (if r ∈ X.1 then yStar X else -yStar X) else 0) :=
        Finset.sum_congr rfl hdiff
      _ = if r ∈ X.1 then yStar X else -yStar X := by
        simp [hXF]
  -- General telescoping identity on L for any potential f : Finset V -> ℝ
  have htele : ∀ (f : Finset V → ℝ) (A : Finset V), A ∈ L →
      ∑ Z ∈ F, (if A ⊆ S Z then
        (if r ∈ Z.1 then f (S Z) - f (par (S Z)) else -(f (par (S Z)) - f (S Z))) else 0) =
      f A - f Finset.univ := by
    intro f
    suffices h : ∀ (k : ℕ) (A : Finset V), A ∈ L → Fintype.card V - A.card ≤ k →
        ∑ Z ∈ F, (if A ⊆ S Z then
          (if r ∈ Z.1 then f (S Z) - f (par (S Z)) else -(f (par (S Z)) - f (S Z))) else 0) =
        f A - f Finset.univ by
      intro A hAL
      exact h (Fintype.card V) A hAL (Nat.sub_le _ _)
    intro k
    induction k with
    | zero =>
        intro A hAL hcard
        have hAu : A = Finset.univ := by
          have hle : Fintype.card V ≤ A.card := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hcard)
          exact Finset.eq_univ_of_card A (le_antisymm (Finset.card_le_univ A) hle)
        subst hAu
        have hzero : ∀ Z ∈ F, ¬ Finset.univ ⊆ S Z := by
          intro Z _ hsub
          exact flipSet_not_mem r Z.1 (hsub (Finset.mem_univ r))
        rw [Finset.sum_eq_zero (fun Z hZF => by simp [hzero Z hZF])]
        ring
    | succ k ih =>
        intro A hAL hcard
        by_cases hAu : A = Finset.univ
        · subst hAu
          have hzero : ∀ Z ∈ F, ¬ Finset.univ ⊆ S Z := by
            intro Z _ hsub
            exact flipSet_not_mem r Z.1 (hsub (Finset.mem_univ r))
          rw [Finset.sum_eq_zero (fun Z hZF => by simp [hzero Z hZF])]
          ring
        · rcases Finset.mem_insert.mp hAL with h1 | h2
          · exact False.elim (hAu h1)
          · rcases Finset.mem_image.mp h2 with ⟨X, hXF, rfl⟩
            have hps := hpar_spec (S X) hAL hAu
            have hlt : (S X).card < (par (S X)).card := Finset.card_lt_card hps.2.1
            have hcard' : Fintype.card V - (par (S X)).card ≤ k := by omega
            have hih := ih (par (S X)) hps.1 hcard'
            have hstep : ∀ Z ∈ F,
                (if S X ⊆ S Z then
                  (if r ∈ Z.1 then f (S Z) - f (par (S Z)) else -(f (par (S Z)) - f (S Z))) else 0) =
                (if par (S X) ⊆ S Z then
                  (if r ∈ Z.1 then f (S Z) - f (par (S Z)) else -(f (par (S Z)) - f (S Z))) else 0) +
                (if Z = X then f (S X) - f (par (S X)) else 0) := by
              intro Z hZF
              by_cases hZX : Z = X
              · subst hZX
                simp only [Finset.Subset.refl, ↓reduceIte, hpar_not_sub Z hZF, zero_add]
                split_ifs <;> ring
              · have hiff : S X ⊆ S Z ↔ par (S X) ⊆ S Z := by
                  rw [hanc_split X hXF Z hZF]
                  simp [hZX]
                simp [hZX, hiff]
            calc
              ∑ Z ∈ F, (if S X ⊆ S Z then
                  (if r ∈ Z.1 then f (S Z) - f (par (S Z)) else -(f (par (S Z)) - f (S Z))) else 0)
                  = ∑ Z ∈ F, ((if par (S X) ⊆ S Z then
                      (if r ∈ Z.1 then f (S Z) - f (par (S Z))
                        else -(f (par (S Z)) - f (S Z))) else 0) +
                      (if Z = X then f (S X) - f (par (S X)) else 0)) :=
                Finset.sum_congr rfl hstep
              _ = (f (par (S X)) - f Finset.univ) + (f (S X) - f (par (S X))) := by
                rw [Finset.sum_add_distrib, hih]
                simp [hXF]
              _ = f (S X) - f Finset.univ := by ring
  -- Edge telescoping identity for any potential f : Finset V -> ℝ
  have hedge_tele : ∀ (f : Finset V → ℝ) (e : E),
      ∑ Z ∈ F, (if e ∈ dicutEdges tail head Z.1 then
        (if r ∈ Z.1 then f (S Z) - f (par (S Z)) else f (par (S Z)) - f (S Z)) else 0) =
      f (proj (head e)) - f (proj (tail e)) := by
    intro f e
    have h1 := htele f (proj (head e)) (hproj_mem_L (head e))
    have h2 := htele f (proj (tail e)) (hproj_mem_L (tail e))
    have hsub : f (proj (head e)) - f (proj (tail e)) =
        (f (proj (head e)) - f Finset.univ) - (f (proj (tail e)) - f Finset.univ) := by ring
    rw [hsub, ← h1, ← h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun Z hZF => ?_)
    simp only [hproj_iff (head e) Z hZF, hproj_iff (tail e) Z hZF]
    have hZin := ((mem_dicutSets tail head Z.1).mp Z.2).1 e
    dsimp only [S, flipSet]
    by_cases hrZ : r ∈ Z.1 <;>
    by_cases ht : tail e ∈ Z.1 <;>
    by_cases hh : head e ∈ Z.1 <;>
    simp [mem_dicutEdges, hrZ, ht, hh] at hZin ⊢
  -- Edge bound for pi itself
  have hpi_edge_le : ∀ e : E, pi (proj (head e)) - pi (proj (tail e)) ≤ wR e := by
    intro e
    have h1 := hedge_tele pi e
    have h2 : ∑ Z ∈ F, (if e ∈ dicutEdges tail head Z.1 then
        (if r ∈ Z.1 then pi (S Z) - pi (par (S Z)) else pi (par (S Z)) - pi (S Z)) else 0) =
        ∑ Z ∈ F, (if e ∈ dicutEdges tail head Z.1 then yStar Z else 0) := by
      refine Finset.sum_congr rfl (fun Z hZF => ?_)
      have hs := hpi_step Z hZF
      split_ifs at hs ⊢ <;> linarith
    rw [← h1, h2]
    calc
      ∑ Z ∈ F, (if e ∈ dicutEdges tail head Z.1 then yStar Z else 0)
          ≤ ∑ Z : ↥(dicutSets tail head),
              (if e ∈ dicutEdges tail head Z.1 then yStar Z else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) (fun Z _ _ => ?_)
        split_ifs
        · exact hyStar_feas.1 Z
        · exact le_refl 0
      _ ≤ wR e := hyStar_feas.2 e
  -- Build threshold list from fractional parts of pi on L
  let pts : Finset ℝ := insert (0 : ℝ) (insert (1 : ℝ) (L.image (fun A => Int.fract (pi A))))
  let l : List ℝ := pts.sort
  have hl_pw_le : l.Pairwise (· ≤ ·) := pts.pairwise_sort (· ≤ ·)
  have hl_nodup : l.Nodup := pts.sort_nodup (· ≤ ·)
  have hl_pw_lt : l.Pairwise (· < ·) := by
    exact List.Pairwise.imp_of_mem (fun {a b} _ _ hle => hle) (by
      have h := List.Pairwise.and hl_pw_le hl_nodup
      exact h.imp (fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne))
  have h0_mem : (0 : ℝ) ∈ l := (Finset.mem_sort _).mpr (Finset.mem_insert_self 0 _)
  have h1_mem : (1 : ℝ) ∈ l :=
    (Finset.mem_sort _).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _))
  have hl_ne : l ≠ [] := List.ne_nil_of_mem h0_mem
  have hpts_bounds : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rw [Finset.mem_sort] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact ⟨le_refl 0, zero_le_one⟩
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact ⟨zero_le_one, le_refl 1⟩
      · rcases Finset.mem_image.mp hx2 with ⟨A, _, rfl⟩
        exact ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩
  have hl_head : l.head hl_ne = 0 := by
    have hge : 0 ≤ l.head hl_ne := (hpts_bounds _ (List.head_mem hl_ne)).1
    have hhead_le : ∀ (m : List ℝ) (hm : m ≠ []), m.Pairwise (· ≤ ·) → (0 : ℝ) ∈ m →
        m.head hm ≤ 0 := by
      intro m
      cases m with
      | nil => intro hm; exact False.elim (hm rfl)
      | cons a t =>
          intro _ hpw hmem
          rcases List.mem_cons.mp hmem with rfl | ht
          · exact le_refl _
          · exact (List.pairwise_cons.mp hpw).1 0 ht
    exact le_antisymm (hhead_le l hl_ne hl_pw_le h0_mem) hge
  have hl_last : l.getLast hl_ne = 1 := by
    have hle : l.getLast hl_ne ≤ 1 := (hpts_bounds _ (List.getLast_mem hl_ne)).2
    have hge : 1 ≤ l.getLast hl_ne := by
      have hlast_ge : ∀ (m : List ℝ) (hm : m ≠ []), m.Pairwise (· ≤ ·) →
          ∀ x ∈ m, x ≤ m.getLast hm := by
        intro m
        induction m with
        | nil => intro hm; exact False.elim (hm rfl)
        | cons a t ih =>
            intro _ hpw x hx
            cases t with
            | nil =>
                simp only [List.mem_singleton] at hx
                subst hx
                simp
            | cons b u =>
                rw [List.getLast_cons (List.cons_ne_nil b u)]
                rcases List.mem_cons.mp hx with rfl | hmem
                · exact (List.pairwise_cons.mp hpw).1 _ (List.getLast_mem (List.cons_ne_nil b u))
                · exact ih (List.cons_ne_nil b u) (List.pairwise_cons.mp hpw).2 x hmem
      exact hlast_ge l hl_ne hl_pw_le 1 h1_mem
    exact le_antisymm hle hge
  -- Rounded objective as a function of threshold beta
  let yAtZ : ℝ → ↥(dicutSets tail head) → ℤ := fun β Z =>
    if Z ∈ F then
      if r ∈ Z.1 then roundAt β (pi (S Z)) - roundAt β (pi (par (S Z)))
      else roundAt β (pi (par (S Z))) - roundAt β (pi (S Z))
    else 0
  let objAt : ℝ → ℝ := fun β => ∑ Z ∈ F, (yAtZ β Z : ℝ)
  have hweighted_obj : weightedSum objAt l = ∑ Z ∈ F, yStar Z := by
    dsimp only [objAt]
    rw [weightedSum_finset_sum]
    refine Finset.sum_congr rfl (fun Z hZF => ?_)
    have hSZL : S Z ∈ L := Finset.mem_insert_of_mem (Finset.mem_image_of_mem S hZF)
    have hparL : par (S Z) ∈ L := (hpar_spec (S Z) hSZL (hS_ne_univ Z)).1
    have hmemSZ : Int.fract (pi (S Z)) ∈ l := (Finset.mem_sort _).mpr
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hSZL)))
    have hmemPar : Int.fract (pi (par (S Z))) ∈ l := (Finset.mem_sort _).mpr
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hparL)))
    have h1 := weightedSum_roundAt (pi (S Z)) l hl_ne hl_pw_lt hl_head hl_last hmemSZ
    have h2 := weightedSum_roundAt (pi (par (S Z))) l hl_ne hl_pw_lt hl_head hl_last hmemPar
    have hstep := hpi_step Z hZF
    by_cases hrZ : r ∈ Z.1
    · have hfn : (fun β => (yAtZ β Z : ℝ)) =
          fun β => (roundAt β (pi (S Z)) : ℝ) - (roundAt β (pi (par (S Z))) : ℝ) := by
        funext β
        simp [yAtZ, hZF, hrZ]
      rw [hfn, weightedSum_sub, h1, h2]
      simp only [hrZ, ↓reduceIte] at hstep
      exact hstep
    · have hfn : (fun β => (yAtZ β Z : ℝ)) =
          fun β => (roundAt β (pi (par (S Z))) : ℝ) - (roundAt β (pi (S Z)) : ℝ) := by
        funext β
        simp [yAtZ, hZF, hrZ]
      rw [hfn, weightedSum_sub, h2, h1]
      simp only [hrZ, ↓reduceIte] at hstep
      linarith
  -- Pick a threshold beta with objAt beta >= sum_F yStar
  have hex_beta : ∃ β : ℝ, ∑ Z ∈ F, yStar Z ≤ objAt β := by
    by_contra h
    have hlt_all : ∀ β ∈ l.tail, objAt β < ∑ Z ∈ F, yStar Z := fun β _ =>
      not_le.mp (fun hge => h ⟨β, hge⟩)
    have hlt := weightedSum_lt_of_forall_lt objAt (∑ Z ∈ F, yStar Z) l hl_ne hl_pw_lt
      (by rw [hl_head, hl_last]; norm_num) hlt_all
    rw [hweighted_obj, hl_head, hl_last] at hlt
    linarith
  obtain ⟨β, hβ_ge⟩ := hex_beta
  -- Show yAtZ beta is nonnegative and satisfies all edge capacities
  have hyZ_nonneg : ∀ Z : ↥(dicutSets tail head), 0 ≤ yAtZ β Z := by
    intro Z
    dsimp only [yAtZ]
    split_ifs with hZF hrZ
    · have hstep := hpi_step Z hZF
      simp only [hrZ, ↓reduceIte] at hstep
      have hpos : 0 < yStar Z := (Finset.mem_filter.mp hZF).2
      have hle : pi (par (S Z)) ≤ pi (S Z) := by linarith
      have hmono := roundAt_mono β hle
      linarith
    · have hstep := hpi_step Z hZF
      simp only [hrZ, ↓reduceIte] at hstep
      have hpos : 0 < yStar Z := (Finset.mem_filter.mp hZF).2
      have hle : pi (S Z) ≤ pi (par (S Z)) := by linarith
      have hmono := roundAt_mono β hle
      linarith
    · exact le_refl 0
  let yInt : ↥(dicutSets tail head) → ℕ := fun Z => (yAtZ β Z).toNat
  have hyInt_coe : ∀ Z : ↥(dicutSets tail head), (yInt Z : ℝ) = (yAtZ β Z : ℝ) := by
    intro Z
    dsimp only [yInt]
    have h1 : ((yAtZ β Z).toNat : ℤ) = yAtZ β Z := Int.toNat_of_nonneg (hyZ_nonneg Z)
    exact_mod_cast h1
  refine ⟨yInt, ?_, ?_⟩
  · intro e
    have hreal_le : ((∑ Z : ↥(dicutSets tail head),
        (if e ∈ dicutEdges tail head Z.1 then yInt Z else 0) : ℕ) : ℝ) ≤ (w e : ℝ) := by
      push_cast
      have hsum_F : ∑ Z : ↥(dicutSets tail head),
          (if e ∈ dicutEdges tail head Z.1 then (yInt Z : ℝ) else 0) =
          ∑ Z ∈ F, (if e ∈ dicutEdges tail head Z.1 then (yAtZ β Z : ℝ) else 0) := by
        have h1 : ∀ Z : ↥(dicutSets tail head),
            (if e ∈ dicutEdges tail head Z.1 then (yInt Z : ℝ) else 0) =
            (if e ∈ dicutEdges tail head Z.1 then (yAtZ β Z : ℝ) else 0) := by
          intro Z; split_ifs <;> [exact hyInt_coe Z; rfl]
        simp_rw [h1]
        symm
        refine Finset.sum_subset (Finset.subset_univ F) (fun Z _ hZnot => ?_)
        simp [yAtZ, hZnot]
      rw [hsum_F]
      have htele_beta := hedge_tele (fun A => (roundAt β (pi A) : ℝ)) e
      have hcongr : ∑ Z ∈ F, (if e ∈ dicutEdges tail head Z.1 then (yAtZ β Z : ℝ) else 0) =
          ∑ Z ∈ F, (if e ∈ dicutEdges tail head Z.1 then
            (if r ∈ Z.1 then (roundAt β (pi (S Z)) : ℝ) - (roundAt β (pi (par (S Z))) : ℝ)
             else (roundAt β (pi (par (S Z))) : ℝ) - (roundAt β (pi (S Z)) : ℝ)) else 0) := by
        refine Finset.sum_congr rfl (fun Z hZF => ?_)
        simp only [yAtZ, hZF, ↓reduceIte]
        split_ifs <;> push_cast <;> rfl
      rw [hcongr, htele_beta]
      have hbound := roundAt_sub_le_int β (c := (w e : ℤ)) (by
        simpa [wR] using hpi_edge_le e)
      exact_mod_cast hbound
    exact_mod_cast hreal_le
  · intro y hy
    have h1 : ∑ X, y X ≤ ∑ X ∈ F, yStar X := by
      rw [← hyStar_eq_F]
      exact hyStar_max y hy
    have h2 : objAt β ≤ ((∑ X : ↥(dicutSets tail head), yInt X : ℕ) : ℝ) := by
      push_cast
      dsimp only [objAt]
      calc
        ∑ Z ∈ F, (yAtZ β Z : ℝ) = ∑ Z ∈ F, (yInt Z : ℝ) :=
          Finset.sum_congr rfl (fun Z _ => (hyInt_coe Z).symm)
        _ ≤ ∑ Z : ↥(dicutSets tail head), (yInt Z : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
            (fun Z _ _ => Nat.cast_nonneg _)
    exact le_trans h1 (le_trans hβ_ge h2)

/-! ### Strong LP duality via Hahn-Banach separation -/

private def PrimalFeasible {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) : Set (E → ℝ) :=
  {x | (∀ e : E, 0 ≤ x e) ∧
    ∀ X : ↥(dicutSets tail head), (1 : ℝ) ≤ ∑ e ∈ dicutEdges tail head X.1, x e}

private lemma weak_duality {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (w : E → ℝ)
    {x : E → ℝ} (hx : x ∈ PrimalFeasible tail head)
    {y : ↥(dicutSets tail head) → ℝ} (hy : y ∈ DualFeasible tail head w) :
    ∑ X, y X ≤ ∑ e : E, w e * x e := by
  calc
    ∑ X : ↥(dicutSets tail head), y X
        ≤ ∑ X : ↥(dicutSets tail head),
            y X * (∑ e ∈ dicutEdges tail head X.1, x e) := by
      refine Finset.sum_le_sum (fun X _ => ?_)
      have h1 := hx.2 X
      have h2 := hy.1 X
      nlinarith
    _ = ∑ X : ↥(dicutSets tail head),
          ∑ e : E, (if e ∈ dicutEdges tail head X.1 then y X * x e else 0) := by
      refine Finset.sum_congr rfl (fun X _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext e; simp) (fun e _ => rfl)
    _ = ∑ e : E, (∑ X : ↥(dicutSets tail head),
          (if e ∈ dicutEdges tail head X.1 then y X else 0)) * x e := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun X _ => ?_)
      split_ifs <;> ring
    _ ≤ ∑ e : E, w e * x e := by
      refine Finset.sum_le_sum (fun e _ => ?_)
      exact mul_le_mul_of_nonneg_right (hy.2 e) (hx.1 e)

private lemma primal_exists_eq_dual_max {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V)
    (hconn : (OMA.S_arxiv_1909_08373.underlying tail head).Connected)
    (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    ∃ xStar ∈ PrimalFeasible tail head,
      ∃ yInt : ↥(dicutSets tail head) → ℕ,
        (∀ e : E, ∑ X : ↥(dicutSets tail head),
          (if e ∈ dicutEdges tail head X.1 then yInt X else 0) ≤ w e) ∧
        (∑ e : E, (w e : ℝ) * xStar e = ((∑ X, yInt X : ℕ) : ℝ)) ∧
        (∀ x ∈ PrimalFeasible tail head,
          ∑ e : E, (w e : ℝ) * xStar e ≤ ∑ e : E, (w e : ℝ) * x e) := by
  let wR : E → ℝ := fun e => (w e : ℝ)
  have hwpos : ∀ e : E, 0 < wR e := fun e => by
    dsimp only [wR]
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hw e))
  obtain ⟨yInt, hyInt_cap, hyInt_max⟩ := dual_exists_int_max tail head hconn w
  let M : ℝ := ((∑ X : ↥(dicutSets tail head), yInt X : ℕ) : ℝ)
  have hM_nonneg : 0 ≤ M := Nat.cast_nonneg _
  have hyInt_feas : (fun X => (yInt X : ℝ)) ∈ DualFeasible tail head wR := by
    refine ⟨fun _ => Nat.cast_nonneg _, fun e => ?_⟩
    have h := hyInt_cap e
    have hcast : ((∑ X : ↥(dicutSets tail head),
        (if e ∈ dicutEdges tail head X.1 then yInt X else 0) : ℕ) : ℝ) ≤ (w e : ℝ) := by
      exact_mod_cast h
    simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero] using hcast
  -- Step A: For every t > M, there exists x in PrimalFeasible with <w, x> <= t
  have happrox : ∀ t : ℝ, M < t →
      ∃ x ∈ PrimalFeasible tail head, ∑ e : E, wR e * x e ≤ t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_le_of_lt hM_nonneg ht
    let Delta : Set (E → ℝ) := {x | (∀ e, 0 ≤ x e) ∧ ∑ e : E, wR e * x e ≤ t}
    have hDelta_compact : IsCompact Delta := by
      have hbox : IsCompact (Set.univ.pi (fun e : E => Set.Icc (0 : ℝ) (t / wR e))) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hsub : Delta ⊆ Set.univ.pi (fun e : E => Set.Icc (0 : ℝ) (t / wR e)) := by
        intro x hx e _
        refine ⟨hx.1 e, ?_⟩
        rw [le_div_iff₀ (hwpos e)]
        have h1 : x e * wR e = wR e * x e := mul_comm _ _
        rw [h1]
        have hle := Finset.single_le_sum (f := fun f => wR f * x f)
          (fun f _ => mul_nonneg (le_of_lt (hwpos f)) (hx.1 f)) (Finset.mem_univ e)
        exact le_trans hle hx.2
      have hcl : IsClosed Delta := by
        have h1 : IsClosed {x : E → ℝ | ∀ e, 0 ≤ x e} := by
          have heq : {x : E → ℝ | ∀ e, 0 ≤ x e} = ⋂ e : E, {x | 0 ≤ x e} := by
            ext x; simp
          rw [heq]
          exact isClosed_iInter (fun e => isClosed_le continuous_const (continuous_apply e))
        have h2 : IsClosed {x : E → ℝ | ∑ e : E, wR e * x e ≤ t} :=
          isClosed_le (continuous_finsetSum Finset.univ
            (fun e _ => continuous_const.mul (continuous_apply e))) continuous_const
        exact h1.inter h2
      exact hbox.of_isClosed_subset hcl hsub
    let B : ℝ := ∑ e : E, t / wR e
    have hB_bound : ∀ x ∈ Delta, ∀ X : ↥(dicutSets tail head),
        ∑ e ∈ dicutEdges tail head X.1, x e ≤ B := by
      intro x hx X
      calc
        ∑ e ∈ dicutEdges tail head X.1, x e
            ≤ ∑ e : E, x e := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun e _ _ => hx.1 e)
        _ ≤ ∑ e : E, t / wR e := by
          refine Finset.sum_le_sum (fun e _ => ?_)
          rw [le_div_iff₀ (hwpos e), mul_comm]
          exact le_trans (Finset.single_le_sum (f := fun f => wR f * x f)
            (fun f _ => mul_nonneg (le_of_lt (hwpos f)) (hx.1 f)) (Finset.mem_univ e)) hx.2
    let Sprod : Set ((E → ℝ) × (↥(dicutSets tail head) → ℝ)) :=
      {p | p.1 ∈ Delta ∧ (∀ X, 0 ≤ p.2 X ∧ p.2 X ≤ B) ∧
        ∀ X, p.2 X ≤ ∑ e ∈ dicutEdges tail head X.1, p.1 e}
    let K : Set (↥(dicutSets tail head) → ℝ) := Prod.snd '' Sprod
    have hK_compact : IsCompact K := by
      have hbox : IsCompact (Delta ×ˢ Set.univ.pi (fun _ : ↥(dicutSets tail head) =>
          Set.Icc (0 : ℝ) B)) :=
        hDelta_compact.prod (isCompact_univ_pi (fun _ => isCompact_Icc))
      have hsub : Sprod ⊆ Delta ×ˢ Set.univ.pi (fun _ : ↥(dicutSets tail head) =>
          Set.Icc (0 : ℝ) B) := by
        intro p hp
        exact ⟨hp.1, fun X _ => hp.2.1 X⟩
      have hcl : IsClosed Sprod := by
        have h1 : IsClosed {p : (E → ℝ) × (↥(dicutSets tail head) → ℝ) | p.1 ∈ Delta} :=
          hDelta_compact.isClosed.preimage continuous_fst
        have h2 : IsClosed {p : (E → ℝ) × (↥(dicutSets tail head) → ℝ) |
            ∀ X, 0 ≤ p.2 X ∧ p.2 X ≤ B} := by
          have heq : {p : (E → ℝ) × (↥(dicutSets tail head) → ℝ) |
              ∀ X, 0 ≤ p.2 X ∧ p.2 X ≤ B} =
              ⋂ X : ↥(dicutSets tail head), {p | 0 ≤ p.2 X} ∩ {p | p.2 X ≤ B} := by
            ext p; simp
          rw [heq]
          exact isClosed_iInter (fun X =>
            (isClosed_le continuous_const ((continuous_apply X).comp continuous_snd)).inter
            (isClosed_le ((continuous_apply X).comp continuous_snd) continuous_const))
        have h3 : IsClosed {p : (E → ℝ) × (↥(dicutSets tail head) → ℝ) |
            ∀ X, p.2 X ≤ ∑ e ∈ dicutEdges tail head X.1, p.1 e} := by
          have heq : {p : (E → ℝ) × (↥(dicutSets tail head) → ℝ) |
              ∀ X, p.2 X ≤ ∑ e ∈ dicutEdges tail head X.1, p.1 e} =
              ⋂ X : ↥(dicutSets tail head),
                {p | p.2 X ≤ ∑ e ∈ dicutEdges tail head X.1, p.1 e} := by
            ext p; simp
          rw [heq]
          refine isClosed_iInter (fun X => isClosed_le
            ((continuous_apply X).comp continuous_snd)
            (continuous_finsetSum _ (fun e _ => (continuous_apply e).comp continuous_fst)))
        exact h1.inter (h2.inter h3)
      exact (hbox.of_isClosed_subset hcl hsub).image continuous_snd
    have hK_convex : Convex ℝ K := by
      rintro _ ⟨⟨x1, z1⟩, hx1, rfl⟩ _ ⟨⟨x2, z2⟩, hx2, rfl⟩ a b ha hb hab
      refine ⟨(a • x1 + b • x2, a • z1 + b • z2), ?_, rfl⟩
      refine ⟨⟨fun e => add_nonneg (mul_nonneg ha (hx1.1.1 e)) (mul_nonneg hb (hx2.1.1 e)), ?_⟩,
        fun X => ⟨add_nonneg (mul_nonneg ha (hx1.2.1 X).1) (mul_nonneg hb (hx2.2.1 X).1), ?_⟩,
        fun X => ?_⟩
      · calc
          ∑ e : E, wR e * (a * x1 e + b * x2 e)
              = a * (∑ e : E, wR e * x1 e) + b * (∑ e : E, wR e * x2 e) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun e _ => by ring)
          _ ≤ a * t + b * t := add_le_add
            (mul_le_mul_of_nonneg_left hx1.1.2 ha) (mul_le_mul_of_nonneg_left hx2.1.2 hb)
          _ = t := by rw [← add_mul, hab, one_mul]
      · calc
          a * z1 X + b * z2 X ≤ a * B + b * B := add_le_add
            (mul_le_mul_of_nonneg_left (hx1.2.1 X).2 ha)
            (mul_le_mul_of_nonneg_left (hx2.2.1 X).2 hb)
          _ = B := by rw [← add_mul, hab, one_mul]
      · calc
          a * z1 X + b * z2 X
              ≤ a * (∑ e ∈ dicutEdges tail head X.1, x1 e) +
                b * (∑ e ∈ dicutEdges tail head X.1, x2 e) := add_le_add
            (mul_le_mul_of_nonneg_left (hx1.2.2 X) ha)
            (mul_le_mul_of_nonneg_left (hx2.2.2 X) hb)
          _ = ∑ e ∈ dicutEdges tail head X.1, (a * x1 e + b * x2 e) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have h1_mem : (fun _ : ↥(dicutSets tail head) => (1 : ℝ)) ∈ K := by
      by_contra hnot
      obtain ⟨f, c, hfK, hcf⟩ :=
        geometric_hahn_banach_closed_point hK_convex hK_compact.isClosed hnot
      have h0K : (0 : ↥(dicutSets tail head) → ℝ) ∈ K := by
        refine ⟨(0, 0), ⟨⟨fun _ => le_refl 0, ?_⟩, fun _ => ⟨le_refl 0, ?_⟩, fun _ => ?_⟩, rfl⟩
        · simp [le_of_lt ht_pos]
        · exact Finset.sum_nonneg (fun e _ => div_nonneg (le_of_lt ht_pos) (le_of_lt (hwpos e)))
        · simp
      have hc_pos : 0 < c := by
        have h0 := hfK 0 h0K
        simpa using h0
      let lam : ↥(dicutSets tail head) → ℝ := fun X => f (Pi.single X 1)
      have hf_repr : ∀ z : ↥(dicutSets tail head) → ℝ, f z = ∑ X, z X * lam X := by
        intro z
        have hz : z = ∑ X : ↥(dicutSets tail head), z X • Pi.single X (1 : ℝ) := by
          ext X
          simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hz]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun X _ => ?_)
        rw [map_smul, smul_eq_mul]
      let yCand : ↥(dicutSets tail head) → ℝ := fun X => (t / c) * max (lam X) 0
      have hyCand_feas : yCand ∈ DualFeasible tail head wR := by
        refine ⟨fun X => mul_nonneg (div_nonneg (le_of_lt ht_pos) (le_of_lt hc_pos)) (le_max_right _ _), ?_⟩
        intro e
        classical
        let xe : E → ℝ := Pi.single e (t / wR e)
        have hxe_Delta : xe ∈ Delta := by
          refine ⟨fun f => ?_, ?_⟩
          · dsimp only [xe]
            by_cases hfe : f = e
            · subst hfe; simp [div_nonneg (le_of_lt ht_pos) (le_of_lt (hwpos f))]
            · simp [Pi.single_eq_of_ne hfe]
          · have hterm : ∀ f : E, wR f * xe f = if f = e then t else 0 := by
              intro f
              dsimp only [xe]
              by_cases hfe : f = e
              · subst hfe
                simp [mul_div_cancel₀ _ (ne_of_gt (hwpos f))]
              · simp [hfe]
            simp_rw [hterm]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            exact le_refl t
        let ze : ↥(dicutSets tail head) → ℝ := fun X =>
          if 0 < lam X then ∑ f ∈ dicutEdges tail head X.1, xe f else 0
        have hze_K : ze ∈ K := by
          refine ⟨(xe, ze), ⟨hxe_Delta, fun X => ⟨?_, ?_⟩, fun X => ?_⟩, rfl⟩
          · dsimp only [ze]
            split_ifs
            · exact Finset.sum_nonneg (fun f _ => hxe_Delta.1 f)
            · exact le_refl 0
          · dsimp only [ze]
            split_ifs
            · exact hB_bound xe hxe_Delta X
            · exact Finset.sum_nonneg (fun f _ => div_nonneg (le_of_lt ht_pos) (le_of_lt (hwpos f)))
          · dsimp only [ze]
            split_ifs
            · exact le_refl _
            · exact Finset.sum_nonneg (fun f _ => hxe_Delta.1 f)
        have hfze : f ze < c := hfK ze hze_K
        rw [hf_repr] at hfze
        have hze_eval : ∑ X : ↥(dicutSets tail head), ze X * lam X =
            (t / wR e) * ∑ X : ↥(dicutSets tail head),
              (if e ∈ dicutEdges tail head X.1 then max (lam X) 0 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun X _ => ?_)
          have hsum_xe : ∑ f ∈ dicutEdges tail head X.1, xe f =
              if e ∈ dicutEdges tail head X.1 then t / wR e else 0 := by
            dsimp only [xe]
            by_cases hmem : e ∈ dicutEdges tail head X.1
            · rw [if_pos hmem, Finset.sum_eq_single e]
              · simp
              · intro f _ hfe; simp [Pi.single_eq_of_ne hfe]
              · intro h; exact False.elim (h hmem)
            · rw [if_neg hmem]
              refine Finset.sum_eq_zero (fun f hf => ?_)
              have hfe : f ≠ e := fun heq => hmem (heq ▸ hf)
              simp [Pi.single_eq_of_ne hfe]
          dsimp only [ze]
          rw [hsum_xe]
          by_cases hmem : e ∈ dicutEdges tail head X.1 <;>
          by_cases hpos : 0 < lam X
          · simp [hmem, hpos, max_eq_left (le_of_lt hpos)]
          · simp [hmem, hpos, max_eq_right (not_lt.mp hpos)]
          · simp [hmem, hpos]
          · simp [hmem, hpos]
        rw [hze_eval] at hfze
        have hcap : ∑ X : ↥(dicutSets tail head),
            (if e ∈ dicutEdges tail head X.1 then yCand X else 0) =
            (t / c) * ∑ X : ↥(dicutSets tail head),
              (if e ∈ dicutEdges tail head X.1 then max (lam X) 0 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun X _ => ?_)
          dsimp only [yCand]
          split_ifs <;> ring
        rw [hcap]
        have h1 : (t / wR e) * (∑ X : ↥(dicutSets tail head),
            (if e ∈ dicutEdges tail head X.1 then max (lam X) 0 else 0)) ≤ c := le_of_lt hfze
        have h2 : t * (∑ X : ↥(dicutSets tail head),
            (if e ∈ dicutEdges tail head X.1 then max (lam X) 0 else 0)) ≤ c * wR e := by
          have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (hwpos e))
          have hrew : (t / wR e) * (∑ X : ↥(dicutSets tail head),
              (if e ∈ dicutEdges tail head X.1 then max (lam X) 0 else 0)) * wR e =
              t * (∑ X : ↥(dicutSets tail head),
                (if e ∈ dicutEdges tail head X.1 then max (lam X) 0 else 0)) := by
            rw [mul_right_comm, div_mul_cancel₀ _ (ne_of_gt (hwpos e))]
          rwa [hrew] at hm
        have h3 : (t / c) * (∑ X : ↥(dicutSets tail head),
            (if e ∈ dicutEdges tail head X.1 then max (lam X) 0 else 0)) ≤ wR e := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
          linarith
        exact h3
      have hyCand_val : t < ∑ X : ↥(dicutSets tail head), yCand X := by
        have h1 : c < ∑ X : ↥(dicutSets tail head), lam X := by
          rw [hf_repr] at hcf
          simpa using hcf
        have h2 : ∑ X : ↥(dicutSets tail head), lam X ≤
            ∑ X : ↥(dicutSets tail head), max (lam X) 0 :=
          Finset.sum_le_sum (fun X _ => le_max_left _ _)
        have h3 : c < ∑ X : ↥(dicutSets tail head), max (lam X) 0 := lt_of_lt_of_le h1 h2
        dsimp only [yCand]
        rw [← Finset.mul_sum]
        have htc : 0 < t / c := div_pos ht_pos hc_pos
        have h4 := mul_lt_mul_of_pos_left h3 htc
        rwa [div_mul_cancel₀ _ (ne_of_gt hc_pos)] at h4
      have hle_M := hyInt_max yCand hyCand_feas
      linarith
    rcases h1_mem with ⟨⟨x, z⟩, ⟨hxDelta, _, hzx⟩, rfl⟩
    refine ⟨x, ⟨hxDelta.1, fun X => hzx X⟩, hxDelta.2⟩
  -- Step B: Minimize <w, x> on the compact nonempty set PrimalFeasible ∩ { <w, x> <= M + 1 }
  let Pcap : Set (E → ℝ) := {x ∈ PrimalFeasible tail head | ∑ e : E, wR e * x e ≤ M + 1}
  have hPcap_ne : Pcap.Nonempty := by
    obtain ⟨x, hxP, hxle⟩ := happrox (M + 1) (by linarith)
    exact ⟨x, hxP, hxle⟩
  have hPcap_compact : IsCompact Pcap := by
    have hbox : IsCompact (Set.univ.pi (fun e : E => Set.Icc (0 : ℝ) ((M + 1) / wR e))) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hsub : Pcap ⊆ Set.univ.pi (fun e : E => Set.Icc (0 : ℝ) ((M + 1) / wR e)) := by
      intro x hx e _
      refine ⟨hx.1.1 e, ?_⟩
      rw [le_div_iff₀ (hwpos e), mul_comm]
      exact le_trans (Finset.single_le_sum (f := fun f => wR f * x f)
        (fun f _ => mul_nonneg (le_of_lt (hwpos f)) (hx.1.1 f)) (Finset.mem_univ e)) hx.2
    have hcl : IsClosed Pcap := by
      have h1 : IsClosed {x : E → ℝ | ∀ e, 0 ≤ x e} := by
        have heq : {x : E → ℝ | ∀ e, 0 ≤ x e} = ⋂ e : E, {x | 0 ≤ x e} := by ext x; simp
        rw [heq]
        exact isClosed_iInter (fun e => isClosed_le continuous_const (continuous_apply e))
      have h2 : IsClosed {x : E → ℝ | ∀ X : ↥(dicutSets tail head),
          (1 : ℝ) ≤ ∑ e ∈ dicutEdges tail head X.1, x e} := by
        have heq : {x : E → ℝ | ∀ X : ↥(dicutSets tail head),
            (1 : ℝ) ≤ ∑ e ∈ dicutEdges tail head X.1, x e} =
            ⋂ X : ↥(dicutSets tail head),
              {x | (1 : ℝ) ≤ ∑ e ∈ dicutEdges tail head X.1, x e} := by ext x; simp
        rw [heq]
        exact isClosed_iInter (fun X => isClosed_le continuous_const
          (continuous_finsetSum _ (fun e _ => continuous_apply e)))
      have h3 : IsClosed {x : E → ℝ | ∑ e : E, wR e * x e ≤ M + 1} :=
        isClosed_le (continuous_finsetSum Finset.univ
          (fun e _ => continuous_const.mul (continuous_apply e))) continuous_const
      exact (h1.inter h2).inter h3
    exact hbox.of_isClosed_subset hcl hsub
  have hcont_w : Continuous (fun x : E → ℝ => ∑ e : E, wR e * x e) :=
    continuous_finsetSum Finset.univ (fun e _ => continuous_const.mul (continuous_apply e))
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := hPcap_compact.exists_isMinOn hPcap_ne hcont_w.continuousOn
  have hxStar_le : ∑ e : E, wR e * xStar e ≤ M := by
    apply le_of_forall_pos_le_add
    intro eps heps
    let eps' : ℝ := min eps 1
    have heps'_pos : 0 < eps' := lt_min heps zero_lt_one
    have heps'_le1 : eps' ≤ 1 := min_le_right _ _
    have heps'_le : eps' ≤ eps := min_le_left _ _
    obtain ⟨x, hxP, hxle⟩ := happrox (M + eps') (by linarith)
    have hxPcap : x ∈ Pcap := ⟨hxP, by linarith⟩
    have hmin : ∑ e : E, wR e * xStar e ≤ ∑ e : E, wR e * x e := hxStar_min hxPcap
    linarith
  have hxStar_ge : M ≤ ∑ e : E, wR e * xStar e := by
    have hwd := weak_duality tail head wR hxStar_mem.1 hyInt_feas
    simpa [M] using hwd
  have hxStar_eq : ∑ e : E, wR e * xStar e = M := le_antisymm hxStar_le hxStar_ge
  refine ⟨xStar, hxStar_mem.1, yInt, hyInt_cap, hxStar_eq, ?_⟩
  intro x hx
  rw [hxStar_eq]
  have hwd := weak_duality tail head wR hx hyInt_feas
  simpa [M] using hwd

/-! ### Extreme point integrality via lexicographic face reduction and sphere compactness -/

private lemma exists_face_const_on_list {E : Type} [Fintype E] :
    ∀ (l : List E) (S : Set (E → ℝ)), S.Nonempty → IsCompact S →
      ∃ S' : Set (E → ℝ), S' ⊆ S ∧ S'.Nonempty ∧ IsCompact S' ∧
        (∀ x ∈ S', ∀ y ∈ S', ∀ e ∈ l, x e = y e) ∧
        (∀ x ∈ S, ∀ y ∈ S, (fun e => (x e + y e) / 2) ∈ S' → x ∈ S' ∧ y ∈ S')
  | [], S, hne, hcomp =>
      ⟨S, Set.Subset.refl _, hne, hcomp, fun _ _ _ _ _ he => False.elim (List.not_mem_nil he),
        fun _ hx _ hy _ => ⟨hx, hy⟩⟩
  | e0 :: rest, S, hne, hcomp => by
      obtain ⟨S1, hS1sub, hS1ne, hS1comp, hS1const, hS1face⟩ :=
        exists_face_const_on_list rest S hne hcomp
      obtain ⟨x0, hx0, hx0_min⟩ :=
        hS1comp.exists_isMinOn hS1ne (continuous_apply e0).continuousOn
      let m : ℝ := x0 e0
      let S' : Set (E → ℝ) := {x ∈ S1 | x e0 = m}
      have hS'sub : S' ⊆ S := fun x hx => hS1sub hx.1
      have hS'ne : S'.Nonempty := ⟨x0, hx0, rfl⟩
      have hS'comp : IsCompact S' :=
        hS1comp.of_isClosed_subset
          (hS1comp.isClosed.inter (isClosed_eq (continuous_apply e0) continuous_const))
          (fun _ hx => hx.1)
      refine ⟨S', hS'sub, hS'ne, hS'comp, ?_, ?_⟩
      · intro x hx y hy e he
        rcases List.mem_cons.mp he with rfl | hrest
        · exact hx.2.trans hy.2.symm
        · exact hS1const x hx.1 y hy.1 e hrest
      · intro x hx y hy hmid
        have hmid1 : (fun e => (x e + y e) / 2) ∈ S1 := hmid.1
        obtain ⟨hx1, hy1⟩ := hS1face x hx y hy hmid1
        have hxm : m ≤ x e0 := hx0_min hx1
        have hym : m ≤ y e0 := hx0_min hy1
        have havg : (x e0 + y e0) / 2 = m := hmid.2
        exact ⟨⟨hx1, by linarith⟩, ⟨hy1, by linarith⟩⟩

private lemma primal_exists_int_min {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V)
    (hconn : (OMA.S_arxiv_1909_08373.underlying tail head).Connected) :
    ∃ xStar ∈ PrimalFeasible tail head,
      ∃ yInt : ↥(dicutSets tail head) → ℕ,
        (∀ e : E, ∑ X : ↥(dicutSets tail head),
          (if e ∈ dicutEdges tail head X.1 then yInt X else 0) ≤ 1) ∧
        (∑ e : E, xStar e = ((∑ X, yInt X : ℕ) : ℝ)) ∧
        (∀ e : E, ∃ n : ℕ, xStar e = (n : ℝ)) := by
  obtain ⟨x0, hx0P, yInt, hyInt_cap, hx0_eq, hx0_min⟩ :=
    primal_exists_eq_dual_max tail head hconn (fun _ => 1) (fun _ => le_refl 1)
  let M1 : ℝ := ((∑ X : ↥(dicutSets tail head), yInt X : ℕ) : ℝ)
  have hx0_sum : ∑ e : E, x0 e = M1 := by
    simpa [M1] using hx0_eq
  let P0 : Set (E → ℝ) := {x ∈ PrimalFeasible tail head | ∑ e : E, x e = M1}
  have hP0_ne : P0.Nonempty := ⟨x0, hx0P, hx0_sum⟩
  have hP0_compact : IsCompact P0 := by
    have hbox : IsCompact (Set.univ.pi (fun _ : E => Set.Icc (0 : ℝ) M1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hsub : P0 ⊆ Set.univ.pi (fun _ : E => Set.Icc (0 : ℝ) M1) := by
      intro x hx e _
      refine ⟨hx.1.1 e, ?_⟩
      rw [← hx.2]
      exact Finset.single_le_sum (f := x) (fun f _ => hx.1.1 f) (Finset.mem_univ e)
    have hcl : IsClosed P0 := by
      have h1 : IsClosed {x : E → ℝ | ∀ e, 0 ≤ x e} := by
        have heq : {x : E → ℝ | ∀ e, 0 ≤ x e} = ⋂ e : E, {x | 0 ≤ x e} := by ext x; simp
        rw [heq]
        exact isClosed_iInter (fun e => isClosed_le continuous_const (continuous_apply e))
      have h2 : IsClosed {x : E → ℝ | ∀ X : ↥(dicutSets tail head),
          (1 : ℝ) ≤ ∑ e ∈ dicutEdges tail head X.1, x e} := by
        have heq : {x : E → ℝ | ∀ X : ↥(dicutSets tail head),
            (1 : ℝ) ≤ ∑ e ∈ dicutEdges tail head X.1, x e} =
            ⋂ X : ↥(dicutSets tail head),
              {x | (1 : ℝ) ≤ ∑ e ∈ dicutEdges tail head X.1, x e} := by ext x; simp
        rw [heq]
        exact isClosed_iInter (fun X => isClosed_le continuous_const
          (continuous_finsetSum _ (fun e _ => continuous_apply e)))
      have h3 : IsClosed {x : E → ℝ | ∑ e : E, x e = M1} :=
        isClosed_eq (continuous_finsetSum Finset.univ (fun e _ => continuous_apply e)) continuous_const
      exact (h1.inter h2).inter h3
    exact hbox.of_isClosed_subset hcl hsub
  obtain ⟨S', hS'sub, hS'ne, _, hS'const, hS'face⟩ :=
    exists_face_const_on_list (Finset.univ : Finset E).toList P0 hP0_ne hP0_compact
  obtain ⟨xStar, hxStarS'⟩ := hS'ne
  have hxStarP0 : xStar ∈ P0 := hS'sub hxStarS'
  -- xStar is an extreme point of PrimalFeasible
  have hxStar_ext : ∀ x y : E → ℝ, x ∈ PrimalFeasible tail head → y ∈ PrimalFeasible tail head →
      (fun e => (x e + y e) / 2) = xStar → x = xStar := by
    intro x y hxP hyP hmid
    have hsum_x : M1 ≤ ∑ e : E, x e := by
      have h := hx0_min x hxP
      rw [hx0_eq] at h
      simpa [M1] using h
    have hsum_y : M1 ≤ ∑ e : E, y e := by
      have h := hx0_min y hyP
      rw [hx0_eq] at h
      simpa [M1] using h
    have hsum_avg : (∑ e : E, x e + ∑ e : E, y e) / 2 = M1 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      calc
        ∑ e : E, (x e + y e) / 2 = ∑ e : E, xStar e := by
          refine Finset.sum_congr rfl (fun e _ => congrFun hmid e)
        _ = M1 := hxStarP0.2
    have hxP0 : x ∈ P0 := ⟨hxP, by linarith⟩
    have hyP0 : y ∈ P0 := ⟨hyP, by linarith⟩
    have hxS' : x ∈ S' := (hS'face x hxP0 y hyP0 (hmid.symm ▸ hxStarS')).1
    ext e
    exact hS'const x hxS' xStar hxStarS' e (Finset.mem_toList.mpr (Finset.mem_univ e))
  -- Active constraints at xStar
  let E0 : Finset E := Finset.univ.filter (fun e => xStar e = 0)
  let U0 : Finset ↥(dicutSets tail head) :=
    Finset.univ.filter (fun X => ∑ e ∈ dicutEdges tail head X.1, xStar e = 1)
  -- Active constraints have trivial kernel
  have hker : ∀ d : E → ℝ, (∀ e ∈ E0, d e = 0) →
      (∀ X ∈ U0, ∑ e ∈ dicutEdges tail head X.1, d e = 0) → d = 0 := by
    intro d hdE hdU
    -- Find eps > 0 such that xStar +- eps * d remains in PrimalFeasible
    let Epos : Finset E := Finset.univ.filter (fun e => xStar e ≠ 0)
    let Upos : Finset ↥(dicutSets tail head) :=
      Finset.univ.filter (fun X => ∑ e ∈ dicutEdges tail head X.1, xStar e ≠ 1)
    let vals : Finset ℝ :=
      insert 1 (Epos.image (fun e => xStar e / (|d e| + 1)) ∪
        Upos.image (fun X =>
          (∑ e ∈ dicutEdges tail head X.1, xStar e - 1) /
            (|∑ e ∈ dicutEdges tail head X.1, d e| + 1)))
    have hvals_ne : vals.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
    let eps : ℝ := vals.min' hvals_ne
    have heps_pos : 0 < eps := by
      rw [Finset.lt_min'_iff]
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv1
      · exact zero_lt_one
      · rcases Finset.mem_union.mp hv1 with hvE | hvU
        · rcases Finset.mem_image.mp hvE with ⟨e, he, rfl⟩
          have hne : xStar e ≠ 0 := (Finset.mem_filter.mp he).2
          have hpos : 0 < xStar e := lt_of_le_of_ne (hxStarP0.1.1 e) hne.symm
          exact div_pos hpos (by positivity)
        · rcases Finset.mem_image.mp hvU with ⟨X, hX, rfl⟩
          have hne : ∑ e ∈ dicutEdges tail head X.1, xStar e ≠ 1 := (Finset.mem_filter.mp hX).2
          have hgt : 1 < ∑ e ∈ dicutEdges tail head X.1, xStar e :=
            lt_of_le_of_ne (hxStarP0.1.2 X) hne.symm
          exact div_pos (by linarith) (by positivity)
    have hpert : ∀ s : ℝ, |s| = 1 → (fun e => xStar e + s * eps * d e) ∈ PrimalFeasible tail head := by
      intro s hs
      have habs_s : |s * eps| = eps := by
        rw [abs_mul, hs, one_mul, abs_of_pos heps_pos]
      refine ⟨fun e => ?_, fun X => ?_⟩
      · by_cases he0 : xStar e = 0
        · have hd0 : d e = 0 := hdE e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he0⟩)
          simp [he0, hd0]
        · have he_mem : e ∈ Epos := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he0⟩
          have heps_le : eps ≤ xStar e / (|d e| + 1) := Finset.min'_le vals _
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he_mem)))
          have hmul : eps * (|d e| + 1) ≤ xStar e := (le_div_iff₀ (by positivity)).mp heps_le
          have h1 : |s * eps * d e| ≤ xStar e := by
            rw [abs_mul, habs_s]
            nlinarith [abs_nonneg (d e)]
          linarith [neg_abs_le (s * eps * d e)]
      · have hsum_split : ∑ e ∈ dicutEdges tail head X.1, (xStar e + s * eps * d e) =
            (∑ e ∈ dicutEdges tail head X.1, xStar e) +
            s * eps * (∑ e ∈ dicutEdges tail head X.1, d e) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsum_split]
        by_cases hX1 : ∑ e ∈ dicutEdges tail head X.1, xStar e = 1
        · have hd0 : ∑ e ∈ dicutEdges tail head X.1, d e = 0 :=
            hdU X (Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX1⟩)
          simp [hX1, hd0]
        · have hX_mem : X ∈ Upos := Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX1⟩
          have heps_le : eps ≤ (∑ e ∈ dicutEdges tail head X.1, xStar e - 1) /
              (|∑ e ∈ dicutEdges tail head X.1, d e| + 1) :=
            Finset.min'_le vals _
              (Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ hX_mem)))
          have hmul : eps * (|∑ e ∈ dicutEdges tail head X.1, d e| + 1) ≤
              ∑ e ∈ dicutEdges tail head X.1, xStar e - 1 :=
            (le_div_iff₀ (by positivity)).mp heps_le
          have h1 : |s * eps * (∑ e ∈ dicutEdges tail head X.1, d e)| ≤
              ∑ e ∈ dicutEdges tail head X.1, xStar e - 1 := by
            rw [abs_mul, habs_s]
            nlinarith [abs_nonneg (∑ e ∈ dicutEdges tail head X.1, d e)]
          linarith [neg_abs_le (s * eps * (∑ e ∈ dicutEdges tail head X.1, d e))]
    have hp := hpert 1 (by norm_num)
    have hm := hpert (-1) (by norm_num)
    have hmid : (fun e => ((xStar e + 1 * eps * d e) + (xStar e + (-1) * eps * d e)) / 2) =
        xStar := by
      ext e; ring
    have heq := hxStar_ext _ _ hp hm hmid
    ext e
    have he : xStar e + 1 * eps * d e = xStar e := congrFun heq e
    have h0 : eps * d e = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt heps_pos)
  -- Positive integer vector c0 combining active constraint normals
  let c0 : E → ℕ := fun e =>
    (if e ∈ E0 then 1 else 0) + (U0.filter (fun X => e ∈ dicutEdges tail head X.1)).card
  have hc0_dot : ∀ d : E → ℝ,
      ∑ e : E, (c0 e : ℝ) * d e =
        (∑ e ∈ E0, d e) + ∑ X ∈ U0, ∑ e ∈ dicutEdges tail head X.1, d e := by
    intro d
    have h1 : ∑ e : E, (c0 e : ℝ) * d e =
        (∑ e : E, (if e ∈ E0 then d e else 0)) +
        (∑ e : E, ∑ X ∈ U0, (if e ∈ dicutEdges tail head X.1 then d e else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      dsimp only [c0]
      push_cast
      rw [add_mul]
      congr 1
      · split_ifs <;> ring
      · rw [Finset.card_filter]
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun X _ => ?_)
        split_ifs <;> ring
    rw [h1]
    congr 1
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext e; simp) (fun _ _ => rfl)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun X _ => ?_)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext e; simp) (fun _ _ => rfl)
  have hc0_pos : ∀ e : E, 1 ≤ c0 e := by
    intro e
    by_contra hlt
    have h0 : c0 e = 0 := by omega
    have he_not : e ∉ E0 := by
      intro hm
      dsimp only [c0] at h0
      simp [hm] at h0
    have hU_not : ∀ X ∈ U0, e ∉ dicutEdges tail head X.1 := by
      intro X hXU hm
      dsimp only [c0] at h0
      have hcard_pos : 0 < (U0.filter (fun Z => e ∈ dicutEdges tail head Z.1)).card :=
        Finset.card_pos.mpr ⟨X, Finset.mem_filter.mpr ⟨hXU, hm⟩⟩
      omega
    have h1eq0 : (Pi.single e (1 : ℝ) : E → ℝ) = 0 := by
      apply hker
      · intro f hf
        have hfe : f ≠ e := fun h => he_not (h ▸ hf)
        simp [Pi.single_eq_of_ne hfe]
      · intro X hXU
        refine Finset.sum_eq_zero (fun f hf => ?_)
        have hfe : f ≠ e := fun h => hU_not X hXU (h ▸ hf)
        simp [Pi.single_eq_of_ne hfe]
    have h := congrFun h1eq0 e
    simp at h
  -- Cone of feasible directions at xStar
  let Cone : Set (E → ℝ) :=
    {d | (∀ e ∈ E0, 0 ≤ d e) ∧ ∀ X ∈ U0, 0 ≤ ∑ e ∈ dicutEdges tail head X.1, d e}
  have hCone_pos : ∀ d ∈ Cone, d ≠ 0 → 0 < ∑ e : E, (c0 e : ℝ) * d e := by
    intro d hd hne
    rw [hc0_dot]
    have hnonneg1 : 0 ≤ ∑ e ∈ E0, d e := Finset.sum_nonneg (fun e he => hd.1 e he)
    have hnonneg2 : 0 ≤ ∑ X ∈ U0, ∑ e ∈ dicutEdges tail head X.1, d e :=
      Finset.sum_nonneg (fun X hX => hd.2 X hX)
    have hge : 0 ≤ (∑ e ∈ E0, d e) + ∑ X ∈ U0, ∑ e ∈ dicutEdges tail head X.1, d e :=
      add_nonneg hnonneg1 hnonneg2
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact hlt
    · have hsum1 : ∑ e ∈ E0, d e = 0 := by linarith
      have hsum2 : ∑ X ∈ U0, ∑ e ∈ dicutEdges tail head X.1, d e = 0 := by linarith
      have hdE : ∀ e ∈ E0, d e = 0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun e he => hd.1 e he)).mp hsum1
      have hdU : ∀ X ∈ U0, ∑ e ∈ dicutEdges tail head X.1, d e = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun X hX => hd.2 X hX)).mp hsum2
      exact False.elim (hne (hker d hdE hdU))
  have hCone_closed : IsClosed Cone := by
    have h1 : IsClosed {d : E → ℝ | ∀ e ∈ E0, 0 ≤ d e} := by
      have heq : {d : E → ℝ | ∀ e ∈ E0, 0 ≤ d e} =
          ⋂ e : E, ⋂ _ : e ∈ E0, {d | 0 ≤ d e} := by ext d; simp
      rw [heq]
      exact isClosed_iInter (fun e => isClosed_iInter (fun _ =>
        isClosed_le continuous_const (continuous_apply e)))
    have h2 : IsClosed {d : E → ℝ | ∀ X ∈ U0, 0 ≤ ∑ e ∈ dicutEdges tail head X.1, d e} := by
      have heq : {d : E → ℝ | ∀ X ∈ U0, 0 ≤ ∑ e ∈ dicutEdges tail head X.1, d e} =
          ⋂ X : ↥(dicutSets tail head), ⋂ _ : X ∈ U0,
            {d | 0 ≤ ∑ e ∈ dicutEdges tail head X.1, d e} := by ext d; simp
      rw [heq]
      exact isClosed_iInter (fun X => isClosed_iInter (fun _ =>
        isClosed_le continuous_const (continuous_finsetSum _ (fun e _ => continuous_apply e))))
    exact h1.inter h2
  -- Prove every coordinate xStar a is a natural number
  have hxStar_int : ∀ a : E, ∃ n : ℕ, xStar a = (n : ℝ) := by
    intro a
    -- Find M >= 1 such that xStar minimizes both M * c0 and M * c0 + 1_a over PrimalFeasible
    have hex_M : ∃ M : ℕ, 1 ≤ M ∧
        ∀ d ∈ Cone, 0 ≤ ∑ e : E, ((M * c0 e + if e = a then 1 else 0 : ℕ) : ℝ) * d e := by
      let CS : Set (E → ℝ) := Cone ∩ Metric.sphere (0 : E → ℝ) 1
      by_cases hCS : CS.Nonempty
      · have hCS_comp : IsCompact CS :=
          (isCompact_sphere (0 : E → ℝ) 1).of_isClosed_subset
            (hCone_closed.inter (isCompact_sphere (0 : E → ℝ) 1).isClosed) Set.inter_subset_right
        have hcont_c0 : Continuous (fun d : E → ℝ => ∑ e : E, (c0 e : ℝ) * d e) :=
          continuous_finsetSum Finset.univ (fun e _ => continuous_const.mul (continuous_apply e))
        obtain ⟨d0, hd0, hd0_min⟩ := hCS_comp.exists_isMinOn hCS hcont_c0.continuousOn
        have hd0_ne : d0 ≠ 0 := by
          intro h0
          have h1 : ‖d0‖ = 1 := by simpa [Metric.mem_sphere] using hd0.2
          simp [h0] at h1
        let delta : ℝ := ∑ e : E, (c0 e : ℝ) * d0 e
        have hdelta_pos : 0 < delta := hCone_pos d0 hd0.1 hd0_ne
        obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / delta)
        let M : ℕ := max M0 1
        have hM1 : 1 ≤ M := le_max_right _ _
        have hMdelta : 1 ≤ (M : ℝ) * delta := by
          have hle : (M0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left M0 1
          have h1 : 1 / delta < (M : ℝ) := lt_of_lt_of_le hM0 hle
          have h2 := (div_lt_iff₀ hdelta_pos).mp h1
          linarith
        refine ⟨M, hM1, ?_⟩
        intro d hd
        have hsplit : ∑ e : E, ((M * c0 e + if e = a then 1 else 0 : ℕ) : ℝ) * d e =
            (M : ℝ) * (∑ e : E, (c0 e : ℝ) * d e) + d a := by
          rw [Finset.mul_sum]
          have hda : d a = ∑ e : E, (if e = a then d e else 0) := by
            simp
          rw [hda, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          push_cast
          split_ifs <;> ring
        rw [hsplit]
        by_cases hd0_eq : d = 0
        · simp [hd0_eq]
        · have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0_eq
          let u : E → ℝ := (‖d‖⁻¹) • d
          have hu_Cone : u ∈ Cone := by
            refine ⟨fun e he => mul_nonneg (inv_nonneg.mpr (norm_nonneg d)) (hd.1 e he), fun X hX => ?_⟩
            have h1 : ∑ e ∈ dicutEdges tail head X.1, u e =
                ‖d‖⁻¹ * ∑ e ∈ dicutEdges tail head X.1, d e := by
              rw [Finset.mul_sum]; rfl
            rw [h1]
            exact mul_nonneg (inv_nonneg.mpr (norm_nonneg d)) (hd.2 X hX)
          have hu_sph : u ∈ Metric.sphere (0 : E → ℝ) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
          have hu_min : delta ≤ ∑ e : E, (c0 e : ℝ) * u e := hd0_min ⟨hu_Cone, hu_sph⟩
          have hcu : ∑ e : E, (c0 e : ℝ) * u e = ‖d‖⁻¹ * ∑ e : E, (c0 e : ℝ) * d e := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun e _ => ?_)
            dsimp only [u, Pi.smul_apply, smul_eq_mul]
            ring
          rw [hcu] at hu_min
          have hcd : ‖d‖ * delta ≤ ∑ e : E, (c0 e : ℝ) * d e := by
            have := mul_le_mul_of_nonneg_left hu_min (le_of_lt hnorm_pos)
            rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hnorm_pos), one_mul] at this
          have hda_bound : |d a| ≤ ‖d‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm d a
          have hda_ge : -‖d‖ ≤ d a := by linarith [neg_abs_le (d a)]
          have hMcd : ‖d‖ ≤ (M : ℝ) * (∑ e : E, (c0 e : ℝ) * d e) := by
            calc
              ‖d‖ = ‖d‖ * 1 := (mul_one _).symm
              _ ≤ ‖d‖ * ((M : ℝ) * delta) := mul_le_mul_of_nonneg_left hMdelta (norm_nonneg d)
              _ = (M : ℝ) * (‖d‖ * delta) := by ring
              _ ≤ (M : ℝ) * (∑ e : E, (c0 e : ℝ) * d e) :=
                mul_le_mul_of_nonneg_left hcd (Nat.cast_nonneg M)
          linarith
      · refine ⟨1, le_refl 1, ?_⟩
        intro d hd
        have hd0_eq : d = 0 := by
          by_contra hne
          have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hne
          let u : E → ℝ := (‖d‖⁻¹) • d
          have hu_Cone : u ∈ Cone := by
            refine ⟨fun e he => mul_nonneg (inv_nonneg.mpr (norm_nonneg d)) (hd.1 e he), fun X hX => ?_⟩
            have h1 : ∑ e ∈ dicutEdges tail head X.1, u e =
                ‖d‖⁻¹ * ∑ e ∈ dicutEdges tail head X.1, d e := by
              rw [Finset.mul_sum]; rfl
            rw [h1]
            exact mul_nonneg (inv_nonneg.mpr (norm_nonneg d)) (hd.2 X hX)
          have hu_sph : u ∈ Metric.sphere (0 : E → ℝ) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
          exact hCS ⟨u, hu_Cone, hu_sph⟩
        simp [hd0_eq]
    obtain ⟨M, hM1, hMcone⟩ := hex_M
    let w1 : E → ℕ := fun e => M * c0 e
    let w2 : E → ℕ := fun e => M * c0 e + if e = a then 1 else 0
    have hw1 : ∀ e, 1 ≤ w1 e := fun e => by
      dsimp only [w1]
      exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by have := hc0_pos e; omega))
    have hw2 : ∀ e, 1 ≤ w2 e := fun e => le_trans (hw1 e) (Nat.le_add_right _ _)
    obtain ⟨x1, hx1P, y1, _, hx1_eq, hx1_min⟩ :=
      primal_exists_eq_dual_max tail head hconn w1 hw1
    obtain ⟨x2, hx2P, y2, _, hx2_eq, hx2_min⟩ :=
      primal_exists_eq_dual_max tail head hconn w2 hw2
    have hdiff_Cone : ∀ x ∈ PrimalFeasible tail head, (fun e => x e - xStar e) ∈ Cone := by
      intro x hxP
      refine ⟨fun e he => ?_, fun X hX => ?_⟩
      · have he0 : xStar e = 0 := (Finset.mem_filter.mp he).2
        linarith [hxP.1 e]
      · have hX1 : ∑ e ∈ dicutEdges tail head X.1, xStar e = 1 := (Finset.mem_filter.mp hX).2
        rw [Finset.sum_sub_distrib, hX1]
        linarith [hxP.2 X]
    have hxStar_le_w1 : ∑ e : E, (w1 e : ℝ) * xStar e ≤ ∑ e : E, (w1 e : ℝ) * x1 e := by
      have hd := hdiff_Cone x1 hx1P
      have hge : 0 ≤ ∑ e : E, (c0 e : ℝ) * (x1 e - xStar e) := by
        rw [hc0_dot]
        exact add_nonneg (Finset.sum_nonneg (fun e he => hd.1 e he))
          (Finset.sum_nonneg (fun X hX => hd.2 X hX))
      have hmul : 0 ≤ (M : ℝ) * ∑ e : E, (c0 e : ℝ) * (x1 e - xStar e) :=
        mul_nonneg (Nat.cast_nonneg M) hge
      have hrew : (M : ℝ) * ∑ e : E, (c0 e : ℝ) * (x1 e - xStar e) =
          (∑ e : E, (w1 e : ℝ) * x1 e) - (∑ e : E, (w1 e : ℝ) * xStar e) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        dsimp only [w1]
        push_cast
        ring
      linarith
    have hxStar_eq_w1 : ∑ e : E, (w1 e : ℝ) * xStar e = ((∑ X, y1 X : ℕ) : ℝ) := by
      have hge := hx1_min xStar hxStarP0.1
      linarith [hx1_eq]
    have hxStar_le_w2 : ∑ e : E, (w2 e : ℝ) * xStar e ≤ ∑ e : E, (w2 e : ℝ) * x2 e := by
      have hge := hMcone (fun e => x2 e - xStar e) (hdiff_Cone x2 hx2P)
      have hrew : ∑ e : E, (w2 e : ℝ) * (x2 e - xStar e) =
          (∑ e : E, (w2 e : ℝ) * x2 e) - (∑ e : E, (w2 e : ℝ) * xStar e) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun e _ => by ring)
      linarith
    have hxStar_eq_w2 : ∑ e : E, (w2 e : ℝ) * xStar e = ((∑ X, y2 X : ℕ) : ℝ) := by
      have hge := hx2_min xStar hxStarP0.1
      linarith [hx2_eq]
    have hw2_sub_w1 : ∑ e : E, (w2 e : ℝ) * xStar e - ∑ e : E, (w1 e : ℝ) * xStar e = xStar a := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ e : E, (w2 e : ℝ) * xStar e - (w1 e : ℝ) * xStar e =
          if e = a then xStar a else 0 := by
        intro e
        dsimp only [w1, w2]
        push_cast
        by_cases hea : e = a
        · subst hea; simp; ring
        · simp [hea]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    let N1 : ℕ := ∑ X, y1 X
    let N2 : ℕ := ∑ X, y2 X
    have hxa_eq : xStar a = (N2 : ℝ) - (N1 : ℝ) := by
      rw [← hw2_sub_w1, hxStar_eq_w1, hxStar_eq_w2]
    have hN12 : N1 ≤ N2 := by
      have h0 : 0 ≤ xStar a := hxStarP0.1.1 a
      have hle : (N1 : ℝ) ≤ (N2 : ℝ) := by linarith
      exact_mod_cast hle
    refine ⟨N2 - N1, ?_⟩
    rw [hxa_eq, Nat.cast_sub hN12]
  exact ⟨xStar, hxStarP0.1, yInt, hyInt_cap, hxStarP0.2, hxStar_int⟩

/-! ### Assembly of the optimal pair for finite weakly connected digraphs -/

private lemma finite_lucchesi_younger {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V)
    (hconn : (OMA.S_arxiv_1909_08373.underlying tail head).Connected) :
    ∃ (F : Set E) (𝓑 : Set (Set E)), OMA.S_arxiv_1909_08373.IsOptimalPair tail head F 𝓑 := by
  obtain ⟨xStar, hxStarP, yInt, hyInt_cap, hxStar_eq, hxStar_int⟩ :=
    primal_exists_int_min tail head hconn
  let Ffin : Finset E := Finset.univ.filter (fun e => 1 ≤ xStar e)
  let Uact : Finset ↥(dicutSets tail head) := Finset.univ.filter (fun X => 1 ≤ yInt X)
  have hyInt_eq_one : ∀ X ∈ Uact, yInt X = 1 := by
    intro X hXU
    have hge1 : 1 ≤ yInt X := (Finset.mem_filter.mp hXU).2
    have hXne := ((mem_dicutSets tail head X.1).mp X.2).2
    rcases hXne with ⟨e, he⟩
    have hle1 : yInt X ≤ 1 := by
      have hsingle : yInt X ≤ ∑ Z : ↥(dicutSets tail head),
          (if e ∈ dicutEdges tail head Z.1 then yInt Z else 0) := by
        have hterm : yInt X = (if e ∈ dicutEdges tail head X.1 then yInt X else 0) := by
          simp [he]
        rw [hterm]
        exact Finset.single_le_sum
          (f := fun Z : ↥(dicutSets tail head) =>
            if e ∈ dicutEdges tail head Z.1 then yInt Z else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ X)
      exact le_trans hsingle (hyInt_cap e)
    omega
  have hUact_disj : ∀ X ∈ Uact, ∀ Y ∈ Uact, X ≠ Y →
      Disjoint (dicutEdges tail head X.1) (dicutEdges tail head Y.1) := by
    intro X hX Y hY hXY
    rw [Finset.disjoint_left]
    intro e heX heY
    have hsum : yInt X + yInt Y ≤ ∑ Z : ↥(dicutSets tail head),
        (if e ∈ dicutEdges tail head Z.1 then yInt Z else 0) := by
      have hpair : ∑ Z ∈ ({X, Y} : Finset ↥(dicutSets tail head)),
          (if e ∈ dicutEdges tail head Z.1 then yInt Z else 0) = yInt X + yInt Y := by
        rw [Finset.sum_pair hXY, if_pos heX, if_pos heY]
      rw [← hpair]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hle1 := le_trans hsum (hyInt_cap e)
    have h1 := hyInt_eq_one X hX
    have h2 := hyInt_eq_one Y hY
    omega
  have hUact_inj : ∀ X ∈ Uact, ∀ Y ∈ Uact,
      (dicutEdges tail head X.1 : Set E) = (dicutEdges tail head Y.1 : Set E) → X = Y := by
    intro X hX Y hY heq
    by_contra hne
    have hXne := ((mem_dicutSets tail head X.1).mp X.2).2
    rcases hXne with ⟨e, heX⟩
    have heY : e ∈ dicutEdges tail head Y.1 := by
      have : e ∈ (dicutEdges tail head Y.1 : Set E) := heq ▸ heX
      simpa using this
    exact Finset.disjoint_left.mp (hUact_disj X hX Y hY hne) heX heY
  have hFfin_le_Uact : Ffin.card ≤ Uact.card := by
    have h1 : (Ffin.card : ℝ) ≤ ∑ e : E, xStar e := by
      have hcard : (Ffin.card : ℝ) = ∑ e ∈ Ffin, (1 : ℝ) := by simp
      rw [hcard]
      calc
        ∑ e ∈ Ffin, (1 : ℝ) ≤ ∑ e ∈ Ffin, xStar e :=
          Finset.sum_le_sum (fun e he => (Finset.mem_filter.mp he).2)
        _ ≤ ∑ e : E, xStar e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ffin)
            (fun e _ _ => hxStarP.1 e)
    have h2 : ∑ X : ↥(dicutSets tail head), yInt X = Uact.card := by
      calc
        ∑ X : ↥(dicutSets tail head), yInt X = ∑ X ∈ Uact, yInt X := by
          symm
          refine Finset.sum_subset (Finset.subset_univ Uact) (fun X _ hnot => ?_)
          have : ¬ 1 ≤ yInt X := by simpa [Uact] using hnot
          omega
        _ = ∑ _X ∈ Uact, 1 := Finset.sum_congr rfl (fun X hX => hyInt_eq_one X hX)
        _ = Uact.card := by simp
    have h3 : (Ffin.card : ℝ) ≤ (Uact.card : ℝ) := by
      rw [hxStar_eq, h2] at h1
      exact h1
    exact_mod_cast h3
  have hFfin_hits : ∀ X : ↥(dicutSets tail head), (Ffin ∩ dicutEdges tail head X.1).Nonempty := by
    intro X
    have hsum := hxStarP.2 X
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : ∑ e ∈ dicutEdges tail head X.1, xStar e = 0 := by
      refine Finset.sum_eq_zero (fun e he => ?_)
      obtain ⟨n, hn⟩ := hxStar_int e
      have hnot : e ∉ Ffin := fun heF =>
        Finset.notMem_empty e (hempty ▸ Finset.mem_inter.mpr ⟨heF, he⟩)
      have hlt : xStar e < 1 := not_le.mp (by simpa [Ffin] using hnot)
      have hn0 : n = 0 := by
        have : (n : ℝ) < 1 := hn ▸ hlt
        have : n < 1 := by exact_mod_cast this
        omega
      simp [hn, hn0]
    linarith
  -- Cardinality chain forces exact tight matching
  have hbiUnion_card : (Uact.biUnion (fun X => Ffin ∩ dicutEdges tail head X.1)).card =
      ∑ X ∈ Uact, (Ffin ∩ dicutEdges tail head X.1).card := by
    refine Finset.card_biUnion (fun X hX Y hY hXY => ?_)
    exact (hUact_disj X hX Y hY hXY).mono Finset.inter_subset_right Finset.inter_subset_right
  have hbiUnion_sub : Uact.biUnion (fun X => Ffin ∩ dicutEdges tail head X.1) ⊆ Ffin := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨_, _, he'⟩
    exact (Finset.mem_inter.mp he').1
  have hsum_ge_Uact : Uact.card ≤ ∑ X ∈ Uact, (Ffin ∩ dicutEdges tail head X.1).card := by
    calc
      Uact.card = ∑ _X ∈ Uact, 1 := by simp
      _ ≤ ∑ X ∈ Uact, (Ffin ∩ dicutEdges tail head X.1).card :=
        Finset.sum_le_sum (fun X _ => Finset.card_pos.mpr (hFfin_hits X))
  have hcard_chain_le : ∑ X ∈ Uact, (Ffin ∩ dicutEdges tail head X.1).card ≤ Ffin.card := by
    rw [← hbiUnion_card]
    exact Finset.card_le_card hbiUnion_sub
  have hUact_eq_Ffin : Uact.card = Ffin.card :=
    le_antisymm (le_trans hsum_ge_Uact hcard_chain_le) hFfin_le_Uact
  have hbiUnion_eq_Ffin : Uact.biUnion (fun X => Ffin ∩ dicutEdges tail head X.1) = Ffin := by
    refine Finset.eq_of_subset_of_card_le hbiUnion_sub ?_
    rw [hbiUnion_card, ← hUact_eq_Ffin]
    exact hsum_ge_Uact
  have heach_one : ∀ X ∈ Uact, (Ffin ∩ dicutEdges tail head X.1).card = 1 := by
    intro X hX
    have hsum_eq : ∑ Z ∈ Uact, ((Ffin ∩ dicutEdges tail head Z.1).card - 1) = 0 := by
      have htot : ∑ Z ∈ Uact, (Ffin ∩ dicutEdges tail head Z.1).card = ∑ _Z ∈ Uact, 1 := by
        have hle := le_trans hcard_chain_le hFfin_le_Uact
        have heq := le_antisymm hle hsum_ge_Uact
        simpa using heq
      have hge1 : ∀ Z ∈ Uact, 1 ≤ (Ffin ∩ dicutEdges tail head Z.1).card :=
        fun Z _ => Finset.card_pos.mpr (hFfin_hits Z)
      have hadd : ∑ Z ∈ Uact, ((Ffin ∩ dicutEdges tail head Z.1).card - 1) +
          ∑ _Z ∈ Uact, 1 = ∑ Z ∈ Uact, (Ffin ∩ dicutEdges tail head Z.1).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun Z hZ => Nat.sub_add_cancel (hge1 Z hZ))
      omega
    have hzero := (Finset.sum_eq_zero_iff.mp hsum_eq) X hX
    have hge1 : 1 ≤ (Ffin ∩ dicutEdges tail head X.1).card :=
      Finset.card_pos.mpr (hFfin_hits X)
    omega
  -- Construct (F, 𝓑) and prove IsOptimalPair
  let F : Set E := (Ffin : Set E)
  let 𝓑 : Set (Set E) := {B | ∃ X ∈ Uact, B = (dicutEdges tail head X.1 : Set E)}
  refine ⟨F, 𝓑, ?_, ?_, ?_, ?_, ?_⟩
  · rintro B ⟨X, _, rfl⟩
    exact ⟨isDicut_of_mem_dicutSets tail head X.2, Set.toFinite _⟩
  · rintro B1 ⟨X, hX, rfl⟩ B2 ⟨Y, hY, rfl⟩ hne
    have hXY : X ≠ Y := fun h => hne (by rw [h])
    rw [Function.onFun, id, id]
    exact Finset.disjoint_coe.mpr (hUact_disj X hX Y hY hXY)
  · intro B hB _ hBne
    obtain ⟨X, hX, hXeq⟩ := dicut_to_mem_dicutSets tail head hB hBne
    rcases hFfin_hits ⟨X, hX⟩ with ⟨e, he⟩
    rw [Finset.mem_inter] at he
    refine ⟨e, he.1, ?_⟩
    rw [← hXeq]
    exact he.2
  · intro e heF
    have heFfin : e ∈ Ffin := heF
    rw [← hbiUnion_eq_Ffin, Finset.mem_biUnion] at heFfin
    rcases heFfin with ⟨X, hX, he⟩
    refine ⟨(dicutEdges tail head X.1 : Set E), ⟨X, hX, rfl⟩, ?_⟩
    exact (Finset.mem_inter.mp he).2
  · rintro B ⟨X, hX, rfl⟩
    have hEq : F ∩ (dicutEdges tail head X.1 : Set E) =
        ((Ffin ∩ dicutEdges tail head X.1 : Finset E) : Set E) := by
      ext e; simp [F]
    rw [hEq, Set.ncard_coe_finset]
    exact heach_one X hX

end LucchesiYoungerFinite

theorem OMA.solution : OMA.R_arxiv_1909_08373_R1.H1 := by
  intro V E tail head hfinV hfinE _ hconn
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype E := Fintype.ofFinite E
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq E := Classical.decEq E
  exact finite_lucchesi_younger tail head hconn
