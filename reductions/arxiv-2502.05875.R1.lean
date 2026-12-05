-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2502_05875

namespace OMA.R_arxiv_2502_05875_R1

open OMA.S_arxiv_2502_05875

/-- Rank-2 case: finite Coxeter index sets of cardinality 2 (all finite and infinite dihedral groups). -/
def H1 : Prop :=
  ∀ (I : Type) (M : CoxeterMatrix I), Finite I → Nat.card I = 2 →
    ∃ L : CompleteLattice (Biclosed M),
      (∀ a b : Biclosed M, L.le a b ↔ a.val ⊆ b.val) ∧
        @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L

/-- Rank >= 3 case: nontrivial index sets that are not finite of cardinality 2. -/
def H2 : Prop :=
  ∀ (I : Type) (M : CoxeterMatrix I), Nontrivial I → ¬ (Finite I ∧ Nat.card I = 2) →
    ∃ L : CompleteLattice (Biclosed M),
      (∀ a b : Biclosed M, L.le a b ↔ a.val ⊆ b.val) ∧
        @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L

lemma closedInRoots_empty {I : Type*} (R : Set (RootSpace I)) :
    ClosedInRoots R ∅ := by
  intro u _ hu
  exact hu.elim

lemma closedInRoots_self {I : Type*} (R : Set (RootSpace I)) :
    ClosedInRoots R R := by
  intro _ _ _ _ _ _ _ _ h
  exact h

lemma isSemidistributive_of_total (L : Type*) [Lattice L]
    (htot : ∀ a b : L, a ≤ b ∨ b ≤ a) : IsSemidistributive L := by
  constructor
  · intro x y z h
    rcases htot y z with hyz | hzy
    · rw [inf_eq_left.mpr hyz]
    · rw [inf_eq_right.mpr hzy, h]
  · intro x y z h
    rcases htot y z with hyz | hzy
    · rw [sup_eq_right.mpr hyz, h]
    · rw [sup_eq_left.mpr hzy]

lemma rank_zero_case (I : Type) (M : CoxeterMatrix I) [IsEmpty I] :
    ∃ L : CompleteLattice (Biclosed M),
      (∀ a b : Biclosed M, L.le a b ↔ a.val ⊆ b.val) ∧
        @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  have hR : positiveRoots M = ∅ := by
    ext v
    simp only [positiveRoots, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, i, -⟩
    exact isEmptyElim i
  have hval : ∀ a : Biclosed M, a.val = ∅ := fun a =>
    Set.subset_empty_iff.mp (hR ▸ a.2.1)
  have hsub : Subsingleton (Biclosed M) := ⟨fun a b => Subtype.ext (by rw [hval a, hval b])⟩
  let botB : Biclosed M :=
    ⟨∅, Set.empty_subset _, closedInRoots_empty _, by simpa using closedInRoots_self (positiveRoots M)⟩
  let _ : SupSet (Biclosed M) := ⟨fun _ => botB⟩
  let L : CompleteLattice (Biclosed M) :=
    completeLatticeOfSup (Biclosed M) (fun s => by
      constructor
      · intro a _
        show a.val ⊆ botB.val
        rw [hval a]
      · intro b _
        show botB.val ⊆ b.val
        exact Set.empty_subset _)
  refine ⟨L, fun _ _ => Iff.rfl, ?_, ?_⟩
  · exact @isSemidistributive_of_total _ L.toLattice (fun a b => Or.inl (by
      show a.val ⊆ b.val
      rw [hval a, hval b]))
  · intro x y hxy
    exact (hxy (@Subsingleton.elim _ hsub x y)).elim

lemma rank_one_case (I : Type) (M : CoxeterMatrix I) [Subsingleton I] (i₀ : I) :
    ∃ L : CompleteLattice (Biclosed M),
      (∀ a b : Biclosed M, L.le a b ↔ a.val ⊆ b.val) ∧
        @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  classical
  have huniq : ∀ i : I, i = i₀ := fun i => Subsingleton.elim i i₀
  have hcartan : cartan M i₀ i₀ = 2 := by
    unfold cartan
    rw [M.diagonal i₀]
    norm_num [Real.cos_pi]
  have hsimple : simpleRoot i₀ i₀ = 1 := by
    unfold simpleRoot
    simp
  have _ : Fintype I := Fintype.ofSubsingleton i₀
  have hrefl : ∀ v : RootSpace I, (reflect M v i₀) i₀ = -v i₀ := by
    intro v
    unfold reflect
    have hsum : (v.sum fun j z => z * cartan M j i₀) = v i₀ * 2 := by
      rw [Finsupp.sum_fintype v (fun j z => z * cartan M j i₀) (fun _ => zero_mul _)]
      rw [Fintype.sum_subsingleton _ i₀, hcartan]
    rw [hsum]
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsimple]
    ring
  have hfold : ∀ (w : List I) (v : RootSpace I),
      (v i₀ = 1 ∨ v i₀ = -1) →
      (w.foldl (reflect M) v) i₀ = 1 ∨ (w.foldl (reflect M) v) i₀ = -1 := by
    intro w
    induction w with
    | nil => intro v hv; exact hv
    | cons j tl ih =>
      intro v hv
      rw [List.foldl_cons, huniq j]
      apply ih
      rw [hrefl]
      rcases hv with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  have hR : positiveRoots M = {simpleRoot i₀} := by
    ext v
    simp only [positiveRoots, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hnn, i, w, hw⟩
      have hv0 : v i₀ = 1 ∨ v i₀ = -1 := by
        rw [← hw, huniq i]
        exact hfold w (simpleRoot i₀) (Or.inl hsimple)
      have hv1 : v i₀ = 1 := by
        rcases hv0 with h | h
        · exact h
        · linarith [hnn i₀]
      ext j
      rw [huniq j, hv1, hsimple]
    · rintro rfl
      refine ⟨fun j => ?_, i₀, [], rfl⟩
      rw [huniq j, hsimple]
      norm_num
  let botB : Biclosed M :=
    ⟨∅, Set.empty_subset _, closedInRoots_empty _, by simpa using closedInRoots_self (positiveRoots M)⟩
  let topB : Biclosed M :=
    ⟨positiveRoots M, Set.Subset.rfl, closedInRoots_self _, by simpa using closedInRoots_empty (positiveRoots M)⟩
  have hne : botB ≠ topB := by
    intro h
    have hv := congrArg Subtype.val h
    simp only [botB, topB, hR] at hv
    exact Set.singleton_ne_empty (simpleRoot i₀) hv.symm
  have hcases : ∀ a : Biclosed M, a = botB ∨ a = topB := by
    intro a
    have ha : a.val ⊆ {simpleRoot i₀} := hR ▸ a.2.1
    rcases Set.subset_singleton_iff_eq.mp ha with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (by simpa [topB, hR] using h))
  let _ : SupSet (Biclosed M) := ⟨fun s => if topB ∈ s then topB else botB⟩
  let L : CompleteLattice (Biclosed M) :=
    completeLatticeOfSup (Biclosed M) (fun s => by
      constructor
      · intro a ha
        show a.val ⊆ (if topB ∈ s then topB else botB).val
        split_ifs with hs
        · exact a.2.1
        · rcases hcases a with rfl | rfl
          · exact Set.Subset.rfl
          · exact (hs ha).elim
      · intro b hb
        show (if topB ∈ s then topB else botB).val ⊆ b.val
        split_ifs with hs
        · exact hb hs
        · exact Set.empty_subset _)
  let _ := L
  have hle_topB : ∀ a : Biclosed M, a ≤ topB := fun a => a.2.1
  have hbotB_le : ∀ a : Biclosed M, botB ≤ a := fun _ => Set.empty_subset _
  have hsSup_eq : ∀ s : Set (Biclosed M), sSup s = if topB ∈ s then topB else botB := fun _ => rfl
  have hsInf_eq : ∀ s : Set (Biclosed M), sInf s = if botB ∈ s then botB else topB := by
    intro s
    apply IsGLB.sInf_eq
    constructor
    · intro a ha
      split_ifs with hs
      · exact hbotB_le a
      · rcases hcases a with rfl | rfl
        · exact (hs ha).elim
        · exact le_rfl
    · intro b hb
      split_ifs with hs
      · exact hb hs
      · exact hle_topB b
  refine ⟨L, fun _ _ => Iff.rfl, ?_, ?_⟩
  · refine @isSemidistributive_of_total _ L.toLattice (fun a b => ?_)
    rcases hcases a with rfl | rfl
    · exact Or.inl (hbotB_le b)
    · exact Or.inr (hle_topB b)
  · intro x y hxy
    let F : CompleteLattice (Fin 2) := inferInstance
    let f : CompleteLatticeHom (Biclosed M) (Fin 2) :=
      { toFun := fun a => if a = topB then 1 else 0
        map_sSup' := fun s => by
          rw [hsSup_eq]
          by_cases hs : topB ∈ s
          · rw [if_pos hs, if_pos rfl]
            symm
            apply le_antisymm le_top
            exact le_sSup ⟨topB, hs, if_pos rfl⟩
          · rw [if_neg hs, if_neg hne]
            symm
            apply le_antisymm _ bot_le
            refine sSup_le ?_
            rintro _ ⟨a, ha, rfl⟩
            have hnt : a ≠ topB := fun h => hs (h ▸ ha)
            dsimp only
            rw [if_neg hnt]
            exact le_rfl
        map_sInf' := fun s => by
          rw [hsInf_eq]
          by_cases hs : botB ∈ s
          · rw [if_pos hs, if_neg hne]
            symm
            apply le_antisymm _ bot_le
            exact sInf_le ⟨botB, hs, if_neg hne⟩
          · rw [if_neg hs, if_pos rfl]
            symm
            apply le_antisymm le_top
            refine le_sInf ?_
            rintro _ ⟨a, ha, rfl⟩
            rcases hcases a with rfl | rfl
            · exact (hs ha).elim
            · dsimp only
              rw [if_pos rfl]
              exact le_rfl }
    refine ⟨2, F, f, ?_, ?_⟩
    · intro z
      fin_cases z
      · exact ⟨botB, if_neg hne⟩
      · exact ⟨topB, if_pos rfl⟩
    · intro hfx
      rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl
      · exact hxy rfl
      · simp [f, hne] at hfx
      · simp [f, hne] at hfx
      · exact hxy rfl

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_05875.main := by
  intro h1 h2 I M
  by_cases hsub : Subsingleton I
  · rcases isEmpty_or_nonempty I with hemp | ⟨⟨i₀⟩⟩
    · exact rank_zero_case I M
    · exact rank_one_case I M i₀
  · have hnt : Nontrivial I := not_subsingleton_iff_nontrivial.mp hsub
    by_cases hrank2 : Finite I ∧ Nat.card I = 2
    · exact h1 I M hrank2.1 hrank2.2
    · exact h2 I M hnt hrank2

end OMA.R_arxiv_2502_05875_R1
