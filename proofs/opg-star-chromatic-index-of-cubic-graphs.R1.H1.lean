-- Credit: @dynamicwebpaige
import OMAReductions.R_opg_star_chromatic_index_of_cubic_graphs_R1

/-!
Proof of `OMA.R_opg_star_chromatic_index_of_cubic_graphs_R1.H1`: every loopless subcubic
multigraph admits a star 6-edge-coloring in all five structural regimes of `R1`:
1. small edge count (`G.edgeSet.ncard ≤ 6`);
2. maximum degree at most 2 (`∀ v, (G.incidenceSet v).ncard ≤ 2`);
3. at most one cubic vertex (`({v : Fin n | (G.incidenceSet v).ncard = 3}).ncard ≤ 1`);
4. subcubic multiforests (no simple cycle of length at least 3, allowing parallel edges);
5. distance-2 line graph maximum degree at most 5 (`Δ(L(G)²) ≤ 5`).

Every case is established by constructing a strong 6-edge-coloring (assigning distinct colors
to every pair of distinct edges at distance at most 2 in the line graph), which immediately
implies `IsStarEdgeColoring`.
-/

namespace SubcubicStarH1

open OMA.S_opg_star_chromatic_index_of_cubic_graphs

/-! ### Strong 6-edge-coloring implies star 6-edge-coloring -/

private def StrongConflict {V E : Type*} (G : Graph V E) (e f : G.edgeSet) : Prop :=
  e ≠ f ∧ ((∃ v : V, G.Inc e.val v ∧ G.Inc f.val v) ∨
    ∃ g : G.edgeSet, (∃ u : V, G.Inc e.val u ∧ G.Inc g.val u) ∧
      (∃ w : V, G.Inc g.val w ∧ G.Inc f.val w))

private def IsStrongEdgeColoring {V E : Type*} (G : Graph V E) (col : G.edgeSet → Fin 6) : Prop :=
  ∀ e f : G.edgeSet, StrongConflict G e f → col e ≠ col f

private lemma StrongConflict.symm {V E : Type*} {G : Graph V E} {e f : G.edgeSet}
    (h : StrongConflict G e f) : StrongConflict G f e := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with ⟨v, he, hf⟩ | ⟨g, ⟨u, he, hgu⟩, ⟨w, hgw, hf⟩⟩
  · exact Or.inl ⟨v, hf, he⟩
  · exact Or.inr ⟨g, ⟨w, hf, hgw⟩, ⟨u, hgu, he⟩⟩

private lemma three_distinct_colors_of_path3 {V E : Type*} {G : Graph V E}
    {col : G.edgeSet → Fin 6} (hcol : IsStrongEdgeColoring G col)
    {x0 x1 x2 x3 : V} (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3)
    {e : Fin 4 → G.edgeSet}
    (he0 : G.IsLink (e 0).val x0 x1) (he1 : G.IsLink (e 1).val x1 x2)
    (he2 : G.IsLink (e 2).val x2 x3) :
    3 ≤ (Set.range (col ∘ e)).ncard := by
  have hne01 : e 0 ≠ e 1 := by
    intro h
    have he1' : G.IsLink (e 0).val x1 x2 := h ▸ he1
    rcases he0.left_eq_or_eq he1' with rfl | rfl
    · exact h01 rfl
    · exact h02 rfl
  have hne12 : e 1 ≠ e 2 := by
    intro h
    have he2' : G.IsLink (e 1).val x2 x3 := h ▸ he2
    rcases he1.left_eq_or_eq he2' with rfl | rfl
    · exact h12 rfl
    · exact h13 rfl
  have hne02 : e 0 ≠ e 2 := by
    intro h
    have he2' : G.IsLink (e 0).val x2 x3 := h ▸ he2
    rcases he0.left_eq_or_eq he2' with rfl | rfl
    · exact h02 rfl
    · exact h03 rfl
  have hc01 : col (e 0) ≠ col (e 1) :=
    hcol (e 0) (e 1) ⟨hne01, Or.inl ⟨x1, he0.inc_right, he1.inc_left⟩⟩
  have hc12 : col (e 1) ≠ col (e 2) :=
    hcol (e 1) (e 2) ⟨hne12, Or.inl ⟨x2, he1.inc_right, he2.inc_left⟩⟩
  have hc02 : col (e 0) ≠ col (e 2) :=
    hcol (e 0) (e 2) ⟨hne02, Or.inr ⟨e 1, ⟨x1, he0.inc_right, he1.inc_left⟩,
      ⟨x2, he1.inc_right, he2.inc_left⟩⟩⟩
  have hsub : ({col (e 0), col (e 1), col (e 2)} : Set (Fin 6)) ⊆ Set.range (col ∘ e) := by
    intro c hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hcard : ({col (e 0), col (e 1), col (e 2)} : Set (Fin 6)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hc01, hc02]) (Set.toFinite _)]
    rw [Set.ncard_insert_of_notMem (by simp [hc12]) (Set.toFinite _)]
    rw [Set.ncard_singleton]
  calc
    3 = ({col (e 0), col (e 1), col (e 2)} : Set (Fin 6)).ncard := hcard.symm
    _ ≤ (Set.range (col ∘ e)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma IsStrongEdgeColoring.toIsStarEdgeColoring {V E : Type*} {G : Graph V E}
    {col : G.edgeSet → Fin 6} (hcol : IsStrongEdgeColoring G col) :
    IsStarEdgeColoring G col := by
  refine ⟨?_, ?_, ?_⟩
  · intro e f hne hv
    exact hcol e f ⟨hne, Or.inl hv⟩
  · intro v e hv hlink
    exact three_distinct_colors_of_path3 hcol
      (fun h => absurd (hv h) (by decide))
      (fun h => absurd (hv h) (by decide))
      (fun h => absurd (hv h) (by decide))
      (fun h => absurd (hv h) (by decide))
      (fun h => absurd (hv h) (by decide))
      (hlink 0) (hlink 1) (hlink 2)
  · intro v e hv hlink
    exact three_distinct_colors_of_path3 hcol
      (fun h => absurd (hv h) (by decide))
      (fun h => absurd (hv h) (by decide))
      (fun h => absurd (hv h) (by decide))
      (fun h => absurd (hv h) (by decide))
      (fun h => absurd (hv h) (by decide))
      (hlink 0) (hlink 1) (hlink 2)

/-! ### Helper cardinality and greedy extension lemmas -/

private lemma exists_notMem_of_ncard_lt_six {T : Set (Fin 6)} (hT : T.ncard < 6) :
    ∃ c : Fin 6, c ∉ T := by
  by_contra h
  have hall : ∀ c : Fin 6, c ∈ T := fun c => not_not.mp (not_exists.mp h c)
  have huniv : (Set.univ : Set (Fin 6)) ⊆ T := fun c _ => hall c
  have hle : (Set.univ : Set (Fin 6)).ncard ≤ T.ncard := Set.ncard_le_ncard huniv (Set.toFinite T)
  have h6 : (Set.univ : Set (Fin 6)).ncard = 6 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

private lemma exists_strongEdgeColoring_extend {n m : ℕ} (G : Graph (Fin n) (Fin m))
    [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    (S : Finset G.edgeSet)
    (col₀ : G.edgeSet → Fin 6)
    (hcol₀ : ∀ e ∈ S, ∀ f ∈ S, StrongConflict G e f → col₀ e ≠ col₀ f)
    (hdeg : ∀ e : G.edgeSet, e ∉ S → ({f : G.edgeSet | StrongConflict G e f}).ncard ≤ 5) :
    ∃ col : G.edgeSet → Fin 6, IsStrongEdgeColoring G col := by
  classical
  suffices hmain : ∀ k : ℕ, ∀ (S : Finset G.edgeSet) (col₀ : G.edgeSet → Fin 6),
      (Finset.univ \ S).card = k →
      (∀ e ∈ S, ∀ f ∈ S, StrongConflict G e f → col₀ e ≠ col₀ f) →
      (∀ e : G.edgeSet, e ∉ S → ({f : G.edgeSet | StrongConflict G e f}).ncard ≤ 5) →
      ∃ col : G.edgeSet → Fin 6, IsStrongEdgeColoring G col by
    exact hmain (Finset.univ \ S).card S col₀ rfl hcol₀ hdeg
  intro k
  induction k with
  | zero =>
    intro S col₀ hk hcol₀ _
    refine ⟨col₀, fun e f hconf => ?_⟩
    have hempty : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp hk
    have hmem : ∀ x : G.edgeSet, x ∈ S := by
      intro x
      by_contra hx
      have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hempty] at this
      exact Finset.notMem_empty x this
    exact hcol₀ e (hmem e) f (hmem f) hconf
  | succ k ih =>
    intro S col₀ hk hcol₀ hdeg
    have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    have heS : e ∉ S := (Finset.mem_sdiff.mp he).2
    let C : Set G.edgeSet := {f : G.edgeSet | f ∈ S ∧ StrongConflict G e f}
    have hCsub : C ⊆ {f : G.edgeSet | StrongConflict G e f} := fun _ hf => hf.2
    have hCcard : C.ncard ≤ 5 :=
      (Set.ncard_le_ncard hCsub (Set.toFinite _)).trans (hdeg e heS)
    have himg : (col₀ '' C).ncard < 6 := by
      have := Set.ncard_image_le (f := col₀) (Set.toFinite C)
      omega
    obtain ⟨c, hc⟩ := exists_notMem_of_ncard_lt_six himg
    let S₁ : Finset G.edgeSet := insert e S
    let col₁ : G.edgeSet → Fin 6 := Function.update col₀ e c
    have hk₁ : (Finset.univ \ S₁).card = k := by
      have hseq : Finset.univ \ S₁ = (Finset.univ \ S).erase e := by
        ext x
        simp only [S₁, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, not_or]
      rw [hseq, Finset.card_erase_of_mem he, hk]
      omega
    have hcol₁ : ∀ a ∈ S₁, ∀ b ∈ S₁, StrongConflict G a b → col₁ a ≠ col₁ b := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haS <;>
        rcases Finset.mem_insert.mp hb with rfl | hbS
      · exact (hab.1 rfl).elim
      · have hne' : b ≠ a := hab.1.symm
        simp only [col₁, Function.update_self, Function.update_of_ne hne']
        intro heq
        exact hc ⟨b, ⟨hbS, hab⟩, heq.symm⟩
      · have hne' : a ≠ b := hab.1
        simp only [col₁, Function.update_self, Function.update_of_ne hne']
        intro heq
        exact hc ⟨a, ⟨haS, hab.symm⟩, heq⟩
      · have hae : a ≠ e := fun h => heS (h ▸ haS)
        have hbe : b ≠ e := fun h => heS (h ▸ hbS)
        simp only [col₁, Function.update_of_ne hae, Function.update_of_ne hbe]
        exact hcol₀ a haS b hbS hab
    have hdeg₁ : ∀ x : G.edgeSet, x ∉ S₁ → ({f : G.edgeSet | StrongConflict G x f}).ncard ≤ 5 := by
      intro x hx
      exact hdeg x (fun h => hx (Finset.mem_insert_of_mem h))
    exact ih S₁ col₁ hk₁ hcol₁ hdeg₁

private lemma conflictSet_eq_iff {n m : ℕ} (G : Graph (Fin n) (Fin m)) (e : G.edgeSet) :
    {f : G.edgeSet | StrongConflict G e f} =
      {f : G.edgeSet | f ≠ e ∧ ((∃ v, G.Inc e.val v ∧ G.Inc f.val v) ∨
        ∃ g : G.edgeSet, (∃ u, G.Inc e.val u ∧ G.Inc g.val u) ∧
          (∃ w, G.Inc g.val w ∧ G.Inc f.val w))} := by
  ext f
  simp [StrongConflict, ne_comm]

/-! ### Case 5 (`Δ(L(G)²) ≤ 5`) and Case 1 (`G.edgeSet.ncard ≤ 6`) -/

private lemma case_conflict_deg_le_five {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (hconf : ∀ e : G.edgeSet, ({f : G.edgeSet | f ≠ e ∧
      ((∃ v, G.Inc e.val v ∧ G.Inc f.val v) ∨
        ∃ g : G.edgeSet, (∃ u, G.Inc e.val u ∧ G.Inc g.val u) ∧
          (∃ w, G.Inc g.val w ∧ G.Inc f.val w))}).ncard ≤ 5) :
    ∃ col : G.edgeSet → Fin 6, IsStarEdgeColoring G col := by
  classical
  let : Fintype G.edgeSet := (Set.toFinite G.edgeSet).fintype
  obtain ⟨col, hcol⟩ := exists_strongEdgeColoring_extend G ∅ (fun _ => 0)
    (by intro _ h; exact (Finset.notMem_empty _ h).elim)
    (by
      intro e _
      rw [conflictSet_eq_iff]
      exact hconf e)
  exact ⟨col, hcol.toIsStarEdgeColoring⟩

private lemma case_small_edges {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (hedge : G.edgeSet.ncard ≤ 6) :
    ∃ col : G.edgeSet → Fin 6, IsStarEdgeColoring G col := by
  apply case_conflict_deg_le_five G
  intro e
  have hsub : {f : G.edgeSet | f ≠ e ∧
      ((∃ v, G.Inc e.val v ∧ G.Inc f.val v) ∨
        ∃ g : G.edgeSet, (∃ u, G.Inc e.val u ∧ G.Inc g.val u) ∧
          (∃ w, G.Inc g.val w ∧ G.Inc f.val w))} ⊆ (Set.univ : Set G.edgeSet) \ {e} := by
    intro f hf
    exact ⟨Set.mem_univ f, hf.1⟩
  have hle : ({f : G.edgeSet | f ≠ e ∧
      ((∃ v, G.Inc e.val v ∧ G.Inc f.val v) ∨
        ∃ g : G.edgeSet, (∃ u, G.Inc e.val u ∧ G.Inc g.val u) ∧
          (∃ w, G.Inc g.val w ∧ G.Inc f.val w))}).ncard ≤
      ((Set.univ : Set G.edgeSet) \ {e}).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have huniv : (Set.univ : Set G.edgeSet).ncard = G.edgeSet.ncard := by
    have himg : Subtype.val '' (Set.univ : Set G.edgeSet) = G.edgeSet := by
      ext x
      simp
    calc
      (Set.univ : Set G.edgeSet).ncard
          = (Subtype.val '' (Set.univ : Set G.edgeSet)).ncard :=
            (Set.ncard_image_of_injective (Set.univ : Set G.edgeSet) Subtype.val_injective).symm
      _ = G.edgeSet.ncard := by rw [himg]
  rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ e), huniv] at hle
  omega

/-! ### Case 3 (at most one cubic vertex) and Case 2 (`Δ(G) ≤ 2`) -/

private lemma incidence_sdiff_singleton_ncard_le {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    {v : Fin n} {e : Fin m} {k : ℕ}
    (he : G.Inc e v) (hdeg : (G.incidenceSet v).ncard ≤ k) :
    (G.incidenceSet v \ {e}).ncard ≤ k - 1 := by
  have hmem : e ∈ G.incidenceSet v := he
  rw [Set.ncard_sdiff_singleton_of_mem hmem]
  omega

private lemma conflict_ncard_le_five_of_not_inc_cubic {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    (hloop : G.Loopless) (hdeg : ∀ v, (G.incidenceSet v).ncard ≤ 3)
    {U : Set (Fin n)} (hU : U.Subsingleton)
    (hnotU : ∀ v, v ∉ U → (G.incidenceSet v).ncard ≤ 2)
    (e : G.edgeSet) (heU : ∀ u ∈ U, ¬ G.Inc e.val u) :
    ({f : G.edgeSet | StrongConflict G e f}).ncard ≤ 5 := by
  have : G.Loopless := hloop
  obtain ⟨a, b, heab⟩ := G.exists_isLink_of_mem_edgeSet e.prop
  have hab : a ≠ b := heab.ne
  have haU : a ∉ U := fun ha => heU a ha heab.inc_left
  have hbU : b ∉ U := fun hb => heU b hb heab.inc_right
  have hda : (G.incidenceSet a).ncard ≤ 2 := hnotU a haU
  have hdb : (G.incidenceSet b).ncard ≤ 2 := hnotU b hbU
  let C : Set (Fin m) := Subtype.val '' {f : G.edgeSet | StrongConflict G e f}
  suffices hC : C.ncard ≤ 5 by
    rwa [← Set.ncard_image_of_injective _ Subtype.val_injective]
  let A : Set (Fin m) := G.incidenceSet a \ {e.val}
  let B : Set (Fin m) := G.incidenceSet b \ {e.val}
  have hAcard : A.ncard ≤ 1 := incidence_sdiff_singleton_ncard_le heab.inc_left hda
  have hBcard : B.ncard ≤ 1 := incidence_sdiff_singleton_ncard_le heab.inc_right hdb
  have hAsub : A.Subsingleton := fun _ hx _ hy => (Set.ncard_le_one_iff (Set.toFinite A)).mp hAcard hx hy
  have hBsub : B.Subsingleton := fun _ hx _ hy => (Set.ncard_le_one_iff (Set.toFinite B)).mp hBcard hx hy
  have hCmem : ∀ f ∈ C, f ∈ A ∨ f ∈ B ∨
      ∃ g ∈ A ∪ B, ∃ y, G.Inc g y ∧ G.Inc f y := by
    rintro f ⟨f', hconf, rfl⟩
    have hfne : f'.val ≠ e.val := fun h => hconf.1 (Subtype.ext h.symm)
    rcases hconf.2 with ⟨x, hex, hfx⟩ | ⟨g, ⟨x, hex, hgx⟩, ⟨y, hgy, hfy⟩⟩
    · rcases hex.eq_or_eq_of_isLink heab with rfl | rfl
      · exact Or.inl ⟨hfx, hfne⟩
      · exact Or.inr (Or.inl ⟨hfx, hfne⟩)
    · by_cases hge : g.val = e.val
      · rw [hge] at hgy
        rcases hgy.eq_or_eq_of_isLink heab with rfl | rfl
        · exact Or.inl ⟨hfy, hfne⟩
        · exact Or.inr (Or.inl ⟨hfy, hfne⟩)
      · refine Or.inr (Or.inr ⟨g.val, ?_, y, hgy, hfy⟩)
        rcases hex.eq_or_eq_of_isLink heab with rfl | rfl
        · exact Or.inl ⟨hgx, hge⟩
        · exact Or.inr ⟨hgx, hge⟩
  have hstep : ∀ {f g : Fin m} {x x' y : Fin n},
      G.IsLink g x x' → G.Inc g y → G.Inc f y → f ∉ A → f ∉ B → f ≠ e.val →
      (x = a ∨ x = b) → f ∈ G.incidenceSet x' \ {g} := by
    intro f g x x' y hgx hgy hfy hfA hfB hfne hxab
    rcases hgy.eq_or_eq_of_isLink hgx with rfl | rfl
    · rcases hxab with rfl | rfl
      · exact (hfA ⟨hfy, hfne⟩).elim
      · exact (hfB ⟨hfy, hfne⟩).elim
    · refine ⟨hfy, ?_⟩
      intro rfl
      rcases hxab with rfl | rfl
      · exact hfA ⟨hgx.inc_left, hfne⟩
      · exact hfB ⟨hgx.inc_left, hfne⟩
  by_cases hAne : A.Nonempty <;> by_cases hBne : B.Nonempty
  · obtain ⟨ga, hga⟩ := hAne
    obtain ⟨gb, hgb⟩ := hBne
    obtain ⟨a', hga_link⟩ := hga.1
    obtain ⟨b', hgb_link⟩ := hgb.1
    have hAeq : ∀ g ∈ A, g = ga := fun g hg => hAsub hg hga
    have hBeq : ∀ g ∈ B, g = gb := fun g hg => hBsub hg hgb
    by_cases hgab : ga = gb
    · have hsub : C ⊆ {ga} := by
        intro f hf
        rcases hCmem f hf with hfA | hfB | ⟨g, hgAB, y, hgy, hfy⟩
        · exact hAeq f hfA
        · rw [hgab]; exact hBeq f hfB
        · have hg_eq : g = ga := by
            rcases hgAB with hgA | hgB
            · exact hAeq g hgA
            · rw [hgab]; exact hBeq g hgB
          rw [hg_eq] at hgy
          have hgab_link : G.IsLink ga a b := by
            have hgb' : G.Inc ga b := by
              rw [hgab]
              exact hgb.1
            rcases hgb'.eq_or_eq_of_isLink hga_link with rfl | rfl
            · exact (hab rfl).elim
            · exact hga_link
          rcases hf with ⟨f', hconf, rfl⟩
          have hfne : f'.val ≠ e.val := fun h => hconf.1 (Subtype.ext h.symm)
          rcases hgy.eq_or_eq_of_isLink hgab_link with rfl | rfl
          · exact hAeq f'.val ⟨hfy, hfne⟩
          · rw [hgab]; exact hBeq f'.val ⟨hfy, hfne⟩
      calc
        C.ncard ≤ ({ga} : Set (Fin m)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = 1 := Set.ncard_singleton ga
        _ ≤ 5 := by omega
    · have hCsub : C ⊆ ({ga} ∪ {gb}) ∪ ((G.incidenceSet a' \ {ga}) ∪
          (G.incidenceSet b' \ {gb})) := by
        intro f hf
        by_cases hfA : f ∈ A
        · exact Or.inl (Or.inl (hAeq f hfA))
        · by_cases hfB : f ∈ B
          · exact Or.inl (Or.inr (hBeq f hfB))
          · rcases hCmem f hf with h | h | ⟨g, hgAB, y, hgy, hfy⟩
            · exact (hfA h).elim
            · exact (hfB h).elim
            · rcases hf with ⟨f', hconf, rfl⟩
              have hfne : f'.val ≠ e.val := fun h => hconf.1 (Subtype.ext h.symm)
              rcases hgAB with hgA | hgB
              · have hgeq : g = ga := hAeq g hgA
                subst hgeq
                exact Or.inr (Or.inl (hstep hga_link hgy hfy hfA hfB hfne (Or.inl rfl)))
              · have hgeq : g = gb := hBeq g hgB
                subst hgeq
                exact Or.inr (Or.inr (hstep hgb_link hgy hfy hfA hfB hfne (Or.inr rfl)))
      by_cases ha'U : a' ∈ U
      · by_cases hb'U : b' ∈ U
        · have hab' : a' = b' := hU ha'U hb'U
          subst hab'
          have hsub' : C ⊆ G.incidenceSet a' := by
            intro f hf
            rcases hCsub hf with (rfl | rfl) | (hf1 | hf2)
            · exact hga_link.inc_right
            · exact hgb_link.inc_right
            · exact hf1.1
            · exact hf2.1
          calc
            C.ncard ≤ (G.incidenceSet a').ncard := Set.ncard_le_ncard hsub' (Set.toFinite _)
            _ ≤ 3 := hdeg a'
            _ ≤ 5 := by omega
        · have h1 : (G.incidenceSet a' \ {ga}).ncard ≤ 2 :=
            incidence_sdiff_singleton_ncard_le hga_link.inc_right (hdeg a')
          have h2 : (G.incidenceSet b' \ {gb}).ncard ≤ 1 :=
            incidence_sdiff_singleton_ncard_le hgb_link.inc_right (hnotU b' hb'U)
          have hu1 := Set.ncard_union_le ({ga} ∪ {gb})
            ((G.incidenceSet a' \ {ga}) ∪ (G.incidenceSet b' \ {gb}))
          have hu2 := Set.ncard_union_le ({ga} : Set (Fin m)) {gb}
          have hu3 := Set.ncard_union_le (G.incidenceSet a' \ {ga}) (G.incidenceSet b' \ {gb})
          have hle := Set.ncard_le_ncard hCsub (Set.toFinite _)
          rw [Set.ncard_singleton, Set.ncard_singleton] at hu2
          omega
      · have h1 : (G.incidenceSet a' \ {ga}).ncard ≤ 1 :=
          incidence_sdiff_singleton_ncard_le hga_link.inc_right (hnotU a' ha'U)
        have h2 : (G.incidenceSet b' \ {gb}).ncard ≤ 2 :=
          incidence_sdiff_singleton_ncard_le hgb_link.inc_right (hdeg b')
        have hu1 := Set.ncard_union_le ({ga} ∪ {gb})
          ((G.incidenceSet a' \ {ga}) ∪ (G.incidenceSet b' \ {gb}))
        have hu2 := Set.ncard_union_le ({ga} : Set (Fin m)) {gb}
        have hu3 := Set.ncard_union_le (G.incidenceSet a' \ {ga}) (G.incidenceSet b' \ {gb})
        have hle := Set.ncard_le_ncard hCsub (Set.toFinite _)
        rw [Set.ncard_singleton, Set.ncard_singleton] at hu2
        omega
  · obtain ⟨ga, hga⟩ := hAne
    obtain ⟨a', hga_link⟩ := hga.1
    have hAeq : ∀ g ∈ A, g = ga := fun g hg => hAsub hg hga
    have hBempty : ∀ g, g ∉ B := fun g hg => hBne ⟨g, hg⟩
    have hCsub : C ⊆ {ga} ∪ (G.incidenceSet a' \ {ga}) := by
      intro f hf
      by_cases hfA : f ∈ A
      · exact Or.inl (hAeq f hfA)
      · rcases hCmem f hf with h | h | ⟨g, hgAB, y, hgy, hfy⟩
        · exact (hfA h).elim
        · exact (hBempty f h).elim
        · rcases hf with ⟨f', hconf, rfl⟩
          have hfne : f'.val ≠ e.val := fun h => hconf.1 (Subtype.ext h.symm)
          rcases hgAB with hgA | hgB
          · have hgeq : g = ga := hAeq g hgA
            subst hgeq
            exact Or.inr (hstep hga_link hgy hfy hfA (hBempty f'.val) hfne (Or.inl rfl))
          · exact (hBempty g hgB).elim
    have h1 : (G.incidenceSet a' \ {ga}).ncard ≤ 2 :=
      incidence_sdiff_singleton_ncard_le hga_link.inc_right (hdeg a')
    have hu := Set.ncard_union_le ({ga} : Set (Fin m)) (G.incidenceSet a' \ {ga})
    have hle := Set.ncard_le_ncard hCsub (Set.toFinite _)
    rw [Set.ncard_singleton] at hu
    omega
  · obtain ⟨gb, hgb⟩ := hBne
    obtain ⟨b', hgb_link⟩ := hgb.1
    have hBeq : ∀ g ∈ B, g = gb := fun g hg => hBsub hg hgb
    have hAempty : ∀ g, g ∉ A := fun g hg => hAne ⟨g, hg⟩
    have hCsub : C ⊆ {gb} ∪ (G.incidenceSet b' \ {gb}) := by
      intro f hf
      by_cases hfB : f ∈ B
      · exact Or.inl (hBeq f hfB)
      · rcases hCmem f hf with h | h | ⟨g, hgAB, y, hgy, hfy⟩
        · exact (hAempty f h).elim
        · exact (hfB h).elim
        · rcases hf with ⟨f', hconf, rfl⟩
          have hfne : f'.val ≠ e.val := fun h => hconf.1 (Subtype.ext h.symm)
          rcases hgAB with hgA | hgB
          · exact (hAempty g hgA).elim
          · have hgeq : g = gb := hBeq g hgB
            subst hgeq
            exact Or.inr (hstep hgb_link hgy hfy (hAempty f'.val) hfB hfne (Or.inr rfl))
    have h1 : (G.incidenceSet b' \ {gb}).ncard ≤ 2 :=
      incidence_sdiff_singleton_ncard_le hgb_link.inc_right (hdeg b')
    have hu := Set.ncard_union_le ({gb} : Set (Fin m)) (G.incidenceSet b' \ {gb})
    have hle := Set.ncard_le_ncard hCsub (Set.toFinite _)
    rw [Set.ncard_singleton] at hu
    omega
  · have hAempty : ∀ g, g ∉ A := fun g hg => hAne ⟨g, hg⟩
    have hBempty : ∀ g, g ∉ B := fun g hg => hBne ⟨g, hg⟩
    have hCempty : C = ∅ := by
      ext f
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hf
      rcases hCmem f hf with h | h | ⟨g, hgAB, _, _, _⟩
      · exact hAempty f h
      · exact hBempty f h
      · rcases hgAB with h | h
        · exact hAempty g h
        · exact hBempty g h
    rw [hCempty, Set.ncard_empty]
    omega

private lemma case_at_most_one_cubic {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (hloop : G.Loopless) (hdeg : ∀ v, (G.incidenceSet v).ncard ≤ 3)
    (hcubic : ({v : Fin n | (G.incidenceSet v).ncard = 3}).ncard ≤ 1) :
    ∃ col : G.edgeSet → Fin 6, IsStarEdgeColoring G col := by
  classical
  let : Fintype G.edgeSet := (Set.toFinite G.edgeSet).fintype
  let U : Set (Fin n) := {v : Fin n | (G.incidenceSet v).ncard = 3}
  have hU : U.Subsingleton := fun _ hx _ hy => (Set.ncard_le_one_iff (Set.toFinite U)).mp hcubic hx hy
  have hnotU : ∀ v, v ∉ U → (G.incidenceSet v).ncard ≤ 2 := by
    intro v hv
    have h3 : (G.incidenceSet v).ncard ≤ 3 := hdeg v
    have hne : (G.incidenceSet v).ncard ≠ 3 := hv
    omega
  let S : Finset G.edgeSet := Finset.univ.filter (fun e => ∃ u ∈ U, G.Inc e.val u)
  have hScard : S.card ≤ 6 := by
    by_cases hUne : U.Nonempty
    · obtain ⟨u, hu⟩ := hUne
      have hsub : Subtype.val '' (S : Set G.edgeSet) ⊆ G.incidenceSet u := by
        rintro x ⟨e, heS, rfl⟩
        have he' : ∃ u' ∈ U, G.Inc e.val u' := (Finset.mem_filter.mp heS).2
        obtain ⟨u', hu', hinc⟩ := he'
        have heq : u' = u := hU hu' hu
        exact heq ▸ hinc
      have hle : (S : Set G.edgeSet).ncard ≤ (G.incidenceSet u).ncard := by
        rw [← Set.ncard_image_of_injective (S : Set G.edgeSet) Subtype.val_injective]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at hle
      have h3 := hdeg u
      omega
    · have hSempty : S = ∅ := by
        ext e
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨u, hu, _⟩
        exact hUne ⟨u, hu⟩
      rw [hSempty]
      simp
  let eqv : S ≃ Fin S.card := S.equivFin
  let col₀ : G.edgeSet → Fin 6 :=
    fun e => if he : e ∈ S then Fin.castLE hScard (eqv ⟨e, he⟩) else 0
  have hcol₀ : ∀ e ∈ S, ∀ f ∈ S, StrongConflict G e f → col₀ e ≠ col₀ f := by
    intro e he f hf hconf heq
    simp only [col₀, he, hf, ↓reduceDIte] at heq
    have h1 : eqv ⟨e, he⟩ = eqv ⟨f, hf⟩ := Fin.castLE_injective hScard heq
    have h2 : (⟨e, he⟩ : S) = ⟨f, hf⟩ := eqv.injective h1
    exact hconf.1 (congrArg Subtype.val h2)
  have hdegS : ∀ e : G.edgeSet, e ∉ S → ({f : G.edgeSet | StrongConflict G e f}).ncard ≤ 5 := by
    intro e heS
    have heU : ∀ u ∈ U, ¬ G.Inc e.val u := by
      intro u hu hinc
      exact heS (Finset.mem_filter.mpr ⟨Finset.mem_univ e, ⟨u, hu, hinc⟩⟩)
    exact conflict_ncard_le_five_of_not_inc_cubic hloop hdeg hU hnotU e heU
  obtain ⟨col, hcol⟩ := exists_strongEdgeColoring_extend G S col₀ hcol₀ hdegS
  exact ⟨col, hcol.toIsStarEdgeColoring⟩

private lemma case_max_deg_le_two {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (hloop : G.Loopless) (hdeg2 : ∀ v, (G.incidenceSet v).ncard ≤ 2) :
    ∃ col : G.edgeSet → Fin 6, IsStarEdgeColoring G col := by
  have hdeg3 : ∀ v, (G.incidenceSet v).ncard ≤ 3 := fun v => (hdeg2 v).trans (by omega)
  have hcubic : ({v : Fin n | (G.incidenceSet v).ncard = 3}).ncard ≤ 1 := by
    have hempty : {v : Fin n | (G.incidenceSet v).ncard = 3} = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      have := hdeg2 v
      have hv' : (G.incidenceSet v).ncard = 3 := hv
      omega
    rw [hempty, Set.ncard_empty]
    omega
  exact case_at_most_one_cubic G hloop hdeg3 hcubic

/-! ### Case 4: Subcubic multiforests (no simple cycle of length at least 3) -/

private def HasNoLongCycle {n m : ℕ} (G : Graph (Fin n) (Fin m)) : Prop :=
  ∀ (k : ℕ) (v : Fin (k + 3) → Fin n) (e : Fin (k + 3) → G.edgeSet),
    Function.Injective v → ¬ ∀ i : Fin (k + 3), G.IsLink (e i).val (v i) (v (i + 1))

private def IsSimplePath {n m : ℕ} (G : Graph (Fin n) (Fin m)) (d : ℕ)
    (p : Fin (d + 1) → Fin n) : Prop :=
  Function.Injective p ∧ ∀ i : Fin d, G.Adj (p i.castSucc) (p i.succ)

private lemma hasNoLongCycle_of_le {n m : ℕ} {H G : Graph (Fin n) (Fin m)}
    (hle : H ≤ G) (hnc : HasNoLongCycle G) : HasNoLongCycle H := by
  intro k v e hv hlink
  exact hnc k v (fun i => ⟨(e i).val, hle.edgeSet_mono (e i).prop⟩) hv
    (fun i => (hlink i).mono hle)

private lemma hasNoLongCycle_adj {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    (hnc : HasNoLongCycle G) (k : ℕ) (v : Fin (k + 3) → Fin n)
    (hv : Function.Injective v) (hadj : ∀ i : Fin (k + 3), G.Adj (v i) (v (i + 1))) : False := by
  let e : Fin (k + 3) → G.edgeSet := fun i =>
    ⟨(hadj i).choose, (hadj i).choose_spec.edge_mem⟩
  exact hnc k v e hv (fun i => (hadj i).choose_spec)

private lemma fin_add_one_val_of_lt {k : ℕ} (i : Fin (k + 3)) (hi : i.val + 1 < k + 3) :
    (i + 1).val = i.val + 1 := by
  rw [Fin.val_add, Fin.val_one']
  rw [Nat.mod_eq_of_lt (by omega : 1 < k + 3), Nat.mod_eq_of_lt hi]

private lemma fin_add_one_val_of_last {k : ℕ} (i : Fin (k + 3)) (hi : i.val = k + 2) :
    (i + 1).val = 0 := by
  rw [Fin.val_add, Fin.val_one']
  rw [Nat.mod_eq_of_lt (by omega : 1 < k + 3), hi]
  exact Nat.mod_self (k + 3)

private lemma not_adj_back_of_isSimplePath {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    (hnc : HasNoLongCycle G) {d : ℕ} {p : Fin (d + 1) → Fin n}
    (hp : IsSimplePath G d p) {a b : Fin (d + 1)} (hab : a.val + 2 ≤ b.val) :
    ¬ G.Adj (p b) (p a) := by
  intro hadj
  let k : ℕ := b.val - a.val - 2
  have hk : a.val + (k + 2) = b.val := by omega
  let v : Fin (k + 3) → Fin n := fun i => p ⟨a.val + i.val, by omega⟩
  have hv : Function.Injective v := by
    intro i j hij
    have h1 := hp.1 hij
    have h2 : a.val + i.val = a.val + j.val := congrArg Fin.val h1
    exact Fin.ext (by omega)
  have hcyc : ∀ i : Fin (k + 3), G.Adj (v i) (v (i + 1)) := by
    intro i
    by_cases hi : i.val + 1 < k + 3
    · have hval : (i + 1).val = i.val + 1 := fin_add_one_val_of_lt i hi
      let j : Fin d := ⟨a.val + i.val, by omega⟩
      have h1 : v i = p j.castSucc := rfl
      have h2 : v (i + 1) = p j.succ := by
        dsimp [v, j]
        congr 1
        exact Fin.ext (by simp [hval]; omega)
      rw [h1, h2]
      exact hp.2 j
    · have hlast : i.val = k + 2 := by omega
      have hval : (i + 1).val = 0 := fin_add_one_val_of_last i hlast
      have h1 : v i = p b := by
        dsimp [v]
        congr 1
        exact Fin.ext (by dsimp only; omega)
      have h2 : v (i + 1) = p a := by
        dsimp [v]
        congr 1
        exact Fin.ext (by simp [hval])
      rw [h1, h2]
      exact hadj
  exact hasNoLongCycle_adj hnc k v hv hcyc

private lemma isSimplePath_length_lt {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    {d : ℕ} {p : Fin (d + 1) → Fin n} (hp : IsSimplePath G d p) : d < n := by
  have hle : Fintype.card (Fin (d + 1)) ≤ Fintype.card (Fin n) :=
    Fintype.card_le_of_injective p hp.1
  simp only [Fintype.card_fin] at hle
  omega

private lemma exists_max_simplePath {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    (hloop : G.Loopless) (hE : G.edgeSet.Nonempty) :
    ∃ (d : ℕ) (p : Fin (d + 1) → Fin n),
      1 ≤ d ∧ IsSimplePath G d p ∧ ∀ d' p', IsSimplePath G d' p' → d' ≤ d := by
  classical
  have : G.Loopless := hloop
  obtain ⟨e, he⟩ := hE
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  have hne : x ≠ y := hxy.ne
  let p1 : Fin 2 → Fin n := fun i => if i.val = 0 then x else y
  have hp1 : IsSimplePath G 1 p1 := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · simp [p1] at hij; exact (hne hij).elim
      · simp [p1] at hij; exact (hne hij.symm).elim
      · rfl
    · intro i
      fin_cases i
      simpa [p1] using hxy.adj
  have h1lt : 1 < n := isSimplePath_length_lt hp1
  let S : Finset ℕ := (Finset.range n).filter (fun d => ∃ p, IsSimplePath G d p)
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1lt, ⟨p1, hp1⟩⟩
  let d : ℕ := S.max' ⟨1, h1S⟩
  have hdS : d ∈ S := Finset.max'_mem S ⟨1, h1S⟩
  obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hdS).2
  refine ⟨d, p, Finset.le_max' S 1 h1S, hp, ?_⟩
  intro d' p' hp'
  have hd'S : d' ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (isSimplePath_length_lt hp'), ⟨p', hp'⟩⟩
  exact Finset.le_max' S d' hd'S

private lemma extend_simplePath {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    {d : ℕ} {p : Fin (d + 1) → Fin n} (hp : IsSimplePath G d p)
    {w : Fin n} (hw : w ∉ Set.range p) (hadj : G.Adj (p (Fin.last d)) w) :
    ∃ p', IsSimplePath G (d + 1) p' := by
  let p' : Fin (d + 2) → Fin n := fun i =>
    if h : i.val ≤ d then p ⟨i.val, by omega⟩ else w
  refine ⟨p', ?_, ?_⟩
  · intro i j hij
    dsimp only [p'] at hij
    split_ifs at hij with hi hj hj
    · have h1 := hp.1 hij
      exact Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) h1)
    · exact (hw ⟨⟨i.val, by omega⟩, hij⟩).elim
    · exact (hw ⟨⟨j.val, by omega⟩, hij.symm⟩).elim
    · exact Fin.ext (by omega)
  · intro i
    by_cases hi : i.val < d
    · have h1 : p' i.castSucc = p ⟨i.val, by omega⟩ := by
        dsimp only [p']
        rw [dif_pos (by simp; omega)]
        congr 1
      have h2 : p' i.succ = p ⟨i.val + 1, by omega⟩ := by
        dsimp only [p']
        rw [dif_pos (by simp; omega)]
        congr 1
      rw [h1, h2]
      exact hp.2 ⟨i.val, hi⟩
    · have hid : i.val = d := by omega
      have h1 : p' i.castSucc = p (Fin.last d) := by
        dsimp only [p']
        rw [dif_pos (by simp; omega)]
        congr 1
        exact Fin.ext (by simp [hid])
      have h2 : p' i.succ = w := by
        dsimp only [p']
        rw [dif_neg (by simp; omega)]
      rw [h1, h2]
      exact hadj

private lemma max_path_leaf {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    (hloop : G.Loopless) (hnc : HasNoLongCycle G)
    {d : ℕ} {p : Fin (d + 1) → Fin n} (hd : 1 ≤ d) (hp : IsSimplePath G d p)
    (hmax : ∀ d' p', IsSimplePath G d' p' → d' ≤ d)
    {w : Fin n} (hadj : G.Adj (p (Fin.last d)) w) :
    w = p ⟨d - 1, by omega⟩ := by
  have : G.Loopless := hloop
  by_cases hw : w ∈ Set.range p
  · obtain ⟨j, rfl⟩ := hw
    by_cases hjd : j.val = d
    · have hjlast : j = Fin.last d := Fin.ext hjd
      rw [hjlast] at hadj
      exact (hadj.ne rfl).elim
    · by_cases hjp : j.val = d - 1
      · congr 1
        exact Fin.ext hjp
      · have hle : j.val + 2 ≤ (Fin.last d).val := by simp; omega
        exact (not_adj_back_of_isSimplePath hnc hp hle hadj).elim
  · obtain ⟨p', hp'⟩ := extend_simplePath hp hw hadj
    have := hmax (d + 1) p' hp'
    omega

private lemma max_path_penultimate_neighbors {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    (hloop : G.Loopless) (hnc : HasNoLongCycle G)
    {d : ℕ} {p : Fin (d + 1) → Fin n} (hd : 1 ≤ d) (hp : IsSimplePath G d p)
    (hmax : ∀ d' p', IsSimplePath G d' p' → d' ≤ d)
    {w : Fin n} (hadj : G.Adj (p ⟨d - 1, by omega⟩) w) :
    (∃ h2 : 2 ≤ d, w = p ⟨d - 2, by omega⟩) ∨
      ∀ z, G.Adj w z → z = p ⟨d - 1, by omega⟩ := by
  have : G.Loopless := hloop
  by_cases hw : w ∈ Set.range p
  · obtain ⟨j, rfl⟩ := hw
    by_cases hjd : j.val = d
    · right
      have hjlast : j = Fin.last d := Fin.ext hjd
      rw [hjlast]
      intro z hz
      exact max_path_leaf hloop hnc hd hp hmax hz
    · by_cases hju : j.val = d - 1
      · have hjeq : j = ⟨d - 1, by omega⟩ := Fin.ext hju
        rw [hjeq] at hadj
        exact (hadj.ne rfl).elim
      · by_cases hj2 : j.val + 1 = d - 1
        · left
          refine ⟨by omega, ?_⟩
          congr 1
          exact Fin.ext (by dsimp only; omega)
        · have hle : j.val + 2 ≤ (⟨d - 1, by omega⟩ : Fin (d + 1)).val := by simp; omega
          exact (not_adj_back_of_isSimplePath hnc hp hle hadj).elim
  · right
    let p' : Fin (d + 1) → Fin n := fun i => if i = Fin.last d then w else p i
    have hp' : IsSimplePath G d p' := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        dsimp only [p'] at hij
        split_ifs at hij with hi hj hj
        · exact hi.trans hj.symm
        · exact (hw ⟨j, hij.symm⟩).elim
        · exact (hw ⟨i, hij⟩).elim
        · exact hp.1 hij
      · intro i
        have hcast : i.castSucc ≠ Fin.last d := by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        by_cases hi : i.val + 1 = d
        · have hsucc : i.succ = Fin.last d := Fin.ext (by simp [hi])
          have h1 : p' i.castSucc = p ⟨d - 1, by omega⟩ := by
            simp only [p', if_neg hcast]
            congr 1
            exact Fin.ext (by simp; omega)
          have h2 : p' i.succ = w := by simp only [p', if_pos hsucc]
          rw [h1, h2]
          exact hadj
        · have hsucc : i.succ ≠ Fin.last d := by
            intro h
            have := congrArg Fin.val h
            simp at this
            omega
          simp only [p', if_neg hcast, if_neg hsucc]
          exact hp.2 i
    intro z hz
    have hlast : p' (Fin.last d) = w := by simp [p']
    have hpen : p' ⟨d - 1, by omega⟩ = p ⟨d - 1, by omega⟩ := by
      have hne : (⟨d - 1, by omega⟩ : Fin (d + 1)) ≠ Fin.last d := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp [p', hne]
    rw [← hpen]
    exact max_path_leaf hloop hnc hd hp' hmax (hlast.symm ▸ hz)

private lemma inc_u_of_inc_leaf {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    {u v : Fin n} (hleaf : ∀ w, G.Adj v w → w = u)
    {e : Fin m} (he : G.Inc e v) : G.Inc e u := by
  obtain ⟨y, hy⟩ := he
  have hyu : y = u := hleaf y hy.adj
  exact hyu ▸ hy.inc_right

private lemma isLink_of_inc_inc_ne {V E : Type*} {G : Graph V E} {e : E} {u v : V}
    (hu : G.Inc e u) (hv : G.Inc e v) (hne : v ≠ u) : G.IsLink e u v := by
  obtain ⟨y, hy⟩ := hu
  rcases hv.eq_or_eq_of_isLink hy with rfl | rfl
  · exact (hne rfl).elim
  · exact hy

private lemma exists_strongEdgeColoring_multiforest {n m : ℕ} :
    ∀ k : ℕ, ∀ (G : Graph (Fin n) (Fin m)),
      G.edgeSet.ncard = k → G.Loopless →
      (∀ v, (G.incidenceSet v).ncard ≤ 3) → HasNoLongCycle G →
      ∃ col : G.edgeSet → Fin 6, IsStrongEdgeColoring G col := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G hk hloop hdeg hnc
    by_cases hE : G.edgeSet.Nonempty
    · obtain ⟨d, p, hd, hp, hmax⟩ := exists_max_simplePath hloop hE
      let v : Fin n := p (Fin.last d)
      let u : Fin n := p ⟨d - 1, by omega⟩
      have hleaf : ∀ w, G.Adj v w → w = u := fun w hw =>
        max_path_leaf hloop hnc hd hp hmax hw
      have huv : G.Adj u v := by
        have h := hp.2 ⟨d - 1, by omega⟩
        have h1 : p (⟨d - 1, by omega⟩ : Fin d).castSucc = u := rfl
        have h2 : p (⟨d - 1, by omega⟩ : Fin d).succ = v := by
          dsimp [v]; congr 1; exact Fin.ext (by simp; omega)
        rwa [h1, h2] at h
      obtain ⟨e₀, he₀_link⟩ := huv
      have he₀_mem : e₀ ∈ G.edgeSet := he₀_link.edge_mem
      let G' : Graph (Fin n) (Fin m) := G.deleteEdges {e₀}
      have : G.Loopless := hloop
      have hG'le : G' ≤ G := Graph.deleteEdges_le
      have hG'loop : G'.Loopless := Graph.Loopless.anti hG'le
      have hG'deg : ∀ x, (G'.incidenceSet x).ncard ≤ 3 := by
        intro x
        have hsub : G'.incidenceSet x ⊆ G.incidenceSet x := fun _ h => h.mono hG'le
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hdeg x)
      have hG'nc : HasNoLongCycle G' := hasNoLongCycle_of_le hG'le hnc
      have hG'card : G'.edgeSet.ncard < k := by
        have hpos : 0 < G.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hE
        have hdiff : G'.edgeSet = G.edgeSet \ {e₀} := rfl
        rw [hdiff, Set.ncard_sdiff_singleton_of_mem he₀_mem]
        omega
      obtain ⟨col', hcol'⟩ := ih G'.edgeSet.ncard hG'card G' rfl hG'loop hG'deg hG'nc
      let e₀s : G.edgeSet := ⟨e₀, he₀_mem⟩
      let Sconf : Set G'.edgeSet :=
        {f : G'.edgeSet | StrongConflict G e₀s ⟨f.val, hG'le.edgeSet_mono f.prop⟩}
      have hG'inc_u : (G'.incidenceSet u).ncard ≤ 2 := by
        have heq : G'.incidenceSet u = G.incidenceSet u \ {e₀} := by
          ext f
          simp [G', Graph.deleteEdges_inc]
        rw [heq]
        exact incidence_sdiff_singleton_ncard_le he₀_link.inc_left (hdeg u)
      have hSconf_card : Sconf.ncard ≤ 4 := by
        let Bad : Set (Fin m) := Subtype.val '' Sconf
        suffices hBad : Bad.ncard ≤ 4 by
          rwa [← Set.ncard_image_of_injective Sconf Subtype.val_injective]
        by_cases h2 : 2 ≤ d
        · let x : Fin n := p ⟨d - 2, by omega⟩
          have hxu : G.Adj x u := by
            have h := hp.2 ⟨d - 2, by omega⟩
            have h1 : p (⟨d - 2, by omega⟩ : Fin d).castSucc = x := rfl
            have h2' : p (⟨d - 2, by omega⟩ : Fin d).succ = u := by
              dsimp [u]; congr 1; exact Fin.ext (by simp; omega)
            rwa [h1, h2'] at h
          obtain ⟨e₁, he₁_link⟩ := hxu
          have hBadSub : Bad ⊆ G'.incidenceSet u ∪ (G.incidenceSet x \ {e₁}) := by
            rintro f ⟨f', hconf, rfl⟩
            have hfne0 : f'.val ≠ e₀ := f'.prop.2
            by_cases hfu : G.Inc f'.val u
            · exact Or.inl (Graph.deleteEdges_inc.mpr ⟨hfu, hfne0⟩)
            · right
              rcases hconf.2 with ⟨a, hea, hfa⟩ | ⟨g, ⟨a, hea, hga⟩, ⟨b, hgb, hfb⟩⟩
              · rcases hea.eq_or_eq_of_isLink he₀_link with rfl | rfl
                · exact (hfu hfa).elim
                · exact (hfu (inc_u_of_inc_leaf hleaf hfa)).elim
              · have hgu : G.Inc g.val u := by
                  rcases hea.eq_or_eq_of_isLink he₀_link with rfl | rfl
                  · exact hga
                  · exact inc_u_of_inc_leaf hleaf hga
                have hbu : b ≠ u := fun h => hfu (h ▸ hfb)
                have hgb_link : G.IsLink g.val u b := isLink_of_inc_inc_ne hgu hgb hbu
                obtain ⟨c, hfc⟩ := hfb
                have hcu : c ≠ u := fun h => hfu (h ▸ hfc.inc_right)
                rcases max_path_penultimate_neighbors hloop hnc hd hp hmax hgb_link.adj with
                  ⟨_, hbx⟩ | hbleaf
                · have hfx : G.Inc f'.val x := by
                    have hfb' : G.Inc f'.val b := hfc.inc_left
                    rwa [hbx] at hfb'
                  refine ⟨hfx, ?_⟩
                  intro hfe₁
                  exact hfu (hfe₁ ▸ he₁_link.inc_right)
                · exact (hcu (hbleaf c hfc.adj)).elim
          have hxcard : (G.incidenceSet x \ {e₁}).ncard ≤ 2 :=
            incidence_sdiff_singleton_ncard_le he₁_link.inc_left (hdeg x)
          have hle := Set.ncard_le_ncard hBadSub (Set.toFinite _)
          have hu := Set.ncard_union_le (G'.incidenceSet u) (G.incidenceSet x \ {e₁})
          omega
        · have hBadSub : Bad ⊆ G'.incidenceSet u := by
            rintro f ⟨f', hconf, rfl⟩
            have hfne0 : f'.val ≠ e₀ := f'.prop.2
            by_cases hfu : G.Inc f'.val u
            · exact Graph.deleteEdges_inc.mpr ⟨hfu, hfne0⟩
            · rcases hconf.2 with ⟨a, hea, hfa⟩ | ⟨g, ⟨a, hea, hga⟩, ⟨b, hgb, hfb⟩⟩
              · rcases hea.eq_or_eq_of_isLink he₀_link with rfl | rfl
                · exact (hfu hfa).elim
                · exact (hfu (inc_u_of_inc_leaf hleaf hfa)).elim
              · have hgu : G.Inc g.val u := by
                  rcases hea.eq_or_eq_of_isLink he₀_link with rfl | rfl
                  · exact hga
                  · exact inc_u_of_inc_leaf hleaf hga
                have hbu : b ≠ u := fun h => hfu (h ▸ hfb)
                have hgb_link : G.IsLink g.val u b := isLink_of_inc_inc_ne hgu hgb hbu
                obtain ⟨c, hfc⟩ := hfb
                have hcu : c ≠ u := fun h => hfu (h ▸ hfc.inc_right)
                rcases max_path_penultimate_neighbors hloop hnc hd hp hmax hgb_link.adj with
                  ⟨h2', _⟩ | hbleaf
                · exact (h2 h2').elim
                · exact (hcu (hbleaf c hfc.adj)).elim
          have hle := Set.ncard_le_ncard hBadSub (Set.toFinite _)
          omega
      have himg : (col' '' Sconf).ncard < 6 := by
        have := Set.ncard_image_le (f := col') (Set.toFinite Sconf)
        omega
      obtain ⟨c₀, hc₀⟩ := exists_notMem_of_ncard_lt_six himg
      let col : G.edgeSet → Fin 6 := fun e =>
        if h : e.val = e₀ then c₀ else col' ⟨e.val, ⟨e.prop, h⟩⟩
      refine ⟨col, ?_⟩
      intro e₁ e₂ hconf
      by_cases h1 : e₁.val = e₀
      · have h2 : e₂.val ≠ e₀ := fun h => hconf.1 (Subtype.ext (h1.trans h.symm))
        simp only [col, h1, h2, ↓reduceDIte]
        intro heq
        have he1_eq : e₁ = e₀s := Subtype.ext h1
        have hconf' : StrongConflict G e₀s ⟨e₂.val, e₂.prop⟩ := he1_eq ▸ hconf
        exact hc₀ ⟨⟨e₂.val, ⟨e₂.prop, h2⟩⟩, hconf', heq.symm⟩
      · by_cases h2 : e₂.val = e₀
        · simp only [col, h1, h2, ↓reduceDIte]
          intro heq
          have he2_eq : e₂ = e₀s := Subtype.ext h2
          have hconf' : StrongConflict G e₀s ⟨e₁.val, e₁.prop⟩ := he2_eq ▸ hconf.symm
          exact hc₀ ⟨⟨e₁.val, ⟨e₁.prop, h1⟩⟩, hconf', heq⟩
        · simp only [col, h1, h2, ↓reduceDIte]
          let e₁' : G'.edgeSet := ⟨e₁.val, ⟨e₁.prop, h1⟩⟩
          let e₂' : G'.edgeSet := ⟨e₂.val, ⟨e₂.prop, h2⟩⟩
          apply hcol' e₁' e₂'
          refine ⟨fun h => hconf.1 (Subtype.ext (congrArg (Subtype.val : G'.edgeSet → Fin m) h)), ?_⟩
          rcases hconf.2 with ⟨w, hw1, hw2⟩ | ⟨g, ⟨a, ha1, hga⟩, ⟨b, hgb, hb2⟩⟩
          · exact Or.inl ⟨w, Graph.deleteEdges_inc.mpr ⟨hw1, h1⟩,
              Graph.deleteEdges_inc.mpr ⟨hw2, h2⟩⟩
          · by_cases hg0 : g.val = e₀
            · rw [hg0] at hga hgb
              have h1u : G.Inc e₁.val u := by
                rcases hga.eq_or_eq_of_isLink he₀_link with rfl | rfl
                · exact ha1
                · exact inc_u_of_inc_leaf hleaf ha1
              have h2u : G.Inc e₂.val u := by
                rcases hgb.eq_or_eq_of_isLink he₀_link with rfl | rfl
                · exact hb2
                · exact inc_u_of_inc_leaf hleaf hb2
              exact Or.inl ⟨u, Graph.deleteEdges_inc.mpr ⟨h1u, h1⟩,
                Graph.deleteEdges_inc.mpr ⟨h2u, h2⟩⟩
            · exact Or.inr ⟨⟨g.val, ⟨g.prop, hg0⟩⟩,
                ⟨a, Graph.deleteEdges_inc.mpr ⟨ha1, h1⟩, Graph.deleteEdges_inc.mpr ⟨hga, hg0⟩⟩,
                ⟨b, Graph.deleteEdges_inc.mpr ⟨hgb, hg0⟩, Graph.deleteEdges_inc.mpr ⟨hb2, h2⟩⟩⟩
    · refine ⟨fun e => (hE ⟨e.val, e.prop⟩).elim, ?_⟩
      intro e
      exact (hE ⟨e.val, e.prop⟩).elim

private lemma case_multiforest {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (hloop : G.Loopless) (hdeg : ∀ v, (G.incidenceSet v).ncard ≤ 3)
    (hnc : HasNoLongCycle G) :
    ∃ col : G.edgeSet → Fin 6, IsStarEdgeColoring G col := by
  obtain ⟨col, hcol⟩ := exists_strongEdgeColoring_multiforest G.edgeSet.ncard G rfl hloop hdeg hnc
  exact ⟨col, hcol.toIsStarEdgeColoring⟩

/-! ### Assembly of `H1` -/

theorem h1 : OMA.R_opg_star_chromatic_index_of_cubic_graphs_R1.H1 := by
  intro n m G hloop hdeg hcases
  rcases hcases with hedge | hdeg2 | hcubic | hnc | hconf
  · exact case_small_edges G hedge
  · exact case_max_deg_le_two G hloop hdeg2
  · exact case_at_most_one_cubic G hloop hdeg hcubic
  · exact case_multiforest G hloop hdeg hnc
  · exact case_conflict_deg_le_five G hconf

end SubcubicStarH1

theorem OMA.solution : OMA.R_opg_star_chromatic_index_of_cubic_graphs_R1.H1 :=
  SubcubicStarH1.h1
