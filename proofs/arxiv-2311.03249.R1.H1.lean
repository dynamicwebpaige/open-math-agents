import OMAReductions.R_arxiv_2311_03249_R1
import Mathlib.Logic.Relation

-- Proof of step H1 of reduction R1 of arxiv-2311.03249
-- Credit: @dynamicwebpaige
-- Proves the Gallai-colouring (rainbow-triangle-free 3-edge-colouring) Erdős–Hajnal theorem
-- with explicit parameters ε = 1 / 3 and C = 1 via Gallai's disconnectivity theorem and
-- the product inequality f_0(V) * f_1(V) * f_2(V) ≥ |V|.

open OMA.S_arxiv_2311_03249

namespace EHMulticolorH1

/-- A symmetric 3-edge-colouring is rainbow-free if every triangle uses at most two colours. -/
def RainbowFree {n : ℕ} (c : EdgeColoring n 3) : Prop :=
  ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
    c u v = c u w ∨ c u v = c v w ∨ c u w = c v w

/-- A vertex subset misses a specific colour `a`. -/
def MissesColor {n : ℕ} (c : EdgeColoring n 3) (a : Fin 3) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v ≠ a

/-- A bipartition of `V` into nonempty parts with no cross-edge of some colour `γ`. -/
def HasCut {n : ℕ} (c : EdgeColoring n 3) (V : Finset (Fin n)) : Prop :=
  ∃ γ : Fin 3, ∃ A B : Finset (Fin n),
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = V ∧
      ∀ u ∈ A, ∀ v ∈ B, c u v ≠ γ

/-- One step along a colour-`γ` edge inside `V'`. -/
def GammaStep {n : ℕ} (c : EdgeColoring n 3) (V' : Finset (Fin n)) (γ : Fin 3)
    (a b : Fin n) : Prop :=
  a ∈ V' ∧ b ∈ V' ∧ a ≠ b ∧ c a b = γ

/-- Reachability in the colour-`γ` subgraph induced on `V'`. -/
def GammaReach {n : ℕ} (c : EdgeColoring n 3) (V' : Finset (Fin n)) (γ : Fin 3) :
    Fin n → Fin n → Prop :=
  Relation.ReflTransGen (GammaStep c V' γ)

lemma pattern_three_three_pairwise_ne (pattern : EdgeColoring 3 3)
    (hpat_sym : IsSymmetric pattern) (hpat_use : UsesEveryColor pattern) :
    pattern 0 1 ≠ pattern 0 2 ∧ pattern 0 1 ≠ pattern 1 2 ∧ pattern 0 2 ≠ pattern 1 2 := by
  classical
  have hmem : ∀ a : Fin 3, a = pattern 0 1 ∨ a = pattern 0 2 ∨ a = pattern 1 2 := by
    intro a
    obtain ⟨u, v, huv, rfl⟩ := hpat_use a
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (hpat_sym 1 0)
    · exact absurd rfl huv
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (hpat_sym 2 0))
    · exact Or.inr (Or.inr (hpat_sym 2 1))
    · exact absurd rfl huv
  have hnot_two : ∀ x y : Fin 3, (∀ a : Fin 3, a = x ∨ a = y) → False := by
    intro x y hxy
    have hsub : (Finset.univ : Finset (Fin 3)) ⊆ ({x, y} : Finset (Fin 3)) := by
      intro a _
      simp [hxy a]
    have h1 : 3 ≤ ({x, y} : Finset (Fin 3)).card := by
      simpa using Finset.card_le_card hsub
    have h2 : ({x, y} : Finset (Fin 3)).card ≤ 2 := by
      calc ({x, y} : Finset (Fin 3)).card ≤ ({y} : Finset (Fin 3)).card + 1 :=
            Finset.card_insert_le x {y}
        _ = 2 := by simp
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    exact hnot_two (pattern 0 2) (pattern 1 2) (fun a => by
      rcases hmem a with h | h | h
      · exact Or.inl (h.trans heq)
      · exact Or.inl h
      · exact Or.inr h)
  · intro heq
    exact hnot_two (pattern 0 2) (pattern 1 2) (fun a => by
      rcases hmem a with h | h | h
      · exact Or.inr (h.trans heq)
      · exact Or.inl h
      · exact Or.inr h)
  · intro heq
    exact hnot_two (pattern 0 1) (pattern 1 2) (fun a => by
      rcases hmem a with h | h | h
      · exact Or.inl h
      · exact Or.inr (h.trans heq)
      · exact Or.inr h)

lemma fin3_eq_of_three_ne {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a : Fin 3) : a = x ∨ a = y ∨ a = z := by
  classical
  let S : Finset (Fin 3) := {x, y, z}
  have hx : x ∉ ({y, z} : Finset (Fin 3)) := by simp [hxy, hxz]
  have hy : y ∉ ({z} : Finset (Fin 3)) := by simp [hyz]
  have hScard : S.card = 3 := by
    simp [S, Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy]
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
  have ha : a ∈ S := by rw [hSuniv]; exact Finset.mem_univ a
  simpa [S] using ha

lemma rainbowFree_of_not_containsPattern {n : ℕ} (pattern : EdgeColoring 3 3)
    (hpat_sym : IsSymmetric pattern) (hpat_use : UsesEveryColor pattern)
    (c : EdgeColoring n 3) (hc_sym : IsSymmetric c) (havoid : ¬ ContainsPattern c pattern) :
    RainbowFree c := by
  obtain ⟨hp01_02, hp01_12, hp02_12⟩ := pattern_three_three_pairwise_ne pattern hpat_sym hpat_use
  intro u v w huv huw hvw
  by_contra hrain
  push Not at hrain
  obtain ⟨hc1, hc2, hc3⟩ := hrain
  have hcov : ∀ a : Fin 3, a = c v w ∨ a = c u w ∨ a = c u v :=
    fin3_eq_of_three_ne hc3.symm hc2.symm hc1.symm
  let opp : Fin 3 → Fin 3 := fun i =>
    match i with
    | ⟨0, _⟩ => pattern 1 2
    | ⟨1, _⟩ => pattern 0 2
    | ⟨2, _⟩ => pattern 0 1
  let pick : Fin 3 → Fin n := fun a =>
    if a = c v w then u else if a = c u w then v else w
  have hpick_vw : pick (c v w) = u := by simp [pick]
  have hpick_uw : pick (c u w) = v := by simp [pick, hc3]
  have hpick_uv : pick (c u v) = w := by simp [pick, hc2, hc1]
  have hopp_inj : Function.Injective opp := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [opp] at hij ⊢
    · exact absurd hij hp02_12.symm
    · exact absurd hij hp01_12.symm
    · exact absurd hij hp02_12
    · exact absurd hij hp01_02.symm
    · exact absurd hij hp01_12
    · exact absurd hij hp01_02
  have hpick_inj : Function.Injective pick := by
    intro a b hab
    rcases hcov a with rfl | rfl | rfl <;> rcases hcov b with rfl | rfl | rfl
    · rfl
    · rw [hpick_vw, hpick_uw] at hab; exact absurd hab huv
    · rw [hpick_vw, hpick_uv] at hab; exact absurd hab huw
    · rw [hpick_uw, hpick_vw] at hab; exact absurd hab huv.symm
    · rfl
    · rw [hpick_uw, hpick_uv] at hab; exact absurd hab hvw
    · rw [hpick_uv, hpick_vw] at hab; exact absurd hab huw.symm
    · rw [hpick_uv, hpick_uw] at hab; exact absurd hab hvw.symm
    · rfl
  have hpick_edge : ∀ a b d : Fin 3, a ≠ b → a ≠ d → b ≠ d → c (pick a) (pick b) = d := by
    intro a b d hab had hbd
    rcases hcov a with rfl | rfl | rfl <;>
    rcases hcov b with rfl | rfl | rfl <;>
    rcases hcov d with rfl | rfl | rfl
    all_goals try exact absurd rfl hab
    all_goals try exact absurd rfl had
    all_goals try exact absurd rfl hbd
    · rw [hpick_vw, hpick_uw]
    · rw [hpick_vw, hpick_uv]
    · rw [hpick_uw, hpick_vw, hc_sym]
    · rw [hpick_uw, hpick_uv]
    · rw [hpick_uv, hpick_vw, hc_sym]
    · rw [hpick_uv, hpick_uw, hc_sym]
  apply havoid
  refine ⟨⟨fun i => pick (opp i), hpick_inj.comp hopp_inj⟩, ?_⟩
  intro i j hij
  have hcol : c (pick (opp i)) (pick (opp j)) = pattern i j := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hpick_edge (pattern 1 2) (pattern 0 2) (pattern 0 1) hp02_12.symm hp01_12.symm hp01_02.symm
    · exact hpick_edge (pattern 1 2) (pattern 0 1) (pattern 0 2) hp01_12.symm hp02_12.symm hp01_02
    · rw [hpat_sym]
      exact hpick_edge (pattern 0 2) (pattern 1 2) (pattern 0 1) hp02_12 hp01_02.symm hp01_12.symm
    · exact absurd rfl hij
    · exact hpick_edge (pattern 0 2) (pattern 0 1) (pattern 1 2) hp01_02.symm hp02_12 hp01_12
    · rw [hpat_sym]
      exact hpick_edge (pattern 0 1) (pattern 1 2) (pattern 0 2) hp01_12 hp01_02 hp02_12.symm
    · rw [hpat_sym]
      exact hpick_edge (pattern 0 1) (pattern 0 2) (pattern 1 2) hp01_02 hp01_12 hp02_12
    · exact absurd rfl hij
  exact congrArg Fin.val hcol

lemma gammaReach_symm {n : ℕ} {c : EdgeColoring n 3} (hc_sym : IsSymmetric c)
    {V' : Finset (Fin n)} {γ : Fin 3} {x y : Fin n}
    (h : GammaReach c V' γ x y) : GammaReach c V' γ y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head
      ⟨hstep.2.1, hstep.1, hstep.2.2.1.symm, (hc_sym _ _).trans hstep.2.2.2⟩ ih

lemma ne_and_color_ne_of_not_gammaReach {n : ℕ} {c : EdgeColoring n 3}
    {V' : Finset (Fin n)} {γ : Fin 3} {x y : Fin n}
    (hx : x ∈ V') (hy : y ∈ V') (hnot : ¬ GammaReach c V' γ x y) :
    x ≠ y ∧ c x y ≠ γ := by
  have hne : x ≠ y := fun h => hnot (h ▸ Relation.ReflTransGen.refl)
  refine ⟨hne, fun hcol => hnot (Relation.ReflTransGen.single ⟨hx, hy, hne, hcol⟩)⟩

lemma gammaReach_mem_left_of_cut {n : ℕ} {c : EdgeColoring n 3}
    {V' A0 B0 : Finset (Fin n)} {γ : Fin 3}
    (hunion : A0 ∪ B0 = V') (hcut : ∀ u ∈ A0, ∀ w ∈ B0, c u w ≠ γ)
    {x y : Fin n} (hreach : GammaReach c V' γ x y) (hx : x ∈ A0) : y ∈ A0 := by
  induction hreach with
  | refl => exact hx
  | @tail q r _ hstep ih =>
    have hq : q ∈ A0 := ih
    have hr : r ∈ A0 ∪ B0 := hunion.symm ▸ hstep.2.1
    rcases Finset.mem_union.mp hr with hrA | hrB
    · exact hrA
    · exact absurd hstep.2.2.2 (hcut q hq r hrB)

lemma exists_not_gammaReach_of_cut {n : ℕ} {c : EdgeColoring n 3} (hc_sym : IsSymmetric c)
    {V' A0 B0 : Finset (Fin n)} {γ : Fin 3}
    (hA0 : A0.Nonempty) (hB0 : B0.Nonempty) (hdisj : Disjoint A0 B0)
    (hunion : A0 ∪ B0 = V') (hcut : ∀ u ∈ A0, ∀ w ∈ B0, c u w ≠ γ) :
    ∀ x ∈ V', ∃ y ∈ V', ¬ GammaReach c V' γ x y := by
  obtain ⟨a0, ha0⟩ := hA0
  obtain ⟨b0, hb0⟩ := hB0
  intro x hx
  have hx' : x ∈ A0 ∪ B0 := hunion.symm ▸ hx
  rcases Finset.mem_union.mp hx' with hxA | hxB
  · refine ⟨b0, hunion ▸ Finset.mem_union_right A0 hb0, fun hreach => ?_⟩
    have hbA : b0 ∈ A0 := gammaReach_mem_left_of_cut hunion hcut hreach hxA
    exact Finset.disjoint_left.mp hdisj hbA hb0
  · refine ⟨a0, hunion ▸ Finset.mem_union_left B0 ha0, fun hreach => ?_⟩
    have hxA : x ∈ A0 :=
      gammaReach_mem_left_of_cut hunion hcut (gammaReach_symm hc_sym hreach) ha0
    exact Finset.disjoint_left.mp hdisj hxA hxB

lemma color_eq_of_gammaReach_left {n : ℕ} {c : EdgeColoring n 3} (hrf : RainbowFree c)
    {V' : Finset (Fin n)} {γ : Fin 3} {x x' y : Fin n}
    (hreach : GammaReach c V' γ x x') (hy : y ∈ V') (hnot : ¬ GammaReach c V' γ x y) :
    ¬ GammaReach c V' γ x' y ∧ c x' y = c x y := by
  induction hreach with
  | refl => exact ⟨hnot, rfl⟩
  | @tail u1 u2 _ hstep ih =>
    obtain ⟨hnot1, hcol1⟩ := ih
    have hnot2 : ¬ GammaReach c V' γ u2 y := fun h2y =>
      hnot1 (Relation.ReflTransGen.head hstep h2y)
    obtain ⟨hu1y, hc1y⟩ := ne_and_color_ne_of_not_gammaReach hstep.1 hy hnot1
    obtain ⟨hu2y, hc2y⟩ := ne_and_color_ne_of_not_gammaReach hstep.2.1 hy hnot2
    have htri := hrf u1 u2 y hstep.2.2.1 hu1y hu2y
    have hceq : c u1 y = c u2 y := by
      rcases htri with h | h | h
      · exact absurd (hstep.2.2.2.symm.trans h) hc1y.symm
      · exact absurd (hstep.2.2.2.symm.trans h) hc2y.symm
      · exact h
    exact ⟨hnot2, hceq.symm.trans hcol1⟩

lemma color_eq_of_gammaReach {n : ℕ} {c : EdgeColoring n 3}
    (hc_sym : IsSymmetric c) (hrf : RainbowFree c)
    {V' : Finset (Fin n)} {γ : Fin 3} {x x' y y' : Fin n}
    (hy : y ∈ V') (hx' : x' ∈ V')
    (hnot : ¬ GammaReach c V' γ x y)
    (hrx : GammaReach c V' γ x x') (hry : GammaReach c V' γ y y') :
    ¬ GammaReach c V' γ x' y' ∧ c x' y' = c x y := by
  obtain ⟨hnot_x'y, hcol_x'y⟩ := color_eq_of_gammaReach_left hrf hrx hy hnot
  have hnot_yx' : ¬ GammaReach c V' γ y x' := fun h => hnot_x'y (gammaReach_symm hc_sym h)
  obtain ⟨hnot_y'x', hcol_y'x'⟩ := color_eq_of_gammaReach_left hrf hry hx' hnot_yx'
  refine ⟨fun h => hnot_y'x' (gammaReach_symm hc_sym h), ?_⟩
  calc c x' y' = c y' x' := hc_sym x' y'
    _ = c y x' := hcol_y'x'
    _ = c x' y := hc_sym y x'
    _ = c x y := hcol_x'y

/-- Gallai's disconnectivity theorem (1967): in every rainbow-triangle-free symmetric
3-edge-colouring of a complete graph on `V` (`|V| ≥ 2`), at least one of the three
monochromatic subgraphs is disconnected. -/
lemma gallai_cut {n : ℕ} {c : EdgeColoring n 3}
    (hc_sym : IsSymmetric c) (hrf : RainbowFree c) :
    ∀ V : Finset (Fin n), 2 ≤ V.card → HasCut c V := by
  classical
  intro V
  induction hcard : V.card using Nat.strong_induction_on generalizing V with
  | h m ih =>
    intro hm
    by_cases hm2 : m = 2
    · have hV2 : V.card = 2 := hcard.trans hm2
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hV2
      let γ : Fin 3 := c x y + 1
      have hne_col : c x y ≠ γ := by
        show c x y ≠ c x y + 1
        generalize c x y = a
        fin_cases a <;> decide
      refine ⟨γ, {x}, {y}, Finset.singleton_nonempty x, Finset.singleton_nonempty y,
        Finset.disjoint_singleton.mpr hxy, by ext z; simp, ?_⟩
      intro u hu w hw
      simp only [Finset.mem_singleton] at hu hw
      subst hu; subst hw
      exact hne_col
    · have hm3 : 3 ≤ m := by omega
      have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hVne
      let V' : Finset (Fin n) := V.erase v
      have hV'card : V'.card = m - 1 := by
        rw [Finset.card_erase_of_mem hv, hcard]
      have hV'lt : V'.card < m := by omega
      have hV'ge2 : 2 ≤ V'.card := by omega
      obtain ⟨γ, A0, B0, hA0, hB0, hdisj0, hunion0, hcut0⟩ :=
        ih V'.card hV'lt V' rfl hV'ge2
      have hnot_all : ∀ x ∈ V', ∃ y ∈ V', ¬ GammaReach c V' γ x y :=
        exists_not_gammaReach_of_cut hc_sym hA0 hB0 hdisj0 hunion0 hcut0
      let Comp : Fin n → Finset (Fin n) := fun x => V'.filter (fun u => GammaReach c V' γ x u)
      have hComp_sub_V' : ∀ x, Comp x ⊆ V' := fun x => Finset.filter_subset _ V'
      have hComp_sub_V : ∀ x, Comp x ⊆ V := fun x => (hComp_sub_V' x).trans (Finset.erase_subset v V)
      have hv_not_Comp : ∀ x, v ∉ Comp x := fun x h =>
        (Finset.notMem_erase v V) (hComp_sub_V' x h)
      have hself_Comp : ∀ x ∈ V', x ∈ Comp x := fun x hx =>
        Finset.mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩
      -- Case 1: some component of G_γ[V'] receives no colour-γ edge from v.
      by_cases hcase1 : ∃ x ∈ V', ∀ u ∈ Comp x, c v u ≠ γ
      · obtain ⟨x, hxV', hno_v⟩ := hcase1
        refine ⟨γ, Comp x, V \ Comp x, ⟨x, hself_Comp x hxV'⟩,
          ⟨v, Finset.mem_sdiff.mpr ⟨hv, hv_not_Comp x⟩⟩,
          Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hComp_sub_V x), ?_⟩
        intro u hu w hw
        obtain ⟨hwV, hwComp⟩ := Finset.mem_sdiff.mp hw
        by_cases hwv : w = v
        · rw [hwv, hc_sym u v]
          exact hno_v u hu
        · have hwV' : w ∈ V' := Finset.mem_erase.mpr ⟨hwv, hwV⟩
          have hnot_xw : ¬ GammaReach c V' γ x w := fun hr =>
            hwComp (Finset.mem_filter.mpr ⟨hwV', hr⟩)
          obtain ⟨huV', hrxu⟩ := Finset.mem_filter.mp hu
          have hnot_uw : ¬ GammaReach c V' γ u w := fun hruw =>
            hnot_xw (hrxu.trans hruw)
          exact (ne_and_color_ne_of_not_gammaReach huV' hwV' hnot_uw).2
      · -- Case 2: v has a colour-γ neighbour in every component of G_γ[V'].
        push Not at hcase1
        -- Key restriction: for x, y in different components and u in Comp x, c v u ∈ {γ, c x y}.
        have hrestrict : ∀ x ∈ V', ∀ y ∈ V', ¬ GammaReach c V' γ x y →
            ∀ u ∈ Comp x, c v u = γ ∨ c v u = c x y := by
          intro x hxV' y hyV' hnot_xy u hu
          obtain ⟨w, hwComp, hcvw⟩ := hcase1 y hyV'
          obtain ⟨huV', hrxu⟩ := Finset.mem_filter.mp hu
          obtain ⟨hwV', hryw⟩ := Finset.mem_filter.mp hwComp
          obtain ⟨hnot_uw, hcuw⟩ :=
            color_eq_of_gammaReach hc_sym hrf hyV' huV' hnot_xy hrxu hryw
          obtain ⟨huw, hcuw_ne⟩ := ne_and_color_ne_of_not_gammaReach huV' hwV' hnot_uw
          have hvu : v ≠ u := (Finset.mem_erase.mp huV').1.symm
          have hvw : v ≠ w := (Finset.mem_erase.mp hwV').1.symm
          have htri := hrf v u w hvu hvw huw
          rcases htri with h | h | h
          · exact Or.inl (h.trans hcvw)
          · exact Or.inr (h.trans hcuw)
          · exact absurd (hcvw.symm.trans h) hcuw_ne.symm
        -- Subcase 2b: some component misses a non-γ colour δ on all cross-edges in V'.
        by_cases hcase2b : ∃ x ∈ V', ∃ δ : Fin 3, δ ≠ γ ∧
            ∀ y ∈ V', ¬ GammaReach c V' γ x y → c x y ≠ δ
        · obtain ⟨x, hxV', δ, hδγ, hno_δ⟩ := hcase2b
          refine ⟨δ, Comp x, V \ Comp x, ⟨x, hself_Comp x hxV'⟩,
            ⟨v, Finset.mem_sdiff.mpr ⟨hv, hv_not_Comp x⟩⟩,
            Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hComp_sub_V x), ?_⟩
          intro u hu w hw
          obtain ⟨hwV, hwComp⟩ := Finset.mem_sdiff.mp hw
          by_cases hwv : w = v
          · obtain ⟨y, hyV', hnot_xy⟩ := hnot_all x hxV'
            rw [hwv, hc_sym u v]
            rcases hrestrict x hxV' y hyV' hnot_xy u hu with h | h
            · exact h ▸ hδγ.symm
            · exact h ▸ hno_δ y hyV' hnot_xy
          · have hwV' : w ∈ V' := Finset.mem_erase.mpr ⟨hwv, hwV⟩
            have hnot_xw : ¬ GammaReach c V' γ x w := fun hr =>
              hwComp (Finset.mem_filter.mpr ⟨hwV', hr⟩)
            obtain ⟨huV', hrxu⟩ := Finset.mem_filter.mp hu
            have hcuw : c u w = c x w :=
              (color_eq_of_gammaReach hc_sym hrf hwV' huV' hnot_xw hrxu
                Relation.ReflTransGen.refl).2
            rw [hcuw]
            exact hno_δ w hwV' hnot_xw
        · -- Subcase 2a: every component sees both non-γ colours, forcing c v u = γ for all u ∈ V'.
          push Not at hcase2b
          let α : Fin 3 := γ + 1
          let β : Fin 3 := γ + 2
          have hαγ : α ≠ γ := by
            show γ + 1 ≠ γ
            fin_cases γ <;> decide
          have hβγ : β ≠ γ := by
            show γ + 2 ≠ γ
            fin_cases γ <;> decide
          have hαβ : α ≠ β := by
            show γ + 1 ≠ γ + 2
            fin_cases γ <;> decide
          have hall_γ : ∀ u ∈ V', c v u = γ := by
            intro u huV'
            obtain ⟨y1, hy1V', hnot1, hcol1⟩ := hcase2b u huV' α hαγ
            obtain ⟨y2, hy2V', hnot2, hcol2⟩ := hcase2b u huV' β hβγ
            have h1 := hrestrict u huV' y1 hy1V' hnot1 u (hself_Comp u huV')
            have h2 := hrestrict u huV' y2 hy2V' hnot2 u (hself_Comp u huV')
            rw [hcol1] at h1
            rw [hcol2] at h2
            rcases h1 with h1 | h1
            · exact h1
            · rcases h2 with h2 | h2
              · exact h2
              · exact absurd (h1.symm.trans h2) hαβ
          refine ⟨α, {v}, V', Finset.singleton_nonempty v, Finset.card_pos.mp (by omega),
            Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v V), ?_, ?_⟩
          · ext z
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, V']
            by_cases hzv : z = v
            · subst hzv; simp [hv]
            · simp [hzv]
          · intro u hu w hw
            simp only [Finset.mem_singleton] at hu
            subst hu
            rw [hall_γ w hw]
            exact hαγ.symm

lemma union_missesColor_of_cut {n : ℕ} {c : EdgeColoring n 3} (hc_sym : IsSymmetric c)
    {γ : Fin 3} {A B S1 S2 : Finset (Fin n)}
    (hS1A : S1 ⊆ A) (hS2B : S2 ⊆ B)
    (hM1 : MissesColor c γ S1) (hM2 : MissesColor c γ S2)
    (hcut : ∀ u ∈ A, ∀ v ∈ B, c u v ≠ γ) :
    MissesColor c γ (S1 ∪ S2) := by
  intro u hu v hv huv
  rcases Finset.mem_union.mp hu with hu1 | hu2 <;>
  rcases Finset.mem_union.mp hv with hv1 | hv2
  · exact hM1 u hu1 v hv1 huv
  · exact hcut u (hS1A hu1) v (hS2B hv2)
  · rw [hc_sym u v]
    exact hcut v (hS1A hv1) u (hS2B hu2)
  · exact hM2 u hu2 v hv2 huv

lemma choose_larger_missesColor {n : ℕ} {c : EdgeColoring n 3} {a : Fin 3}
    {V X Y : Finset (Fin n)} (hXV : X ⊆ V) (hYV : Y ⊆ V)
    (hMX : MissesColor c a X) (hMY : MissesColor c a Y) :
    ∃ Z : Finset (Fin n), Z ⊆ V ∧ MissesColor c a Z ∧ X.card ≤ Z.card ∧ Y.card ≤ Z.card := by
  by_cases h : X.card ≤ Y.card
  · exact ⟨Y, hYV, hMY, h, le_rfl⟩
  · exact ⟨X, hXV, hMX, le_rfl, by omega⟩

/-- Exact product inequality for rainbow-triangle-free 3-edge-colourings:
every nonempty vertex set `V` contains subsets `S0, S1, S2` missing colours `0, 1, 2`
respectively with `|V| ≤ |S0| * |S1| * |S2|`. -/
lemma prod_bound {n : ℕ} {c : EdgeColoring n 3}
    (hc_sym : IsSymmetric c) (hrf : RainbowFree c) :
    ∀ V : Finset (Fin n), V.Nonempty →
      ∃ S0 S1 S2 : Finset (Fin n),
        S0 ⊆ V ∧ S1 ⊆ V ∧ S2 ⊆ V ∧
        MissesColor c 0 S0 ∧ MissesColor c 1 S1 ∧ MissesColor c 2 S2 ∧
        V.card ≤ S0.card * S1.card * S2.card := by
  intro V
  induction hcard : V.card using Nat.strong_induction_on generalizing V with
  | h m ih =>
    intro hVne
    by_cases hm2 : 2 ≤ m
    · obtain ⟨γ, A, B, hAne, hBne, hdisj, hunion, hcut⟩ :=
        gallai_cut hc_sym hrf V (hcard.symm ▸ hm2)
      have hAV : A ⊆ V := hunion ▸ Finset.subset_union_left
      have hBV : B ⊆ V := hunion ▸ Finset.subset_union_right
      have hsum : A.card + B.card = m := by
        rw [← hcard, ← hunion, Finset.card_union_of_disjoint hdisj]
      have hApos : 0 < A.card := Finset.card_pos.mpr hAne
      have hBpos : 0 < B.card := Finset.card_pos.mpr hBne
      have hAlt : A.card < m := by omega
      have hBlt : B.card < m := by omega
      obtain ⟨A0, A1, A2, hA0A, hA1A, hA2A, hMA0, hMA1, hMA2, hprodA⟩ :=
        ih A.card hAlt A rfl hAne
      obtain ⟨B0, B1, B2, hB0B, hB1B, hB2B, hMB0, hMB1, hMB2, hprodB⟩ :=
        ih B.card hBlt B rfl hBne
      fin_cases γ
      · -- γ = 0: take S0 = A0 ∪ B0, and larger of (A1, B1) and (A2, B2).
        obtain ⟨S1, hS1V, hMS1, hA1le, hB1le⟩ :=
          choose_larger_missesColor (hA1A.trans hAV) (hB1B.trans hBV) hMA1 hMB1
        obtain ⟨S2, hS2V, hMS2, hA2le, hB2le⟩ :=
          choose_larger_missesColor (hA2A.trans hAV) (hB2B.trans hBV) hMA2 hMB2
        have hdisj0 : Disjoint A0 B0 := Disjoint.mono hA0A hB0B hdisj
        refine ⟨A0 ∪ B0, S1, S2,
          Finset.union_subset (hA0A.trans hAV) (hB0B.trans hBV), hS1V, hS2V,
          union_missesColor_of_cut hc_sym hA0A hB0B hMA0 hMB0 hcut, hMS1, hMS2, ?_⟩
        rw [Finset.card_union_of_disjoint hdisj0, ← hsum]
        have h1 : A0.card * A1.card * A2.card ≤ A0.card * S1.card * S2.card :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hA1le) hA2le
        have h2 : B0.card * B1.card * B2.card ≤ B0.card * S1.card * S2.card :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hB1le) hB2le
        calc A.card + B.card
            ≤ A0.card * A1.card * A2.card + B0.card * B1.card * B2.card :=
              Nat.add_le_add hprodA hprodB
          _ ≤ A0.card * S1.card * S2.card + B0.card * S1.card * S2.card :=
              Nat.add_le_add h1 h2
          _ = (A0.card + B0.card) * S1.card * S2.card := by ring
      · -- γ = 1: take S1 = A1 ∪ B1, and larger of (A0, B0) and (A2, B2).
        obtain ⟨S0, hS0V, hMS0, hA0le, hB0le⟩ :=
          choose_larger_missesColor (hA0A.trans hAV) (hB0B.trans hBV) hMA0 hMB0
        obtain ⟨S2, hS2V, hMS2, hA2le, hB2le⟩ :=
          choose_larger_missesColor (hA2A.trans hAV) (hB2B.trans hBV) hMA2 hMB2
        have hdisj1 : Disjoint A1 B1 := Disjoint.mono hA1A hB1B hdisj
        refine ⟨S0, A1 ∪ B1, S2,
          hS0V, Finset.union_subset (hA1A.trans hAV) (hB1B.trans hBV), hS2V,
          hMS0, union_missesColor_of_cut hc_sym hA1A hB1B hMA1 hMB1 hcut, hMS2, ?_⟩
        rw [Finset.card_union_of_disjoint hdisj1, ← hsum]
        have h1 : A0.card * A1.card * A2.card ≤ S0.card * A1.card * S2.card :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hA0le) hA2le
        have h2 : B0.card * B1.card * B2.card ≤ S0.card * B1.card * S2.card :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hB0le) hB2le
        calc A.card + B.card
            ≤ A0.card * A1.card * A2.card + B0.card * B1.card * B2.card :=
              Nat.add_le_add hprodA hprodB
          _ ≤ S0.card * A1.card * S2.card + S0.card * B1.card * S2.card :=
              Nat.add_le_add h1 h2
          _ = S0.card * (A1.card + B1.card) * S2.card := by ring
      · -- γ = 2: take S2 = A2 ∪ B2, and larger of (A0, B0) and (A1, B1).
        obtain ⟨S0, hS0V, hMS0, hA0le, hB0le⟩ :=
          choose_larger_missesColor (hA0A.trans hAV) (hB0B.trans hBV) hMA0 hMB0
        obtain ⟨S1, hS1V, hMS1, hA1le, hB1le⟩ :=
          choose_larger_missesColor (hA1A.trans hAV) (hB1B.trans hBV) hMA1 hMB1
        have hdisj2 : Disjoint A2 B2 := Disjoint.mono hA2A hB2B hdisj
        refine ⟨S0, S1, A2 ∪ B2,
          hS0V, hS1V, Finset.union_subset (hA2A.trans hAV) (hB2B.trans hBV),
          hMS0, hMS1, union_missesColor_of_cut hc_sym hA2A hB2B hMA2 hMB2 hcut, ?_⟩
        rw [Finset.card_union_of_disjoint hdisj2, ← hsum]
        have h1 : A0.card * A1.card * A2.card ≤ S0.card * S1.card * A2.card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hA0le hA1le)
        have h2 : B0.card * B1.card * B2.card ≤ S0.card * S1.card * B2.card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hB0le hB1le)
        calc A.card + B.card
            ≤ A0.card * A1.card * A2.card + B0.card * B1.card * B2.card :=
              Nat.add_le_add hprodA hprodB
          _ ≤ S0.card * S1.card * A2.card + S0.card * S1.card * B2.card :=
              Nat.add_le_add h1 h2
          _ = S0.card * S1.card * (A2.card + B2.card) := by ring
    · have hVpos : 0 < V.card := Finset.card_pos.mpr hVne
      have hV1 : V.card = 1 := by omega
      have hmiss : ∀ a : Fin 3, MissesColor c a V := by
        intro a u hu v hv huv
        exact absurd (Finset.card_le_one.mp (by omega : V.card ≤ 1) u hu v hv) huv
      refine ⟨V, V, V, Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _,
        hmiss 0, hmiss 1, hmiss 2, ?_⟩
      rw [← hcard, hV1]

end EHMulticolorH1

open EHMulticolorH1 in
theorem OMA.solution : OMA.R_arxiv_2311_03249_R1.H1 := by
  intro pattern hpat_sym hpat_use
  refine ⟨(1 : ℝ) / 3, 1, by norm_num, by norm_num, ?_⟩
  intro n hn c hc_sym havoid
  have hrf : RainbowFree c :=
    rainbowFree_of_not_containsPattern pattern hpat_sym hpat_use c hc_sym havoid
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨S0, S1, S2, -, -, -, hM0, hM1, hM2, hprod⟩ := prod_bound hc_sym hrf Finset.univ huniv_ne
  have hprod_n : n ≤ S0.card * S1.card * S2.card := by
    simpa using hprod
  have hpick : ∃ S : Finset (Fin n), MissesAColor c S ∧ n ≤ S.card ^ 3 := by
    by_cases h01 : S1.card ≤ S0.card
    · by_cases h02 : S2.card ≤ S0.card
      · refine ⟨S0, ⟨0, hM0⟩, ?_⟩
        calc n ≤ S0.card * S1.card * S2.card := hprod_n
          _ ≤ S0.card * S0.card * S0.card :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h01) h02
          _ = S0.card ^ 3 := by ring
      · refine ⟨S2, ⟨2, hM2⟩, ?_⟩
        have h12 : S1.card ≤ S2.card := by omega
        have h02' : S0.card ≤ S2.card := by omega
        calc n ≤ S0.card * S1.card * S2.card := hprod_n
          _ ≤ S2.card * S2.card * S2.card :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul h02' h12)
          _ = S2.card ^ 3 := by ring
    · by_cases h12 : S2.card ≤ S1.card
      · refine ⟨S1, ⟨1, hM1⟩, ?_⟩
        have h01' : S0.card ≤ S1.card := by omega
        calc n ≤ S0.card * S1.card * S2.card := hprod_n
          _ ≤ S1.card * S1.card * S1.card :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ h01') h12
          _ = S1.card ^ 3 := by ring
      · refine ⟨S2, ⟨2, hM2⟩, ?_⟩
        have h02' : S0.card ≤ S2.card := by omega
        have h12' : S1.card ≤ S2.card := by omega
        calc n ≤ S0.card * S1.card * S2.card := hprod_n
          _ ≤ S2.card * S2.card * S2.card :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul h02' h12')
          _ = S2.card ^ 3 := by ring
  obtain ⟨S, hSmiss, hScube⟩ := hpick
  refine ⟨S, hSmiss, ?_⟩
  rw [one_mul]
  have hreal : (n : ℝ) ≤ (S.card : ℝ) ^ (3 : ℕ) := by exact_mod_cast hScube
  have hpow : Real.rpow (n : ℝ) ((1 : ℝ) / 3) ≤
      Real.rpow ((S.card : ℝ) ^ (3 : ℕ)) ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) hreal (by norm_num)
  have hsimp : Real.rpow ((S.card : ℝ) ^ (3 : ℕ)) ((1 : ℝ) / 3) = (S.card : ℝ) := by
    change ((S.card : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = (S.card : ℝ)
    rw [← Real.rpow_natCast (S.card : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  linarith
