-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2502_05875_R1

open OMA.S_arxiv_2502_05875

namespace Rank2

section FiniteLattices

def le4 (a b : Fin 4) : Prop :=
  a = 0 ∨ b = 3 ∨ a = b

abbrev partialOrder4 : PartialOrder (Fin 4) where
  le := le4
  lt a b := le4 a b ∧ ¬ le4 b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := Or.inr (Or.inr rfl)
  le_trans a b c hab hbc := by
    rcases hab with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hbc with h | rfl | rfl
      · exact absurd h (by decide)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
    · exact hbc
  le_antisymm a b hab hba := by
    rcases hab with rfl | rfl | rfl
    · rcases hba with rfl | h | rfl
      · rfl
      · exact absurd h (by decide)
      · rfl
    · rcases hba with h | rfl | rfl
      · exact absurd h (by decide)
      · rfl
      · rfl
    · rfl

noncomputable def sSup4 (s : Set (Fin 4)) : Fin 4 := by
  classical
  exact
    if (3 : Fin 4) ∈ s ∨ ((1 : Fin 4) ∈ s ∧ (2 : Fin 4) ∈ s) then 3
    else if (2 : Fin 4) ∈ s then 2
    else if (1 : Fin 4) ∈ s then 1
    else 0

lemma isLUB_sSup4 (s : Set (Fin 4)) :
    @IsLUB (Fin 4) partialOrder4.toLE s (sSup4 s) := by
  classical
  constructor
  · intro x hx
    show le4 x (sSup4 s)
    unfold sSup4
    fin_cases x <;> (dsimp only at hx ⊢; split_ifs <;> simp_all [le4])
  · intro b hb
    show le4 (sSup4 s) b
    unfold sSup4
    split_ifs with h1 h2 h3
    · rcases h1 with h3s | ⟨h1s, h2s⟩
      · exact hb h3s
      · have hb1 : le4 1 b := hb h1s
        have hb2 : le4 2 b := hb h2s
        fin_cases b <;> simp_all [le4]
    · exact hb h2
    · exact hb h3
    · exact Or.inl rfl

noncomputable abbrev completeLattice4 : CompleteLattice (Fin 4) :=
  @completeLatticeOfSup (Fin 4) partialOrder4 ⟨sSup4⟩ isLUB_sSup4

lemma sSup4_eq (s : Set (Fin 4)) :
    @sSup (Fin 4) completeLattice4.toSupSet s = sSup4 s := rfl

lemma sInf4_eq (s : Set (Fin 4)) :
    @sInf (Fin 4) completeLattice4.toInfSet s =
      by
        classical
        exact
          if (0 : Fin 4) ∈ s ∨ ((1 : Fin 4) ∈ s ∧ (2 : Fin 4) ∈ s) then 0
          else if (2 : Fin 4) ∈ s then 2
          else if (1 : Fin 4) ∈ s then 1
          else 3 := by
  classical
  apply @IsGLB.sInf_eq (Fin 4) completeLattice4.toCompleteSemilatticeInf
  constructor
  · intro x hx
    show le4 _ x
    fin_cases x <;> (dsimp only at hx ⊢; split_ifs <;> simp_all [le4])
  · intro b hb
    show le4 b _
    split_ifs with h1 h2 h3
    · rcases h1 with h0s | ⟨h1s, h2s⟩
      · exact hb h0s
      · have hb1 : le4 b 1 := hb h1s
        have hb2 : le4 b 2 := hb h2s
        fin_cases b <;> simp_all [le4]
    · exact hb h2
    · exact hb h3
    · exact Or.inr (Or.inl rfl)

def le5 (a b : Fin 5) : Prop :=
  a = 0 ∨ b = 4 ∨ a = b ∨ (a = 1 ∧ b = 2)

abbrev partialOrder5 : PartialOrder (Fin 5) where
  le := le5
  lt a b := le5 a b ∧ ¬ le5 b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := Or.inr (Or.inr (Or.inl rfl))
  le_trans a b c hab hbc := by
    rcases hab with rfl | rfl | rfl | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · rcases hbc with h | rfl | rfl | ⟨h, -⟩
      · exact absurd h (by decide)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact absurd h (by decide)
    · exact hbc
    · rcases hbc with h | rfl | rfl | ⟨h, -⟩
      · exact absurd h (by decide)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact absurd h (by decide)
  le_antisymm a b hab hba := by
    rcases hab with rfl | rfl | rfl | ⟨rfl, rfl⟩
    · rcases hba with rfl | h | rfl | ⟨-, h⟩
      · rfl
      · exact absurd h (by decide)
      · rfl
      · exact absurd h (by decide)
    · rcases hba with h | rfl | rfl | ⟨h, -⟩
      · exact absurd h (by decide)
      · rfl
      · rfl
      · exact absurd h (by decide)
    · rfl
    · rcases hba with h | h | h | ⟨h, -⟩ <;> exact absurd h (by decide)

noncomputable def sSup5 (s : Set (Fin 5)) : Fin 5 := by
  classical
  exact
    if (4 : Fin 5) ∈ s ∨ (((1 : Fin 5) ∈ s ∨ (2 : Fin 5) ∈ s) ∧ (3 : Fin 5) ∈ s) then 4
    else if (3 : Fin 5) ∈ s then 3
    else if (2 : Fin 5) ∈ s then 2
    else if (1 : Fin 5) ∈ s then 1
    else 0

lemma isLUB_sSup5 (s : Set (Fin 5)) :
    @IsLUB (Fin 5) partialOrder5.toLE s (sSup5 s) := by
  classical
  constructor
  · intro x hx
    show le5 x (sSup5 s)
    unfold sSup5
    fin_cases x <;> (dsimp only at hx ⊢; split_ifs <;> simp_all [le5])
  · intro b hb
    show le5 (sSup5 s) b
    unfold sSup5
    split_ifs with h1 h2 h3 h4
    · rcases h1 with h4s | ⟨h12s, h3s⟩
      · exact hb h4s
      · have hb3 : le5 3 b := hb h3s
        rcases h12s with h1s | h2s
        · have hb1 : le5 1 b := hb h1s
          fin_cases b <;> simp_all [le5]
        · have hb2 : le5 2 b := hb h2s
          fin_cases b <;> simp_all [le5]
    · exact hb h2
    · exact hb h3
    · exact hb h4
    · exact Or.inl rfl

noncomputable abbrev completeLattice5 : CompleteLattice (Fin 5) :=
  @completeLatticeOfSup (Fin 5) partialOrder5 ⟨sSup5⟩ isLUB_sSup5

lemma sSup5_eq (s : Set (Fin 5)) :
    @sSup (Fin 5) completeLattice5.toSupSet s = sSup5 s := rfl

lemma sInf5_eq (s : Set (Fin 5)) :
    @sInf (Fin 5) completeLattice5.toInfSet s =
      by
        classical
        exact
          if (0 : Fin 5) ∈ s ∨ (((1 : Fin 5) ∈ s ∨ (2 : Fin 5) ∈ s) ∧ (3 : Fin 5) ∈ s) then 0
          else if (3 : Fin 5) ∈ s then 3
          else if (1 : Fin 5) ∈ s then 1
          else if (2 : Fin 5) ∈ s then 2
          else 4 := by
  classical
  apply @IsGLB.sInf_eq (Fin 5) completeLattice5.toCompleteSemilatticeInf
  constructor
  · intro x hx
    show le5 _ x
    fin_cases x <;> (dsimp only at hx ⊢; split_ifs <;> simp_all [le5])
  · intro b hb
    show le5 b _
    split_ifs with h1 h2 h3 h4
    · rcases h1 with h0s | ⟨h12s, h3s⟩
      · exact hb h0s
      · have hb3 : le5 b 3 := hb h3s
        rcases h12s with h1s | h2s
        · have hb1 : le5 b 1 := hb h1s
          fin_cases b <;> simp_all [le5]
        · have hb2 : le5 b 2 := hb h2s
          fin_cases b <;> simp_all [le5]
    · exact hb h2
    · exact hb h3
    · exact hb h4
    · exact Or.inr (Or.inl rfl)

end FiniteLattices

section Geometry

variable {I : Type*} (M : CoxeterMatrix I) (i₀ i₁ : I)

noncomputable def cParam : ℝ := -cartan M i₀ i₁

noncomputable def quadForm (v : RootSpace I) : ℝ :=
  (v i₀) ^ 2 - cParam M i₀ i₁ * (v i₀) * (v i₁) + (v i₁) ^ 2

def slopeLe (u v : RootSpace I) : Prop :=
  u i₁ * v i₀ ≤ v i₁ * u i₀

def IsDown (B : Set (RootSpace I)) : Prop :=
  B ⊆ positiveRoots M ∧ ∀ u ∈ positiveRoots M, ∀ v ∈ B, slopeLe i₀ i₁ u v → u ∈ B

def IsUp (B : Set (RootSpace I)) : Prop :=
  B ⊆ positiveRoots M ∧ ∀ u ∈ B, ∀ v ∈ positiveRoots M, slopeLe i₀ i₁ u v → v ∈ B

def InC1 (a : Biclosed M) : Prop :=
  simpleRoot i₀ ∈ a.val ∧ simpleRoot i₁ ∉ a.val

def InC2 (a : Biclosed M) : Prop :=
  simpleRoot i₀ ∉ a.val ∧ simpleRoot i₁ ∈ a.val

lemma root_ext {i₀ i₁ : I} (hcov : ∀ i : I, i = i₀ ∨ i = i₁) {u v : RootSpace I}
    (h0 : u i₀ = v i₀) (h1 : u i₁ = v i₁) : u = v := by
  ext i
  rcases hcov i with rfl | rfl
  · exact h0
  · exact h1

lemma cartan_diag (i : I) : cartan M i i = 2 := by
  unfold cartan
  rw [M.diagonal i]
  norm_num [Real.cos_pi]

lemma cartan_symm (i j : I) : cartan M i j = cartan M j i := by
  unfold cartan
  rw [M.symmetric i j]

lemma simpleRoot_same (i : I) : simpleRoot i i = 1 := by
  unfold simpleRoot
  simp

lemma simpleRoot_ne_apply {i j : I} (h : i ≠ j) : simpleRoot i j = 0 := by
  unfold simpleRoot
  simp [h]

lemma simpleRoot_ne {i₀ i₁ : I} (hne : i₀ ≠ i₁) : simpleRoot i₀ ≠ simpleRoot i₁ := by
  intro h
  have := congrArg (fun v : RootSpace I => v i₀) h
  rw [simpleRoot_same, simpleRoot_ne_apply hne.symm] at this
  norm_num at this

lemma sum_two {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    (v : RootSpace I) (f : I → ℝ → ℝ) (hf : ∀ i, f i 0 = 0) :
    v.sum f = f i₀ (v i₀) + f i₁ (v i₁) := by
  classical
  rw [Finsupp.sum]
  have hsub : v.support ⊆ ({i₀, i₁} : Finset I) := by
    intro i _
    rcases hcov i with rfl | rfl <;> simp
  rw [Finset.sum_subset hsub]
  · exact Finset.sum_pair hne
  · intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi]
    exact hf i

lemma reflect_i0_apply {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    (v : RootSpace I) :
    (reflect M v i₀) i₀ = cParam M i₀ i₁ * v i₁ - v i₀ ∧ (reflect M v i₀) i₁ = v i₁ := by
  unfold reflect
  have hsum : (v.sum fun j z => z * cartan M j i₀) = 2 * v i₀ - cParam M i₀ i₁ * v i₁ := by
    rw [sum_two hne hcov v (fun j z => z * cartan M j i₀) (fun _ => zero_mul _)]
    rw [cartan_diag, cartan_symm M i₁ i₀]
    unfold cParam
    ring
  rw [hsum]
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    simpleRoot_same, simpleRoot_ne_apply hne]
  constructor <;> ring

lemma reflect_i1_apply {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    (v : RootSpace I) :
    (reflect M v i₁) i₀ = v i₀ ∧ (reflect M v i₁) i₁ = cParam M i₀ i₁ * v i₀ - v i₁ := by
  unfold reflect
  have hsum : (v.sum fun j z => z * cartan M j i₁) = 2 * v i₁ - cParam M i₀ i₁ * v i₀ := by
    rw [sum_two hne hcov v (fun j z => z * cartan M j i₁) (fun _ => zero_mul _)]
    rw [cartan_diag]
    unfold cParam
    ring
  rw [hsum]
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    simpleRoot_same, simpleRoot_ne_apply hne.symm]
  constructor <;> ring

lemma quadForm_reflect {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    (v : RootSpace I) (j : I) :
    quadForm M i₀ i₁ (reflect M v j) = quadForm M i₀ i₁ v := by
  rcases hcov j with rfl | rfl
  · obtain ⟨h0, h1⟩ := reflect_i0_apply M hne hcov v
    unfold quadForm
    rw [h0, h1]
    ring
  · obtain ⟨h0, h1⟩ := reflect_i1_apply M hne hcov v
    unfold quadForm
    rw [h0, h1]
    ring

lemma quadForm_foldl {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    (w : List I) (v : RootSpace I) :
    quadForm M i₀ i₁ (w.foldl (reflect M) v) = quadForm M i₀ i₁ v := by
  induction w generalizing v with
  | nil => rfl
  | cons j tl ih =>
    rw [List.foldl_cons, ih, quadForm_reflect M hne hcov]

lemma quadForm_simpleRoot {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) (i : I) :
    quadForm M i₀ i₁ (simpleRoot i) = 1 := by
  rcases hcov i with rfl | rfl
  · unfold quadForm
    rw [simpleRoot_same, simpleRoot_ne_apply hne]
    ring
  · unfold quadForm
    rw [simpleRoot_same, simpleRoot_ne_apply hne.symm]
    ring

lemma quadForm_eq_one {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {v : RootSpace I} (hv : v ∈ positiveRoots M) :
    quadForm M i₀ i₁ v = 1 := by
  rcases hv with ⟨-, i, w, rfl⟩
  rw [quadForm_foldl M hne hcov, quadForm_simpleRoot M hne hcov]

lemma simpleRoot_mem_pos (i : I) : simpleRoot i ∈ positiveRoots M := by
  refine ⟨fun j => ?_, i, [], rfl⟩
  by_cases h : i = j
  · subst h; rw [simpleRoot_same]; norm_num
  · rw [simpleRoot_ne_apply h]

lemma pos_not_both_zero {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {v : RootSpace I} (hv : v ∈ positiveRoots M) :
    0 < v i₀ ∨ 0 < v i₁ := by
  have hq := quadForm_eq_one M hne hcov hv
  have h0 : 0 ≤ v i₀ := hv.1 i₀
  have h1 : 0 ≤ v i₁ := hv.1 i₁
  by_contra h
  push Not at h
  have hz0 : v i₀ = 0 := le_antisymm h.1 h0
  have hz1 : v i₁ = 0 := le_antisymm h.2 h1
  unfold quadForm at hq
  rw [hz0, hz1] at hq
  norm_num at hq

lemma slopeLe_refl (u : RootSpace I) : slopeLe i₀ i₁ u u := le_rfl

lemma slopeLe_total (u v : RootSpace I) : slopeLe i₀ i₁ u v ∨ slopeLe i₀ i₁ v u :=
  le_total _ _

lemma slopeLe_trans {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {u v w : RootSpace I} (hu : u ∈ positiveRoots M) (hv : v ∈ positiveRoots M)
    (hw : w ∈ positiveRoots M)
    (huv : slopeLe i₀ i₁ u v) (hvw : slopeLe i₀ i₁ v w) : slopeLe i₀ i₁ u w := by
  unfold slopeLe at *
  have hu0 : 0 ≤ u i₀ := hu.1 i₀
  have hv0 : 0 ≤ v i₀ := hv.1 i₀
  have hw0 : 0 ≤ w i₀ := hw.1 i₀
  have hw1 : 0 ≤ w i₁ := hw.1 i₁
  rcases lt_or_eq_of_le hv0 with hvpos | hvzero
  · have h1 : u i₁ * v i₀ * w i₀ ≤ v i₁ * u i₀ * w i₀ :=
      mul_le_mul_of_nonneg_right huv hw0
    have h2 : v i₁ * w i₀ * u i₀ ≤ w i₁ * v i₀ * u i₀ :=
      mul_le_mul_of_nonneg_right hvw hu0
    have h3 : (u i₁ * w i₀) * v i₀ ≤ (w i₁ * u i₀) * v i₀ := by linarith
    exact le_of_mul_le_mul_right h3 hvpos
  · have hv1pos : 0 < v i₁ := by
      rcases pos_not_both_zero M hne hcov hv with h | h
      · linarith
      · exact h
    have hvw0 : v i₁ * w i₀ ≤ 0 := by rw [← hvzero, mul_zero] at hvw; exact hvw
    have hw0' : w i₀ = 0 := by nlinarith
    rw [hw0', mul_zero]
    exact mul_nonneg hw1 hu0

lemma slopeLe_antisymm {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {u v : RootSpace I} (hu : u ∈ positiveRoots M) (hv : v ∈ positiveRoots M)
    (huv : slopeLe i₀ i₁ u v) (hvu : slopeLe i₀ i₁ v u) : u = v := by
  have heq : u i₁ * v i₀ = v i₁ * u i₀ := le_antisymm huv hvu
  have hqu := quadForm_eq_one M hne hcov hu
  have hqv := quadForm_eq_one M hne hcov hv
  unfold quadForm at hqu hqv
  have hx2 : (v i₀) ^ 2 = (u i₀) ^ 2 := by
    have hid : (v i₀) ^ 2 * ((u i₀) ^ 2 - cParam M i₀ i₁ * (u i₀) * (u i₁) + (u i₁) ^ 2) -
        (u i₀) ^ 2 * ((v i₀) ^ 2 - cParam M i₀ i₁ * (v i₀) * (v i₁) + (v i₁) ^ 2) =
        (u i₁ * v i₀ - v i₁ * u i₀) * (u i₁ * v i₀ + v i₁ * u i₀ - cParam M i₀ i₁ * u i₀ * v i₀) := by
      ring
    rw [hqu, hqv, heq] at hid
    linarith
  have hy2 : (v i₁) ^ 2 = (u i₁) ^ 2 := by
    have hid : (v i₁) ^ 2 * ((u i₀) ^ 2 - cParam M i₀ i₁ * (u i₀) * (u i₁) + (u i₁) ^ 2) -
        (u i₁) ^ 2 * ((v i₀) ^ 2 - cParam M i₀ i₁ * (v i₀) * (v i₁) + (v i₁) ^ 2) =
        (v i₁ * u i₀ - u i₁ * v i₀) * (v i₁ * u i₀ + u i₁ * v i₀ - cParam M i₀ i₁ * u i₁ * v i₁) := by
      ring
    rw [hqu, hqv, heq] at hid
    linarith
  have hx : u i₀ = v i₀ := by nlinarith [hu.1 i₀, hv.1 i₀]
  have hy : u i₁ = v i₁ := by nlinarith [hu.1 i₁, hv.1 i₁]
  exact root_ext hcov hx hy

lemma slopeLe_min {i₀ i₁ : I} (hne : i₀ ≠ i₁) {v : RootSpace I} (hv : v ∈ positiveRoots M) :
    slopeLe i₀ i₁ (simpleRoot i₀) v := by
  unfold slopeLe
  rw [simpleRoot_ne_apply hne, simpleRoot_same, zero_mul, mul_one]
  exact hv.1 i₁

lemma slopeLe_max {i₀ i₁ : I} (hne : i₀ ≠ i₁) {v : RootSpace I} (hv : v ∈ positiveRoots M) :
    slopeLe i₀ i₁ v (simpleRoot i₁) := by
  unfold slopeLe
  rw [simpleRoot_ne_apply hne.symm, simpleRoot_same, mul_zero, one_mul]
  exact hv.1 i₀

lemma closedInRoots_iff_convex {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {B : Set (RootSpace I)} (hB : B ⊆ positiveRoots M) :
    ClosedInRoots (positiveRoots M) B ↔
      ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ positiveRoots M,
        slopeLe i₀ i₁ u w → slopeLe i₀ i₁ w v → w ∈ B := by
  constructor
  · intro hcl u hu v hv w hw huw hwv
    by_cases hvu : slopeLe i₀ i₁ v u
    · have huv : slopeLe i₀ i₁ u v := slopeLe_trans M hne hcov (hB hu) hw (hB hv) huw hwv
      have heq : u = v := slopeLe_antisymm M hne hcov (hB hu) (hB hv) huv hvu
      subst heq
      have hwu : w = u := slopeLe_antisymm M hne hcov hw (hB hu) hwv huw
      rwa [hwu]
    · unfold slopeLe at hvu huw hwv
      set D : ℝ := u i₀ * v i₁ - u i₁ * v i₀
      have hD : 0 < D := by linarith
      set a : ℝ := (w i₀ * v i₁ - w i₁ * v i₀) / D
      set b : ℝ := (u i₀ * w i₁ - u i₁ * w i₀) / D
      have ha : 0 ≤ a := div_nonneg (by linarith) hD.le
      have hb : 0 ≤ b := div_nonneg (by linarith) hD.le
      have hcomb : a • u + b • v = w := by
        apply root_ext hcov
        · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          dsimp only [a, b]
          field_simp [hD.ne']
          dsimp only [D]
          ring
        · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          dsimp only [a, b]
          field_simp [hD.ne']
          dsimp only [D]
          ring
      rw [← hcomb] at hw ⊢
      exact hcl u v hu hv a b ha hb hw
  · intro hconv u v hu hv a b ha hb hw
    have hstep : ∀ (u' v' : RootSpace I) (a' b' : ℝ),
        u' ∈ B → v' ∈ B → 0 ≤ a' → 0 ≤ b' →
        slopeLe i₀ i₁ u' v' → a' • u' + b' • v' ∈ positiveRoots M →
        a' • u' + b' • v' ∈ B := by
      intro u' v' a' b' hu' hv' ha' hb' huv' hw'
      apply hconv u' hu' v' hv' (a' • u' + b' • v') hw'
      · unfold slopeLe at huv' ⊢
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
      · unfold slopeLe at huv' ⊢
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
    rcases slopeLe_total i₀ i₁ u v with huv | hvu
    · exact hstep u v a b hu hv ha hb huv hw
    · rw [add_comm] at hw ⊢
      exact hstep v u b a hv hu hb ha hvu hw

lemma biclosed_iff {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {B : Set (RootSpace I)} :
    (B ⊆ positiveRoots M ∧ ClosedInRoots (positiveRoots M) B ∧
      ClosedInRoots (positiveRoots M) (positiveRoots M \ B)) ↔
      IsDown M i₀ i₁ B ∨ IsUp M i₀ i₁ B := by
  constructor
  · rintro ⟨hB, hcl, hclC⟩
    rw [closedInRoots_iff_convex M hne hcov hB] at hcl
    rw [closedInRoots_iff_convex M hne hcov Set.sdiff_subset] at hclC
    by_cases h0 : simpleRoot i₀ ∈ B
    · by_cases h1 : simpleRoot i₁ ∈ B
      · left
        refine ⟨hB, fun u hu _ _ _ => hcl (simpleRoot i₀) h0 (simpleRoot i₁) h1 u hu
          (slopeLe_min M hne hu) (slopeLe_max M hne hu)⟩
      · left
        refine ⟨hB, fun u hu v hv huv => hcl (simpleRoot i₀) h0 v hv u hu
          (slopeLe_min M hne hu) huv⟩
    · by_cases h1 : simpleRoot i₁ ∈ B
      · right
        refine ⟨hB, fun u hu v hv huv => hcl u hu (simpleRoot i₁) h1 v hv
          huv (slopeLe_max M hne hv)⟩
      · left
        refine ⟨hB, fun u _ v hv _ => ?_⟩
        have hvC : v ∈ positiveRoots M \ B :=
          hclC (simpleRoot i₀) ⟨simpleRoot_mem_pos M i₀, h0⟩
            (simpleRoot i₁) ⟨simpleRoot_mem_pos M i₁, h1⟩ v (hB hv)
            (slopeLe_min M hne (hB hv)) (slopeLe_max M hne (hB hv))
        exact (hvC.2 hv).elim
  · rintro (⟨hB, hdown⟩ | ⟨hB, hup⟩)
    · refine ⟨hB, ?_, ?_⟩
      · rw [closedInRoots_iff_convex M hne hcov hB]
        intro _ _ v hv w hw _ hwv
        exact hdown w hw v hv hwv
      · rw [closedInRoots_iff_convex M hne hcov Set.sdiff_subset]
        intro u hu _ _ w hw huw _
        refine ⟨hw, fun hwB => hu.2 (hdown u hu.1 w hwB huw)⟩
    · refine ⟨hB, ?_, ?_⟩
      · rw [closedInRoots_iff_convex M hne hcov hB]
        intro u hu _ _ w hw huw _
        exact hup u hu w hw huw
      · rw [closedInRoots_iff_convex M hne hcov Set.sdiff_subset]
        intro _ _ v hv w hw _ hwv
        refine ⟨hw, fun hwB => hv.2 (hup w hwB v hv.1 hwv)⟩

lemma isDown_empty : IsDown M i₀ i₁ ∅ :=
  ⟨Set.empty_subset _, fun _ _ _ hv _ => hv.elim⟩

lemma isUp_empty : IsUp M i₀ i₁ ∅ :=
  ⟨Set.empty_subset _, fun _ hu _ _ _ => hu.elim⟩

lemma isDown_all : IsDown M i₀ i₁ (positiveRoots M) :=
  ⟨Set.Subset.rfl, fun _ hu _ _ _ => hu⟩

lemma isUp_all : IsUp M i₀ i₁ (positiveRoots M) :=
  ⟨Set.Subset.rfl, fun _ _ _ hv _ => hv⟩

lemma isDown_total {i₀ i₁ : I} {A B : Set (RootSpace I)}
    (hA : IsDown M i₀ i₁ A) (hB : IsDown M i₀ i₁ B) : A ⊆ B ∨ B ⊆ A := by
  by_cases h : A ⊆ B
  · exact Or.inl h
  · right
    rw [Set.not_subset] at h
    rcases h with ⟨x, hxA, hxB⟩
    intro y hyB
    rcases slopeLe_total i₀ i₁ x y with hxy | hyx
    · exact (hxB (hB.2 x (hA.1 hxA) y hyB hxy)).elim
    · exact hA.2 y (hB.1 hyB) x hxA hyx

lemma isUp_total {i₀ i₁ : I} {A B : Set (RootSpace I)}
    (hA : IsUp M i₀ i₁ A) (hB : IsUp M i₀ i₁ B) : A ⊆ B ∨ B ⊆ A := by
  by_cases h : A ⊆ B
  · exact Or.inl h
  · right
    rw [Set.not_subset] at h
    rcases h with ⟨x, hxA, hxB⟩
    intro y hyB
    rcases slopeLe_total i₀ i₁ y x with hyx | hxy
    · exact (hxB (hB.2 y hyB x (hA.1 hxA) hyx)).elim
    · exact hA.2 x hxA y (hB.1 hyB) hxy

def botB : Biclosed M :=
  ⟨∅, Set.empty_subset _, fun _ _ hu => hu.elim, by
    rw [Set.sdiff_empty]
    exact fun _ _ _ _ _ _ _ _ h => h⟩

def topB : Biclosed M :=
  ⟨positiveRoots M, Set.Subset.rfl, fun _ _ _ _ _ _ _ _ h => h, by
    rw [Set.sdiff_self]
    exact fun _ _ hu => hu.elim⟩

lemma eq_botB_of_not_mem {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {a : Biclosed M} (h0 : simpleRoot i₀ ∉ a.val) (h1 : simpleRoot i₁ ∉ a.val) :
    a = botB M := by
  apply Subtype.ext
  apply Set.eq_empty_of_forall_notMem
  intro v hv
  rcases (biclosed_iff M hne hcov).mp a.2 with hdown | hup
  · exact h0 (hdown.2 (simpleRoot i₀) (simpleRoot_mem_pos M i₀) v hv (slopeLe_min M hne (a.2.1 hv)))
  · exact h1 (hup.2 v hv (simpleRoot i₁) (simpleRoot_mem_pos M i₁) (slopeLe_max M hne (a.2.1 hv)))

lemma eq_topB_of_mem {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {a : Biclosed M} (h0 : simpleRoot i₀ ∈ a.val) (h1 : simpleRoot i₁ ∈ a.val) :
    a = topB M := by
  apply Subtype.ext
  apply Set.Subset.antisymm a.2.1
  intro v hv
  rcases (biclosed_iff M hne hcov).mp a.2 with hdown | hup
  · exact hdown.2 v hv (simpleRoot i₁) h1 (slopeLe_max M hne hv)
  · exact hup.2 (simpleRoot i₀) h0 v hv (slopeLe_min M hne hv)

lemma isDown_of_inC1 {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {a : Biclosed M} (ha : InC1 M i₀ i₁ a) : IsDown M i₀ i₁ a.val := by
  rcases (biclosed_iff M hne hcov).mp a.2 with hdown | hup
  · exact hdown
  · exact (ha.2 (hup.2 (simpleRoot i₀) ha.1 (simpleRoot i₁) (simpleRoot_mem_pos M i₁)
      (slopeLe_max M hne (simpleRoot_mem_pos M i₀)))).elim

lemma isUp_of_inC2 {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {a : Biclosed M} (ha : InC2 M i₀ i₁ a) : IsUp M i₀ i₁ a.val := by
  rcases (biclosed_iff M hne hcov).mp a.2 with hdown | hup
  · exact (ha.1 (hdown.2 (simpleRoot i₀) (simpleRoot_mem_pos M i₀) (simpleRoot i₁) ha.2
      (slopeLe_min M hne (simpleRoot_mem_pos M i₁)))).elim
  · exact hup

lemma biclosed_four_cases {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    (a : Biclosed M) :
    a = botB M ∨ InC1 M i₀ i₁ a ∨ InC2 M i₀ i₁ a ∨ a = topB M := by
  by_cases h0 : simpleRoot i₀ ∈ a.val
  · by_cases h1 : simpleRoot i₁ ∈ a.val
    · exact Or.inr (Or.inr (Or.inr (eq_topB_of_mem M hne hcov h0 h1)))
    · exact Or.inr (Or.inl ⟨h0, h1⟩)
  · by_cases h1 : simpleRoot i₁ ∈ a.val
    · exact Or.inr (Or.inr (Or.inl ⟨h0, h1⟩))
    · exact Or.inl (eq_botB_of_not_mem M hne hcov h0 h1)

lemma isDown_iff_not_inC2 {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    (a : Biclosed M) : IsDown M i₀ i₁ a.val ↔ ¬ InC2 M i₀ i₁ a := by
  constructor
  · intro hdown hC2
    exact hC2.1 (hdown.2 (simpleRoot i₀) (simpleRoot_mem_pos M i₀) (simpleRoot i₁) hC2.2
      (slopeLe_min M hne (simpleRoot_mem_pos M i₁)))
  · intro hnot
    rcases biclosed_four_cases M hne hcov a with rfl | h1 | h2 | rfl
    · exact isDown_empty M i₀ i₁
    · exact isDown_of_inC1 M hne hcov h1
    · exact (hnot h2).elim
    · exact isDown_all M i₀ i₁

lemma isUp_iff_not_inC1 {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    (a : Biclosed M) : IsUp M i₀ i₁ a.val ↔ ¬ InC1 M i₀ i₁ a := by
  constructor
  · intro hup hC1
    exact hC1.2 (hup.2 (simpleRoot i₀) hC1.1 (simpleRoot i₁) (simpleRoot_mem_pos M i₁)
      (slopeLe_max M hne (simpleRoot_mem_pos M i₀)))
  · intro hnot
    rcases biclosed_four_cases M hne hcov a with rfl | h1 | h2 | rfl
    · exact isUp_empty M i₀ i₁
    · exact (hnot h1).elim
    · exact isUp_of_inC2 M hne hcov h2
    · exact isUp_all M i₀ i₁

lemma single_i0_inC1 {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) :
    ∃ a : Biclosed M, InC1 M i₀ i₁ a := by
  have hd : IsDown M i₀ i₁ {simpleRoot i₀} := by
    refine ⟨Set.singleton_subset_iff.mpr (simpleRoot_mem_pos M i₀), fun u hu v hv huv => ?_⟩
    rw [Set.mem_singleton_iff] at hv ⊢
    subst hv
    exact slopeLe_antisymm M hne hcov hu (simpleRoot_mem_pos M i₀) huv (slopeLe_min M hne hu)
  refine ⟨⟨{simpleRoot i₀}, (biclosed_iff M hne hcov).mpr (Or.inl hd)⟩, ?_, ?_⟩
  · exact Set.mem_singleton _
  · intro h
    exact simpleRoot_ne hne (Set.mem_singleton_iff.mp h).symm

lemma single_i1_inC2 {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) :
    ∃ a : Biclosed M, InC2 M i₀ i₁ a := by
  have hu : IsUp M i₀ i₁ {simpleRoot i₁} := by
    refine ⟨Set.singleton_subset_iff.mpr (simpleRoot_mem_pos M i₁), fun u hu v hv huv => ?_⟩
    rw [Set.mem_singleton_iff] at hu ⊢
    subst hu
    exact slopeLe_antisymm M hne hcov hv (simpleRoot_mem_pos M i₁) (slopeLe_max M hne hv) huv
  refine ⟨⟨{simpleRoot i₁}, (biclosed_iff M hne hcov).mpr (Or.inr hu)⟩, ?_, ?_⟩
  · intro h
    exact simpleRoot_ne hne (Set.mem_singleton_iff.mp h)
  · exact Set.mem_singleton _

end Geometry

section CompleteLatticeRank2

variable {I : Type*} (M : CoxeterMatrix I) {i₀ i₁ : I}

lemma isDown_iUnion {S : Set (Biclosed M)} (hS : ∀ a ∈ S, IsDown M i₀ i₁ a.val) :
    IsDown M i₀ i₁ (⋃ a ∈ S, a.val) := by
  refine ⟨Set.iUnion₂_subset fun a ha => (hS a ha).1, fun u hu v hv huv => ?_⟩
  rcases Set.mem_iUnion₂.mp hv with ⟨a, ha, hva⟩
  exact Set.mem_iUnion₂.mpr ⟨a, ha, (hS a ha).2 u hu v hva huv⟩

lemma isUp_iUnion {S : Set (Biclosed M)} (hS : ∀ a ∈ S, IsUp M i₀ i₁ a.val) :
    IsUp M i₀ i₁ (⋃ a ∈ S, a.val) := by
  refine ⟨Set.iUnion₂_subset fun a ha => (hS a ha).1, fun u hu v hv huv => ?_⟩
  rcases Set.mem_iUnion₂.mp hu with ⟨a, ha, hua⟩
  exact Set.mem_iUnion₂.mpr ⟨a, ha, (hS a ha).2 u hua v hv huv⟩

lemma isDown_iInter {S : Set (Biclosed M)} (hS : ∀ a ∈ S, IsDown M i₀ i₁ a.val) :
    IsDown M i₀ i₁ (positiveRoots M ∩ ⋂ a ∈ S, a.val) := by
  refine ⟨Set.inter_subset_left, fun u hu v hv huv => ⟨hu, ?_⟩⟩
  refine Set.mem_iInter₂.mpr fun a ha => ?_
  exact (hS a ha).2 u hu v (Set.mem_iInter₂.mp hv.2 a ha) huv

lemma isUp_iInter {S : Set (Biclosed M)} (hS : ∀ a ∈ S, IsUp M i₀ i₁ a.val) :
    IsUp M i₀ i₁ (positiveRoots M ∩ ⋂ a ∈ S, a.val) := by
  refine ⟨Set.inter_subset_left, fun u hu v hv huv => ⟨hv, ?_⟩⟩
  refine Set.mem_iInter₂.mpr fun a ha => ?_
  exact (hS a ha).2 u (Set.mem_iInter₂.mp hu.2 a ha) v hv huv

noncomputable def sSupRank2 (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    (S : Set (Biclosed M)) : Biclosed M := by
  classical
  exact
    if hD : ∀ a ∈ S, IsDown M i₀ i₁ a.val then
      ⟨⋃ a ∈ S, a.val, (biclosed_iff M hne hcov).mpr (Or.inl (isDown_iUnion M hD))⟩
    else if hU : ∀ a ∈ S, IsUp M i₀ i₁ a.val then
      ⟨⋃ a ∈ S, a.val, (biclosed_iff M hne hcov).mpr (Or.inr (isUp_iUnion M hU))⟩
    else
      topB M

lemma isLUB_sSupRank2 (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    (S : Set (Biclosed M)) : IsLUB S (sSupRank2 M hne hcov S) := by
  classical
  constructor
  · intro a ha
    show a.val ⊆ (sSupRank2 M hne hcov S).val
    unfold sSupRank2
    split_ifs
    · exact Set.subset_biUnion_of_mem ha
    · exact Set.subset_biUnion_of_mem ha
    · exact a.2.1
  · intro b hb
    show (sSupRank2 M hne hcov S).val ⊆ b.val
    unfold sSupRank2
    split_ifs with hD hU
    · exact Set.iUnion₂_subset fun a ha => hb ha
    · exact Set.iUnion₂_subset fun a ha => hb ha
    · push Not at hD hU
      rcases hD with ⟨a₂, ha₂S, ha₂notD⟩
      rcases hU with ⟨a₁, ha₁S, ha₁notU⟩
      have hC2 : InC2 M i₀ i₁ a₂ := by
        by_contra h
        exact ha₂notD ((isDown_iff_not_inC2 M hne hcov a₂).mpr h)
      have hC1 : InC1 M i₀ i₁ a₁ := by
        by_contra h
        exact ha₁notU ((isUp_iff_not_inC1 M hne hcov a₁).mpr h)
      have hb0 : simpleRoot i₀ ∈ b.val := hb ha₁S hC1.1
      have hb1 : simpleRoot i₁ ∈ b.val := hb ha₂S hC2.2
      rw [eq_topB_of_mem M hne hcov hb0 hb1]

noncomputable abbrev completeLatticeRank2 (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) :
    CompleteLattice (Biclosed M) :=
  @completeLatticeOfSup (Biclosed M) _ ⟨sSupRank2 M hne hcov⟩ (isLUB_sSupRank2 M hne hcov)

lemma bot_eq_botB (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) :
    letI := completeLatticeRank2 M hne hcov
    (⊥ : Biclosed M) = botB M := by
  let _ : CompleteLattice (Biclosed M) := completeLatticeRank2 M hne hcov
  apply le_antisymm bot_le
  exact Set.empty_subset _

lemma top_eq_topB (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) :
    letI := completeLatticeRank2 M hne hcov
    (⊤ : Biclosed M) = topB M := by
  let _ : CompleteLattice (Biclosed M) := completeLatticeRank2 M hne hcov
  apply le_antisymm _ le_top
  exact (⊤ : Biclosed M).2.1

lemma sSup_val_of_down (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {S : Set (Biclosed M)} (hD : ∀ a ∈ S, IsDown M i₀ i₁ a.val) :
    letI := completeLatticeRank2 M hne hcov
    (sSup S).val = ⋃ a ∈ S, a.val := by
  classical
  change (sSupRank2 M hne hcov S).val = _
  unfold sSupRank2
  rw [dif_pos hD]

lemma sSup_val_of_up (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {S : Set (Biclosed M)} (hU : ∀ a ∈ S, IsUp M i₀ i₁ a.val) :
    letI := completeLatticeRank2 M hne hcov
    (sSup S).val = ⋃ a ∈ S, a.val := by
  classical
  change (sSupRank2 M hne hcov S).val = _
  unfold sSupRank2
  split_ifs <;> rfl

lemma sSup_eq_top_of_mix (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {S : Set (Biclosed M)} (h1 : ∃ a ∈ S, InC1 M i₀ i₁ a) (h2 : ∃ b ∈ S, InC2 M i₀ i₁ b) :
    letI := completeLatticeRank2 M hne hcov
    sSup S = topB M := by
  classical
  change sSupRank2 M hne hcov S = topB M
  unfold sSupRank2
  have hnD : ¬ ∀ a ∈ S, IsDown M i₀ i₁ a.val := by
    intro h
    rcases h2 with ⟨b, hbS, hb2⟩
    exact (isDown_iff_not_inC2 M hne hcov b).mp (h b hbS) hb2
  have hnU : ¬ ∀ a ∈ S, IsUp M i₀ i₁ a.val := by
    intro h
    rcases h1 with ⟨a, haS, ha1⟩
    exact (isUp_iff_not_inC1 M hne hcov a).mp (h a haS) ha1
  rw [dif_neg hnD, dif_neg hnU]

lemma sInf_val_of_down (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {S : Set (Biclosed M)} (hD : ∀ a ∈ S, IsDown M i₀ i₁ a.val) :
    letI := completeLatticeRank2 M hne hcov
    (sInf S).val = positiveRoots M ∩ ⋂ a ∈ S, a.val := by
  let _ : CompleteLattice (Biclosed M) := completeLatticeRank2 M hne hcov
  let u : Biclosed M :=
    ⟨positiveRoots M ∩ ⋂ a ∈ S, a.val, (biclosed_iff M hne hcov).mpr (Or.inl (isDown_iInter M hD))⟩
  have hglb : IsGLB S u := by
    constructor
    · intro a ha
      show positiveRoots M ∩ ⋂ b ∈ S, b.val ⊆ a.val
      intro v hv
      exact Set.mem_iInter₂.mp hv.2 a ha
    · intro b hb
      show b.val ⊆ positiveRoots M ∩ ⋂ a ∈ S, a.val
      intro v hv
      exact ⟨b.2.1 hv, Set.mem_iInter₂.mpr fun a ha => hb ha hv⟩
  exact congrArg Subtype.val hglb.sInf_eq

lemma sInf_val_of_up (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {S : Set (Biclosed M)} (hU : ∀ a ∈ S, IsUp M i₀ i₁ a.val) :
    letI := completeLatticeRank2 M hne hcov
    (sInf S).val = positiveRoots M ∩ ⋂ a ∈ S, a.val := by
  let _ : CompleteLattice (Biclosed M) := completeLatticeRank2 M hne hcov
  let u : Biclosed M :=
    ⟨positiveRoots M ∩ ⋂ a ∈ S, a.val, (biclosed_iff M hne hcov).mpr (Or.inr (isUp_iInter M hU))⟩
  have hglb : IsGLB S u := by
    constructor
    · intro a ha
      show positiveRoots M ∩ ⋂ b ∈ S, b.val ⊆ a.val
      intro v hv
      exact Set.mem_iInter₂.mp hv.2 a ha
    · intro b hb
      show b.val ⊆ positiveRoots M ∩ ⋂ a ∈ S, a.val
      intro v hv
      exact ⟨b.2.1 hv, Set.mem_iInter₂.mpr fun a ha => hb ha hv⟩
  exact congrArg Subtype.val hglb.sInf_eq

lemma sInf_eq_bot_of_mix (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {S : Set (Biclosed M)} (h1 : ∃ a ∈ S, InC1 M i₀ i₁ a) (h2 : ∃ b ∈ S, InC2 M i₀ i₁ b) :
    letI := completeLatticeRank2 M hne hcov
    sInf S = botB M := by
  let _ : CompleteLattice (Biclosed M) := completeLatticeRank2 M hne hcov
  apply IsGLB.sInf_eq
  constructor
  · intro a _
    exact Set.empty_subset _
  · intro b hb
    rcases h1 with ⟨a₁, ha₁S, ha₁⟩
    rcases h2 with ⟨a₂, ha₂S, ha₂⟩
    have hb0 : simpleRoot i₀ ∉ b.val := fun h => ha₂.1 (hb ha₂S h)
    have hb1 : simpleRoot i₁ ∉ b.val := fun h => ha₁.2 (hb ha₁S h)
    rw [eq_botB_of_not_mem M hne hcov hb0 hb1]

lemma sup_eq_top_of_mix (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {a b : Biclosed M} (ha : InC1 M i₀ i₁ a) (hb : InC2 M i₀ i₁ b) :
    letI := completeLatticeRank2 M hne hcov
    a ⊔ b = topB M := by
  let _ : CompleteLattice (Biclosed M) := completeLatticeRank2 M hne hcov
  rw [← sSup_pair]
  exact sSup_eq_top_of_mix M hne hcov ⟨a, Set.mem_insert a {b}, ha⟩
    ⟨b, Set.mem_insert_of_mem a rfl, hb⟩

lemma inf_eq_bot_of_mix (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {a b : Biclosed M} (ha : InC1 M i₀ i₁ a) (hb : InC2 M i₀ i₁ b) :
    letI := completeLatticeRank2 M hne hcov
    a ⊓ b = botB M := by
  let _ : CompleteLattice (Biclosed M) := completeLatticeRank2 M hne hcov
  rw [← sInf_pair]
  exact sInf_eq_bot_of_mix M hne hcov ⟨a, Set.mem_insert a {b}, ha⟩
    ⟨b, Set.mem_insert_of_mem a rfl, hb⟩

lemma isSemidistributive_rank2 (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) :
    @IsSemidistributive _ (completeLatticeRank2 M hne hcov).toLattice := by
  let _ : CompleteLattice (Biclosed M) := completeLatticeRank2 M hne hcov
  have hcomp_or_mix : ∀ y z : Biclosed M,
      y ≤ z ∨ z ≤ y ∨ (InC1 M i₀ i₁ y ∧ InC2 M i₀ i₁ z) ∨ (InC2 M i₀ i₁ y ∧ InC1 M i₀ i₁ z) := by
    intro y z
    rcases biclosed_four_cases M hne hcov y with rfl | hy1 | hy2 | rfl
    · exact Or.inl (Set.empty_subset _)
    · rcases biclosed_four_cases M hne hcov z with rfl | hz1 | hz2 | rfl
      · exact Or.inr (Or.inl (Set.empty_subset _))
      · rcases isDown_total M (isDown_of_inC1 M hne hcov hy1) (isDown_of_inC1 M hne hcov hz1) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨hy1, hz2⟩))
      · exact Or.inl y.2.1
    · rcases biclosed_four_cases M hne hcov z with rfl | hz1 | hz2 | rfl
      · exact Or.inr (Or.inl (Set.empty_subset _))
      · exact Or.inr (Or.inr (Or.inr ⟨hy2, hz1⟩))
      · rcases isUp_total M (isUp_of_inC2 M hne hcov hy2) (isUp_of_inC2 M hne hcov hz2) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inl y.2.1
    · exact Or.inr (Or.inl z.2.1)
  have hjoin_mix : ∀ x y z : Biclosed M, InC1 M i₀ i₁ y → InC2 M i₀ i₁ z →
      x ⊔ y = x ⊔ z → x = topB M := by
    intro x y z hy hz hxy
    rcases biclosed_four_cases M hne hcov x with rfl | hx1 | hx2 | rfl
    · rw [← bot_eq_botB M hne hcov, bot_sup_eq, bot_sup_eq] at hxy
      exact (hz.1 (hxy ▸ hy.1)).elim
    · have hxz : x ⊔ z = topB M := sup_eq_top_of_mix M hne hcov hx1 hz
      have hxy' : x ⊔ y = topB M := hxy.trans hxz
      have hsub : (x ⊔ y).val = x.val ∪ y.val := by
        rw [← sSup_pair, sSup_val_of_down M hne hcov]
        · simp
        · rintro a (rfl | rfl)
          · exact isDown_of_inC1 M hne hcov hx1
          · exact isDown_of_inC1 M hne hcov hy
      have hmem1 : simpleRoot i₁ ∈ (x ⊔ y).val := by
        rw [hxy']
        exact simpleRoot_mem_pos M i₁
      rw [hsub] at hmem1
      rcases hmem1 with h | h
      · exact (hx1.2 h).elim
      · exact (hy.2 h).elim
    · have hxy' : x ⊔ y = topB M := by
        rw [sup_comm]
        exact sup_eq_top_of_mix M hne hcov hy hx2
      have hxz' : x ⊔ z = topB M := hxy.symm.trans hxy'
      have hsub : (x ⊔ z).val = x.val ∪ z.val := by
        rw [← sSup_pair, sSup_val_of_up M hne hcov]
        · simp
        · rintro a (rfl | rfl)
          · exact isUp_of_inC2 M hne hcov hx2
          · exact isUp_of_inC2 M hne hcov hz
      have hmem0 : simpleRoot i₀ ∈ (x ⊔ z).val := by
        rw [hxz']
        exact simpleRoot_mem_pos M i₀
      rw [hsub] at hmem0
      rcases hmem0 with h | h
      · exact (hx2.1 h).elim
      · exact (hz.1 h).elim
    · rfl
  have hmeet_mix : ∀ x y z : Biclosed M, InC1 M i₀ i₁ y → InC2 M i₀ i₁ z →
      x ⊓ y = x ⊓ z → x = botB M := by
    intro x y z hy hz hxy
    rcases biclosed_four_cases M hne hcov x with rfl | hx1 | hx2 | rfl
    · rfl
    · have hxz : x ⊓ z = botB M := inf_eq_bot_of_mix M hne hcov hx1 hz
      have hxy' : x ⊓ y = botB M := hxy.trans hxz
      have hsub : (x ⊓ y).val = positiveRoots M ∩ (x.val ∩ y.val) := by
        rw [← sInf_pair, sInf_val_of_down M hne hcov]
        · simp
        · rintro a (rfl | rfl)
          · exact isDown_of_inC1 M hne hcov hx1
          · exact isDown_of_inC1 M hne hcov hy
      have hmem0 : simpleRoot i₀ ∈ (x ⊓ y).val := by
        rw [hsub]
        exact ⟨simpleRoot_mem_pos M i₀, hx1.1, hy.1⟩
      rw [hxy'] at hmem0
      exact hmem0.elim
    · have hxy' : x ⊓ y = botB M := by
        rw [inf_comm]
        exact inf_eq_bot_of_mix M hne hcov hy hx2
      have hxz' : x ⊓ z = botB M := hxy.symm.trans hxy'
      have hsub : (x ⊓ z).val = positiveRoots M ∩ (x.val ∩ z.val) := by
        rw [← sInf_pair, sInf_val_of_up M hne hcov]
        · simp
        · rintro a (rfl | rfl)
          · exact isUp_of_inC2 M hne hcov hx2
          · exact isUp_of_inC2 M hne hcov hz
      have hmem1 : simpleRoot i₁ ∈ (x ⊓ z).val := by
        rw [hsub]
        exact ⟨simpleRoot_mem_pos M i₁, hx2.2, hz.2⟩
      rw [hxz'] at hmem1
      exact hmem1.elim
    · rw [← top_eq_topB M hne hcov, top_inf_eq, top_inf_eq] at hxy
      exact (hz.1 (hxy ▸ hy.1)).elim
  constructor
  · intro x y z h
    rcases hcomp_or_mix y z with hyz | hzy | ⟨hy, hz⟩ | ⟨hy, hz⟩
    · rw [inf_eq_left.mpr hyz]
    · rw [inf_eq_right.mpr hzy, h]
    · have hx : x = topB M := hjoin_mix x y z hy hz h
      rw [hx, ← top_eq_topB M hne hcov, top_sup_eq, top_sup_eq]
    · have hx : x = topB M := hjoin_mix x z y hz hy h.symm
      rw [hx, ← top_eq_topB M hne hcov, top_sup_eq, top_sup_eq]
  · intro x y z h
    rcases hcomp_or_mix y z with hyz | hzy | ⟨hy, hz⟩ | ⟨hy, hz⟩
    · rw [sup_eq_right.mpr hyz, h]
    · rw [sup_eq_left.mpr hzy]
    · have hx : x = botB M := hmeet_mix x y z hy hz h
      rw [hx, ← bot_eq_botB M hne hcov, bot_inf_eq, bot_inf_eq]
    · have hx : x = botB M := hmeet_mix x z y hz hy h.symm
      rw [hx, ← bot_eq_botB M hne hcov, bot_inf_eq, bot_inf_eq]

end CompleteLatticeRank2

section SeparatingQuotients

variable {I : Type*} (M : CoxeterMatrix I) {i₀ i₁ : I}

lemma sSup_inC1 (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {S : Set (Biclosed M)} (hsub : ∀ a ∈ S, a = botB M ∨ InC1 M i₀ i₁ a)
    (hne1 : ∃ a ∈ S, InC1 M i₀ i₁ a) :
    letI := completeLatticeRank2 M hne hcov
    InC1 M i₀ i₁ (sSup S) ∧ (sSup S).val = ⋃ a ∈ S, a.val := by
  let _ : CompleteLattice (Biclosed M) := completeLatticeRank2 M hne hcov
  have hD : ∀ a ∈ S, IsDown M i₀ i₁ a.val := fun a ha => by
    rcases hsub a ha with rfl | h1
    · exact isDown_empty M i₀ i₁
    · exact isDown_of_inC1 M hne hcov h1
  have hval := sSup_val_of_down M hne hcov hD
  refine ⟨⟨?_, ?_⟩, hval⟩
  · rw [hval]
    rcases hne1 with ⟨a, haS, ha1⟩
    exact Set.mem_iUnion₂.mpr ⟨a, haS, ha1.1⟩
  · rw [hval]
    intro hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨a, haS, ha1⟩
    rcases hsub a haS with rfl | h1
    · exact ha1.elim
    · exact h1.2 ha1

lemma sSup_inC2 (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {S : Set (Biclosed M)} (hsub : ∀ a ∈ S, a = botB M ∨ InC2 M i₀ i₁ a)
    (hne2 : ∃ a ∈ S, InC2 M i₀ i₁ a) :
    letI := completeLatticeRank2 M hne hcov
    InC2 M i₀ i₁ (sSup S) ∧ (sSup S).val = ⋃ a ∈ S, a.val := by
  let _ : CompleteLattice (Biclosed M) := completeLatticeRank2 M hne hcov
  have hU : ∀ a ∈ S, IsUp M i₀ i₁ a.val := fun a ha => by
    rcases hsub a ha with rfl | h2
    · exact isUp_empty M i₀ i₁
    · exact isUp_of_inC2 M hne hcov h2
  have hval := sSup_val_of_up M hne hcov hU
  refine ⟨⟨?_, ?_⟩, hval⟩
  · rw [hval]
    intro hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨a, haS, ha0⟩
    rcases hsub a haS with rfl | h2
    · exact ha0.elim
    · exact h2.1 ha0
  · rw [hval]
    rcases hne2 with ⟨a, haS, ha2⟩
    exact Set.mem_iUnion₂.mpr ⟨a, haS, ha2.2⟩

lemma sInf_inC1 (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {S : Set (Biclosed M)} (hsub : ∀ a ∈ S, a = topB M ∨ InC1 M i₀ i₁ a)
    (hne1 : ∃ a ∈ S, InC1 M i₀ i₁ a) :
    letI := completeLatticeRank2 M hne hcov
    InC1 M i₀ i₁ (sInf S) ∧ (sInf S).val = positiveRoots M ∩ ⋂ a ∈ S, a.val := by
  let _ : CompleteLattice (Biclosed M) := completeLatticeRank2 M hne hcov
  have hD : ∀ a ∈ S, IsDown M i₀ i₁ a.val := fun a ha => by
    rcases hsub a ha with rfl | h1
    · exact isDown_all M i₀ i₁
    · exact isDown_of_inC1 M hne hcov h1
  have hval := sInf_val_of_down M hne hcov hD
  refine ⟨⟨?_, ?_⟩, hval⟩
  · rw [hval]
    refine ⟨simpleRoot_mem_pos M i₀, Set.mem_iInter₂.mpr fun a ha => ?_⟩
    rcases hsub a ha with rfl | h1
    · exact simpleRoot_mem_pos M i₀
    · exact h1.1
  · rw [hval]
    intro hmem
    rcases hne1 with ⟨a, haS, ha1⟩
    exact ha1.2 (Set.mem_iInter₂.mp hmem.2 a haS)

lemma sInf_inC2 (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    {S : Set (Biclosed M)} (hsub : ∀ a ∈ S, a = topB M ∨ InC2 M i₀ i₁ a)
    (hne2 : ∃ a ∈ S, InC2 M i₀ i₁ a) :
    letI := completeLatticeRank2 M hne hcov
    InC2 M i₀ i₁ (sInf S) ∧ (sInf S).val = positiveRoots M ∩ ⋂ a ∈ S, a.val := by
  let _ : CompleteLattice (Biclosed M) := completeLatticeRank2 M hne hcov
  have hU : ∀ a ∈ S, IsUp M i₀ i₁ a.val := fun a ha => by
    rcases hsub a ha with rfl | h2
    · exact isUp_all M i₀ i₁
    · exact isUp_of_inC2 M hne hcov h2
  have hval := sInf_val_of_up M hne hcov hU
  refine ⟨⟨?_, ?_⟩, hval⟩
  · rw [hval]
    intro hmem
    rcases hne2 with ⟨a, haS, ha2⟩
    exact ha2.1 (Set.mem_iInter₂.mp hmem.2 a haS)
  · rw [hval]
    refine ⟨simpleRoot_mem_pos M i₁, Set.mem_iInter₂.mpr fun a ha => ?_⟩
    rcases hsub a ha with rfl | h2
    · exact simpleRoot_mem_pos M i₁
    · exact h2.2

noncomputable def f4 (i₀ i₁ : I) (a : Biclosed M) : Fin 4 := by
  classical
  exact
    if a = topB M then 3
    else if InC2 M i₀ i₁ a then 2
    else if InC1 M i₀ i₁ a then 1
    else 0

lemma f4_bot : f4 M i₀ i₁ (botB M) = 0 := by
  classical
  unfold f4
  have hnt : botB M ≠ topB M := fun h => by
    have h0 : simpleRoot i₀ ∈ (botB M).val := by rw [h]; exact simpleRoot_mem_pos M i₀
    exact h0.elim
  have hn2 : ¬ InC2 M i₀ i₁ (botB M) := fun h => h.2.elim
  have hn1 : ¬ InC1 M i₀ i₁ (botB M) := fun h => h.1.elim
  rw [if_neg hnt, if_neg hn2, if_neg hn1]

lemma f4_top : f4 M i₀ i₁ (topB M) = 3 := by
  classical
  unfold f4
  rw [if_pos rfl]

lemma f4_inC1 {a : Biclosed M} (ha : InC1 M i₀ i₁ a) : f4 M i₀ i₁ a = 1 := by
  classical
  unfold f4
  have hnt : a ≠ topB M := fun h => ha.2 (by rw [h]; exact simpleRoot_mem_pos M i₁)
  have hn2 : ¬ InC2 M i₀ i₁ a := fun h => h.1 ha.1
  rw [if_neg hnt, if_neg hn2, if_pos ha]

lemma f4_inC2 {a : Biclosed M} (ha : InC2 M i₀ i₁ a) : f4 M i₀ i₁ a = 2 := by
  classical
  unfold f4
  have hnt : a ≠ topB M := fun h => ha.1 (by rw [h]; exact simpleRoot_mem_pos M i₀)
  rw [if_neg hnt, if_pos ha]

lemma f4_eq_iff (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) (a : Biclosed M) :
    (f4 M i₀ i₁ a = 0 ↔ a = botB M) ∧
    (f4 M i₀ i₁ a = 1 ↔ InC1 M i₀ i₁ a) ∧
    (f4 M i₀ i₁ a = 2 ↔ InC2 M i₀ i₁ a) ∧
    (f4 M i₀ i₁ a = 3 ↔ a = topB M) := by
  rcases biclosed_four_cases M hne hcov a with rfl | h1 | h2 | rfl
  · have hnt : botB M ≠ topB M := fun h => by
      have : simpleRoot i₀ ∈ (botB M).val := by rw [h]; exact simpleRoot_mem_pos M i₀
      exact this.elim
    refine ⟨by simp [f4_bot], ?_, ?_, ?_⟩
    · rw [f4_bot]; simp [InC1, botB]
    · rw [f4_bot]; simp [InC2, botB]
    · rw [f4_bot]; simp [hnt]
  · have hnb : a ≠ botB M := fun h => by rw [h] at h1; exact h1.1.elim
    have hnt : a ≠ topB M := fun h => h1.2 (by rw [h]; exact simpleRoot_mem_pos M i₁)
    have hn2 : ¬ InC2 M i₀ i₁ a := fun h => h.1 h1.1
    simp [f4_inC1 M h1, hnb, h1, hn2, hnt]
  · have hnb : a ≠ botB M := fun h => by rw [h] at h2; exact h2.2.elim
    have hnt : a ≠ topB M := fun h => h2.1 (by rw [h]; exact simpleRoot_mem_pos M i₀)
    have hn1 : ¬ InC1 M i₀ i₁ a := fun h => h2.1 h.1
    simp [f4_inC2 M h2, hnb, hn1, h2, hnt]
  · have hnb : topB M ≠ botB M := fun h => by
      have : simpleRoot i₀ ∈ (botB M).val := by rw [← h]; exact simpleRoot_mem_pos M i₀
      exact this.elim
    have hn1 : ¬ InC1 M i₀ i₁ (topB M) := fun h => h.2 (simpleRoot_mem_pos M i₁)
    have hn2 : ¬ InC2 M i₀ i₁ (topB M) := fun h => h.1 (simpleRoot_mem_pos M i₀)
    simp [f4_top, hnb, hn1, hn2]

noncomputable def hom4 (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) :
    letI := completeLatticeRank2 M hne hcov
    letI := completeLattice4
    CompleteLatticeHom (Biclosed M) (Fin 4) := by
  classical
  letI := completeLatticeRank2 M hne hcov
  letI := completeLattice4
  refine
    { toFun := f4 M i₀ i₁
      map_sSup' := fun S => by
        rw [sSup4_eq]
        unfold sSup4
        have hmem3 : (3 : Fin 4) ∈ f4 M i₀ i₁ '' S ↔ topB M ∈ S := by
          simp only [Set.mem_image, (f4_eq_iff M hne hcov _).2.2.2]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro h; exact ⟨topB M, h, rfl⟩
        have hmem2 : (2 : Fin 4) ∈ f4 M i₀ i₁ '' S ↔ ∃ a ∈ S, InC2 M i₀ i₁ a := by
          simp only [Set.mem_image, (f4_eq_iff M hne hcov _).2.2.1]
        have hmem1 : (1 : Fin 4) ∈ f4 M i₀ i₁ '' S ↔ ∃ a ∈ S, InC1 M i₀ i₁ a := by
          simp only [Set.mem_image, (f4_eq_iff M hne hcov _).2.1]
        split_ifs with h1 h2 h3
        · rcases h1 with h3s | ⟨h1s, h2s⟩
          · have hs : sSup S = topB M :=
              le_antisymm (show sSup S ≤ topB M from (sSup S).2.1) (le_sSup (hmem3.mp h3s))
            rw [hs, f4_top]
          · rw [sSup_eq_top_of_mix M hne hcov (hmem1.mp h1s) (hmem2.mp h2s), f4_top]
        · have hnot3 : topB M ∉ S := fun h => h1 (Or.inl (hmem3.mpr h))
          have hnot1 : ∀ a ∈ S, ¬ InC1 M i₀ i₁ a := fun a ha hC1 =>
            h1 (Or.inr ⟨hmem1.mpr ⟨a, ha, hC1⟩, h2⟩)
          have hsub : ∀ a ∈ S, a = botB M ∨ InC2 M i₀ i₁ a := fun a ha => by
            rcases biclosed_four_cases M hne hcov a with rfl | hC1 | hC2 | rfl
            · exact Or.inl rfl
            · exact (hnot1 a ha hC1).elim
            · exact Or.inr hC2
            · exact (hnot3 ha).elim
          exact f4_inC2 M (sSup_inC2 M hne hcov hsub (hmem2.mp h2)).1
        · have hnot3 : topB M ∉ S := fun h => h1 (Or.inl (hmem3.mpr h))
          have hnot2 : ∀ a ∈ S, ¬ InC2 M i₀ i₁ a := fun a ha hC2 =>
            h2 (hmem2.mpr ⟨a, ha, hC2⟩)
          have hsub : ∀ a ∈ S, a = botB M ∨ InC1 M i₀ i₁ a := fun a ha => by
            rcases biclosed_four_cases M hne hcov a with rfl | hC1 | hC2 | rfl
            · exact Or.inl rfl
            · exact Or.inr hC1
            · exact (hnot2 a ha hC2).elim
            · exact (hnot3 ha).elim
          exact f4_inC1 M (sSup_inC1 M hne hcov hsub (hmem1.mp h3)).1
        · have hnot3 : topB M ∉ S := fun h => h1 (Or.inl (hmem3.mpr h))
          have hnot2 : ∀ a ∈ S, ¬ InC2 M i₀ i₁ a := fun a ha hC2 =>
            h2 (hmem2.mpr ⟨a, ha, hC2⟩)
          have hnot1 : ∀ a ∈ S, ¬ InC1 M i₀ i₁ a := fun a ha hC1 =>
            h3 (hmem1.mpr ⟨a, ha, hC1⟩)
          have hs : sSup S = botB M := by
            apply le_antisymm _ (show botB M ≤ sSup S from Set.empty_subset _)
            refine sSup_le fun a ha => ?_
            rcases biclosed_four_cases M hne hcov a with rfl | hC1 | hC2 | rfl
            · exact le_rfl
            · exact (hnot1 a ha hC1).elim
            · exact (hnot2 a ha hC2).elim
            · exact (hnot3 ha).elim
          rw [hs, f4_bot]
      map_sInf' := fun S => by
        rw [sInf4_eq]
        have hmem0 : (0 : Fin 4) ∈ f4 M i₀ i₁ '' S ↔ botB M ∈ S := by
          simp only [Set.mem_image, (f4_eq_iff M hne hcov _).1]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro h; exact ⟨botB M, h, rfl⟩
        have hmem2 : (2 : Fin 4) ∈ f4 M i₀ i₁ '' S ↔ ∃ a ∈ S, InC2 M i₀ i₁ a := by
          simp only [Set.mem_image, (f4_eq_iff M hne hcov _).2.2.1]
        have hmem1 : (1 : Fin 4) ∈ f4 M i₀ i₁ '' S ↔ ∃ a ∈ S, InC1 M i₀ i₁ a := by
          simp only [Set.mem_image, (f4_eq_iff M hne hcov _).2.1]
        split_ifs with h1 h2 h3
        · rcases h1 with h0s | ⟨h1s, h2s⟩
          · have hs : sInf S = botB M :=
              le_antisymm (sInf_le (hmem0.mp h0s)) (show botB M ≤ sInf S from Set.empty_subset _)
            rw [hs, f4_bot]
          · rw [sInf_eq_bot_of_mix M hne hcov (hmem1.mp h1s) (hmem2.mp h2s), f4_bot]
        · have hnot0 : botB M ∉ S := fun h => h1 (Or.inl (hmem0.mpr h))
          have hnot1 : ∀ a ∈ S, ¬ InC1 M i₀ i₁ a := fun a ha hC1 =>
            h1 (Or.inr ⟨hmem1.mpr ⟨a, ha, hC1⟩, h2⟩)
          have hsub : ∀ a ∈ S, a = topB M ∨ InC2 M i₀ i₁ a := fun a ha => by
            rcases biclosed_four_cases M hne hcov a with rfl | hC1 | hC2 | rfl
            · exact (hnot0 ha).elim
            · exact (hnot1 a ha hC1).elim
            · exact Or.inr hC2
            · exact Or.inl rfl
          exact f4_inC2 M (sInf_inC2 M hne hcov hsub (hmem2.mp h2)).1
        · have hnot0 : botB M ∉ S := fun h => h1 (Or.inl (hmem0.mpr h))
          have hnot2 : ∀ a ∈ S, ¬ InC2 M i₀ i₁ a := fun a ha hC2 =>
            h2 (hmem2.mpr ⟨a, ha, hC2⟩)
          have hsub : ∀ a ∈ S, a = topB M ∨ InC1 M i₀ i₁ a := fun a ha => by
            rcases biclosed_four_cases M hne hcov a with rfl | hC1 | hC2 | rfl
            · exact (hnot0 ha).elim
            · exact Or.inr hC1
            · exact (hnot2 a ha hC2).elim
            · exact Or.inl rfl
          exact f4_inC1 M (sInf_inC1 M hne hcov hsub (hmem1.mp h3)).1
        · have hnot0 : botB M ∉ S := fun h => h1 (Or.inl (hmem0.mpr h))
          have hnot2 : ∀ a ∈ S, ¬ InC2 M i₀ i₁ a := fun a ha hC2 =>
            h2 (hmem2.mpr ⟨a, ha, hC2⟩)
          have hnot1 : ∀ a ∈ S, ¬ InC1 M i₀ i₁ a := fun a ha hC1 =>
            h3 (hmem1.mpr ⟨a, ha, hC1⟩)
          have hs : sInf S = topB M := by
            apply le_antisymm (show sInf S ≤ topB M from (sInf S).2.1)
            refine le_sInf fun a ha => ?_
            rcases biclosed_four_cases M hne hcov a with rfl | hC1 | hC2 | rfl
            · exact (hnot0 ha).elim
            · exact (hnot1 a ha hC1).elim
            · exact (hnot2 a ha hC2).elim
            · exact le_rfl
          rw [hs, f4_top] }

lemma hom4_surjective (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) :
    Function.Surjective (hom4 M hne hcov) := by
  intro z
  fin_cases z
  · exact ⟨botB M, f4_bot M⟩
  · rcases single_i0_inC1 M hne hcov with ⟨a, ha⟩
    exact ⟨a, f4_inC1 M ha⟩
  · rcases single_i1_inC2 M hne hcov with ⟨a, ha⟩
    exact ⟨a, f4_inC2 M ha⟩
  · exact ⟨topB M, f4_top M⟩

/-- Generic N5 quotient collapsing one side P2 to 3 and splitting P1 at membership of v. -/
lemma exists_hom5 (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    (P1 P2 : Biclosed M → Prop) (v : RootSpace I) (hv : v ∈ positiveRoots M)
    (hpart : ∀ a : Biclosed M, a = botB M ∨ P1 a ∨ P2 a ∨ a = topB M)
    (hnb1 : ¬ P1 (botB M)) (hnt1 : ¬ P1 (topB M))
    (hnb2 : ¬ P2 (botB M)) (hnt2 : ¬ P2 (topB M))
    (hdisj : ∀ a, P1 a → ¬ P2 a)
    (hsup1 : ∀ S : Set (Biclosed M), (∀ a ∈ S, a = botB M ∨ P1 a) → (∃ a ∈ S, P1 a) →
      letI := completeLatticeRank2 M hne hcov
      P1 (sSup S) ∧ (sSup S).val = ⋃ a ∈ S, a.val)
    (hsup2 : ∀ S : Set (Biclosed M), (∀ a ∈ S, a = botB M ∨ P2 a) → (∃ a ∈ S, P2 a) →
      letI := completeLatticeRank2 M hne hcov
      P2 (sSup S))
    (hsupMix : ∀ S : Set (Biclosed M), (∃ a ∈ S, P1 a) → (∃ b ∈ S, P2 b) →
      letI := completeLatticeRank2 M hne hcov
      sSup S = topB M)
    (hinf1 : ∀ S : Set (Biclosed M), (∀ a ∈ S, a = topB M ∨ P1 a) → (∃ a ∈ S, P1 a) →
      letI := completeLatticeRank2 M hne hcov
      P1 (sInf S) ∧ (sInf S).val = positiveRoots M ∩ ⋂ a ∈ S, a.val)
    (hinf2 : ∀ S : Set (Biclosed M), (∀ a ∈ S, a = topB M ∨ P2 a) → (∃ a ∈ S, P2 a) →
      letI := completeLatticeRank2 M hne hcov
      P2 (sInf S))
    (hinfMix : ∀ S : Set (Biclosed M), (∃ a ∈ S, P1 a) → (∃ b ∈ S, P2 b) →
      letI := completeLatticeRank2 M hne hcov
      sInf S = botB M)
    {x y : Biclosed M} (hx : P1 x) (hy : P1 y) (hvx : v ∉ x.val) (hvy : v ∈ y.val)
    (hw2 : ∃ c : Biclosed M, P2 c) :
    letI := completeLatticeRank2 M hne hcov
    letI := completeLattice5
    ∃ f : CompleteLatticeHom (Biclosed M) (Fin 5), Function.Surjective f ∧ f x ≠ f y := by
  classical
  let _ : CompleteLattice (Biclosed M) := completeLatticeRank2 M hne hcov
  let _ : CompleteLattice (Fin 5) := completeLattice5
  have hbot_ne_top : botB M ≠ topB M := fun h => by
    have : simpleRoot i₀ ∈ (botB M).val := by rw [h]; exact simpleRoot_mem_pos M i₀
    exact this.elim
  let g : Biclosed M → Fin 5 := fun a =>
    if a = topB M then 4
    else if P2 a then 3
    else if P1 a then (if v ∈ a.val then 2 else 1)
    else 0
  have hg_bot : g (botB M) = 0 := by
    dsimp only [g]
    rw [if_neg hbot_ne_top, if_neg hnb2, if_neg hnb1]
  have hg_top : g (topB M) = 4 := by
    dsimp only [g]
    rw [if_pos rfl]
  have hg_P2 : ∀ {a}, P2 a → g a = 3 := fun {a} ha => by
    dsimp only [g]
    have hnt : a ≠ topB M := fun h => hnt2 (h ▸ ha)
    rw [if_neg hnt, if_pos ha]
  have hg_P1_in : ∀ {a}, P1 a → v ∈ a.val → g a = 2 := fun {a} ha hva => by
    dsimp only [g]
    have hnt : a ≠ topB M := fun h => hnt1 (h ▸ ha)
    rw [if_neg hnt, if_neg (hdisj a ha), if_pos ha, if_pos hva]
  have hg_P1_out : ∀ {a}, P1 a → v ∉ a.val → g a = 1 := fun {a} ha hva => by
    dsimp only [g]
    have hnt : a ≠ topB M := fun h => hnt1 (h ▸ ha)
    rw [if_neg hnt, if_neg (hdisj a ha), if_pos ha, if_neg hva]
  have hg_iff : ∀ a,
      (g a = 0 ↔ a = botB M) ∧
      (g a = 1 ↔ P1 a ∧ v ∉ a.val) ∧
      (g a = 2 ↔ P1 a ∧ v ∈ a.val) ∧
      (g a = 3 ↔ P2 a) ∧
      (g a = 4 ↔ a = topB M) := by
    intro a
    rcases hpart a with rfl | h1 | h2 | rfl
    · simp [hg_bot, hnb1, hnb2, hbot_ne_top]
    · have hnb : a ≠ botB M := fun h => hnb1 (h ▸ h1)
      have hnt : a ≠ topB M := fun h => hnt1 (h ▸ h1)
      by_cases hva : v ∈ a.val
      · simp [hg_P1_in h1 hva, hnb, hnt, h1, hva, hdisj a h1]
      · simp [hg_P1_out h1 hva, hnb, hnt, h1, hva, hdisj a h1]
    · have hnb : a ≠ botB M := fun h => hnb2 (h ▸ h2)
      have hnt : a ≠ topB M := fun h => hnt2 (h ▸ h2)
      have hn1 : ¬ P1 a := fun h => hdisj a h h2
      simp [hg_P2 h2, hnb, hnt, hn1, h2]
    · simp [hg_top, hnt1, hnt2, hbot_ne_top.symm]
  let f : CompleteLatticeHom (Biclosed M) (Fin 5) :=
    { toFun := g
      map_sSup' := fun S => by
        rw [sSup5_eq]
        unfold sSup5
        have hmem4 : (4 : Fin 5) ∈ g '' S ↔ topB M ∈ S := by
          simp only [Set.mem_image, (hg_iff _).2.2.2.2]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro h; exact ⟨topB M, h, rfl⟩
        have hmem3 : (3 : Fin 5) ∈ g '' S ↔ ∃ a ∈ S, P2 a := by
          simp only [Set.mem_image, (hg_iff _).2.2.2.1]
        have hmem2 : (2 : Fin 5) ∈ g '' S ↔ ∃ a ∈ S, P1 a ∧ v ∈ a.val := by
          simp only [Set.mem_image, (hg_iff _).2.2.1]
        have hmem1 : (1 : Fin 5) ∈ g '' S ↔ ∃ a ∈ S, P1 a ∧ v ∉ a.val := by
          simp only [Set.mem_image, (hg_iff _).2.1]
        have hmem12 : ((1 : Fin 5) ∈ g '' S ∨ (2 : Fin 5) ∈ g '' S) ↔ ∃ a ∈ S, P1 a := by
          rw [hmem1, hmem2]
          constructor
          · rintro (⟨a, ha, h1, -⟩ | ⟨a, ha, h1, -⟩) <;> exact ⟨a, ha, h1⟩
          · rintro ⟨a, ha, h1⟩
            by_cases hva : v ∈ a.val
            · exact Or.inr ⟨a, ha, h1, hva⟩
            · exact Or.inl ⟨a, ha, h1, hva⟩
        split_ifs with h1 h2 h3 h4
        · rcases h1 with h4s | ⟨h12s, h3s⟩
          · have hs : sSup S = topB M :=
              le_antisymm (show sSup S ≤ topB M from (sSup S).2.1) (le_sSup (hmem4.mp h4s))
            rw [hs, hg_top]
          · rw [hsupMix S (hmem12.mp h12s) (hmem3.mp h3s), hg_top]
        · have hnot4 : topB M ∉ S := fun h => h1 (Or.inl (hmem4.mpr h))
          have hnot1 : ∀ a ∈ S, ¬ P1 a := fun a ha hP1 =>
            h1 (Or.inr ⟨hmem12.mpr ⟨a, ha, hP1⟩, h2⟩)
          have hsub : ∀ a ∈ S, a = botB M ∨ P2 a := fun a ha => by
            rcases hpart a with rfl | hP1 | hP2 | rfl
            · exact Or.inl rfl
            · exact (hnot1 a ha hP1).elim
            · exact Or.inr hP2
            · exact (hnot4 ha).elim
          exact hg_P2 (hsup2 S hsub (hmem3.mp h2))
        · have hnot4 : topB M ∉ S := fun h => h1 (Or.inl (hmem4.mpr h))
          have hnot2 : ∀ a ∈ S, ¬ P2 a := fun a ha hP2 => h2 (hmem3.mpr ⟨a, ha, hP2⟩)
          have hsub : ∀ a ∈ S, a = botB M ∨ P1 a := fun a ha => by
            rcases hpart a with rfl | hP1 | hP2 | rfl
            · exact Or.inl rfl
            · exact Or.inr hP1
            · exact (hnot2 a ha hP2).elim
            · exact (hnot4 ha).elim
          rcases hmem2.mp h3 with ⟨a, haS, ha1, hva⟩
          obtain ⟨hP1sup, hval⟩ := hsup1 S hsub ⟨a, haS, ha1⟩
          exact hg_P1_in hP1sup (by rw [hval]; exact Set.mem_iUnion₂.mpr ⟨a, haS, hva⟩)
        · have hnot4 : topB M ∉ S := fun h => h1 (Or.inl (hmem4.mpr h))
          have hnot2 : ∀ a ∈ S, ¬ P2 a := fun a ha hP2 => h2 (hmem3.mpr ⟨a, ha, hP2⟩)
          have hsub : ∀ a ∈ S, a = botB M ∨ P1 a := fun a ha => by
            rcases hpart a with rfl | hP1 | hP2 | rfl
            · exact Or.inl rfl
            · exact Or.inr hP1
            · exact (hnot2 a ha hP2).elim
            · exact (hnot4 ha).elim
          rcases hmem1.mp h4 with ⟨a, haS, ha1, -⟩
          obtain ⟨hP1sup, hval⟩ := hsup1 S hsub ⟨a, haS, ha1⟩
          have hvnot : v ∉ (sSup S).val := by
            rw [hval]
            intro hmem
            rcases Set.mem_iUnion₂.mp hmem with ⟨b, hbS, hvb⟩
            rcases hsub b hbS with rfl | hb1
            · exact hvb.elim
            · exact h3 (hmem2.mpr ⟨b, hbS, hb1, hvb⟩)
          exact hg_P1_out hP1sup hvnot
        · have hnot4 : topB M ∉ S := fun h => h1 (Or.inl (hmem4.mpr h))
          have hnot2 : ∀ a ∈ S, ¬ P2 a := fun a ha hP2 => h2 (hmem3.mpr ⟨a, ha, hP2⟩)
          have hnot1 : ∀ a ∈ S, ¬ P1 a := fun a ha hP1 => by
            by_cases hva : v ∈ a.val
            · exact h3 (hmem2.mpr ⟨a, ha, hP1, hva⟩)
            · exact h4 (hmem1.mpr ⟨a, ha, hP1, hva⟩)
          have hs : sSup S = botB M := by
            apply le_antisymm _ (show botB M ≤ sSup S from Set.empty_subset _)
            refine sSup_le fun a ha => ?_
            rcases hpart a with rfl | hP1 | hP2 | rfl
            · exact le_rfl
            · exact (hnot1 a ha hP1).elim
            · exact (hnot2 a ha hP2).elim
            · exact (hnot4 ha).elim
          rw [hs, hg_bot]
      map_sInf' := fun S => by
        rw [sInf5_eq]
        have hmem0 : (0 : Fin 5) ∈ g '' S ↔ botB M ∈ S := by
          simp only [Set.mem_image, (hg_iff _).1]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro h; exact ⟨botB M, h, rfl⟩
        have hmem3 : (3 : Fin 5) ∈ g '' S ↔ ∃ a ∈ S, P2 a := by
          simp only [Set.mem_image, (hg_iff _).2.2.2.1]
        have hmem2 : (2 : Fin 5) ∈ g '' S ↔ ∃ a ∈ S, P1 a ∧ v ∈ a.val := by
          simp only [Set.mem_image, (hg_iff _).2.2.1]
        have hmem1 : (1 : Fin 5) ∈ g '' S ↔ ∃ a ∈ S, P1 a ∧ v ∉ a.val := by
          simp only [Set.mem_image, (hg_iff _).2.1]
        have hmem12 : ((1 : Fin 5) ∈ g '' S ∨ (2 : Fin 5) ∈ g '' S) ↔ ∃ a ∈ S, P1 a := by
          rw [hmem1, hmem2]
          constructor
          · rintro (⟨a, ha, h1, -⟩ | ⟨a, ha, h1, -⟩) <;> exact ⟨a, ha, h1⟩
          · rintro ⟨a, ha, h1⟩
            by_cases hva : v ∈ a.val
            · exact Or.inr ⟨a, ha, h1, hva⟩
            · exact Or.inl ⟨a, ha, h1, hva⟩
        split_ifs with h1 h2 h3 h4
        · rcases h1 with h0s | ⟨h12s, h3s⟩
          · have hs : sInf S = botB M :=
              le_antisymm (sInf_le (hmem0.mp h0s)) (show botB M ≤ sInf S from Set.empty_subset _)
            rw [hs, hg_bot]
          · rw [hinfMix S (hmem12.mp h12s) (hmem3.mp h3s), hg_bot]
        · have hnot0 : botB M ∉ S := fun h => h1 (Or.inl (hmem0.mpr h))
          have hnot1 : ∀ a ∈ S, ¬ P1 a := fun a ha hP1 =>
            h1 (Or.inr ⟨hmem12.mpr ⟨a, ha, hP1⟩, h2⟩)
          have hsub : ∀ a ∈ S, a = topB M ∨ P2 a := fun a ha => by
            rcases hpart a with rfl | hP1 | hP2 | rfl
            · exact (hnot0 ha).elim
            · exact (hnot1 a ha hP1).elim
            · exact Or.inr hP2
            · exact Or.inl rfl
          exact hg_P2 (hinf2 S hsub (hmem3.mp h2))
        · have hnot0 : botB M ∉ S := fun h => h1 (Or.inl (hmem0.mpr h))
          have hnot2 : ∀ a ∈ S, ¬ P2 a := fun a ha hP2 => h2 (hmem3.mpr ⟨a, ha, hP2⟩)
          have hsub : ∀ a ∈ S, a = topB M ∨ P1 a := fun a ha => by
            rcases hpart a with rfl | hP1 | hP2 | rfl
            · exact (hnot0 ha).elim
            · exact Or.inr hP1
            · exact (hnot2 a ha hP2).elim
            · exact Or.inl rfl
          rcases hmem1.mp h3 with ⟨a, haS, ha1, hva⟩
          obtain ⟨hP1inf, hval⟩ := hinf1 S hsub ⟨a, haS, ha1⟩
          have hvnot : v ∉ (sInf S).val := by
            rw [hval]
            intro hmem
            exact hva (Set.mem_iInter₂.mp hmem.2 a haS)
          exact hg_P1_out hP1inf hvnot
        · have hnot0 : botB M ∉ S := fun h => h1 (Or.inl (hmem0.mpr h))
          have hnot2 : ∀ a ∈ S, ¬ P2 a := fun a ha hP2 => h2 (hmem3.mpr ⟨a, ha, hP2⟩)
          have hsub : ∀ a ∈ S, a = topB M ∨ P1 a := fun a ha => by
            rcases hpart a with rfl | hP1 | hP2 | rfl
            · exact (hnot0 ha).elim
            · exact Or.inr hP1
            · exact (hnot2 a ha hP2).elim
            · exact Or.inl rfl
          rcases hmem2.mp h4 with ⟨a, haS, ha1, -⟩
          obtain ⟨hP1inf, hval⟩ := hinf1 S hsub ⟨a, haS, ha1⟩
          have hvin : v ∈ (sInf S).val := by
            rw [hval]
            refine ⟨hv, Set.mem_iInter₂.mpr fun b hbS => ?_⟩
            rcases hsub b hbS with rfl | hb1
            · exact hv
            · by_contra hvb
              exact h3 (hmem1.mpr ⟨b, hbS, hb1, hvb⟩)
          exact hg_P1_in hP1inf hvin
        · have hnot0 : botB M ∉ S := fun h => h1 (Or.inl (hmem0.mpr h))
          have hnot2 : ∀ a ∈ S, ¬ P2 a := fun a ha hP2 => h2 (hmem3.mpr ⟨a, ha, hP2⟩)
          have hnot1 : ∀ a ∈ S, ¬ P1 a := fun a ha hP1 => by
            by_cases hva : v ∈ a.val
            · exact h4 (hmem2.mpr ⟨a, ha, hP1, hva⟩)
            · exact h3 (hmem1.mpr ⟨a, ha, hP1, hva⟩)
          have hs : sInf S = topB M := by
            apply le_antisymm (show sInf S ≤ topB M from (sInf S).2.1)
            refine le_sInf fun a ha => ?_
            rcases hpart a with rfl | hP1 | hP2 | rfl
            · exact (hnot0 ha).elim
            · exact (hnot1 a ha hP1).elim
            · exact (hnot2 a ha hP2).elim
            · exact le_rfl
          rw [hs, hg_top] }
  refine ⟨f, ?_, ?_⟩
  · intro z
    fin_cases z
    · exact ⟨botB M, hg_bot⟩
    · exact ⟨x, hg_P1_out hx hvx⟩
    · exact ⟨y, hg_P1_in hy hvy⟩
    · rcases hw2 with ⟨c, hc⟩
      exact ⟨c, hg_P2 hc⟩
    · exact ⟨topB M, hg_top⟩
  · show g x ≠ g y
    rw [hg_P1_out hx hvx, hg_P1_in hy hvy]
    decide

lemma hasSeparatingFiniteQuotients_rank2 (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) :
    @HasSeparatingFiniteQuotients _ (completeLatticeRank2 M hne hcov) := by
  let _ : CompleteLattice (Biclosed M) := completeLatticeRank2 M hne hcov
  intro x y hxy
  by_cases h4 : hom4 M hne hcov x ≠ hom4 M hne hcov y
  · exact ⟨4, completeLattice4, hom4 M hne hcov, hom4_surjective M hne hcov, h4⟩
  · push Not at h4
    have h4val : f4 M i₀ i₁ x = f4 M i₀ i₁ y := h4
    rcases biclosed_four_cases M hne hcov x with rfl | hx1 | hx2 | rfl
    · have hy : y = botB M := (f4_eq_iff M hne hcov y).1.mp (h4val.symm.trans (f4_bot M))
      exact (hxy hy.symm).elim
    · have hy1 : InC1 M i₀ i₁ y := (f4_eq_iff M hne hcov y).2.1.mp (h4val.symm.trans (f4_inC1 M hx1))
      have hsep : ∀ a b : Biclosed M, InC1 M i₀ i₁ a → InC1 M i₀ i₁ b →
          a.val ⊆ b.val → a ≠ b →
          ∃ (k : ℕ) (F : CompleteLattice (Fin k)),
            letI := F
            ∃ f : CompleteLatticeHom (Biclosed M) (Fin k), Function.Surjective f ∧ f a ≠ f b := by
        intro a b ha hb hab hneab
        have hnot : ¬ b.val ⊆ a.val := fun hba => hneab (Subtype.ext (Set.Subset.antisymm hab hba))
        rw [Set.not_subset] at hnot
        rcases hnot with ⟨v, hvb, hva⟩
        obtain ⟨f, hsurj, hfv⟩ := exists_hom5 M hne hcov (InC1 M i₀ i₁) (InC2 M i₀ i₁) v (b.2.1 hvb)
          (biclosed_four_cases M hne hcov)
          (fun h => h.1.elim) (fun h => h.2 (simpleRoot_mem_pos M i₁))
          (fun h => h.2.elim) (fun h => h.1 (simpleRoot_mem_pos M i₀))
          (fun _ h1 h2 => h2.1 h1.1)
          (fun S hs hn => sSup_inC1 M hne hcov hs hn)
          (fun S hs hn => (sSup_inC2 M hne hcov hs hn).1)
          (fun S h1 h2 => sSup_eq_top_of_mix M hne hcov h1 h2)
          (fun S hs hn => sInf_inC1 M hne hcov hs hn)
          (fun S hs hn => (sInf_inC2 M hne hcov hs hn).1)
          (fun S h1 h2 => sInf_eq_bot_of_mix M hne hcov h1 h2)
          ha hb hva hvb (single_i1_inC2 M hne hcov)
        exact ⟨5, completeLattice5, f, hsurj, hfv⟩
      rcases isDown_total M (isDown_of_inC1 M hne hcov hx1) (isDown_of_inC1 M hne hcov hy1) with hsub | hsub
      · exact hsep x y hx1 hy1 hsub hxy
      · rcases hsep y x hy1 hx1 hsub hxy.symm with ⟨k, F, f, hsurj, hneq⟩
        exact ⟨k, F, f, hsurj, hneq.symm⟩
    · have hy2 : InC2 M i₀ i₁ y := (f4_eq_iff M hne hcov y).2.2.1.mp (h4val.symm.trans (f4_inC2 M hx2))
      have hsep : ∀ a b : Biclosed M, InC2 M i₀ i₁ a → InC2 M i₀ i₁ b →
          a.val ⊆ b.val → a ≠ b →
          ∃ (k : ℕ) (F : CompleteLattice (Fin k)),
            letI := F
            ∃ f : CompleteLatticeHom (Biclosed M) (Fin k), Function.Surjective f ∧ f a ≠ f b := by
        intro a b ha hb hab hneab
        have hnot : ¬ b.val ⊆ a.val := fun hba => hneab (Subtype.ext (Set.Subset.antisymm hab hba))
        rw [Set.not_subset] at hnot
        rcases hnot with ⟨v, hvb, hva⟩
        have hpart2 : ∀ c : Biclosed M, c = botB M ∨ InC2 M i₀ i₁ c ∨ InC1 M i₀ i₁ c ∨ c = topB M := by
          intro c
          rcases biclosed_four_cases M hne hcov c with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
        obtain ⟨f, hsurj, hfv⟩ := exists_hom5 M hne hcov (InC2 M i₀ i₁) (InC1 M i₀ i₁) v (b.2.1 hvb)
          hpart2
          (fun h => h.2.elim) (fun h => h.1 (simpleRoot_mem_pos M i₀))
          (fun h => h.1.elim) (fun h => h.2 (simpleRoot_mem_pos M i₁))
          (fun _ h2 h1 => h2.1 h1.1)
          (fun S hs hn => sSup_inC2 M hne hcov hs hn)
          (fun S hs hn => (sSup_inC1 M hne hcov hs hn).1)
          (fun S h2 h1 => sSup_eq_top_of_mix M hne hcov h1 h2)
          (fun S hs hn => sInf_inC2 M hne hcov hs hn)
          (fun S hs hn => (sInf_inC1 M hne hcov hs hn).1)
          (fun S h2 h1 => sInf_eq_bot_of_mix M hne hcov h1 h2)
          ha hb hva hvb (single_i0_inC1 M hne hcov)
        exact ⟨5, completeLattice5, f, hsurj, hfv⟩
      rcases isUp_total M (isUp_of_inC2 M hne hcov hx2) (isUp_of_inC2 M hne hcov hy2) with hsub | hsub
      · exact hsep x y hx2 hy2 hsub hxy
      · rcases hsep y x hy2 hx2 hsub hxy.symm with ⟨k, F, f, hsurj, hneq⟩
        exact ⟨k, F, f, hsurj, hneq.symm⟩
    · have hy : y = topB M := (f4_eq_iff M hne hcov y).2.2.2.mp (h4val.symm.trans (f4_top M))
      exact (hxy hy.symm).elim

end SeparatingQuotients

end Rank2

open Rank2 in
theorem OMA.solution : OMA.R_arxiv_2502_05875_R1.H1 := by
  intro I M hfin hcard
  have _ : Fintype I := Fintype.ofFinite I
  have hcard' : Fintype.card I = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard
  let e : I ≃ Fin 2 := Fintype.equivFinOfCardEq hcard'
  let i₀ : I := e.symm 0
  let i₁ : I := e.symm 1
  have hne : i₀ ≠ i₁ := fun h => absurd (e.symm.injective h) (by decide)
  have hcov : ∀ i : I, i = i₀ ∨ i = i₁ := fun i => by
    have h := e.symm_apply_apply i
    generalize e i = k at h
    fin_cases k
    · left; exact h.symm
    · right; exact h.symm
  exact ⟨completeLatticeRank2 M hne hcov, fun _ _ => Iff.rfl,
    isSemidistributive_rank2 M hne hcov, hasSeparatingFiniteQuotients_rank2 M hne hcov⟩
