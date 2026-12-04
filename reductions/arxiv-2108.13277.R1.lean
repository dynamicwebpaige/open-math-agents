import OMAStatements.S_arxiv_2108_13277
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for Hadwiger's Covering Conjecture (`arxiv-2108.13277`)

We prove unconditionally for all dimensions:
1. **Convex accessibility lemma**: if `K` is convex, `a ∈ interior K`, `b ∈ K`, and `0 < t ≤ 1`,
   then `t • a + (1 - t) • b ∈ interior K`.
2. **Boltyanski's Illumination-to-Covering Theorem**: if a compact convex set `K` is illuminated by
   a finite set of directions `D`, then there exists `δ > 0` such that `K` is covered by the
   translates `-(δ • v) + interior K` for `v ∈ D` (hence by at most `D.card` translates of
   `interior K`).
3. **Affine invariance and smaller-homothety sufficiency**: covering by at most `m` translates of
   the interior is invariant under invertible affine maps `x ↦ e x + c`, and if `0 ∈ interior K`
   then any finite cover by translates of `λ • K` (`0 < λ < 1`) already covers `K` by translates
   of `interior K`.
4. **Dimension `n = 1`**: every 1-dimensional convex body is covered by `2 = 2 ^ 1` translates of
   its interior.

The remaining dimensions `n ≥ 2` are split cleanly into:
- `H1`: Levi's 1955 theorem — Hadwiger's covering conjecture for `n = 2` (at most `4` translates).
- `H2`: Hadwiger's covering conjecture for `n ≥ 3` (at most `2 ^ n` translates).
-/

namespace OMA.R_arxiv_2108_13277_R1

/-! ### Section 1: Convex accessibility lemma -/

/-- If `K` is convex, `a ∈ interior K`, `b ∈ K`, and `0 < t ≤ 1`, then the convex combination
`t • a + (1 - t) • b` lies in `interior K`. -/
theorem convex_combo_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {a b : E} (ha : a ∈ interior K) (hb : b ∈ K)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t • a + (1 - t) • b ∈ interior K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ha ⊢
  obtain ⟨r, hr, hball⟩ := ha
  refine ⟨t * r, mul_pos ht0 hr, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let a' : E := a + t⁻¹ • (z - (t • a + (1 - t) • b))
  have ha' : a' ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : a' - a = t⁻¹ • (z - (t • a + (1 - t) • b)) := by
      simp [a']
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    calc t⁻¹ * ‖z - (t • a + (1 - t) • b)‖
        < t⁻¹ * (t * r) := mul_lt_mul_of_pos_left hz (inv_pos.mpr ht0)
      _ = r := by field_simp [ht0.ne']
  have hz_eq : z = t • a' + (1 - t) • b := by
    dsimp only [a']
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rw [hz_eq]
  exact hK ha' hb ht0.le (by linarith) (by ring)

/-- Ray accessibility: if `p ∈ K` and `p + ε • v ∈ interior K`, then `p + δ • v ∈ interior K`
for every `0 < δ ≤ ε`. -/
lemma add_smul_mem_interior_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {p v : E} (hp : p ∈ K) {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ ≤ ε) (hmem : p + ε • v ∈ interior K) :
    p + δ • v ∈ interior K := by
  have hε : 0 < ε := lt_of_lt_of_le hδ hδε
  have ht0 : 0 < δ / ε := div_pos hδ hε
  have ht1 : δ / ε ≤ 1 := (div_le_one hε).mpr hδε
  have hcomb := convex_combo_mem_interior hK hmem hp ht0 ht1
  have heq : (δ / ε) • (p + ε • v) + (1 - δ / ε) • p = p + δ • v := by
    rw [smul_add, smul_smul, div_mul_cancel₀ δ hε.ne', add_right_comm, ← add_smul]
    have h1 : δ / ε + (1 - δ / ε) = 1 := by ring
    rw [h1, one_smul]
  rwa [heq] at hcomb

/-! ### Section 2: Boltyanski's Illumination-to-Covering Theorem -/

/-- Boltyanski's illumination-to-covering theorem: if a compact convex set `K` is illuminated by
a finite set of directions `D`, then there exists a uniform step `δ > 0` such that `K` is covered
by the translates `-(δ • v) + interior K` for `v ∈ D`. -/
theorem boltyanski_illumination_covering {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (hcomp : IsCompact K) (D : Finset E)
    (hillum : ∀ p ∈ K, ∃ v ∈ D, ∃ ε : ℝ, 0 < ε ∧ p + ε • v ∈ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ K ⊆ ⋃ v ∈ D, (fun x => -(δ • v) + x) '' interior K := by
  let U : ℕ → Set E := fun k =>
    ⋃ v ∈ D, (fun x => -(((1 : ℝ) / ((k : ℝ) + 1)) • v) + x) '' interior K
  have hU_open : ∀ k : ℕ, IsOpen (U k) := by
    intro k
    refine isOpen_biUnion fun v _ => ?_
    exact (Homeomorph.addLeft (-(((1 : ℝ) / ((k : ℝ) + 1)) • v))).isOpenMap _ isOpen_interior
  have hU_cov : K ⊆ ⋃ k : ℕ, U k := by
    intro p hp
    obtain ⟨v, hvD, ε, hε, hmem⟩ := hillum p hp
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    refine Set.mem_biUnion hvD ?_
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hstep := add_smul_mem_interior_of_le hK hp hk_pos hk.le hmem
    refine ⟨p + (1 / ((k : ℝ) + 1)) • v, hstep, ?_⟩
    dsimp only
    abel
  obtain ⟨s, hs_cov⟩ := hcomp.elim_finite_subcover U hU_open hU_cov
  let kmax : ℕ := s.sup id
  let δ : ℝ := 1 / ((kmax : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun p hp => ?_⟩
  have hp_mem := hs_cov hp
  simp only [U, Set.mem_iUnion, Set.mem_image] at hp_mem
  obtain ⟨k, hks, v, hvD, x, hx_int, hpx⟩ := hp_mem
  have hk_le : k ≤ kmax := Finset.le_sup (f := id) hks
  have hδ_le : δ ≤ 1 / ((k : ℝ) + 1) := by
    dsimp only [δ]
    apply one_div_le_one_div_of_le
    · positivity
    · exact add_le_add (Nat.cast_le.mpr hk_le) le_rfl
  have hpx' : p + (1 / ((k : ℝ) + 1)) • v = x := by
    rw [← hpx]
    abel
  have hstep : p + δ • v ∈ interior K :=
    add_smul_mem_interior_of_le hK hp hδ hδ_le (hpx' ▸ hx_int)
  refine Set.mem_biUnion hvD ⟨p + δ • v, hstep, ?_⟩
  dsimp only
  abel

/-- Covering bound from illumination: if a compact convex set `K` is illuminated by `D`, then `K`
is covered by at most `D.card` translates of `interior K`. -/
theorem covering_of_illumination {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (hcomp : IsCompact K) (D : Finset E)
    (hillum : ∀ p ∈ K, ∃ v ∈ D, ∃ ε : ℝ, 0 < ε ∧ p + ε • v ∈ interior K) :
    ∃ T : Finset E, T.card ≤ D.card ∧ K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K := by
  classical
  obtain ⟨δ, _, hcov⟩ := boltyanski_illumination_covering hK hcomp D hillum
  refine ⟨D.image (fun v => -(δ • v)), Finset.card_image_le, fun p hp => ?_⟩
  have hp' := hcov hp
  simp only [Set.mem_iUnion] at hp' ⊢
  obtain ⟨v, hvD, x, hx_int, hpx⟩ := hp'
  exact ⟨-(δ • v), Finset.mem_image_of_mem _ hvD, x, hx_int, hpx⟩

/-! ### Section 3: Affine invariance and smaller-homothety sufficiency -/

/-- Invertible affine maps commute with `interior`. -/
lemma interior_affine_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (c : E) (K : Set E) :
    interior ((fun x => e x + c) '' K) = (fun x => e x + c) '' interior K := by
  let φ : E ≃ₜ E := e.toHomeomorph.trans (Homeomorph.addRight c)
  change interior (φ '' K) = φ '' interior K
  exact (φ.image_interior K).symm

/-- Invertible affine maps preserve convexity. -/
lemma convex_affine_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (c : E) {K : Set E} (hK : Convex ℝ K) :
    Convex ℝ ((fun x => e x + c) '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hK hx hy ha hb hab, ?_⟩
  dsimp only
  rw [map_add, map_smul, map_smul, smul_add, smul_add]
  have hc : a • c + b • c = c := by
    rw [← add_smul, hab, one_smul]
  calc a • e x + b • e y + c
      = a • e x + b • e y + (a • c + b • c) := by rw [hc]
    _ = a • e x + a • c + (b • e y + b • c) := by abel

/-- Invertible affine maps preserve compactness. -/
lemma isCompact_affine_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (c : E) {K : Set E} (hcomp : IsCompact K) :
    IsCompact ((fun x => e x + c) '' K) :=
  hcomp.image (e.continuous.add continuous_const)

/-- Invertible affine maps preserve nonemptiness of the interior. -/
lemma interior_nonempty_affine_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (c : E) {K : Set E} (hne : (interior K).Nonempty) :
    (interior ((fun x => e x + c) '' K)).Nonempty := by
  rw [interior_affine_image]
  exact hne.image _

/-- Forward direction of affine invariance for interior-translate covers. -/
lemma covering_affine_image_mp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (c : E) (K : Set E) (m : ℕ)
    (h : ∃ T : Finset E, T.card ≤ m ∧ K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K) :
    ∃ T : Finset E, T.card ≤ m ∧
      (fun x => e x + c) '' K ⊆
        ⋃ t ∈ T, (fun x => t + x) '' interior ((fun x => e x + c) '' K) := by
  classical
  obtain ⟨T, hTcard, hTcov⟩ := h
  refine ⟨T.image (fun t => e t), Finset.card_image_le.trans hTcard, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hp' := hTcov hp
  simp only [Set.mem_iUnion] at hp' ⊢
  obtain ⟨t, htT, u, hu_int, htu⟩ := hp'
  refine ⟨e t, Finset.mem_image_of_mem _ htT, e u + c, ?_, ?_⟩
  · rw [interior_affine_image]
    exact ⟨u, hu_int, rfl⟩
  · dsimp only at htu ⊢
    rw [← add_assoc, ← map_add, htu]

/-- Affine invariance of Hadwiger's covering condition in every dimension. -/
theorem covering_iff_affine_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (c : E) (K : Set E) (m : ℕ) :
    (∃ T : Finset E, T.card ≤ m ∧ K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K) ↔
    (∃ T : Finset E, T.card ≤ m ∧
      (fun x => e x + c) '' K ⊆
        ⋃ t ∈ T, (fun x => t + x) '' interior ((fun x => e x + c) '' K)) := by
  constructor
  · exact covering_affine_image_mp e c K m
  · intro h
    have hback := covering_affine_image_mp e.symm (-(e.symm c)) ((fun x => e x + c) '' K) m h
    have himg : (fun y => e.symm y + -(e.symm c)) '' ((fun x => e x + c) '' K) = K := by
      ext x
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        have heq : e.symm (e p + c) + -(e.symm c) = p := by
          rw [map_add, e.symm_apply_apply]
          abel
        dsimp only
        rwa [heq]
      · intro hx
        refine ⟨e x + c, ⟨x, hx, rfl⟩, ?_⟩
        dsimp only
        rw [map_add, e.symm_apply_apply]
        abel
    rwa [himg] at hback

/-- If `K` is convex with `0 ∈ interior K`, then every strict contraction `λ • K` (`0 ≤ λ < 1`)
is contained in `interior K`. -/
lemma smul_image_subset_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    (fun x => lam • x) '' K ⊆ interior K := by
  rintro _ ⟨x, hx, rfl⟩
  have hcomb := convex_combo_mem_interior hK h0 hx (t := 1 - lam) (by linarith) (by linarith)
  have heq : (1 - lam) • (0 : E) + (1 - (1 - lam)) • x = lam • x := by
    rw [smul_zero, zero_add]
    have h1 : (1 - (1 - lam) : ℝ) = lam := by ring
    rw [h1]
  rwa [heq] at hcomb

/-- Smaller-homothety sufficiency: if `K` is convex with `0 ∈ interior K` and `K` is covered by
translates `s + λ • K` with `0 < λ < 1`, then the same translation vectors cover `K` by
translates of `interior K`. -/
theorem covering_of_smaller_homothety {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (S : Finset E)
    (hcov : K ⊆ ⋃ s ∈ S, (fun x => s + lam • x) '' K) :
    K ⊆ ⋃ s ∈ S, (fun x => s + x) '' interior K := by
  intro p hp
  have hp' := hcov hp
  simp only [Set.mem_iUnion] at hp' ⊢
  obtain ⟨s, hsS, x, hxK, hsx⟩ := hp'
  refine ⟨s, hsS, lam • x, ?_, hsx⟩
  exact smul_image_subset_interior hK h0 hlam0.le hlam1 ⟨x, hxK, rfl⟩

/-! ### Section 4: Complete proof for `n = 1` -/

/-- Hadwiger's covering conjecture in dimension `n = 1`: every 1-dimensional convex body is
covered by at most `2 = 2 ^ 1` translates of its interior. -/
theorem hadwiger_one (K : Set (EuclideanSpace ℝ (Fin 1)))
    (hK : Convex ℝ K) (hcomp : IsCompact K) (hne : (interior K).Nonempty) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 1)), T.card ≤ 2 ^ 1 ∧
      K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let D : Finset (EuclideanSpace ℝ (Fin 1)) := {e₀, -e₀}
  have hD_card : D.card ≤ 2 ^ 1 := by
    have hle : D.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    simpa using hle
  obtain ⟨o, ho⟩ := hne
  have hillum : ∀ p ∈ K, ∃ v ∈ D, ∃ ε : ℝ, 0 < ε ∧ p + ε • v ∈ interior K := by
    intro p _
    rcases lt_trichotomy (p 0) (o 0) with hlt | heq | hgt
    · refine ⟨e₀, by simp [D], o 0 - p 0, sub_pos.mpr hlt, ?_⟩
      have hpeq : p + (o 0 - p 0) • e₀ = o := by
        ext i
        fin_cases i
        simp [e₀]
      rwa [hpeq]
    · have hpo : p = o := by
        ext i
        fin_cases i
        exact heq
      have hp_int : p ∈ interior K := hpo ▸ ho
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
      refine ⟨e₀, by simp [D], r / 2, half_pos hr, hball ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      have he₀_norm : ‖e₀‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [e₀]
      rw [he₀_norm, mul_one]
      linarith
    · refine ⟨-e₀, by simp [D], p 0 - o 0, sub_pos.mpr hgt, ?_⟩
      have hpeq : p + (p 0 - o 0) • (-e₀) = o := by
        ext i
        fin_cases i
        simp [e₀]
      rwa [hpeq]
  obtain ⟨T, hTcard, hTcov⟩ := covering_of_illumination hK hcomp D hillum
  exact ⟨T, hTcard.trans hD_card, hTcov⟩

/-! ### Section 5: Hypotheses and main reduction -/

/-- Levi's 1955 theorem: Hadwiger's covering conjecture in dimension `n = 2`. -/
def H1 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), T.card ≤ 4 ∧
      K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K

/-- Hadwiger's covering conjecture in dimensions `n ≥ 3`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    ∃ T : Finset (EuclideanSpace ℝ (Fin n)), T.card ≤ 2 ^ n ∧
      K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2108_13277.main := by
  intro h1 h2 n hn K hK hcomp hne
  by_cases h1n : n = 1
  · subst h1n
    exact hadwiger_one K hK hcomp hne
  · by_cases h2n : n = 2
    · subst h2n
      have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
      rw [h4]
      exact h1 K hK hcomp hne
    · exact h2 n (by omega) K hK hcomp hne

end OMA.R_arxiv_2108_13277_R1
