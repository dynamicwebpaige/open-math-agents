-- Credit: @dynamicwebpaige

import OMAReductions.R_arxiv_1904_06426_R1

namespace OMA.P_arxiv_1904_06426_R1_H1

open OMA.S_arxiv_1904_06426 OMA.R_arxiv_1904_06426_R1
open Polynomial
open scoped BigOperators Classical

/-! ### Section 1: Hopf lift scaling, antipodal orthogonality, and uniqueness -/

private lemma complex_mul_star (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def]
  exact Complex.mul_conj z

private lemma isHopfLift_neg_antipodal {a : Fin 3 → ℝ} {q : ℂ × ℂ}
    (hq : IsHopfLift a q) :
    IsHopfLift (-a) (-star q.2, star q.1) := by
  unfold IsHopfLift at hq ⊢
  dsimp only at hq ⊢
  have hlen : Real.sqrt (∑ k : Fin 3, ((-a) k) ^ 2) =
      Real.sqrt (∑ k : Fin 3, (a k) ^ 2) := by
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Pi.neg_apply]
  rw [hlen]
  set L := Real.sqrt (∑ k : Fin 3, (a k) ^ 2)
  have hns1 : Complex.normSq (star q.1) = Complex.normSq q.1 := by
    rw [Complex.star_def, Complex.normSq_conj]
  have hns2 : Complex.normSq (-star q.2) = Complex.normSq q.2 := by
    rw [Complex.normSq_neg, Complex.star_def, Complex.normSq_conj]
  refine ⟨?_, ?_, ?_⟩
  · rw [hns2, hns1]
    linarith [hq.1]
  · rw [star_star]
    have hlhs : 2 * -star q.2 * q.1 = -(2 * q.1 * star q.2) := by ring
    rw [hlhs, hq.2.1]
    apply Complex.ext
    · simp [Pi.neg_apply, neg_div]
    · simp [Pi.neg_apply, neg_div]
  · rw [hns2, hns1]
    simp only [Pi.neg_apply, neg_div]
    linarith [hq.2.2]

private lemma isHopfLift_pos_smul {a : Fin 3 → ℝ} {c : ℝ} {q : ℂ × ℂ}
    (hc : 0 < c) (hq : IsHopfLift (c • a) q) :
    IsHopfLift a q := by
  unfold IsHopfLift at hq ⊢
  dsimp only at hq ⊢
  have hsum : ∑ k : Fin 3, ((c • a) k) ^ 2 = c ^ 2 * ∑ k : Fin 3, (a k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Pi.smul_apply, smul_eq_mul, mul_pow]
  have hlen : Real.sqrt (∑ k : Fin 3, ((c • a) k) ^ 2) =
      c * Real.sqrt (∑ k : Fin 3, (a k) ^ 2) := by
    rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hdiv : ∀ k : Fin 3,
      ((c • a) k) / Real.sqrt (∑ j : Fin 3, ((c • a) j) ^ 2) =
        a k / Real.sqrt (∑ j : Fin 3, (a j) ^ 2) := by
    intro k
    rw [hlen, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc.ne']
  rw [hdiv 0, hdiv 1, hdiv 2] at hq
  exact hq

private lemma isHopfLift_neg_smul {a : Fin 3 → ℝ} {c : ℝ} {q : ℂ × ℂ}
    (hc : c < 0) (hq : IsHopfLift (c • a) q) :
    IsHopfLift (-a) q := by
  have hca : c • a = (-c) • (-a) := by
    ext k
    simp [Pi.smul_apply, Pi.neg_apply]
  rw [hca] at hq
  exact isHopfLift_pos_smul (by linarith) hq

private lemma isHopfLift_unique {a : Fin 3 → ℝ} {p q : ℂ × ℂ}
    (hp : IsHopfLift a p) (hq : IsHopfLift a q) :
    ∃ μ : ℂ, μ ≠ 0 ∧ q = (μ * p.1, μ * p.2) := by
  unfold IsHopfLift at hp hq
  dsimp only at hp hq
  have hn1 : Complex.normSq q.1 = Complex.normSq p.1 := by
    linarith [hp.1, hp.2.2, hq.1, hq.2.2]
  have hn2 : Complex.normSq q.2 = Complex.normSq p.2 := by
    linarith [hp.1, hp.2.2, hq.1, hq.2.2]
  have hcross : p.1 * star p.2 = q.1 * star q.2 := by
    have h2 : (2 : ℂ) * (p.1 * star p.2) = (2 : ℂ) * (q.1 * star q.2) := by
      linear_combination hp.2.1 - hq.2.1
    exact mul_left_cancel₀ two_ne_zero h2
  have hcross' : p.2 * star p.1 = q.2 * star q.1 := by
    have h := congrArg star hcross
    simpa [star_mul, star_star] using h
  set μ : ℂ := q.1 * star p.1 + q.2 * star p.2
  have hq1 : q.1 = μ * p.1 := by
    symm
    calc
      μ * p.1 = q.1 * (p.1 * star p.1) + q.2 * (p.1 * star p.2) := by
        simp only [μ]; ring
      _ = q.1 * (Complex.normSq p.1 : ℂ) + q.2 * (q.1 * star q.2) := by
        rw [complex_mul_star, hcross]
      _ = q.1 * (Complex.normSq p.1 : ℂ) + q.1 * (q.2 * star q.2) := by ring
      _ = q.1 * ((Complex.normSq p.1 + Complex.normSq p.2 : ℝ) : ℂ) := by
        rw [complex_mul_star, hn2, Complex.ofReal_add]; ring
      _ = q.1 := by rw [hp.1]; simp
  have hq2 : q.2 = μ * p.2 := by
    symm
    calc
      μ * p.2 = q.1 * (p.2 * star p.1) + q.2 * (p.2 * star p.2) := by
        simp only [μ]; ring
      _ = q.1 * (q.2 * star q.1) + q.2 * (Complex.normSq p.2 : ℂ) := by
        rw [hcross', complex_mul_star]
      _ = q.2 * (q.1 * star q.1) + q.2 * (Complex.normSq p.2 : ℂ) := by ring
      _ = q.2 * ((Complex.normSq p.1 + Complex.normSq p.2 : ℝ) : ℂ) := by
        rw [complex_mul_star, hn1, Complex.ofReal_add]; ring
      _ = q.2 := by rw [hp.1]; simp
  have hμ : μ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hq1 hq2
    have h1 := hq.1
    rw [hq1, hq2] at h1
    norm_num at h1
  exact ⟨μ, hμ, Prod.ext hq1 hq2⟩

private lemma antipodal_det_ne_zero {a : Fin 3 → ℝ} {p q : ℂ × ℂ}
    (hp : IsHopfLift a p) (hq : IsHopfLift (-a) q) :
    p.1 * q.2 - p.2 * q.1 ≠ 0 := by
  have hp' := isHopfLift_neg_antipodal hp
  obtain ⟨μ, hμ, hqeq⟩ := isHopfLift_unique hp' hq
  have hq1 : q.1 = μ * (-star p.2) := congrArg Prod.fst hqeq
  have hq2 : q.2 = μ * star p.1 := congrArg Prod.snd hqeq
  have hdet : p.1 * q.2 - p.2 * q.1 = μ := by
    rw [hq1, hq2]
    calc
      p.1 * (μ * star p.1) - p.2 * (μ * -star p.2)
          = μ * (p.1 * star p.1 + p.2 * star p.2) := by ring
      _ = μ * ((Complex.normSq p.1 + Complex.normSq p.2 : ℝ) : ℂ) := by
        rw [complex_mul_star, complex_mul_star, Complex.ofReal_add]
      _ = μ := by rw [hp.1]; simp
  rw [hdet]
  exact hμ

/-! ### Section 2: Linear independence of homogeneous degree-D bases and rank invariance -/

private lemma linearIndependent_X_pow (D : ℕ) :
    LinearIndependent ℂ (fun k : Fin (D + 1) => (X : Polynomial ℂ) ^ (k : ℕ)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (i : ℕ)) hg
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hcoeff
  have hsum : ∑ x ∈ s, g x * (if (i : ℕ) = (x : ℕ) then (1 : ℂ) else 0) = g i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      have hne : (i : ℕ) ≠ (b : ℕ) := fun h => hbi (Fin.ext h.symm)
      simp [hne]
    · intro hni
      exact absurd hi hni
  rw [hsum] at hcoeff
  exact hcoeff

private lemma linearIndependent_linear_prod_univ {a b c d : ℂ}
    (hdet : a * d - b * c ≠ 0) (hc : c ≠ 0) :
    ∀ (D : ℕ) (g : Fin (D + 1) → ℂ),
      (∑ k : Fin (D + 1),
        g k • ((C a * X - C b) ^ (k : ℕ) * (C c * X - C d) ^ (D - (k : ℕ)))) = 0 →
      ∀ k : Fin (D + 1), g k = 0 := by
  set Lp : Polynomial ℂ := C a * X - C b
  set Lm : Polynomial ℂ := C c * X - C d
  have hLm_ne : Lm ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : Polynomial ℂ => p.coeff 1) h0
    simp [Lm] at h1
    exact hc h1
  set x₀ : ℂ := d / c
  have hLm_eval : Polynomial.aeval x₀ Lm = 0 := by
    simp [Lm, x₀, mul_div_cancel₀ _ hc]
  have hLp_eval : Polynomial.aeval x₀ Lp ≠ 0 := by
    intro h0
    apply hdet
    simp only [Lp, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply, x₀] at h0
    calc
      a * d - b * c = (a * (d / c) - b) * c := by
        field_simp [hc]
      _ = 0 := by rw [h0, zero_mul]
  intro D
  induction D with
  | zero =>
    intro g hg k
    rw [Fin.sum_univ_one] at hg
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    have h0 : C (g 0) = 0 := by
      simpa [Polynomial.smul_eq_C_mul] using hg
    exact Polynomial.C_eq_zero.mp h0
  | succ D ih =>
    intro g hg
    rw [Fin.sum_univ_castSucc] at hg
    have hlast_pow : (Fin.last (D + 1) : ℕ) = D + 1 := Fin.val_last (D + 1)
    have hsub_zero : D + 1 - (Fin.last (D + 1) : ℕ) = 0 := by omega
    have hev := congrArg (Polynomial.aeval x₀) hg
    simp only [map_add, map_sum, map_smul, map_mul, map_pow, map_zero,
      smul_eq_mul] at hev
    have hsum_zero :
        ∑ k : Fin (D + 1),
          g k.castSucc * ((Polynomial.aeval x₀ Lp) ^ (k.castSucc : ℕ) *
            (Polynomial.aeval x₀ Lm) ^ (D + 1 - (k.castSucc : ℕ))) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hpos : D + 1 - (k.castSucc : ℕ) = (D - (k : ℕ)) + 1 := by
        simp only [Fin.val_castSucc]
        omega
      rw [hpos, pow_succ, hLm_eval, mul_zero, mul_zero, mul_zero]
    rw [hsum_zero, zero_add, hsub_zero, pow_zero, mul_one] at hev
    have hlast : g (Fin.last (D + 1)) = 0 := by
      rcases mul_eq_zero.mp hev with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ hLp_eval)
    rw [hlast, zero_smul, add_zero] at hg
    have hfac :
        (∑ k : Fin (D + 1),
          g k.castSucc • (Lp ^ (k : ℕ) * Lm ^ (D - (k : ℕ)))) * Lm = 0 := by
      rw [Finset.sum_mul]
      rw [← hg]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpos : D + 1 - (k.castSucc : ℕ) = (D - (k : ℕ)) + 1 := by
        simp only [Fin.val_castSucc]
        omega
      rw [hpos, Fin.val_castSucc, pow_succ, ← mul_assoc, smul_mul_assoc]
    have hred :
        ∑ k : Fin (D + 1),
          g k.castSucc • (Lp ^ (k : ℕ) * Lm ^ (D - (k : ℕ))) = 0 := by
      rcases mul_eq_zero.mp hfac with h | h
      · exact h
      · exact absurd h hLm_ne
    have hprev := ih (fun k => g k.castSucc) hred
    intro k
    refine Fin.lastCases ?_ ?_ k
    · exact hlast
    · exact hprev

private lemma linearIndependent_linear_prod_of_ne_zero {a b c d : ℂ}
    (hdet : a * d - b * c ≠ 0) (hc : c ≠ 0) (D : ℕ) :
    LinearIndependent ℂ
      (fun k : Fin (D + 1) =>
        (C a * X - C b) ^ (k : ℕ) * (C c * X - C d) ^ (D - (k : ℕ))) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  let g' : Fin (D + 1) → ℂ := fun k => if k ∈ s then g k else 0
  have hg' :
      ∑ k : Fin (D + 1),
        g' k • ((C a * X - C b) ^ (k : ℕ) * (C c * X - C d) ^ (D - (k : ℕ))) = 0 := by
    calc
      ∑ k : Fin (D + 1),
          g' k • ((C a * X - C b) ^ (k : ℕ) * (C c * X - C d) ^ (D - (k : ℕ)))
          = ∑ k ∈ s,
              g' k • ((C a * X - C b) ^ (k : ℕ) * (C c * X - C d) ^ (D - (k : ℕ))) := by
        refine (Finset.sum_subset (Finset.subset_univ s) ?_).symm
        intro k _ hks
        simp [g', hks]
      _ = ∑ k ∈ s,
            g k • ((C a * X - C b) ^ (k : ℕ) * (C c * X - C d) ^ (D - (k : ℕ))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [g', hk]
      _ = 0 := hg
  have hzero := linearIndependent_linear_prod_univ hdet hc D g' hg' i
  simpa [g', hi] using hzero

private lemma linearIndependent_linear_prod {a b c d : ℂ}
    (hdet : a * d - b * c ≠ 0) (D : ℕ) :
    LinearIndependent ℂ
      (fun k : Fin (D + 1) =>
        (C a * X - C b) ^ (k : ℕ) * (C c * X - C d) ^ (D - (k : ℕ))) := by
  by_cases hc : c = 0
  · have ha : a ≠ 0 := by
      intro ha
      apply hdet
      simp [ha, hc]
    have hdet' : c * b - d * a ≠ 0 := by
      intro h
      apply hdet
      linear_combination -h
    have hli := (linearIndependent_linear_prod_of_ne_zero hdet' ha D).comp
      Fin.rev Fin.rev_injective
    have heq :
        (fun k : Fin (D + 1) =>
          (C c * X - C d) ^ (k : ℕ) * (C a * X - C b) ^ (D - (k : ℕ))) ∘ Fin.rev =
        (fun k : Fin (D + 1) =>
          (C a * X - C b) ^ (k : ℕ) * (C c * X - C d) ^ (D - (k : ℕ))) := by
      funext k
      simp only [Function.comp_apply, Fin.val_rev]
      have h1 : D + 1 - (k.val + 1) = D - k.val := by omega
      have h2 : D - (D - k.val) = k.val := by omega
      rw [h1, h2, mul_comm]
    rwa [heq] at hli
  · exact linearIndependent_linear_prod_of_ne_zero hdet hc D

private lemma span_range_smul_eq {α : Type*} {f h : α → Polynomial ℂ} {c : α → ℂ}
    (hc : ∀ x, c x ≠ 0) (hfh : ∀ x, f x = c x • h x) :
    Submodule.span ℂ (Set.range f) = Submodule.span ℂ (Set.range h) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [hfh x]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have hx : h x = (c x)⁻¹ • f x := by
      rw [hfh x, smul_smul, inv_mul_cancel₀ (hc x), one_smul]
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

private lemma finrank_span_image_eq_of_linearIndependent {n : ℕ}
    {v w : Fin n → Polynomial ℂ}
    (hv : LinearIndependent ℂ v) (hw : LinearIndependent ℂ w)
    (I : Set (Fin n)) :
    Module.finrank ℂ (Submodule.span ℂ (v '' I)) =
      Module.finrank ℂ (Submodule.span ℂ (w '' I)) := by
  have hvI : LinearIndependent ℂ (fun x : I => v x.1) :=
    hv.comp Subtype.val Subtype.val_injective
  have hwI : LinearIndependent ℂ (fun x : I => w x.1) :=
    hw.comp Subtype.val Subtype.val_injective
  have hrv : Set.range (fun x : I => v x.1) = v '' I := by
    ext y; simp
  have hrw : Set.range (fun x : I => w x.1) = w '' I := by
    ext y; simp
  rw [← hrv, ← hrw, finrank_span_eq_card hvI, finrank_span_eq_card hwI]

private lemma columnRank_eq_of_two_directions
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    (z : N) (multiplicity : ι → ℕ)
    (S : ι → Prop)
    (lift : ι → ℂ × ℂ) (qp qm : ℂ × ℂ)
    (hdet : qp.1 * qm.2 - qp.2 * qm.1 ≠ 0)
    (hpos : ∀ i, S i → ∃ μ : ℂ, μ ≠ 0 ∧ lift i = (μ * qp.1, μ * qp.2))
    (hneg : ∀ i, ¬ S i → ∃ μ : ℂ, μ ≠ 0 ∧ lift i = (μ * qm.1, μ * qm.2)) :
    columnRank P z multiplicity lift =
      columnRank P z multiplicity (fun i => if S i then (1, 0) else (0, 1)) := by
  let posRoots : Finset ι := Finset.univ.filter (fun i => 0 < P.toLinearMap (P.root i) z)
  let D : ℕ := ∑ i ∈ posRoots, multiplicity i
  let a : P.weylGroup → ℕ := fun g =>
    ∑ i ∈ posRoots.filter (fun i => S (g.val.indexEquiv i)), multiplicity i
  let b : P.weylGroup → ℕ := fun g =>
    ∑ i ∈ posRoots.filter (fun i => ¬ S (g.val.indexEquiv i)), multiplicity i
  have hab : ∀ g, a g + b g = D := fun g =>
    Finset.sum_filter_add_sum_filter_not posRoots (fun i => S (g.val.indexEquiv i)) multiplicity
  let idx : P.weylGroup → Fin (D + 1) := fun g =>
    ⟨a g, Nat.lt_succ_of_le (by have := hab g; omega)⟩
  let Lp : Polynomial ℂ := C qp.1 * X - C qp.2
  let Lm : Polynomial ℂ := C qm.1 * X - C qm.2
  let v₁ : Fin (D + 1) → Polynomial ℂ := fun k =>
    Lp ^ (k : ℕ) * Lm ^ (D - (k : ℕ))
  let v₀ : Fin (D + 1) → Polynomial ℂ := fun k =>
    (X : Polynomial ℂ) ^ (k : ℕ)
  let μ : ι → ℂ := fun i =>
    if h : S i then Classical.choose (hpos i h) else Classical.choose (hneg i h)
  have hμ_ne : ∀ i, μ i ≠ 0 := by
    intro i
    by_cases h : S i
    · simp only [μ, dif_pos h]
      exact (Classical.choose_spec (hpos i h)).1
    · simp only [μ, dif_neg h]
      exact (Classical.choose_spec (hneg i h)).1
  have hμ_pos : ∀ i, S i → lift i = (μ i * qp.1, μ i * qp.2) := by
    intro i h
    simp only [μ, dif_pos h]
    exact (Classical.choose_spec (hpos i h)).2
  have hμ_neg : ∀ i, ¬ S i → lift i = (μ i * qm.1, μ i * qm.2) := by
    intro i h
    simp only [μ, dif_neg h]
    exact (Classical.choose_spec (hneg i h)).2
  let c₁ : P.weylGroup → ℂ := fun g =>
    (∏ i ∈ posRoots.filter (fun i => S (g.val.indexEquiv i)),
        μ (g.val.indexEquiv i) ^ multiplicity i) *
      (∏ i ∈ posRoots.filter (fun i => ¬ S (g.val.indexEquiv i)),
        μ (g.val.indexEquiv i) ^ multiplicity i)
  have hc₁_ne : ∀ g, c₁ g ≠ 0 := by
    intro g
    apply mul_ne_zero <;>
    · rw [Finset.prod_ne_zero_iff]
      intro i _
      exact pow_ne_zero _ (hμ_ne _)
  have hcol₁ : ∀ g, column P z multiplicity lift g = c₁ g • v₁ (idx g) := by
    intro g
    unfold column
    have hfilt :
        Finset.univ.filter (fun i => 0 < P.toLinearMap (P.root i) z) = posRoots :=
      Finset.filter_congr_decidable _ _ _
    rw [hfilt, ← Finset.prod_filter_mul_prod_filter_not posRoots
      (fun i => S (g.val.indexEquiv i))]
    dsimp only
    have hpA :
        (∏ i ∈ posRoots.filter (fun i => S (g.val.indexEquiv i)),
            (C (lift (g.val.indexEquiv i)).1 * X -
              C (lift (g.val.indexEquiv i)).2) ^ multiplicity i) =
          C (∏ i ∈ posRoots.filter (fun i => S (g.val.indexEquiv i)),
              μ (g.val.indexEquiv i) ^ multiplicity i) * Lp ^ a g := by
      have hterm : ∀ i ∈ posRoots.filter (fun i => S (g.val.indexEquiv i)),
          (C (lift (g.val.indexEquiv i)).1 * X -
            C (lift (g.val.indexEquiv i)).2) ^ multiplicity i =
          C (μ (g.val.indexEquiv i) ^ multiplicity i) * Lp ^ multiplicity i := by
        intro i hi
        have hS : S (g.val.indexEquiv i) := (Finset.mem_filter.mp hi).2
        rw [hμ_pos _ hS]
        have hlin : C (μ (g.val.indexEquiv i) * qp.1) * X -
            C (μ (g.val.indexEquiv i) * qp.2) =
            C (μ (g.val.indexEquiv i)) * Lp := by
          simp only [Lp, map_mul]
          ring
        rw [hlin, mul_pow, map_pow]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← map_prod,
        Finset.prod_pow_eq_pow_sum]
    have hpB :
        (∏ i ∈ posRoots.filter (fun i => ¬ S (g.val.indexEquiv i)),
            (C (lift (g.val.indexEquiv i)).1 * X -
              C (lift (g.val.indexEquiv i)).2) ^ multiplicity i) =
          C (∏ i ∈ posRoots.filter (fun i => ¬ S (g.val.indexEquiv i)),
              μ (g.val.indexEquiv i) ^ multiplicity i) * Lm ^ b g := by
      have hterm : ∀ i ∈ posRoots.filter (fun i => ¬ S (g.val.indexEquiv i)),
          (C (lift (g.val.indexEquiv i)).1 * X -
            C (lift (g.val.indexEquiv i)).2) ^ multiplicity i =
          C (μ (g.val.indexEquiv i) ^ multiplicity i) * Lm ^ multiplicity i := by
        intro i hi
        have hS : ¬ S (g.val.indexEquiv i) := (Finset.mem_filter.mp hi).2
        rw [hμ_neg _ hS]
        have hlin : C (μ (g.val.indexEquiv i) * qm.1) * X -
            C (μ (g.val.indexEquiv i) * qm.2) =
            C (μ (g.val.indexEquiv i)) * Lm := by
          simp only [Lm, map_mul]
          ring
        rw [hlin, mul_pow, map_pow]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← map_prod,
        Finset.prod_pow_eq_pow_sum]
    rw [hpA, hpB]
    have hb_eq : b g = D - a g := by have := hab g; omega
    rw [hb_eq]
    simp only [c₁, v₁, idx, Polynomial.smul_eq_C_mul, map_mul]
    ring
  let c₀ : P.weylGroup → ℂ := fun g => (-1 : ℂ) ^ b g
  have hc₀_ne : ∀ g, c₀ g ≠ 0 := fun g => pow_ne_zero _ (by norm_num)
  have hcol₀ : ∀ g,
      column P z multiplicity (fun i => if S i then (1, 0) else (0, 1)) g =
        c₀ g • v₀ (idx g) := by
    intro g
    unfold column
    have hfilt :
        Finset.univ.filter (fun i => 0 < P.toLinearMap (P.root i) z) = posRoots :=
      Finset.filter_congr_decidable _ _ _
    rw [hfilt, ← Finset.prod_filter_mul_prod_filter_not posRoots
      (fun i => S (g.val.indexEquiv i))]
    dsimp only
    trans ((X : Polynomial ℂ) ^ a g * C ((-1 : ℂ) ^ b g))
    · congr 1
      · refine (Finset.prod_congr rfl fun i hi => ?_).trans (Finset.prod_pow_eq_pow_sum _ _ _)
        have hS : S (g.val.indexEquiv i) := (Finset.mem_filter.mp hi).2
        simp [hS]
      · trans (∏ i ∈ posRoots.filter (fun i => ¬ S (g.val.indexEquiv i)),
            C ((-1 : ℂ) ^ multiplicity i))
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hS : ¬ S (g.val.indexEquiv i) := (Finset.mem_filter.mp hi).2
          simp [hS]
        · rw [← map_prod, Finset.prod_pow_eq_pow_sum]
    · simp only [c₀, v₀, idx, Polynomial.smul_eq_C_mul]
      ring
  unfold columnRank
  rw [span_range_smul_eq hc₁_ne hcol₁, span_range_smul_eq hc₀_ne hcol₀]
  have hr₁ : Set.range (fun g => v₁ (idx g)) = v₁ '' Set.range idx := by
    ext y; simp
  have hr₀ : Set.range (fun g => v₀ (idx g)) = v₀ '' Set.range idx := by
    ext y; simp
  rw [hr₁, hr₀]
  exact finrank_span_image_eq_of_linearIndependent
    (linearIndependent_linear_prod hdet D)
    (linearIndependent_X_pow D)
    (Set.range idx)

/-! ### Section 3: Weyl group transitivity on regular coweights -/

private lemma weylGroup_indexEquiv_injective
    {ι M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) [P.IsRootSystem] :
    Function.Injective (fun g : P.weylGroup => g.val.indexEquiv) := by
  intro g h hgh
  dsimp only at hgh
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  ext m
  have hm : m ∈ Submodule.span ℝ (Set.range P.root) := by
    rw [RootPairing.IsRootSystem.span_root_eq_top]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨i, rfl⟩
    simp only [RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.weightEquiv_apply,
      RootPairing.Hom.root_weightMap_apply]
    rw [hgh]
  · simp
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy]
  · intro r x _ hx
    rw [map_smul, map_smul, hx]

private lemma root_coweightMap
    {ι M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) (g : P.weylGroup) (i : ι) (v : N) :
    P.toLinearMap (P.root i) (g.val.coweightMap v) =
      P.toLinearMap (P.root (g.val.indexEquiv i)) v := by
  have h := RootPairing.Hom.weight_coweight_transpose_apply P P v g.val.toHom
  have hi := congrArg (fun f => f (P.root i)) h
  simp only [LinearMap.dualMap_apply,
    RootPairing.Hom.root_weightMap_apply] at hi
  exact hi.symm

private noncomputable def rootForm
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    (v₁ v₂ : N) : ℝ :=
  ∑ i : ι, P.toLinearMap (P.root i) v₁ * P.toLinearMap (P.root i) v₂

private lemma rootForm_coreflection
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    (j : ι) (v₁ v₂ : N) :
    rootForm P (P.coreflection j v₁) (P.coreflection j v₂) = rootForm P v₁ v₂ := by
  unfold rootForm
  have hterm : ∀ i : ι,
      P.toLinearMap (P.root i) (P.coreflection j v₁) *
        P.toLinearMap (P.root i) (P.coreflection j v₂) =
      P.toLinearMap (P.root (P.reflectionPerm j i)) v₁ *
        P.toLinearMap (P.root (P.reflectionPerm j i)) v₂ := by
    intro i
    have h1 := root_coweightMap P (RootPairing.weylGroup.ofIdx P j) i v₁
    have h2 := root_coweightMap P (RootPairing.weylGroup.ofIdx P j) i v₂
    exact congrArg₂ (· * ·) h1 h2
  simp_rw [hterm]
  exact Equiv.sum_comp (P.reflectionPerm j)
    (fun i => P.toLinearMap (P.root i) v₁ * P.toLinearMap (P.root i) v₂)

private lemma rootForm_coroot_pos
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) (j : ι) :
    0 < rootForm P (P.coroot j) (P.coroot j) := by
  unfold rootForm
  have hle :
      P.toLinearMap (P.root j) (P.coroot j) * P.toLinearMap (P.root j) (P.coroot j) ≤
        ∑ i : ι, P.toLinearMap (P.root i) (P.coroot j) *
          P.toLinearMap (P.root i) (P.coroot j) :=
    Finset.single_le_sum
      (f := fun i => P.toLinearMap (P.root i) (P.coroot j) *
        P.toLinearMap (P.root i) (P.coroot j))
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [P.root_coroot_two j] at hle
  linarith

private lemma rootForm_sub_right
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    (v₁ v₂ v₃ : N) :
    rootForm P v₁ (v₂ - v₃) = rootForm P v₁ v₂ - rootForm P v₁ v₃ := by
  unfold rootForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub]
  ring

private lemma rootForm_smul_right
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    (v₁ : N) (r : ℝ) (v₂ : N) :
    rootForm P v₁ (r • v₂) = r * rootForm P v₁ v₂ := by
  unfold rootForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

private lemma rootForm_neg_right
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    (v₁ v₂ : N) :
    rootForm P v₁ (-v₂) = -rootForm P v₁ v₂ := by
  unfold rootForm
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_neg]
  ring

private lemma rootForm_sub_left
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    (v₁ v₂ v₃ : N) :
    rootForm P (v₁ - v₂) v₃ = rootForm P v₁ v₃ - rootForm P v₂ v₃ := by
  unfold rootForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub]
  ring

private lemma rootForm_smul_left
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    (r : ℝ) (v₁ v₂ : N) :
    rootForm P (r • v₁) v₂ = r * rootForm P v₁ v₂ := by
  unfold rootForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

private lemma two_mul_rootForm_coroot
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    (j : ι) (u : N) :
    2 * rootForm P u (P.coroot j) =
      P.toLinearMap (P.root j) u * rootForm P (P.coroot j) (P.coroot j) := by
  have h := rootForm_coreflection P j u (P.coroot j)
  rw [P.coreflection_apply_self j, P.coreflection_apply j u,
    rootForm_neg_right, rootForm_sub_left, rootForm_smul_left] at h
  change -(rootForm P u (P.coroot j) -
      P.toLinearMap (P.root j) u * rootForm P (P.coroot j) (P.coroot j)) =
    rootForm P u (P.coroot j) at h
  linarith

private lemma rootForm_coreflection_sub
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    (j : ι) (w v : N) :
    rootForm P w (P.coreflection j v) - rootForm P w v =
      -(rootForm P (P.coroot j) (P.coroot j) / 2) *
        P.toLinearMap (P.root j) v * P.toLinearMap (P.root j) w := by
  rw [P.coreflection_apply j v, rootForm_sub_right, rootForm_smul_right]
  have h := two_mul_rootForm_coroot P j w
  have h' : rootForm P w (P.coroot j) =
      (P.toLinearMap (P.root j) w * rootForm P (P.coroot j) (P.coroot j)) / 2 := by
    linarith
  change rootForm P w v - P.toLinearMap (P.root j) v * rootForm P w (P.coroot j) -
      rootForm P w v = _
  rw [h']
  ring

private lemma exists_weylGroup_same_signs
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsRootSystem]
    (z w : N)
    (hz : ∀ i, P.toLinearMap (P.root i) z ≠ 0)
    (hw : ∀ i, P.toLinearMap (P.root i) w ≠ 0) :
    ∃ g₀ : P.weylGroup, ∀ i : ι,
      0 < P.toLinearMap (P.root i) w ↔
        0 < P.toLinearMap (P.root (g₀.val.indexEquiv i)) z := by
  have : Finite P.weylGroup :=
    Finite.of_injective _ (weylGroup_indexEquiv_injective P)
  have : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  have hne : (Finset.univ : Finset P.weylGroup).Nonempty := ⟨1, Finset.mem_univ 1⟩
  obtain ⟨g₀, _, hg₀⟩ := Finset.exists_max_image Finset.univ
    (fun g : P.weylGroup => rootForm P w (g.val.coweightMap z)) hne
  refine ⟨g₀, fun j => ?_⟩
  let sj : P.weylGroup := RootPairing.weylGroup.ofIdx P j
  have hmax : rootForm P w ((g₀ * sj).val.coweightMap z) ≤
      rootForm P w (g₀.val.coweightMap z) :=
    hg₀ (g₀ * sj) (Finset.mem_univ _)
  have hcomp : (g₀ * sj).val.coweightMap z =
      P.coreflection j (g₀.val.coweightMap z) := rfl
  rw [hcomp] at hmax
  have hsub := rootForm_coreflection_sub P j w (g₀.val.coweightMap z)
  have hpos := rootForm_coroot_pos P j
  have hprod :
      0 ≤ P.toLinearMap (P.root j) (g₀.val.coweightMap z) *
        P.toLinearMap (P.root j) w := by
    nlinarith
  rw [root_coweightMap P g₀ j z] at hprod
  have hz' := hz (g₀.val.indexEquiv j)
  have hw' := hw j
  constructor
  · intro hwpos
    rcases lt_or_gt_of_ne hz' with h | h
    · nlinarith
    · exact h
  · intro hzpos
    rcases lt_or_gt_of_ne hw' with h | h
    · nlinarith
    · exact h

private lemma columnRank_collinearLift_eq
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsRootSystem]
    (z w : N) (multiplicity : ι → ℕ)
    (hz : ∀ i, P.toLinearMap (P.root i) z ≠ 0)
    (hw : ∀ i, P.toLinearMap (P.root i) w ≠ 0) :
    columnRank P z multiplicity (collinearLift P z) =
      columnRank P z multiplicity (collinearLift P w) := by
  obtain ⟨g₀, hg₀⟩ := exists_weylGroup_same_signs P z w hz hw
  have hcol : ∀ g : P.weylGroup,
      column P z multiplicity (collinearLift P w) g =
        column P z multiplicity (collinearLift P z) (g₀ * g) := by
    intro g
    unfold column
    refine Finset.prod_congr rfl fun i _ => ?_
    have hidx : (g₀ * g).val.indexEquiv i = g₀.val.indexEquiv (g.val.indexEquiv i) := rfl
    have hiff := hg₀ (g.val.indexEquiv i)
    have hlift_eq :
        collinearLift P w (g.val.indexEquiv i) =
          collinearLift P z ((g₀ * g).val.indexEquiv i) := by
      unfold collinearLift
      rw [hidx, if_congr hiff rfl rfl]
    rw [hlift_eq]
  have hrange :
      Set.range (column P z multiplicity (collinearLift P w)) =
        Set.range (column P z multiplicity (collinearLift P z)) := by
    ext p
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g₀ * g, (hcol g).symm⟩
    · rintro ⟨g, rfl⟩
      refine ⟨g₀⁻¹ * g, ?_⟩
      rw [hcol, mul_inv_cancel_left]
  unfold columnRank
  rw [hrange]

/-! ### Section 4: The three regimes of H1 -/

private lemma case_isEmpty
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    (z : N) (multiplicity : ι → ℕ) (lift : ι → ℂ × ℂ)
    (he : IsEmpty ι) :
    columnRank P z multiplicity (collinearLift P z) =
      columnRank P z multiplicity lift := by
  have hcol : column P z multiplicity (collinearLift P z) =
      column P z multiplicity lift := by
    funext g
    unfold column
    have hfilt : Finset.univ.filter (fun i => 0 < P.toLinearMap (P.root i) z) = ∅ :=
      Finset.eq_empty_of_isEmpty _
    rw [hfilt, Finset.prod_empty, Finset.prod_empty]
  unfold columnRank
  rw [hcol]

private lemma case_collinear
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsRootSystem]
    (z : N) (multiplicity : ι → ℕ)
    (hz : ∀ i, P.toLinearMap (P.root i) z ≠ 0)
    (x : Fin 3 → N) (lift : ι → ℂ × ℂ)
    (hx : ∀ i, rootCoordinates P x i ≠ 0)
    (hlift : ∀ i, IsHopfLift (rootCoordinates P x i) (lift i))
    (u : Fin 3 → ℝ) (w : N) (hxw : ∀ k : Fin 3, x k = u k • w) :
    columnRank P z multiplicity (collinearLift P z) =
      columnRank P z multiplicity lift := by
  by_cases hne : Nonempty ι
  · rcases hne with ⟨i₀⟩
    have hrc : ∀ i : ι, rootCoordinates P x i = (P.toLinearMap (P.root i) w) • u := by
      intro i
      ext k
      simp [rootCoordinates, hxw k, map_smul, smul_eq_mul, mul_comm]
    have hw : ∀ i : ι, P.toLinearMap (P.root i) w ≠ 0 := by
      intro i h0
      apply hx i
      rw [hrc i, h0, zero_smul]
    have hex : ∃ qp qm : ℂ × ℂ,
        IsHopfLift u qp ∧ IsHopfLift (-u) qm ∧ qp.1 * qm.2 - qp.2 * qm.1 ≠ 0 := by
      rcases lt_or_gt_of_ne (hw i₀) with hlt | hgt
      · have hqm : IsHopfLift (-u) (lift i₀) :=
          isHopfLift_neg_smul hlt (hrc i₀ ▸ hlift i₀)
        have hqp : IsHopfLift u (-star (lift i₀).2, star (lift i₀).1) := by
          have := isHopfLift_neg_antipodal hqm
          rwa [neg_neg] at this
        exact ⟨(-star (lift i₀).2, star (lift i₀).1), lift i₀, hqp, hqm,
          antipodal_det_ne_zero hqp hqm⟩
      · have hqp : IsHopfLift u (lift i₀) :=
          isHopfLift_pos_smul hgt (hrc i₀ ▸ hlift i₀)
        have hqm : IsHopfLift (-u) (-star (lift i₀).2, star (lift i₀).1) :=
          isHopfLift_neg_antipodal hqp
        exact ⟨lift i₀, (-star (lift i₀).2, star (lift i₀).1), hqp, hqm,
          antipodal_det_ne_zero hqp hqm⟩
    rcases hex with ⟨qp, qm, hqp, hqm, hdet⟩
    have hpos : ∀ i, 0 < P.toLinearMap (P.root i) w →
        ∃ μ : ℂ, μ ≠ 0 ∧ lift i = (μ * qp.1, μ * qp.2) := by
      intro i hi
      exact isHopfLift_unique hqp (isHopfLift_pos_smul hi (hrc i ▸ hlift i))
    have hneg : ∀ i, ¬ (0 < P.toLinearMap (P.root i) w) →
        ∃ μ : ℂ, μ ≠ 0 ∧ lift i = (μ * qm.1, μ * qm.2) := by
      intro i hi
      have hlt : P.toLinearMap (P.root i) w < 0 :=
        lt_of_le_of_ne (not_lt.mp hi) (hw i)
      exact isHopfLift_unique hqm (isHopfLift_neg_smul hlt (hrc i ▸ hlift i))
    have hrank_w : columnRank P z multiplicity lift =
        columnRank P z multiplicity (collinearLift P w) :=
      columnRank_eq_of_two_directions P z multiplicity
        (fun i => 0 < P.toLinearMap (P.root i) w) lift qp qm hdet hpos hneg
    rw [hrank_w]
    exact columnRank_collinearLift_eq P z w multiplicity hz hw
  · exact case_isEmpty P z multiplicity lift (not_nonempty_iff.mp hne)

private lemma case_card_le_two
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    (z : N) (multiplicity : ι → ℕ)
    (hz : ∀ i, P.toLinearMap (P.root i) z ≠ 0)
    (x : Fin 3 → N) (lift : ι → ℂ × ℂ)
    (hlift : ∀ i, IsHopfLift (rootCoordinates P x i) (lift i))
    (hcard : Fintype.card ι ≤ 2) :
    columnRank P z multiplicity (collinearLift P z) =
      columnRank P z multiplicity lift := by
  by_cases hne : Nonempty ι
  · rcases hne with ⟨i₀⟩
    have hopp_root : ∀ i : ι, P.root (P.reflectionPerm i i) = -P.root i := by
      intro i
      rw [P.root_reflectionPerm, P.reflection_apply_self]
    have hopp_ne : ∀ i : ι, P.reflectionPerm i i ≠ i := by
      intro i heq
      have hroot : P.root i = -P.root i := by
        have h := hopp_root i
        rwa [heq] at h
      have htwo := P.root_coroot_two i
      have hneg : P.toLinearMap (P.root i) (P.coroot i) =
          -P.toLinearMap (P.root i) (P.coroot i) := by
        conv_lhs => rw [hroot]
        simp
      linarith
    have hex_pos : ∃ i_pos : ι, 0 < P.toLinearMap (P.root i_pos) z := by
      rcases lt_or_gt_of_ne (hz i₀) with hlt | hgt
      · refine ⟨P.reflectionPerm i₀ i₀, ?_⟩
        rw [hopp_root i₀, map_neg, LinearMap.neg_apply]
        linarith
      · exact ⟨i₀, hgt⟩
    rcases hex_pos with ⟨i_pos, hi_pos⟩
    let i_neg : ι := P.reflectionPerm i_pos i_pos
    have hne_pn : i_neg ≠ i_pos := hopp_ne i_pos
    have hi_neg : P.toLinearMap (P.root i_neg) z < 0 := by
      simp only [i_neg, hopp_root i_pos, map_neg, LinearMap.neg_apply]
      linarith
    have huniv : ∀ i : ι, i = i_pos ∨ i = i_neg := by
      have hpair_card : ({i_pos, i_neg} : Finset ι).card = 2 :=
        Finset.card_pair hne_pn.symm
      have hsub : ({i_pos, i_neg} : Finset ι) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
          rw [hpair_card, Finset.card_univ]; exact hcard)
      intro i
      have hmem : i ∈ ({i_pos, i_neg} : Finset ι) := by
        rw [hsub]; exact Finset.mem_univ i
      simpa using hmem
    have hrc_neg : rootCoordinates P x i_neg = -rootCoordinates P x i_pos := by
      ext k
      simp [rootCoordinates, i_neg, hopp_root i_pos, Pi.neg_apply]
    have hdet : (lift i_pos).1 * (lift i_neg).2 - (lift i_pos).2 * (lift i_neg).1 ≠ 0 :=
      antipodal_det_ne_zero (hlift i_pos) (hrc_neg ▸ hlift i_neg)
    have hpos : ∀ i, 0 < P.toLinearMap (P.root i) z →
        ∃ μ : ℂ, μ ≠ 0 ∧ lift i = (μ * (lift i_pos).1, μ * (lift i_pos).2) := by
      intro i hi
      rcases huniv i with rfl | rfl
      · exact ⟨1, one_ne_zero, by simp⟩
      · linarith
    have hneg : ∀ i, ¬ (0 < P.toLinearMap (P.root i) z) →
        ∃ μ : ℂ, μ ≠ 0 ∧ lift i = (μ * (lift i_neg).1, μ * (lift i_neg).2) := by
      intro i hi
      rcases huniv i with rfl | rfl
      · exact absurd hi_pos hi
      · exact ⟨1, one_ne_zero, by simp⟩
    exact (columnRank_eq_of_two_directions P z multiplicity
      (fun i => 0 < P.toLinearMap (P.root i) z) lift (lift i_pos) (lift i_neg)
      hdet hpos hneg).symm
  · exact case_isEmpty P z multiplicity lift (not_nonempty_iff.mp hne)

private lemma case_zero_multiplicity
    {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    (z : N) (multiplicity : ι → ℕ) (lift : ι → ℂ × ℂ)
    (hzero : ∀ i, 0 < P.toLinearMap (P.root i) z → multiplicity i = 0) :
    columnRank P z multiplicity (collinearLift P z) =
      columnRank P z multiplicity lift := by
  have hcol_one : ∀ lift' : ι → ℂ × ℂ, ∀ g : P.weylGroup,
      column P z multiplicity lift' g = 1 := by
    intro lift' g
    unfold column
    refine Finset.prod_eq_one fun i hi => ?_
    have hpos : 0 < P.toLinearMap (P.root i) z := (Finset.mem_filter.mp hi).2
    rw [hzero i hpos, pow_zero]
  have heq : column P z multiplicity (collinearLift P z) =
      column P z multiplicity lift := by
    funext g
    rw [hcol_one, hcol_one]
  unfold columnRank
  rw [heq]

private lemma h1_proof : OMA.R_arxiv_1904_06426_R1.H1 := by
  intro ι M N _ _ _ _ _ P _ _ _ z _weight multiplicity hz _hwt x lift hx hlift hcase
  rcases hcase with ⟨u, w, hxw⟩ | hcard | hzero
  · exact (case_collinear P z multiplicity hz x lift hx hlift u w hxw).le
  · exact (case_card_le_two P z multiplicity hz x lift hlift hcard).le
  · exact (case_zero_multiplicity P z multiplicity lift hzero).le

end OMA.P_arxiv_1904_06426_R1_H1

theorem OMA.solution : OMA.R_arxiv_1904_06426_R1.H1 :=
  OMA.P_arxiv_1904_06426_R1_H1.h1_proof
