import OMAReductions.R_arxiv_2206_08606_R1

-- Credit: @dynamicwebpaige
-- Complete proof of OMA.R_arxiv_2206_08606_R1.H1:
-- Generic membership T in singularSpan T (Conjecture 6.5 of Sodomaco and Teixeira Turatti)
-- for every order k >= 1 and every positive format n : Fin k -> N with at most two nontrivial
-- factors #{i | 2 <= n i} <= 2.
--
-- Proof outline:
--   1. At most one nontrivial factor (card <= 1): there is an axis i0 with n i = 1 for all i != i0.
--      Every multi-index j is determined by j i0. On the principal open set T(idx1 0) != 0,
--      choosing x i0 a = T(idx1 a) and x i _ = 1 for i != i0 gives a singular tuple whose
--      rank-1 product is T itself, so T in singularSpan T.
--   2. Exactly two nontrivial factors (card = 2): there are axes i1 != i2 with n i = 1 outside
--      {i1, i2}; swapping if necessary, assume m = n i1 <= n i2 = r. Identifying Tensor n with
--      m x r complex matrices M, form the generic matrix G over MvPolynomial (∀ i, Fin (n i)) C,
--      set A_gen = G * G^T, and define the Zariski-open witness
--        p = det(A_gen) * resultant(charpoly(A_gen), charpoly(A_gen)', m, m - 1).
--      Evaluating at the diagonal-entry tensor T0 with M(T0)_{a,b} = (a + 1) * delta_{a,b} yields
--      A(T0) = diag((a + 1)^2), which has nonzero determinant and separable characteristic
--      polynomial, so p != 0.
--   3. Whenever eval T p != 0, the complex-symmetric matrix A = M * M^T has det A != 0 and
--      separable charpoly, hence m pairwise distinct nonzero eigenvalues sigma_t in C with
--      eigenvectors u_t != 0. Setting v_t = M^T u_t gives M v_t = sigma_t u_t and v_t != 0,
--      so each (u_t, v_t) defines a singular tuple of T. Symmetry of A implies bilinear
--      orthogonality u_s . u_t = 0 for s != t; linear independence of eigenvectors implies
--      det(U) != 0, hence det(U^T U) = det(U)^2 != 0 and u_t . u_t != 0 for all t.
--      Left-multiplying by the invertible matrix U^T verifies
--        M = sum_t (u_t . u_t)^(-1) * (u_t otimes v_t),
--      expressing T as an explicit C-linear combination of rank-1 singular tuples in singularSpan T.

namespace TensorSingularH1

open scoped BigOperators Matrix
open OMA.S_arxiv_2206_08606

private def idx1 {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) (i₀ : Fin k)
    (a : Fin (n i₀)) : ∀ i, Fin (n i) :=
  fun i => if h : i = i₀ then h ▸ a else ⟨0, hn i⟩

private lemma idx1_self {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) (i₀ : Fin k)
    (a : Fin (n i₀)) : idx1 hn i₀ a i₀ = a := by
  simp [idx1]

private lemma eq_idx1 {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) (i₀ : Fin k)
    (hrest : ∀ i, i ≠ i₀ → n i = 1) (j : ∀ i, Fin (n i)) :
    j = idx1 hn i₀ (j i₀) := by
  funext i
  by_cases hi : i = i₀
  · subst hi
    simp [idx1]
  · simp only [idx1, dif_neg hi]
    ext
    have h1 := hrest i hi
    have hlt := (j i).isLt
    omega

private lemma holdsGenerically_of_at_most_one_nontrivial {k : ℕ} {n : Fin k → ℕ}
    (hn : ∀ i, 0 < n i) (i₀ : Fin k) (hrest : ∀ i, i ≠ i₀ → n i = 1) :
    HoldsGenerically (fun T : Tensor n => T ∈ singularSpan T) := by
  let a₀ : Fin (n i₀) := ⟨0, hn i₀⟩
  refine ⟨MvPolynomial.X (idx1 hn i₀ a₀), MvPolynomial.X_ne_zero _, ?_⟩
  intro T hT
  have hT₀ : T (idx1 hn i₀ a₀) ≠ 0 := by
    simpa [MvPolynomial.eval_X] using hT
  let x : ∀ i, Fin (n i) → ℂ := fun i a => if h : i = i₀ then T (idx1 hn i₀ (h ▸ a)) else 1
  have hx_ne : ∀ i, x i ≠ 0 := by
    intro i hzero
    by_cases hi : i = i₀
    · subst hi
      have h0 := congr_fun hzero a₀
      simp only [x, dite_true, Pi.zero_apply] at h0
      exact hT₀ h0
    · have h0 := congr_fun hzero ⟨0, hn i⟩
      simp only [x, dif_neg hi, Pi.zero_apply] at h0
      exact one_ne_zero h0
  have hcontr_i0 : ∀ c : Fin (n i₀), contraction T x i₀ c = x i₀ c := by
    intro c
    unfold contraction
    have hfilt : Finset.univ.filter (fun j : ∀ b, Fin (n b) => j i₀ = c) = {idx1 hn i₀ c} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj
        rw [eq_idx1 hn i₀ hrest j, hj]
      · intro hj
        rw [hj, idx1_self]
    rw [hfilt, Finset.sum_singleton]
    have hprod : ∏ b ∈ Finset.univ.erase i₀, x b (idx1 hn i₀ c b) = 1 := by
      refine Finset.prod_eq_one fun b hb => ?_
      have hne : b ≠ i₀ := Finset.ne_of_mem_erase hb
      simp [x, hne]
    rw [hprod, mul_one]
    simp [x]
  have hx_sing : IsSingularTuple T x := by
    refine ⟨hx_ne, ?_⟩
    intro i a b
    by_cases hi : i = i₀
    · subst hi
      rw [hcontr_i0 a, hcontr_i0 b]
      ring
    · have hab : a = b := by
        ext
        have h1 := hrest i hi
        have ha := a.isLt
        have hb := b.isLt
        omega
      rw [hab]
  have hTeq : T = fun j => ∏ i, x i (j i) := by
    funext j
    rw [Finset.prod_eq_single i₀]
    · simp only [x, dite_true]
      rw [← eq_idx1 hn i₀ hrest j]
    · intro b _ hb
      simp [x, hb]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  exact Submodule.subset_span ⟨x, hx_sing, hTeq⟩

private lemma matrix_singular_decomposition {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℂ)
    (hdet : (M * Mᵀ).det ≠ 0)
    (hsep : (M * Mᵀ).charpoly.Separable) :
    ∃ (u : Fin m → Fin m → ℂ) (v : Fin m → Fin r → ℂ) (c : Fin m → ℂ) (σ : Fin m → ℂ),
      (∀ t, u t ≠ 0) ∧
      (∀ t, v t ≠ 0) ∧
      (∀ t, M.mulVec (v t) = σ t • u t) ∧
      (∀ t, Mᵀ.mulVec (u t) = v t) ∧
      (∀ a b, M a b = ∑ t : Fin m, c t * (u t a * v t b)) := by
  let A : Matrix (Fin m) (Fin m) ℂ := M * Mᵀ
  have hAsymm : Aᵀ = A := by
    simp [A, Matrix.transpose_mul]
  have hsplit : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  have hcard_roots : A.charpoly.roots.card = m := by
    rw [← hsplit.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hnodup : A.charpoly.roots.Nodup := Polynomial.nodup_roots hsep
  let Sroots : Finset ℂ := A.charpoly.roots.toFinset
  have hS_card : Sroots.card = m := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  let eσ : Fin m ≃ Sroots :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
  let σ : Fin m → ℂ := fun t => (eσ t).1
  have hσ_inj : Function.Injective σ := Subtype.val_injective.comp eσ.injective
  have hσ_mem : ∀ t : Fin m, σ t ∈ A.charpoly.roots := fun t =>
    Multiset.mem_toFinset.mp (eσ t).2
  have hσ_root : ∀ t : Fin m, A.charpoly.IsRoot (σ t) := fun t =>
    Polynomial.isRoot_of_mem_roots (hσ_mem t)
  have hσ_ne : ∀ t : Fin m, σ t ≠ 0 := by
    intro t ht
    apply hdet
    change A.det = 0
    rw [Matrix.det_eq_prod_roots_charpoly]
    exact Multiset.prod_eq_zero (ht ▸ hσ_mem t)
  have heig : ∀ t : Fin m, ∃ w : Fin m → ℂ, w ≠ 0 ∧ A.mulVec w = σ t • w := by
    intro t
    have h0 : (Matrix.scalar (Fin m) (σ t) - A).det = 0 := by
      rw [← Matrix.eval_charpoly]
      exact hσ_root t
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    refine ⟨w, hw0, ?_⟩
    have hsub : σ t • w - A.mulVec w = 0 := by
      have hsc : (Matrix.scalar (Fin m) (σ t)).mulVec w = σ t • w := by
        ext a
        simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
      rw [← hsc, ← Matrix.sub_mulVec]
      exact hw
    exact (sub_eq_zero.mp hsub).symm
  let u : Fin m → Fin m → ℂ := fun t => Classical.choose (heig t)
  have hu_ne : ∀ t : Fin m, u t ≠ 0 := fun t => (Classical.choose_spec (heig t)).1
  have hu_eig : ∀ t : Fin m, A.mulVec (u t) = σ t • u t := fun t =>
    (Classical.choose_spec (heig t)).2
  let v : Fin m → Fin r → ℂ := fun t => Mᵀ.mulVec (u t)
  have hMv : ∀ t : Fin m, M.mulVec (v t) = σ t • u t := by
    intro t
    simp only [v, Matrix.mulVec_mulVec]
    exact hu_eig t
  have hv_ne : ∀ t : Fin m, v t ≠ 0 := by
    intro t hvt
    have h1 : σ t • u t = 0 := by
      rw [← hMv t, hvt, Matrix.mulVec_zero]
    rcases smul_eq_zero.mp h1 with hσ0 | hu0
    · exact hσ_ne t hσ0
    · exact hu_ne t hu0
  have hsym : ∀ x y : Fin m → ℂ, dotProduct (A.mulVec x) y = dotProduct x (A.mulVec y) := by
    intro x y
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    have hab : A a b = A b a := by
      have h := congr_fun (congr_fun hAsymm b) a
      simpa [Matrix.transpose_apply] using h
    rw [hab]
    ring
  have horth : ∀ s t : Fin m, s ≠ t → dotProduct (u s) (u t) = 0 := by
    intro s t hst
    have h1 : σ s * dotProduct (u s) (u t) = σ t * dotProduct (u s) (u t) := by
      calc σ s * dotProduct (u s) (u t)
          = dotProduct (σ s • u s) (u t) := by rw [smul_dotProduct, smul_eq_mul]
        _ = dotProduct (A.mulVec (u s)) (u t) := by rw [hu_eig s]
        _ = dotProduct (u s) (A.mulVec (u t)) := hsym (u s) (u t)
        _ = dotProduct (u s) (σ t • u t) := by rw [hu_eig t]
        _ = σ t * dotProduct (u s) (u t) := by rw [dotProduct_smul, smul_eq_mul]
    have h2 : (σ s - σ t) * dotProduct (u s) (u t) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp h2 with hdiff | hdot
    · exact absurd (hσ_inj (sub_eq_zero.mp hdiff)) hst
    · exact hdot
  have hu_li : LinearIndependent ℂ u := by
    let f : Module.End ℂ (Fin m → ℂ) := Matrix.toLin' A
    refine f.eigenvectors_linearIndependent' σ hσ_inj u fun t => ?_
    refine ⟨?_, hu_ne t⟩
    rw [Module.End.mem_eigenspace_iff]
    exact hu_eig t
  let U : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a t => u t a
  have hU_det : U.det ≠ 0 := by
    intro hdet0
    obtain ⟨w, hw0, hUw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hlin : ∑ t : Fin m, w t • u t = 0 := by
      funext a
      have ha := congr_fun hUw a
      simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, U] at ha
      simpa only [mul_comm] using ha
    have hwz := Fintype.linearIndependent_iff.mp hu_li w hlin
    exact hw0 (funext hwz)
  have hUtU : Uᵀ * U = Matrix.diagonal (fun t : Fin m => dotProduct (u t) (u t)) := by
    ext s t
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply, U]
    by_cases hst : s = t
    · subst hst
      simp [dotProduct]
    · simp only [hst, ↓reduceIte]
      exact horth s t hst
  have hdot_ne : ∀ t : Fin m, dotProduct (u t) (u t) ≠ 0 := by
    have hprod : ∏ t : Fin m, dotProduct (u t) (u t) ≠ 0 := by
      rw [← Matrix.det_diagonal, ← hUtU, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero hU_det hU_det
    intro t
    exact (Finset.prod_ne_zero_iff.mp hprod) t (Finset.mem_univ t)
  let c : Fin m → ℂ := fun t => (dotProduct (u t) (u t))⁻¹
  let Rmat : Matrix (Fin m) (Fin r) ℂ := Matrix.of fun a b => ∑ t : Fin m, c t * (u t a * v t b)
  have hUt_eq : Uᵀ * Rmat = Uᵀ * M := by
    ext s b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, U, Rmat]
    have hLHS : ∑ a : Fin m, u s a * ∑ t : Fin m, c t * (u t a * v t b) = v s b := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single s]
      · have hfac : ∑ a : Fin m, u s a * (c s * (u s a * v s b)) =
            c s * (∑ a : Fin m, u s a * u s a) * v s b := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hfac]
        change (dotProduct (u s) (u s))⁻¹ * dotProduct (u s) (u s) * v s b = v s b
        rw [inv_mul_cancel₀ (hdot_ne s), one_mul]
      · intro t _ hts
        have hfac : ∑ a : Fin m, u s a * (c t * (u t a * v t b)) =
            c t * (∑ a : Fin m, u s a * u t a) * v t b := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hfac]
        change c t * dotProduct (u s) (u t) * v t b = 0
        rw [horth s t (Ne.symm hts), mul_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ s) h
    have hRHS : ∑ a : Fin m, u s a * M a b = v s b := by
      simp only [v, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hLHS, hRHS]
  have hRmat : Rmat = M := by
    have hUt_unit : IsUnit Uᵀ.det := by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr hU_det
    calc Rmat = (1 : Matrix (Fin m) (Fin m) ℂ) * Rmat := by rw [Matrix.one_mul]
      _ = (Uᵀ⁻¹ * Uᵀ) * Rmat := by rw [Matrix.nonsing_inv_mul _ hUt_unit]
      _ = Uᵀ⁻¹ * (Uᵀ * Rmat) := by rw [Matrix.mul_assoc]
      _ = Uᵀ⁻¹ * (Uᵀ * M) := by rw [hUt_eq]
      _ = (Uᵀ⁻¹ * Uᵀ) * M := by rw [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin m) (Fin m) ℂ) * M := by rw [Matrix.nonsing_inv_mul _ hUt_unit]
      _ = M := by rw [Matrix.one_mul]
  refine ⟨u, v, c, σ, hu_ne, hv_ne, hMv, fun _ => rfl, ?_⟩
  intro a b
  exact (congr_fun (congr_fun hRmat a) b).symm

private def idx2 {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) (i₁ i₂ : Fin k)
    (a : Fin (n i₁)) (b : Fin (n i₂)) : ∀ i, Fin (n i) :=
  fun i => if h1 : i = i₁ then h1 ▸ a else if h2 : i = i₂ then h2 ▸ b else ⟨0, hn i⟩

private lemma idx2_i1 {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) (i₁ i₂ : Fin k)
    (a : Fin (n i₁)) (b : Fin (n i₂)) : idx2 hn i₁ i₂ a b i₁ = a := by
  simp [idx2]

private lemma idx2_i2 {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) {i₁ i₂ : Fin k}
    (hne : i₁ ≠ i₂) (a : Fin (n i₁)) (b : Fin (n i₂)) : idx2 hn i₁ i₂ a b i₂ = b := by
  simp [idx2, Ne.symm hne]

private lemma eq_idx2 {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) {i₁ i₂ : Fin k}
    (hne : i₁ ≠ i₂) (hrest : ∀ i, i ≠ i₁ → i ≠ i₂ → n i = 1) (j : ∀ i, Fin (n i)) :
    j = idx2 hn i₁ i₂ (j i₁) (j i₂) := by
  funext i
  by_cases h1 : i = i₁
  · subst h1
    simp [idx2]
  · by_cases h2 : i = i₂
    · subst h2
      simp [idx2, Ne.symm hne]
    · simp only [idx2, dif_neg h1, dif_neg h2]
      ext
      have h1' := hrest i h1 h2
      have hlt := (j i).isLt
      omega

private lemma charpoly_derivative_natDegree {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℂ) :
    A.charpoly.derivative.natDegree = m - 1 := by
  have hdeg : A.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hle : A.charpoly.derivative.natDegree ≤ m - 1 := by
    have h := Polynomial.natDegree_derivative_le A.charpoly
    omega
  have hge : m - 1 ≤ A.charpoly.derivative.natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hm]
    have hcoeff : A.charpoly.coeff m = 1 := by
      have hlc : A.charpoly.coeff A.charpoly.natDegree = 1 := A.charpoly_monic.leadingCoeff
      rwa [hdeg] at hlc
    rw [hcoeff, one_mul]
    have hcast : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hm]
    rw [hcast]
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  exact le_antisymm hle hge

private lemma holdsGenerically_of_two_nontrivial_le {k : ℕ} {n : Fin k → ℕ}
    (hn : ∀ i, 0 < n i) {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) (hle : n i₁ ≤ n i₂)
    (hrest : ∀ i, i ≠ i₁ → i ≠ i₂ → n i = 1) :
    HoldsGenerically (fun T : Tensor n => T ∈ singularSpan T) := by
  let G : Matrix (Fin (n i₁)) (Fin (n i₂)) (MvPolynomial (∀ i, Fin (n i)) ℂ) :=
    Matrix.of fun a b => MvPolynomial.X (idx2 hn i₁ i₂ a b)
  let Agen : Matrix (Fin (n i₁)) (Fin (n i₁)) (MvPolynomial (∀ i, Fin (n i)) ℂ) := G * Gᵀ
  let discGen : MvPolynomial (∀ i, Fin (n i)) ℂ :=
    Polynomial.resultant Agen.charpoly Agen.charpoly.derivative (n i₁) (n i₁ - 1)
  let p : MvPolynomial (∀ i, Fin (n i)) ℂ := Agen.det * discGen
  let matOf : Tensor n → Matrix (Fin (n i₁)) (Fin (n i₂)) ℂ :=
    fun T => Matrix.of fun a b => T (idx2 hn i₁ i₂ a b)
  have hmap_Agen : ∀ T : Tensor n, Agen.map (MvPolynomial.eval T) = matOf T * (matOf T)ᵀ := by
    intro T
    ext a c
    simp only [Agen, matOf, G, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_X]
  have heval_det : ∀ T : Tensor n,
      MvPolynomial.eval T Agen.det = (matOf T * (matOf T)ᵀ).det := by
    intro T
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap_Agen T]
  have heval_disc : ∀ T : Tensor n,
      MvPolynomial.eval T discGen =
        Polynomial.resultant (matOf T * (matOf T)ᵀ).charpoly
          (matOf T * (matOf T)ᵀ).charpoly.derivative := by
    intro T
    have h1 : MvPolynomial.eval T discGen =
        Polynomial.resultant (matOf T * (matOf T)ᵀ).charpoly
          (matOf T * (matOf T)ᵀ).charpoly.derivative (n i₁) (n i₁ - 1) := by
      dsimp only [discGen]
      rw [← Polynomial.resultant_map_map Agen.charpoly Agen.charpoly.derivative (n i₁) (n i₁ - 1)
        (MvPolynomial.eval T), ← Polynomial.derivative_map, ← Matrix.charpoly_map, hmap_Agen T]
    have hdeg1 : (matOf T * (matOf T)ᵀ).charpoly.natDegree = n i₁ := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hdeg2 : (matOf T * (matOf T)ᵀ).charpoly.derivative.natDegree = n i₁ - 1 :=
      charpoly_derivative_natDegree (hn i₁) (matOf T * (matOf T)ᵀ)
    rw [hdeg1, hdeg2]
    exact h1
  have heval_disc_iff : ∀ T : Tensor n,
      MvPolynomial.eval T discGen ≠ 0 ↔ (matOf T * (matOf T)ᵀ).charpoly.Separable := by
    intro T
    rw [heval_disc T, ← isUnit_iff_ne_zero,
      Polynomial.isUnit_resultant_iff_isCoprime (matOf T * (matOf T)ᵀ).charpoly_monic,
      Polynomial.separable_def]
  have hp_ne : p ≠ 0 := by
    let T₀ : Tensor n := fun j =>
      if (j i₁ : ℕ) = (j i₂ : ℕ) then ((j i₁ : ℕ) + 1 : ℂ) else 0
    have hA0 : matOf T₀ * (matOf T₀)ᵀ =
        Matrix.diagonal (fun a : Fin (n i₁) => ((a : ℕ) + 1 : ℂ) ^ 2) := by
      ext a c
      simp only [matOf, T₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.diagonal_apply, idx2_i1, idx2_i2 hn hne]
      let b₀ : Fin (n i₂) := ⟨a.val, lt_of_lt_of_le a.isLt hle⟩
      rw [Finset.sum_eq_single b₀]
      · simp only [b₀, ↓reduceIte]
        by_cases hac : a = c
        · subst hac
          simp [sq]
        · have hne_val : c.val ≠ a.val := fun h => hac (Fin.ext h.symm)
          simp [hac, hne_val]
      · intro b _ hb
        have hne_val : a.val ≠ b.val := fun h => hb (Fin.ext h.symm)
        simp [hne_val]
      · intro h
        exact absurd (Finset.mem_univ b₀) h
    have hA0_det : (matOf T₀ * (matOf T₀)ᵀ).det ≠ 0 := by
      rw [hA0, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
      intro a _
      exact pow_ne_zero 2 (by exact_mod_cast Nat.succ_ne_zero a.val)
    have hA0_sep : (matOf T₀ * (matOf T₀)ᵀ).charpoly.Separable := by
      rw [hA0, Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
      intro a b hab
      have hcast : (((a.val + 1) ^ 2 : ℕ) : ℂ) = (((b.val + 1) ^ 2 : ℕ) : ℂ) := by
        push_cast
        exact hab
      have hnat : (a.val + 1) ^ 2 = (b.val + 1) ^ 2 := Nat.cast_injective hcast
      exact Fin.ext (by nlinarith)
    have hT0 : MvPolynomial.eval T₀ p ≠ 0 := by
      change MvPolynomial.eval T₀ (Agen.det * discGen) ≠ 0
      rw [map_mul, heval_det T₀]
      exact mul_ne_zero hA0_det ((heval_disc_iff T₀).mpr hA0_sep)
    intro hp0
    exact hT0 (by rw [hp0, map_zero])
  refine ⟨p, hp_ne, ?_⟩
  intro T hpT
  have hp_mul : MvPolynomial.eval T Agen.det * MvPolynomial.eval T discGen ≠ 0 := by
    simpa [p, map_mul] using hpT
  have hdetT : (matOf T * (matOf T)ᵀ).det ≠ 0 := by
    rw [← heval_det T]
    exact left_ne_zero_of_mul hp_mul
  have hsepT : (matOf T * (matOf T)ᵀ).charpoly.Separable :=
    (heval_disc_iff T).mp (right_ne_zero_of_mul hp_mul)
  obtain ⟨u, v, c, σ, hu_ne, hv_ne, hMv, hMtu, hdecomp⟩ :=
    matrix_singular_decomposition (matOf T) hdetT hsepT
  let x : Fin (n i₁) → ∀ i, Fin (n i) → ℂ := fun t i a =>
    if h1 : i = i₁ then u t (h1 ▸ a)
    else if h2 : i = i₂ then v t (h2 ▸ a)
    else 1
  have hx_sing : ∀ t : Fin (n i₁), IsSingularTuple T (x t) := by
    intro t
    refine ⟨?_, ?_⟩
    · intro i hzero
      by_cases h1 : i = i₁
      · subst i
        apply hu_ne t
        funext a
        have ha := congr_fun hzero a
        simpa [x] using ha
      · by_cases h2 : i = i₂
        · subst i
          apply hv_ne t
          funext b
          have hb := congr_fun hzero b
          simpa [x, Ne.symm hne] using hb
        · have h0 := congr_fun hzero ⟨0, hn i⟩
          simp only [x, dif_neg h1, dif_neg h2, Pi.zero_apply] at h0
          exact one_ne_zero h0
    · intro i a b
      by_cases h1 : i = i₁
      · subst i
        have hci1 : ∀ a' : Fin (n i₁), contraction T (x t) i₁ a' = σ t * u t a' := by
          intro a'
          unfold contraction
          have hsum : ∑ j ∈ Finset.univ.filter (fun j : ∀ d, Fin (n d) => j i₁ = a'),
                T j * ∏ d ∈ Finset.univ.erase i₁, x t d (j d) =
              ∑ b' : Fin (n i₂),
                T (idx2 hn i₁ i₂ a' b') * ∏ d ∈ Finset.univ.erase i₁, x t d (idx2 hn i₁ i₂ a' b' d) := by
            symm
            refine Finset.sum_nbij (fun b' : Fin (n i₂) => idx2 hn i₁ i₂ a' b') ?_ ?_ ?_ ?_
            · intro b' _
              simp [idx2_i1]
            · intro b₁ _ b₂ _ heq
              have h := congr_fun heq i₂
              simpa [idx2_i2 hn hne] using h
            · intro j hj
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact ⟨j i₂, Finset.mem_coe.mpr (Finset.mem_univ _), by
                rw [← hj]
                exact (eq_idx2 hn hne hrest j).symm⟩
            · intro b' _
              rfl
          rw [hsum]
          have hterm : ∀ b' : Fin (n i₂),
              ∏ d ∈ Finset.univ.erase i₁, x t d (idx2 hn i₁ i₂ a' b' d) = v t b' := by
            intro b'
            rw [Finset.prod_eq_single i₂]
            · simp only [x, idx2_i2 hn hne, dif_neg (Ne.symm hne), dite_true]
            · intro d hd hd2
              have hd1 : d ≠ i₁ := Finset.ne_of_mem_erase hd
              simp only [x, dif_neg hd1, dif_neg hd2]
            · intro hi2
              exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₂⟩) hi2
          simp_rw [hterm]
          have hmv := congr_fun (hMv t) a'
          simpa [matOf, Matrix.mulVec, dotProduct] using hmv
        rw [hci1 a, hci1 b]
        simp only [x, dite_true]
        ring
      · by_cases h2 : i = i₂
        · subst i
          have hci2 : ∀ b' : Fin (n i₂), contraction T (x t) i₂ b' = v t b' := by
            intro b'
            unfold contraction
            have hsum : ∑ j ∈ Finset.univ.filter (fun j : ∀ d, Fin (n d) => j i₂ = b'),
                  T j * ∏ d ∈ Finset.univ.erase i₂, x t d (j d) =
                ∑ a' : Fin (n i₁),
                  T (idx2 hn i₁ i₂ a' b') * ∏ d ∈ Finset.univ.erase i₂, x t d (idx2 hn i₁ i₂ a' b' d) := by
              symm
              refine Finset.sum_nbij (fun a' : Fin (n i₁) => idx2 hn i₁ i₂ a' b') ?_ ?_ ?_ ?_
              · intro a' _
                simp [idx2_i2 hn hne]
              · intro a₁ _ a₂ _ heq
                have h := congr_fun heq i₁
                simpa [idx2_i1] using h
              · intro j hj
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact ⟨j i₁, Finset.mem_coe.mpr (Finset.mem_univ _), by
                  rw [← hj]
                  exact (eq_idx2 hn hne hrest j).symm⟩
              · intro a' _
                rfl
            rw [hsum]
            have hterm : ∀ a' : Fin (n i₁),
                ∏ d ∈ Finset.univ.erase i₂, x t d (idx2 hn i₁ i₂ a' b' d) = u t a' := by
              intro a'
              rw [Finset.prod_eq_single i₁]
              · simp only [x, idx2_i1, dite_true]
              · intro d hd hd1
                have hd2 : d ≠ i₂ := Finset.ne_of_mem_erase hd
                simp only [x, dif_neg hd1, dif_neg hd2]
              · intro hi1
                exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩) hi1
            simp_rw [hterm]
            have hmtu := congr_fun (hMtu t) b'
            simpa [matOf, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hmtu
          rw [hci2 a, hci2 b]
          simp only [x, dif_neg (Ne.symm hne), dite_true]
          ring
        · have hab : a = b := by
            ext
            have h1' := hrest i h1 h2
            have ha := a.isLt
            have hb := b.isLt
            omega
          rw [hab]
  have hprod_x : ∀ (t : Fin (n i₁)) (j : ∀ i, Fin (n i)),
      (∏ i : Fin k, x t i (j i)) = u t (j i₁) * v t (j i₂) := by
    intro t j
    rw [← Finset.mul_prod_erase Finset.univ (fun i => x t i (j i)) (Finset.mem_univ i₁)]
    have hrest_prod : ∏ i ∈ Finset.univ.erase i₁, x t i (j i) = v t (j i₂) := by
      rw [Finset.prod_eq_single i₂]
      · simp only [x, dif_neg (Ne.symm hne), dite_true]
      · intro d hd hd2
        have hd1 : d ≠ i₁ := Finset.ne_of_mem_erase hd
        simp only [x, dif_neg hd1, dif_neg hd2]
      · intro hi2
        exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₂⟩) hi2
    rw [hrest_prod]
    simp only [x, dite_true]
  have hTeq : T = ∑ t : Fin (n i₁), c t • (fun j => ∏ i : Fin k, x t i (j i)) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hprod_x]
    have hTj : T j = matOf T (j i₁) (j i₂) := by
      simp only [matOf, Matrix.of_apply]
      rw [← eq_idx2 hn hne hrest j]
    rw [hTj]
    exact hdecomp (j i₁) (j i₂)
  have hmem : (∑ t : Fin (n i₁), c t • (fun j => ∏ i : Fin k, x t i (j i))) ∈ singularSpan T := by
    refine Submodule.sum_mem _ fun t _ => ?_
    exact Submodule.smul_mem _ (c t) (Submodule.subset_span ⟨x t, hx_sing t, rfl⟩)
  exact hTeq.symm ▸ hmem

private lemma holdsGenerically_of_card_le_two {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ)
    (hn : ∀ i, 0 < n i) (hcard : (Finset.univ.filter (fun i : Fin k => 2 ≤ n i)).card ≤ 2) :
    HoldsGenerically (fun T : Tensor n => T ∈ singularSpan T) := by
  let S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => 2 ≤ n i)
  have hnotS : ∀ i : Fin k, i ∉ S → n i = 1 := by
    intro i hi
    have hlt : ¬ (2 ≤ n i) := by
      simpa [S] using hi
    have hpos := hn i
    omega
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by
    change S.card ≤ 2 at hcard
    omega
  rcases hcases with h0 | h1 | h2
  · have hSempty : S = ∅ := Finset.card_eq_zero.mp h0
    refine holdsGenerically_of_at_most_one_nontrivial hn ⟨0, hk⟩ ?_
    intro i _
    exact hnotS i (by rw [hSempty]; exact Finset.notMem_empty i)
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    refine holdsGenerically_of_at_most_one_nontrivial hn i₀ ?_
    intro i hi
    exact hnotS i (by rw [hi₀]; simpa using hi)
  · obtain ⟨i₁, i₂, hne, hS⟩ := Finset.card_eq_two.mp h2
    have hrest : ∀ i, i ≠ i₁ → i ≠ i₂ → n i = 1 := by
      intro i h1' h2'
      exact hnotS i (by rw [hS]; simp [h1', h2'])
    by_cases hle : n i₁ ≤ n i₂
    · exact holdsGenerically_of_two_nontrivial_le hn hne hle hrest
    · exact holdsGenerically_of_two_nontrivial_le hn (Ne.symm hne) (by omega)
        (fun i h2' h1' => hrest i h1' h2')

end TensorSingularH1

theorem OMA.solution : OMA.R_arxiv_2206_08606_R1.H1 := by
  intro k hk n hn hcard
  exact TensorSingularH1.holdsGenerically_of_card_le_two hk n hn hcard
