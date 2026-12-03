import OMAReductions.R_arxiv_2501_12623_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of Step H1 for Zeta-Function Total-Degree Bound (arxiv-2501.12623.R1.H1)

We prove `OMA.R_arxiv_2501_12623_R1.H1`, establishing the sharp rational zeta-function
degree bound for all non-constant affine-linear (`d = 1`) and univariate (`n = 1`)
polynomial systems over finite fields `F : Type`:

1. **Frobenius fixed subfield (`frobField F m`)**:
   - Realize `{y : AlgebraicClosure F | y ^ (q ^ m) = y}` as an
     `IntermediateField F (AlgebraicClosure F)` of cardinality `q ^ m` (using
     `card_frobenius_fixed` from `R1` and Frobenius linearity in characteristic `p`).
2. **Affine-linear systems (`d = 1`, bound `≤ 1`)**:
   - Expand any degree `≤ 1` multivariate polynomial `f` as `C c + ∑ i, C (a i) * X i`.
   - Using an `F`-linear retraction `frobField F m →ₗ[F] F`, show `A x = b` has a
     solution over `frobField F m` iff it has a solution over `F`.
   - When inconsistent, `N_m = 0` for all `m ≥ 1` (`P = Q = 1`, degree `0 ≤ 1`).
   - When consistent, prove kernel-dimension invariance under field extension via
     rank-nullity and `F`-linear functional lifting, giving
     `N_m = (q ^ k) ^ m` (`P = 1, Q = 1 - q^k X`, degree `≤ 1`).
3. **Univariate systems (`n = 1`, bound `≤ d`)**:
   - Transfer `MvPolynomial (Fin 1) F` to `Polynomial F` via `MvPolynomial.uniqueAlgEquiv`,
     preserving degree and evaluation.
   - Replace the system by `g = Finset.univ.gcd f` (`g ≠ 0`, `g.natDegree ≤ d`), and
     decompose the root locus into the disjoint union of root loci of the distinct monic
     irreducible factors `p ∈ (normalizedFactors g).toFinset`.
   - For each monic irreducible `p` of degree `e`, prove `y ^ (q ^ m) = y ↔ e ∣ m`
     via `IntermediateField.adjoin F {y}` and cardinality comparison `q ^ m = (q ^ e) ^ s`,
     and count `e` distinct roots by perfection of finite fields (`PerfectField.ofFinite`).
   - Assemble via `logDeriv_finset_sum` and `logDeriv_periodic` from `R1`, yielding
     total degree `≤ ∑ p ∈ S, p.natDegree ≤ g.natDegree ≤ d`.
-/

namespace OMA.P_arxiv_2501_12623_R1_H1

open OMA.S_arxiv_2501_12623
open OMA.R_arxiv_2501_12623_R1

/-! ### Part 1: The Frobenius fixed subfield `𝔽_{q^m}` inside `AlgebraicClosure F` -/

noncomputable def frobField (F : Type) [Field F] [Fintype F] (m : ℕ) :
    IntermediateField F (AlgebraicClosure F) where
  carrier := {y : AlgebraicClosure F | y ^ (Fintype.card F ^ m) = y}
  mul_mem' {x y} hx hy := by
    change (x * y) ^ (Fintype.card F ^ m) = x * y
    rw [mul_pow, hx, hy]
  one_mem' := by
    change (1 : AlgebraicClosure F) ^ (Fintype.card F ^ m) = 1
    exact one_pow _
  add_mem' {x y} hx hy := by
    obtain ⟨p, hp_char, k, hp_prime, hcard⟩ := FiniteField.card' F
    have : Fact p.Prime := ⟨hp_prime⟩
    have : CharP F p := hp_char
    have : CharP (AlgebraicClosure F) p :=
      charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
    change (x + y) ^ (Fintype.card F ^ m) = x + y
    rw [hcard, ← pow_mul, add_pow_char_pow, pow_mul, ← hcard, hx, hy]
  zero_mem' := by
    change (0 : AlgebraicClosure F) ^ (Fintype.card F ^ m) = 0
    exact zero_pow (pow_ne_zero m Fintype.card_ne_zero)
  inv_mem' {x} hx := by
    change x⁻¹ ^ (Fintype.card F ^ m) = x⁻¹
    rw [inv_pow, hx]
  algebraMap_mem' a := by
    change (algebraMap F (AlgebraicClosure F) a) ^ (Fintype.card F ^ m) =
      algebraMap F (AlgebraicClosure F) a
    rw [← map_pow, FiniteField.pow_card_pow]

lemma natCard_frobField (F : Type) [Field F] [Fintype F] (m : ℕ) (hm : 0 < m) :
    Nat.card (frobField F m) = Fintype.card F ^ m :=
  card_frobenius_fixed m hm

lemma finite_frobField (F : Type) [Field F] [Fintype F] (m : ℕ) (hm : 0 < m) :
    Finite (frobField F m) := by
  apply Nat.finite_of_card_ne_zero
  rw [natCard_frobField F m hm]
  exact pow_ne_zero m Fintype.card_ne_zero

/-! ### Part 2: Linear algebra invariance under field extension -/

lemma exists_retraction (F K : Type*) [Field F] [Field K] [Algebra F K] :
    ∃ π : K →ₗ[F] F, ∀ a : F, π (algebraMap F K a) = a := by
  have hinj : Function.Injective (Algebra.linearMap F K) := (algebraMap F K).injective
  obtain ⟨π, hπ⟩ := (Algebra.linearMap F K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨π, fun a => LinearMap.congr_fun hπ a⟩

lemma exists_functional_eq_one (F K : Type*) [Field F] [Field K] [Algebra F K]
    {v : K} (hv : v ≠ 0) :
    ∃ π : K →ₗ[F] F, π v = 1 := by
  let f : F →ₗ[F] K := LinearMap.toSpanSingleton F K v
  have hinj : Function.Injective f := fun a b hab => by
    have hsub : (a - b) • v = 0 := by
      simp only [sub_smul, sub_eq_zero]
      exact hab
    rcases smul_eq_zero.mp hsub with h0 | hv0
    · exact sub_eq_zero.mp h0
    · exact absurd hv0 hv
  obtain ⟨π, hπ⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨π, ?_⟩
  have h1 := LinearMap.congr_fun hπ (1 : F)
  simpa [f] using h1

lemma linearIndependent_map_extension {F K : Type*} [Field F] [Field K] [Algebra F K]
    {s t : ℕ} {u : Fin s → (Fin t → F)} (hu : LinearIndependent F u) :
    LinearIndependent K (fun a i => algebraMap F K (u a i)) := by
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro c hc a₀
  by_contra hc0
  obtain ⟨π, hπ⟩ := exists_functional_eq_one F K hc0
  have hF : ∑ a : Fin s, π (c a) • u a = 0 := by
    ext i
    have hci := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci ⊢
    have hmap := congrArg π hci
    rw [map_sum, map_zero] at hmap
    have hterm : ∀ a : Fin s, π (c a * algebraMap F K (u a i)) = π (c a) * u a i := by
      intro a
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    simpa [hterm] using hmap
  have hzero := hu (fun a => π (c a)) hF a₀
  rw [hπ] at hzero
  exact one_ne_zero hzero

lemma finrank_ker_map_matrix {F K : Type*} [Field F] [Field K] [Algebra F K]
    {r n : ℕ} (A : Matrix (Fin r) (Fin n) F) :
    Module.finrank K (LinearMap.ker (Matrix.mulVecLin (A.map (algebraMap F K)))) =
      Module.finrank F (LinearMap.ker (Matrix.mulVecLin A)) := by
  let T_F : (Fin n → F) →ₗ[F] (Fin r → F) := Matrix.mulVecLin A
  let T_K : (Fin n → K) →ₗ[K] (Fin r → K) := Matrix.mulVecLin (A.map (algebraMap F K))
  have hcomm : ∀ v : Fin n → F,
      T_K (fun i => algebraMap F K (v i)) = fun j => algebraMap F K (T_F v j) := by
    intro v
    ext j
    simp only [T_K, T_F, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      map_sum, map_mul]
  let b_ker := Module.finBasis F (LinearMap.ker T_F)
  let b_im := Module.finBasis F (LinearMap.range T_F)
  set k : ℕ := Module.finrank F (LinearMap.ker T_F)
  set l : ℕ := Module.finrank F (LinearMap.range T_F)
  have hkl : l + k = n := by
    have h := LinearMap.finrank_range_add_finrank_ker T_F
    simpa [l, k, Module.finrank_fin_fun] using h
  have hker_li_F : LinearIndependent F (fun a : Fin k => (b_ker a : Fin n → F)) :=
    b_ker.linearIndependent.map' (LinearMap.ker T_F).subtype (Submodule.ker_subtype _)
  have hker_li_K : LinearIndependent K (fun a : Fin k => fun i => algebraMap F K ((b_ker a : Fin n → F) i)) :=
    linearIndependent_map_extension hker_li_F
  let v_K : Fin k → LinearMap.ker T_K := fun a =>
    ⟨fun i => algebraMap F K ((b_ker a : Fin n → F) i), by
      rw [LinearMap.mem_ker, hcomm]
      have ha : T_F (b_ker a : Fin n → F) = 0 := LinearMap.mem_ker.mp (b_ker a).2
      ext j
      simp [ha]⟩
  have hv_K_li : LinearIndependent K v_K :=
    LinearIndependent.of_comp (LinearMap.ker T_K).subtype hker_li_K
  have hk_le : k ≤ Module.finrank K (LinearMap.ker T_K) := by
    simpa [Fintype.card_fin] using hv_K_li.fintype_card_le_finrank
  have him_li_F : LinearIndependent F (fun b : Fin l => (b_im b : Fin r → F)) :=
    b_im.linearIndependent.map' (LinearMap.range T_F).subtype (Submodule.ker_subtype _)
  have him_li_K : LinearIndependent K (fun b : Fin l => fun j => algebraMap F K ((b_im b : Fin r → F) j)) :=
    linearIndependent_map_extension him_li_F
  let im_K : Fin l → LinearMap.range T_K := fun b =>
    ⟨fun j => algebraMap F K ((b_im b : Fin r → F) j), by
      obtain ⟨w, hw⟩ := (b_im b).2
      refine ⟨fun i => algebraMap F K (w i), ?_⟩
      rw [hcomm, hw]⟩
  have him_K_li : LinearIndependent K im_K :=
    LinearIndependent.of_comp (LinearMap.range T_K).subtype him_li_K
  have hl_le : l ≤ Module.finrank K (LinearMap.range T_K) := by
    simpa [Fintype.card_fin] using him_K_li.fintype_card_le_finrank
  have hkl_K : Module.finrank K (LinearMap.range T_K) + Module.finrank K (LinearMap.ker T_K) = n := by
    have h := LinearMap.finrank_range_add_finrank_ker T_K
    simpa [Module.finrank_fin_fun] using h
  change Module.finrank K (LinearMap.ker T_K) = k
  omega

/-! ### Part 3: Affine-linear systems (`d = 1`) -/

lemma mvPolynomial_eq_affine_of_totalDegree_le_one {F : Type*} [CommRing F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (hf : f.totalDegree ≤ 1) :
    f = MvPolynomial.C (f.coeff 0) +
      ∑ i : Fin n, MvPolynomial.C (f.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
  ext m
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
  have hterm : ∀ i : Fin n,
      MvPolynomial.coeff m (MvPolynomial.C (f.coeff (Finsupp.single i 1)) * MvPolynomial.X i) =
        if Finsupp.single i 1 = m then f.coeff (Finsupp.single i 1) else 0 := by
    intro i
    rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  by_cases hm0 : m = 0
  · subst hm0
    have hne : ∀ i : Fin n, Finsupp.single i (1 : ℕ) ≠ 0 := fun i =>
      Finsupp.single_ne_zero.mpr one_ne_zero
    simp [hne]
  · by_cases hm1 : ∃ i : Fin n, m = Finsupp.single i 1
    · rcases hm1 with ⟨i, rfl⟩
      have hne0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      rw [if_neg hne0, zero_add, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [if_neg]
        intro heq
        have h1 := congrArg (fun d : Fin n →₀ ℕ => d j) heq
        simp [hji] at h1
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · push Not at hm1
      have hne0 : (0 : Fin n →₀ ℕ) ≠ m := Ne.symm hm0
      rw [if_neg hne0, zero_add]
      have hsum0 : (∑ i : Fin n,
          if Finsupp.single i (1 : ℕ) = m then f.coeff (Finsupp.single i 1) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg (Ne.symm (hm1 i))]
      rw [hsum0]
      by_contra hcoeff_ne
      have hmem : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
      have hdeg_le : m.sum (fun _ k => k) ≤ 1 := le_trans (MvPolynomial.le_totalDegree hmem) hf
      have hsum_fin : ∑ i : Fin n, m i ≤ 1 := by
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg_le
      have hex : ∃ i : Fin n, m i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hm0
        ext i
        exact hall i
      rcases hex with ⟨i, hi_ne⟩
      have hi_le : m i ≤ ∑ j : Fin n, m j :=
        Finset.single_le_sum (f := fun j : Fin n => m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hi_eq : m i = 1 := by omega
      have hother : ∀ j : Fin n, j ≠ i → m j = 0 := by
        intro j hji
        have hpair : m i + m j ≤ ∑ l : Fin n, m l := by
          have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset (f := fun l : Fin n => m l) hsub
          rw [Finset.sum_pair (Ne.symm hji)] at hle
          exact hle
        omega
      apply hm1 i
      ext j
      by_cases hji : j = i
      · subst hji; simp [hi_eq]
      · simp [Ne.symm hji, hother j hji]

lemma solve_linear (F : Type) [Field F] [Fintype F] (n r : ℕ)
    (equations : Fin r → MvPolynomial (Fin n) F)
    (hdeg : ∀ j, (equations j).totalDegree ≤ 1) :
    ∃ P Q : Polynomial ℚ, P ≠ 0 ∧ Q ≠ 0 ∧ P.natDegree + Q.natDegree ≤ 1 ∧
      (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
        (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
          (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) * pointCountSeries equations := by
  classical
  let A : Matrix (Fin r) (Fin n) F := fun j i => (equations j).coeff (Finsupp.single i 1)
  let b : Fin r → F := fun j => -(equations j).coeff 0
  have heval_lin : ∀ (m : ℕ) (x : Fin n → frobField F m) (j : Fin r),
      MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) (fun i => (x i : AlgebraicClosure F))
          (equations j) = 0 ↔
        Matrix.mulVecLin (A.map (algebraMap F (frobField F m))) x j =
          algebraMap F (frobField F m) (b j) := by
    intro m x j
    have hform := mvPolynomial_eq_affine_of_totalDegree_le_one (equations j) (hdeg j)
    have hLHS : MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F))
        (fun i => (x i : AlgebraicClosure F)) (equations j) =
        ((algebraMap F (frobField F m) ((equations j).coeff 0) +
          Matrix.mulVecLin (A.map (algebraMap F (frobField F m))) x j : frobField F m) :
            AlgebraicClosure F) := by
      conv_lhs => rw [hform]
      rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_C, MvPolynomial.eval₂_sum]
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        IntermediateField.coe_add, IntermediateField.coe_sum, IntermediateField.coe_mul, A]
      rfl
    rw [hLHS, ← IntermediateField.coe_zero (frobField F m), Subtype.coe_inj]
    have hb : algebraMap F (frobField F m) (b j) =
        -algebraMap F (frobField F m) ((equations j).coeff 0) := by
      simp [b]
    rw [hb, add_eq_zero_iff_eq_neg']
  have hcount_equiv : ∀ m : ℕ,
      extensionPointCount equations m =
        Nat.card {x : Fin n → frobField F m //
          Matrix.mulVecLin (A.map (algebraMap F (frobField F m))) x =
            fun j => algebraMap F (frobField F m) (b j)} := by
    intro m
    unfold extensionPointCount
    let e₁ : {x : Fin n → AlgebraicClosure F //
        (∀ i : Fin n, x i ^ (Fintype.card F ^ m) = x i) ∧
        (∀ j : Fin r, MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (equations j) = 0)} ≃
        {x : Fin n → frobField F m //
          Matrix.mulVecLin (A.map (algebraMap F (frobField F m))) x =
            fun j => algebraMap F (frobField F m) (b j)} :=
      { toFun := fun ⟨x, hfrob, hsol⟩ =>
          ⟨fun i => ⟨x i, hfrob i⟩, funext fun j => (heval_lin m (fun i => ⟨x i, hfrob i⟩) j).mp (hsol j)⟩
        invFun := fun ⟨x, hsol⟩ =>
          ⟨fun i => (x i : AlgebraicClosure F), fun i => (x i).2,
            fun j => (heval_lin m x j).mpr (congrFun hsol j)⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact Nat.card_congr e₁
  by_cases hcons : ∃ x₀ : Fin n → F, Matrix.mulVecLin A x₀ = b
  · obtain ⟨x₀, hx₀⟩ := hcons
    set k : ℕ := Module.finrank F (LinearMap.ker (Matrix.mulVecLin A))
    have hcount_pow : ∀ m : ℕ, 0 < m →
        extensionPointCount equations m = (Fintype.card F ^ k) ^ m := by
      intro m hm
      rw [hcount_equiv m]
      let K := frobField F m
      have : Finite K := finite_frobField F m hm
      let x₀K : Fin n → K := fun i => algebraMap F K (x₀ i)
      have hx₀K : Matrix.mulVecLin (A.map (algebraMap F K)) x₀K =
          fun j => algebraMap F K (b j) := by
        funext j
        have hj := congrFun hx₀ j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hj
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          x₀K, ← map_mul, ← map_sum]
        exact congrArg (algebraMap F K) hj
      let T_K := Matrix.mulVecLin (A.map (algebraMap F K))
      let eshift : {x : Fin n → K // T_K x = fun j => algebraMap F K (b j)} ≃
          LinearMap.ker T_K :=
        { toFun := fun ⟨x, hx⟩ => ⟨x - x₀K, by rw [LinearMap.mem_ker, map_sub, hx, hx₀K, sub_self]⟩
          invFun := fun ⟨v, hv⟩ => ⟨v + x₀K, by
            rw [map_add, LinearMap.mem_ker.mp hv, zero_add, hx₀K]⟩
          left_inv := fun ⟨x, _⟩ => by ext i; simp
          right_inv := fun ⟨v, _⟩ => by ext i; simp }
      rw [Nat.card_congr eshift]
      let bK := Module.finBasis K (LinearMap.ker T_K)
      have hcard_ker : Nat.card (LinearMap.ker T_K) =
          (Nat.card K) ^ Module.finrank K (LinearMap.ker T_K) := by
        rw [Nat.card_congr bK.equivFun.toEquiv, Nat.card_fun, Nat.card_fin]
      rw [hcard_ker, finrank_ker_map_matrix A, natCard_frobField F m hm, ← pow_mul, mul_comm, pow_mul]
    have hS : pointCountSeries equations =
        PowerSeries.mk (fun m : ℕ => ((Fintype.card F ^ k : ℕ) : ℚ) ^ (m + 1)) := by
      unfold pointCountSeries
      ext m
      simp only [PowerSeries.coeff_mk]
      rw [hcount_pow (m + 1) (Nat.succ_pos m)]
      norm_cast
    rw [hS]
    have hg := logDeriv_geom ((Fintype.card F ^ k : ℕ) : ℚ)
    exact ⟨1, 1 - Polynomial.C ((Fintype.card F ^ k : ℕ) : ℚ) * Polynomial.X,
      hg.1, hg.2.1, hg.2.2.1, hg.2.2.2⟩
  · have hcount_zero : ∀ m : ℕ, extensionPointCount equations m = 0 := by
      intro m
      rw [hcount_equiv m]
      have : IsEmpty {x : Fin n → frobField F m //
          Matrix.mulVecLin (A.map (algebraMap F (frobField F m))) x =
            fun j => algebraMap F (frobField F m) (b j)} := by
        refine ⟨fun ⟨x, hx⟩ => ?_⟩
        obtain ⟨π, hπ⟩ := exists_retraction F (frobField F m)
        apply hcons
        refine ⟨fun i => π (x i), ?_⟩
        ext j
        have hj := congrArg π (congrFun hx j)
        rw [hπ] at hj
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply] at hj ⊢
        rw [map_sum] at hj
        have hterm : ∀ i : Fin n, π (algebraMap F (frobField F m) (A j i) * x i) = A j i * π (x i) := by
          intro i
          rw [← Algebra.smul_def, map_smul, smul_eq_mul]
        simpa [hterm] using hj
      exact Nat.card_of_isEmpty
    have hS : pointCountSeries equations = 0 := by
      unfold pointCountSeries
      ext m
      simp [hcount_zero (m + 1)]
    rw [hS]
    have hz := logDeriv_zero
    exact ⟨1, 1, hz.1, hz.2.1, le_trans hz.2.2.1 (Nat.zero_le 1), hz.2.2.2⟩

/-! ### Part 4: Univariate systems (`n = 1`) -/

lemma natDegree_uniqueAlgEquiv {F : Type*} [CommSemiring F] (p : MvPolynomial (Fin 1) F) :
    (MvPolynomial.uniqueAlgEquiv F (Fin 1) p).natDegree = p.totalDegree := by
  classical
  let f : Polynomial F := MvPolynomial.uniqueAlgEquiv F (Fin 1) p
  have hcoeff : ∀ k : ℕ, f.coeff k = p.coeff (Finsupp.single (0 : Fin 1) k) := fun k =>
    MvPolynomial.coeff_uniqueAlgEquiv F p k
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff]
    by_contra hne
    have hmem : Finsupp.single (0 : Fin 1) k ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
    have hle := MvPolynomial.le_totalDegree hmem
    simp [Finsupp.sum_single_index] at hle
    omega
  · rw [MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro m hm
    have hmeq : m = Finsupp.single (0 : Fin 1) (m 0) := Finsupp.unique_single m
    have hne : f.coeff (m 0) ≠ 0 := by
      rw [hcoeff, ← hmeq]
      exact MvPolynomial.mem_support_iff.mp hm
    have hsum : m.sum (fun _ e => e) = m 0 := by
      conv_lhs => rw [hmeq]
      simp [Finsupp.sum_single_index]
    rw [hsum]
    exact Polynomial.le_natDegree_of_ne_zero hne

lemma eval₂_finset_gcd_eq_zero_iff {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial F) (y : AlgebraicClosure F) :
    Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y (s.gcd f) = 0 ↔
      ∀ j ∈ s, Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y (f j) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t hat ih =>
    rw [Finset.gcd_insert]
    constructor
    · intro hg j hj
      have hdvd : gcd (f a) (t.gcd f) ∣ f j := by
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact gcd_dvd_left _ _
        · exact dvd_trans (gcd_dvd_right _ _) (Finset.gcd_dvd hjt)
      obtain ⟨h, hh⟩ := hdvd
      rw [hh, Polynomial.eval₂_mul, hg, zero_mul]
    · intro hall
      have ha : Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y (f a) = 0 :=
        hall a (Finset.mem_insert_self a t)
      have ht : Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y (t.gcd f) = 0 :=
        ih.mpr (fun j hj => hall j (Finset.mem_insert_of_mem hj))
      have hdvd_euc : EuclideanDomain.gcd (f a) (t.gcd f) ∣ gcd (f a) (t.gcd f) :=
        dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
      obtain ⟨c, hc⟩ := hdvd_euc
      have hbez : EuclideanDomain.gcd (f a) (t.gcd f) =
          f a * EuclideanDomain.gcdA (f a) (t.gcd f) +
            t.gcd f * EuclideanDomain.gcdB (f a) (t.gcd f) :=
        EuclideanDomain.gcd_eq_gcd_ab (f a) (t.gcd f)
      have heuc0 : Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y
          (EuclideanDomain.gcd (f a) (t.gcd f)) = 0 := by
        rw [hbez, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, ha, ht]
        ring
      rw [hc, Polynomial.eval₂_mul, heuc0, zero_mul]

lemma irreducible_root_frob_iff {F : Type} [Field F] [Fintype F]
    {p : Polynomial F} (hp_irred : Irreducible p) (hp_monic : p.Monic)
    {y : AlgebraicClosure F}
    (hy : Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y p = 0)
    {m : ℕ} (hm : 0 < m) :
    y ^ (Fintype.card F ^ m) = y ↔ p.natDegree ∣ m := by
  let L : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F ({y} : Set (AlgebraicClosure F))
  have hy_int : IsIntegral F y := ⟨p, hp_monic, hy⟩
  have : Module.Finite F L := IntermediateField.adjoin.finiteDimensional hy_int
  have hmin : minpoly F y = p := (minpoly.eq_of_irreducible_of_monic hp_irred hy hp_monic).symm
  have hfinrank : Module.finrank F L = p.natDegree := by
    rw [IntermediateField.adjoin.finrank hy_int, hmin]
  have hL_card : Nat.card L = Fintype.card F ^ p.natDegree := by
    let bL := Module.finBasis F L
    rw [Nat.card_congr bL.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_fin, hfinrank]
  have hL_fin : Finite L := by
    apply Nat.finite_of_card_ne_zero
    rw [hL_card]
    exact pow_ne_zero _ Fintype.card_ne_zero
  constructor
  · intro hfrob
    let Km : IntermediateField F (AlgebraicClosure F) := frobField F m
    have hKm_fin : Finite Km := finite_frobField F m hm
    have hle : L ≤ Km := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact hfrob
    let incl : L →+* Km := (IntermediateField.inclusion hle).toRingHom
    let _ : Algebra L Km := RingHom.toAlgebra incl
    have : Module.Finite L Km := Module.Finite.of_finite
    let bKm := Module.finBasis L Km
    set s : ℕ := Module.finrank L Km
    have hcard_Km : Nat.card Km = (Nat.card L) ^ s := by
      rw [Nat.card_congr bKm.equivFun.toEquiv, Nat.card_fun, Nat.card_fin]
    rw [natCard_frobField F m hm, hL_card, ← pow_mul] at hcard_Km
    have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
    have hmeq : m = p.natDegree * s := Nat.pow_right_injective hq_gt hcard_Km
    exact ⟨s, hmeq⟩
  · rintro ⟨t, rfl⟩
    let _ : Fintype L := Fintype.ofFinite L
    have hL_fcard : Fintype.card L = Fintype.card F ^ p.natDegree := by
      rw [← Nat.card_eq_fintype_card, hL_card]
    let yL : L := ⟨y, IntermediateField.mem_adjoin_simple_self F y⟩
    have hpow := FiniteField.pow_card_pow t yL
    rw [hL_fcard, ← pow_mul] at hpow
    have hcoe := congrArg (fun z : L => (z : AlgebraicClosure F)) hpow
    simpa [yL] using hcoe

lemma card_irreducible_roots_frob {F : Type} [Field F] [Fintype F]
    {p : Polynomial F} (hp_irred : Irreducible p) (hp_monic : p.Monic)
    {m : ℕ} (hm : 0 < m) :
    Nat.card {y : AlgebraicClosure F //
      y ^ (Fintype.card F ^ m) = y ∧
      Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y p = 0} =
      if p.natDegree ∣ m then p.natDegree else 0 := by
  classical
  by_cases hdvd : p.natDegree ∣ m
  · rw [if_pos hdvd]
    have hsep : p.Separable := PerfectField.separable_of_irreducible hp_irred
    let pm : Polynomial (AlgebraicClosure F) := p.map (algebraMap F (AlgebraicClosure F))
    have hpm_ne : pm ≠ 0 := Polynomial.map_ne_zero hp_irred.ne_zero
    have hpm_sep : pm.Separable := hsep.map
    have hpm_splits : pm.Splits := IsAlgClosed.splits pm
    have hpm_deg : pm.natDegree = p.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap F (AlgebraicClosure F)).injective p
    have hcard_roots : pm.roots.toFinset.card = p.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hpm_sep),
        ← Polynomial.Splits.natDegree_eq_card_roots hpm_splits, hpm_deg]
    have hequiv : {y : AlgebraicClosure F //
        y ^ (Fintype.card F ^ m) = y ∧
        Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y p = 0} ≃ pm.roots.toFinset :=
      Equiv.subtypeEquivRight fun y => by
        constructor
        · rintro ⟨_, hy⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hpm_ne, Polynomial.IsRoot,
            Polynomial.eval_map]
          exact hy
        · intro hy
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hpm_ne, Polynomial.IsRoot,
            Polynomial.eval_map] at hy
          exact ⟨(irreducible_root_frob_iff hp_irred hp_monic hy hm).mpr hdvd, hy⟩
    rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe, hcard_roots]
  · rw [if_neg hdvd]
    have : IsEmpty {y : AlgebraicClosure F //
        y ^ (Fintype.card F ^ m) = y ∧
        Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y p = 0} := by
      refine ⟨fun ⟨y, hfrob, hy⟩ => ?_⟩
      exact hdvd ((irreducible_root_frob_iff hp_irred hp_monic hy hm).mp hfrob)
    exact Nat.card_of_isEmpty

lemma solve_univariate (F : Type) [Field F] [Fintype F] (r d : ℕ) (hr : 0 < r)
    (equations : Fin r → MvPolynomial (Fin 1) F)
    (hdeg : ∀ j, 1 ≤ (equations j).totalDegree ∧ (equations j).totalDegree ≤ d) :
    ∃ P Q : Polynomial ℚ, P ≠ 0 ∧ Q ≠ 0 ∧ P.natDegree + Q.natDegree ≤ d ∧
      (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
        (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
          (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) * pointCountSeries equations := by
  classical
  let f : Fin r → Polynomial F := fun j => MvPolynomial.uniqueAlgEquiv F (Fin 1) (equations j)
  let g : Polynomial F := Finset.univ.gcd f
  let j₀ : Fin r := ⟨0, hr⟩
  have hf0_deg : 1 ≤ (f j₀).natDegree ∧ (f j₀).natDegree ≤ d := by
    change 1 ≤ (MvPolynomial.uniqueAlgEquiv F (Fin 1) (equations j₀)).natDegree ∧
      (MvPolynomial.uniqueAlgEquiv F (Fin 1) (equations j₀)).natDegree ≤ d
    rw [natDegree_uniqueAlgEquiv]
    exact hdeg j₀
  have hf0_ne : f j₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hf0_deg
    omega
  have hg_dvd_f0 : g ∣ f j₀ := Finset.gcd_dvd (Finset.mem_univ j₀)
  have hg_ne : g ≠ 0 := fun hg0 => hf0_ne (zero_dvd_iff.mp (hg0 ▸ hg_dvd_f0))
  have hg_deg : g.natDegree ≤ d := le_trans (Polynomial.natDegree_le_of_dvd hg_dvd_f0 hf0_ne) hf0_deg.2
  let S : Finset (Polynomial F) := (UniqueFactorizationMonoid.normalizedFactors g).toFinset
  have hS_irred : ∀ p ∈ S, Irreducible p := fun p hp =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have hS_monic : ∀ p ∈ S, p.Monic := by
    intro p hp
    have hnorm : normalize p = p :=
      UniqueFactorizationMonoid.normalize_normalized_factor p (Multiset.mem_toFinset.mp hp)
    have hne : p ≠ 0 := (hS_irred p hp).ne_zero
    have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    have h1 : (normalize p).leadingCoeff = normalize p.leadingCoeff := Polynomial.leadingCoeff_normalize p
    rw [hnorm] at h1
    have hassoc : Associated p.leadingCoeff (1 : F) :=
      associated_one_iff_isUnit.mpr (isUnit_iff_ne_zero.mpr hlc_ne)
    have hnorm1 : normalize p.leadingCoeff = normalize (1 : F) :=
      normalize_eq_normalize_iff.mpr (dvd_dvd_iff_associated.mpr hassoc)
    rw [Polynomial.Monic, h1, hnorm1, normalize_one]
  have hS_pos : ∀ p ∈ S, 0 < p.natDegree := by
    intro p hp
    by_contra h0
    push Not at h0
    have hdeg0 : p.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc_ne : p.coeff 0 ≠ 0 := by
      intro hc
      apply (hS_irred p hp).ne_zero
      rw [hC, hc, map_zero]
    exact (hS_irred p hp).not_isUnit (by rw [hC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc_ne))
  have hS_disj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      ∀ y : AlgebraicClosure F,
        Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y p = 0 →
        Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y q ≠ 0 := by
    intro p hp q hq hpq y hyp hyq
    have hnotdvd : ¬ (p ∣ q) := by
      intro hdvd
      exact hpq (UniqueFactorizationMonoid.normalizedFactors_eq_of_dvd g p
        (Multiset.mem_toFinset.mp hp) q (Multiset.mem_toFinset.mp hq) hdvd)
    let d_pq : Polynomial F := EuclideanDomain.gcd p q
    have hd_unit : IsUnit d_pq := by
      rcases (hS_irred p hp).dvd_iff.mp (EuclideanDomain.gcd_dvd_left p q) with hu | hassoc
      · exact hu
      · exfalso
        exact hnotdvd (dvd_trans hassoc.dvd (EuclideanDomain.gcd_dvd_right p q))
    have hbez : d_pq = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      EuclideanDomain.gcd_eq_gcd_ab p q
    have hval0 : Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y d_pq = 0 := by
      rw [hbez, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hyp, hyq]
      ring
    have hval_ne : Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y d_pq ≠ 0 :=
      (hd_unit.map (Polynomial.eval₂RingHom (algebraMap F (AlgebraicClosure F)) y)).ne_zero
    exact hval_ne hval0
  have hg_root_iff : ∀ y : AlgebraicClosure F,
      Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y g = 0 ↔
        ∃ p ∈ S, Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y p = 0 := by
    intro y
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hg_ne
    have hu_ne : Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y (u : Polynomial F) ≠ 0 := by
      have hunit : IsUnit (Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y (u : Polynomial F)) :=
        u.isUnit.map (Polynomial.eval₂RingHom (algebraMap F (AlgebraicClosure F)) y)
      exact hunit.ne_zero
    rw [← hu, Polynomial.eval₂_mul, mul_eq_zero]
    simp only [hu_ne, or_false]
    have hprod : Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y
        (UniqueFactorizationMonoid.normalizedFactors g).prod =
        ((UniqueFactorizationMonoid.normalizedFactors g).map
          (Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y)).prod := by
      simpa using (map_multiset_prod (Polynomial.eval₂RingHom (algebraMap F (AlgebraicClosure F)) y)
        (UniqueFactorizationMonoid.normalizedFactors g))
    rw [hprod, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    simp only [S, Multiset.mem_toFinset]
  have hS_deg_sum : ∑ p ∈ S, p.natDegree ≤ d := by
    have hsub : S.val ≤ UniqueFactorizationMonoid.normalizedFactors g := Multiset.dedup_le _
    have hdvd_prod : (∏ p ∈ S, p) ∣ (UniqueFactorizationMonoid.normalizedFactors g).prod := by
      have hprod_eq : (∏ p ∈ S, p) = S.val.prod := by
        rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
      rw [hprod_eq]
      exact Multiset.prod_dvd_prod_of_le hsub
    have hdvd_g : (∏ p ∈ S, p) ∣ g :=
      dvd_trans hdvd_prod (UniqueFactorizationMonoid.prod_normalizedFactors hg_ne).dvd
    have hprod_deg : (∏ p ∈ S, p).natDegree = ∑ p ∈ S, p.natDegree :=
      Polynomial.natDegree_prod S id (fun p hp => (hS_irred p hp).ne_zero)
    rw [← hprod_deg]
    exact le_trans (Polynomial.natDegree_le_of_dvd hdvd_g hg_ne) hg_deg
  have hcount : ∀ m : ℕ, 0 < m →
      extensionPointCount equations m =
        ∑ p ∈ S, if p.natDegree ∣ m then p.natDegree else 0 := by
    intro m hm
    unfold extensionPointCount
    have he1 : {x : Fin 1 → AlgebraicClosure F //
        (∀ i : Fin 1, x i ^ (Fintype.card F ^ m) = x i) ∧
        (∀ j : Fin r, MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (equations j) = 0)} ≃
        {y : AlgebraicClosure F //
          y ^ (Fintype.card F ^ m) = y ∧
          Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y g = 0} :=
      { toFun := fun ⟨x, hfrob, hsol⟩ =>
          ⟨x 0, hfrob 0, (eval₂_finset_gcd_eq_zero_iff Finset.univ f (x 0)).mpr fun j _ => by
            have hj := hsol j
            rwa [← MvPolynomial.eval₂_uniqueAlgEquiv (f := equations j)] at hj⟩
        invFun := fun ⟨y, hfrob, hy⟩ =>
          ⟨fun _ => y, fun _ => hfrob, fun j => by
            rw [← MvPolynomial.eval₂_uniqueAlgEquiv (f := equations j)]
            exact (eval₂_finset_gcd_eq_zero_iff Finset.univ f y).mp hy j (Finset.mem_univ j)⟩
        left_inv := fun ⟨x, _, _⟩ => by
          ext i
          fin_cases i
          rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hex_unique : ∀ y : AlgebraicClosure F,
        Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y g = 0 →
        ∃! p : S, Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y p.1 = 0 := by
      intro y hy
      obtain ⟨p, hpS, hyp⟩ := (hg_root_iff y).mp hy
      refine ⟨⟨p, hpS⟩, hyp, ?_⟩
      rintro ⟨q, hqS⟩ hyq
      by_contra hne
      have hne' : q ≠ p := fun h => hne (Subtype.ext h)
      exact hS_disj q hqS p hpS hne' y hyq hyp
    let e2 : {y : AlgebraicClosure F //
        y ^ (Fintype.card F ^ m) = y ∧
        Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y g = 0} ≃
        Σ p : S, {y : AlgebraicClosure F //
          y ^ (Fintype.card F ^ m) = y ∧
          Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y p.1 = 0} :=
      { toFun := fun ⟨y, hfrob, hy⟩ =>
          let h := hex_unique y hy
          ⟨Classical.choose h, ⟨y, hfrob, (Classical.choose_spec h).1⟩⟩
        invFun := fun ⟨p, ⟨y, hfrob, hyp⟩⟩ =>
          ⟨y, hfrob, (hg_root_iff y).mpr ⟨p.1, p.2, hyp⟩⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨p, ⟨y, hfrob, hyp⟩⟩ => by
          have h := hex_unique y ((hg_root_iff y).mpr ⟨p.1, p.2, hyp⟩)
          have hpeq : Classical.choose h = p :=
            ((Classical.choose_spec h).2 p hyp).symm
          exact Sigma.ext hpeq (by cases hpeq; rfl) }
    have : ∀ p : S, Finite {y : AlgebraicClosure F //
        y ^ (Fintype.card F ^ m) = y ∧
        Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y p.1 = 0} := fun p => by
      have : Finite (frobField F m) := finite_frobField F m hm
      exact Finite.of_injective
        (fun z : {y : AlgebraicClosure F //
          y ^ (Fintype.card F ^ m) = y ∧
          Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) y p.1 = 0} =>
            (⟨z.1, z.2.1⟩ : frobField F m))
        (fun a b hab => Subtype.ext (congrArg (fun x : frobField F m => (x : AlgebraicClosure F)) hab))
    rw [Nat.card_congr (he1.trans e2), Nat.card_sigma, ← Finset.sum_coe_sort S]
    apply Finset.sum_congr rfl
    intro p _
    exact card_irreducible_roots_frob (hS_irred p.1 p.2) (hS_monic p.1 p.2) hm
  have hseries : pointCountSeries equations =
      ∑ p ∈ S, PowerSeries.mk (fun m : ℕ => if p.natDegree ∣ (m + 1) then (p.natDegree : ℚ) else 0) := by
    unfold pointCountSeries
    ext m
    rw [PowerSeries.coeff_mk, map_sum, hcount (m + 1) (Nat.succ_pos m), Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [PowerSeries.coeff_mk]
    split_ifs <;> simp
  rw [hseries]
  obtain ⟨P, Q, hP, hQ, hPQdeg, hPQeq⟩ := logDeriv_finset_sum S
    (fun p => PowerSeries.mk (fun m : ℕ => if p.natDegree ∣ (m + 1) then (p.natDegree : ℚ) else 0))
    (fun p => p.natDegree)
    (fun p hp => by
      have hper := logDeriv_periodic (hS_pos p hp)
      exact ⟨1, 1 - Polynomial.X ^ p.natDegree, hper.1, hper.2.1, hper.2.2.1, hper.2.2.2⟩)
  exact ⟨P, Q, hP, hQ, le_trans hPQdeg hS_deg_sum, hPQeq⟩

end OMA.P_arxiv_2501_12623_R1_H1

theorem OMA.solution : OMA.R_arxiv_2501_12623_R1.H1 := by
  intro F _ _ n r d _ hr _ hcase equations hdeg
  by_cases hd1 : d = 1
  · subst hd1
    simp only [↓reduceIte]
    exact OMA.P_arxiv_2501_12623_R1_H1.solve_linear F n r equations (fun j => (hdeg j).2)
  · simp only [hd1, ↓reduceIte]
    have hn1 : n = 1 := hcase.resolve_right hd1
    subst hn1
    exact OMA.P_arxiv_2501_12623_R1_H1.solve_univariate F r d hr equations hdeg
