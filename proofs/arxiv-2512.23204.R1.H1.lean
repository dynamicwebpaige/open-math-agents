import OMAReductions.R_arxiv_2512_23204_R1
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

-- Credit: @dynamicwebpaige

namespace OMA.Proof_arxiv_2512_23204_R1_H1

open OMA.S_arxiv_2512_23204
open scoped ContDiff Nat.Prime

/-! ### Section 1: Model submanifold and topological properties -/

private def openDomain (n : ℕ) : Set (Domain n) :=
  Set.univ.pi (fun _ => Set.Ioo (-1 : ℝ) 2)

private lemma isOpen_openDomain (n : ℕ) : IsOpen (openDomain n) :=
  isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

private lemma zero_mem_openDomain (n : ℕ) : (0 : Domain n) ∈ openDomain n := by
  intro _ _
  exact ⟨by norm_num, by norm_num⟩

private lemma nonempty_openDomain (n : ℕ) : (openDomain n).Nonempty :=
  ⟨0, zero_mem_openDomain n⟩

private lemma isCompact_closure_openDomain (n : ℕ) : IsCompact (closure (openDomain n)) := by
  rw [openDomain, closure_pi_set]
  refine isCompact_univ_pi fun _ => ?_
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 2)]
  exact isCompact_Icc

private def quadMap (m : ℕ) (x : Domain (m + m)) : Values :=
  fun ℓ =>
    if ℓ = 0 then
      ∑ k : Fin m, (x (Fin.castAdd m k) * x (Fin.castAdd m k) -
        x (Fin.natAdd m k) * x (Fin.natAdd m k))
    else
      ∑ k : Fin m, 2 * (x (Fin.castAdd m k) * x (Fin.natAdd m k))

private lemma quadMap_zero (m : ℕ) (x : Domain (m + m)) :
    quadMap m x 0 =
      ∑ k : Fin m, (x (Fin.castAdd m k) * x (Fin.castAdd m k) -
        x (Fin.natAdd m k) * x (Fin.natAdd m k)) := by
  simp [quadMap]

private lemma quadMap_one (m : ℕ) (x : Domain (m + m)) :
    quadMap m x 1 =
      ∑ k : Fin m, 2 * (x (Fin.castAdd m k) * x (Fin.natAdd m k)) := by
  simp [quadMap]

private lemma quadMap_apply_zero (m : ℕ) : quadMap m 0 = 0 := by
  ext ℓ
  fin_cases ℓ <;> simp [quadMap]

private lemma contDiff_quadMap (m : ℕ) : ContDiff ℝ ∞ (quadMap m) := by
  rw [contDiff_pi]
  intro ℓ
  dsimp [quadMap]
  split_ifs
  · refine ContDiff.sum fun k _ => ?_
    exact ((contDiff_apply ℝ ℝ (Fin.castAdd m k)).mul
      (contDiff_apply ℝ ℝ (Fin.castAdd m k))).sub
      ((contDiff_apply ℝ ℝ (Fin.natAdd m k)).mul
      (contDiff_apply ℝ ℝ (Fin.natAdd m k)))
  · refine ContDiff.sum fun k _ => ?_
    exact contDiff_const.mul
      ((contDiff_apply ℝ ℝ (Fin.castAdd m k)).mul
      (contDiff_apply ℝ ℝ (Fin.natAdd m k)))

/-! ### Section 2: Hessian computation and nondegeneracy -/

private def partner (m : ℕ) (i : Fin (m + m)) : Fin (m + m) :=
  if h : i.1 < m then ⟨i.1 + m, by omega⟩ else ⟨i.1 - m, by omega⟩

private def sgn (m : ℕ) (i : Fin (m + m)) : ℝ :=
  if i.1 < m then 1 else -1

private lemma partner_partner (m : ℕ) (i : Fin (m + m)) : partner m (partner m i) = i := by
  ext
  by_cases h : i.1 < m
  · have h1 : ¬ (i.1 + m < m) := by omega
    simp [partner, h, h1]
  · have h1 : i.1 - m < m := by omega
    simp [partner, h, h1]
    omega

private lemma partner_ne_self (m : ℕ) (i : Fin (m + m)) : partner m i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  unfold partner at hv
  split_ifs at hv <;> simp_all <;> omega

private lemma sgn_partner (m : ℕ) (i : Fin (m + m)) : sgn m (partner m i) = -sgn m i := by
  by_cases h : i.1 < m
  · have h1 : ¬ (i.1 + m < m) := by omega
    simp [sgn, partner, h, h1]
  · have h1 : i.1 - m < m := by omega
    simp [sgn, partner, h, h1]

private lemma sgn_sq (m : ℕ) (i : Fin (m + m)) : (sgn m i) ^ 2 = 1 := by
  unfold sgn
  split_ifs <;> norm_num

private lemma iteratedFDeriv_two_mul_coord {n : ℕ} (a b : Fin n) (x u v : Domain n) :
    iteratedFDeriv ℝ 2 (fun y : Domain n => y a * y b) x ![u, v] =
      u a * v b + u b * v a := by
  let pa : Domain n →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) a
  let pb : Domain n →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) b
  let L : Domain n →L[ℝ] (Domain n →L[ℝ] ℝ) := pa.smulRight pb + pb.smulRight pa
  have hf1 : fderiv ℝ (fun y : Domain n => y a * y b) = L := by
    ext y w
    have hmul : HasFDerivAt (fun y : Domain n => y a * y b) (y a • pb + y b • pa) y :=
      pa.hasFDerivAt.mul pb.hasFDerivAt
    rw [hmul.fderiv]
    simp [L, pa, pb]
  rw [iteratedFDeriv_two_apply, hf1, L.hasFDerivAt.fderiv]
  simp [L, pa, pb]

private lemma iteratedFDeriv_two_quadMap_zero (m : ℕ) (x : Domain (m + m))
    (i j : Fin (m + m)) :
    iteratedFDeriv ℝ 2 (fun y => quadMap m y 0) x
      ![Pi.single i (1 : ℝ), Pi.single j (1 : ℝ)] =
      if j = i then 2 * sgn m i else 0 := by
  have hfun : (fun y => quadMap m y 0) =
      fun y => ∑ k : Fin m, (y (Fin.castAdd m k) * y (Fin.castAdd m k) -
        y (Fin.natAdd m k) * y (Fin.natAdd m k)) := by
    ext y
    exact quadMap_zero m y
  rw [hfun, iteratedFDeriv_fun_sum_apply]
  swap
  · intro k _
    exact (((contDiff_apply ℝ ℝ (Fin.castAdd m k)).mul
      (contDiff_apply ℝ ℝ (Fin.castAdd m k))).sub
      ((contDiff_apply ℝ ℝ (Fin.natAdd m k)).mul
      (contDiff_apply ℝ ℝ (Fin.natAdd m k)))).contDiffAt
  let ei : Domain (m + m) := Pi.single i (1 : ℝ)
  let ej : Domain (m + m) := Pi.single j (1 : ℝ)
  have hterm : ∀ k : Fin m,
      iteratedFDeriv ℝ 2
        (fun y : Domain (m + m) => y (Fin.castAdd m k) * y (Fin.castAdd m k) -
          y (Fin.natAdd m k) * y (Fin.natAdd m k))
        x ![ei, ej] =
      2 * (ei (Fin.castAdd m k) * ej (Fin.castAdd m k)) -
      2 * (ei (Fin.natAdd m k) * ej (Fin.natAdd m k)) := by
    intro k
    change iteratedFDeriv ℝ 2
      ((fun y : Domain (m + m) => y (Fin.castAdd m k) * y (Fin.castAdd m k)) -
        (fun y : Domain (m + m) => y (Fin.natAdd m k) * y (Fin.natAdd m k)))
      x ![ei, ej] = _
    rw [iteratedFDeriv_sub_apply
      (((contDiff_apply ℝ ℝ (Fin.castAdd m k)).mul
        (contDiff_apply ℝ ℝ (Fin.castAdd m k))).contDiffAt)
      (((contDiff_apply ℝ ℝ (Fin.natAdd m k)).mul
        (contDiff_apply ℝ ℝ (Fin.natAdd m k))).contDiffAt)]
    rw [sub_apply, iteratedFDeriv_two_mul_coord, iteratedFDeriv_two_mul_coord]
    ring
  rw [sum_apply]
  change ∑ k : Fin m, iteratedFDeriv ℝ 2
    (fun y : Domain (m + m) => y (Fin.castAdd m k) * y (Fin.castAdd m k) -
      y (Fin.natAdd m k) * y (Fin.natAdd m k)) x ![ei, ej] = _
  simp_rw [hterm]
  by_cases hi : i.1 < m
  · let k0 : Fin m := ⟨i.1, hi⟩
    have hsum :
        ∑ k : Fin m,
          (2 * (ei (Fin.castAdd m k) * ej (Fin.castAdd m k)) -
           2 * (ei (Fin.natAdd m k) * ej (Fin.natAdd m k))) =
        2 * (ei (Fin.castAdd m k0) * ej (Fin.castAdd m k0)) -
        2 * (ei (Fin.natAdd m k0) * ej (Fin.natAdd m k0)) := by
      refine Finset.sum_eq_single k0 (fun k _ hk => ?_) (fun hk => (hk (Finset.mem_univ _)).elim)
      have h1 : Fin.castAdd m k ≠ i := by
        intro heq
        apply hk
        ext
        have := congrArg Fin.val heq
        simpa [k0] using this
      have h2 : Fin.natAdd m k ≠ i := by
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_natAdd] at this
        omega
      simp only [ei, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
      ring
    rw [hsum]
    have hc : Fin.castAdd m k0 = i := by ext; simp [k0]
    have hn : Fin.natAdd m k0 ≠ i := by
      intro heq
      have := congrArg Fin.val heq
      simp only [Fin.val_natAdd] at this
      omega
    rw [hc]
    simp only [ei, ej, Pi.single_eq_same, Pi.single_eq_of_ne hn, sgn, hi, ↓reduceIte, Pi.single_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have hij' : i ≠ j := Ne.symm hij
      simp [hij, hij']
  · let k0 : Fin m := ⟨i.1 - m, by omega⟩
    have hsum :
        ∑ k : Fin m,
          (2 * (ei (Fin.castAdd m k) * ej (Fin.castAdd m k)) -
           2 * (ei (Fin.natAdd m k) * ej (Fin.natAdd m k))) =
        2 * (ei (Fin.castAdd m k0) * ej (Fin.castAdd m k0)) -
        2 * (ei (Fin.natAdd m k0) * ej (Fin.natAdd m k0)) := by
      refine Finset.sum_eq_single k0 (fun k _ hk => ?_) (fun hk => (hk (Finset.mem_univ _)).elim)
      have h1 : Fin.castAdd m k ≠ i := by
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_castAdd] at this
        omega
      have h2 : Fin.natAdd m k ≠ i := by
        intro heq
        apply hk
        ext
        have := congrArg Fin.val heq
        simp only [Fin.val_natAdd] at this
        simp only [k0]
        omega
      simp only [ei, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
      ring
    rw [hsum]
    have hc : Fin.castAdd m k0 ≠ i := by
      intro heq
      have := congrArg Fin.val heq
      simp only [Fin.val_castAdd] at this
      omega
    have hn : Fin.natAdd m k0 = i := by
      ext
      simp only [Fin.val_natAdd, k0]
      omega
    rw [hn]
    simp only [ei, ej, Pi.single_eq_same, Pi.single_eq_of_ne hc, sgn, hi, ↓reduceIte, Pi.single_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have hij' : i ≠ j := Ne.symm hij
      simp [hij, hij']

private lemma iteratedFDeriv_two_quadMap_one (m : ℕ) (x : Domain (m + m))
    (i j : Fin (m + m)) :
    iteratedFDeriv ℝ 2 (fun y => quadMap m y 1) x
      ![Pi.single i (1 : ℝ), Pi.single j (1 : ℝ)] =
      if j = partner m i then 2 else 0 := by
  have hfun : (fun y => quadMap m y 1) =
      fun y => ∑ k : Fin m, (2 : ℝ) • (y (Fin.castAdd m k) * y (Fin.natAdd m k)) := by
    ext y
    simpa [smul_eq_mul] using quadMap_one m y
  rw [hfun, iteratedFDeriv_fun_sum_apply]
  swap
  · intro k _
    exact (contDiff_const.mul ((contDiff_apply ℝ ℝ (Fin.castAdd m k)).mul
      (contDiff_apply ℝ ℝ (Fin.natAdd m k)))).contDiffAt
  let ei : Domain (m + m) := Pi.single i (1 : ℝ)
  let ej : Domain (m + m) := Pi.single j (1 : ℝ)
  have hterm : ∀ k : Fin m,
      iteratedFDeriv ℝ 2
        (fun y : Domain (m + m) => (2 : ℝ) • (y (Fin.castAdd m k) * y (Fin.natAdd m k)))
        x ![ei, ej] =
      2 * (ei (Fin.castAdd m k) * ej (Fin.natAdd m k) +
        ei (Fin.natAdd m k) * ej (Fin.castAdd m k)) := by
    intro k
    change iteratedFDeriv ℝ 2
      ((2 : ℝ) • (fun y : Domain (m + m) => y (Fin.castAdd m k) * y (Fin.natAdd m k)))
      x ![ei, ej] = _
    rw [iteratedFDeriv_const_smul_apply
      (((contDiff_apply ℝ ℝ (Fin.castAdd m k)).mul
        (contDiff_apply ℝ ℝ (Fin.natAdd m k))).contDiffAt)]
    rw [smul_apply, smul_eq_mul, iteratedFDeriv_two_mul_coord]
  rw [sum_apply]
  change ∑ k : Fin m, iteratedFDeriv ℝ 2
    (fun y : Domain (m + m) => (2 : ℝ) • (y (Fin.castAdd m k) * y (Fin.natAdd m k)))
    x ![ei, ej] = _
  simp_rw [hterm]
  by_cases hi : i.1 < m
  · let k0 : Fin m := ⟨i.1, hi⟩
    have hsum :
        ∑ k : Fin m,
          2 * (ei (Fin.castAdd m k) * ej (Fin.natAdd m k) +
            ei (Fin.natAdd m k) * ej (Fin.castAdd m k)) =
        2 * (ei (Fin.castAdd m k0) * ej (Fin.natAdd m k0) +
          ei (Fin.natAdd m k0) * ej (Fin.castAdd m k0)) := by
      refine Finset.sum_eq_single k0 (fun k _ hk => ?_) (fun hk => (hk (Finset.mem_univ _)).elim)
      have h1 : Fin.castAdd m k ≠ i := by
        intro heq
        apply hk
        ext
        have := congrArg Fin.val heq
        simpa [k0] using this
      have h2 : Fin.natAdd m k ≠ i := by
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_natAdd] at this
        omega
      simp only [ei, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
      ring
    rw [hsum]
    have hc : Fin.castAdd m k0 = i := by ext; simp [k0]
    have hn : Fin.natAdd m k0 = partner m i := by
      ext
      simp only [Fin.val_natAdd, partner, hi, ↓reduceDIte, k0]
      omega
    have hne : partner m i ≠ i := partner_ne_self m i
    rw [hc, hn]
    simp only [ei, ej, Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_apply]
    by_cases hij : j = partner m i
    · subst hij; simp
    · have hij' : partner m i ≠ j := Ne.symm hij
      simp [hij, hij']
  · let k0 : Fin m := ⟨i.1 - m, by omega⟩
    have hsum :
        ∑ k : Fin m,
          2 * (ei (Fin.castAdd m k) * ej (Fin.natAdd m k) +
            ei (Fin.natAdd m k) * ej (Fin.castAdd m k)) =
        2 * (ei (Fin.castAdd m k0) * ej (Fin.natAdd m k0) +
          ei (Fin.natAdd m k0) * ej (Fin.castAdd m k0)) := by
      refine Finset.sum_eq_single k0 (fun k _ hk => ?_) (fun hk => (hk (Finset.mem_univ _)).elim)
      have h1 : Fin.castAdd m k ≠ i := by
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_castAdd] at this
        omega
      have h2 : Fin.natAdd m k ≠ i := by
        intro heq
        apply hk
        ext
        have := congrArg Fin.val heq
        simp only [Fin.val_natAdd] at this
        simp only [k0]
        omega
      simp only [ei, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
      ring
    rw [hsum]
    have hc : Fin.castAdd m k0 = partner m i := by
      ext
      simp only [Fin.val_castAdd, partner, hi, ↓reduceDIte, k0]
    have hn : Fin.natAdd m k0 = i := by
      ext
      simp only [Fin.val_natAdd, k0]
      omega
    have hne : partner m i ≠ i := partner_ne_self m i
    rw [hc, hn]
    simp only [ei, ej, Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_apply]
    by_cases hij : j = partner m i
    · subst hij; simp
    · have hij' : partner m i ≠ j := Ne.symm hij
      simp [hij, hij']

private lemma hessian_quadMap_apply (m : ℕ) (x : Domain (m + m)) (θ : Values)
    (i j : Fin (m + m)) :
    hessian (quadMap m) x θ i j =
      (if j = i then 2 * sgn m i * θ 0 else 0) +
      (if j = partner m i then 2 * θ 1 else 0) := by
  simp only [hessian, Matrix.of_apply, Fin.sum_univ_two,
    iteratedFDeriv_two_quadMap_zero, iteratedFDeriv_two_quadMap_one]
  split_ifs <;> ring

private lemma hessian_quadMap_det_ne_zero (m : ℕ) (x : Domain (m + m)) (θ : Values)
    (hθ : (∑ i : Fin 2, (θ i) ^ 2) = 1) :
    (hessian (quadMap m) x θ).det ≠ 0 := by
  have hθ2 : (θ 0) ^ 2 + (θ 1) ^ 2 = 1 := by
    simpa [Fin.sum_univ_two] using hθ
  set H : Matrix (Fin (m + m)) (Fin (m + m)) ℝ := hessian (quadMap m) x θ
  have hH_sq : H * H = (4 : ℝ) • (1 : Matrix (Fin (m + m)) (Fin (m + m)) ℝ) := by
    ext i k
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hrow : ∀ j : Fin (m + m),
        H i j * H j k =
          (if j = i then 2 * sgn m i * θ 0 * H j k else 0) +
          (if j = partner m i then 2 * θ 1 * H j k else 0) := by
      intro j
      change hessian (quadMap m) x θ i j * H j k = _
      rw [hessian_quadMap_apply]
      split_ifs <;> ring
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    change 2 * sgn m i * θ 0 * hessian (quadMap m) x θ i k +
      2 * θ 1 * hessian (quadMap m) x θ (partner m i) k = _
    rw [hessian_quadMap_apply, hessian_quadMap_apply, partner_partner, sgn_partner]
    by_cases hki : k = i
    · subst hki
      have hne1 : k ≠ partner m k := Ne.symm (partner_ne_self m k)
      simp only [↓reduceIte, hne1]
      have hs := sgn_sq m k
      nlinarith
    · by_cases hkp : k = partner m i
      · subst hkp
        have hne1 : partner m i ≠ i := partner_ne_self m i
        have hne2 : i ≠ partner m i := Ne.symm hne1
        simp only [↓reduceIte, hne1, hne2]
        ring
      · simp only [hki, hkp, ↓reduceIte]
        have hne_ik : i ≠ k := Ne.symm hki
        simp [hne_ik]
  have hinv : ((1 / 4 : ℝ) • H) * H = 1 := by
    rw [Matrix.smul_mul, hH_sq, smul_smul]
    norm_num
  have hdet : (((1 / 4 : ℝ) • H).det) * H.det = 1 := by
    have := congrArg Matrix.det hinv
    rwa [Matrix.det_mul, Matrix.det_one] at this
  exact right_ne_zero_of_mul_eq_one hdet

/-! ### Section 3: Finiteness of the counted rational set -/

private lemma finite_rationalSet (m Q : ℕ) (δ : ℝ) (hδ1 : δ < 1 / 4) :
    Finite {a : ((Fin (m + m) → ℤ) × (Fin 2 → ℤ)) × ℕ //
      1 ≤ a.2 ∧ a.2 ≤ Q ∧
        Metric.infDist
          ((fun i => (a.1.1 i : ℝ) / (a.2 : ℝ)),
           (fun i => (a.1.2 i : ℝ) / (a.2 : ℝ)))
          (graph (openDomain (m + m)) (quadMap m)) ≤ δ / (a.2 : ℝ)} := by
  let B : ℤ := (8 * (m : ℤ) + 3) * (Q : ℤ)
  let Target := ((Fin (m + m) → {t : ℤ // t ∈ Finset.Icc (-B) B}) ×
    (Fin 2 → {t : ℤ // t ∈ Finset.Icc (-B) B})) × {q : ℕ // q ∈ Finset.Icc 1 Q}
  have hMne : (graph (openDomain (m + m)) (quadMap m)).Nonempty :=
    ⟨(0, quadMap m 0), zero_mem_openDomain (m + m), rfl⟩
  have hbound : ∀ a : {a : ((Fin (m + m) → ℤ) × (Fin 2 → ℤ)) × ℕ //
      1 ≤ a.2 ∧ a.2 ≤ Q ∧
        Metric.infDist
          ((fun i => (a.1.1 i : ℝ) / (a.2 : ℝ)),
           (fun i => (a.1.2 i : ℝ) / (a.2 : ℝ)))
          (graph (openDomain (m + m)) (quadMap m)) ≤ δ / (a.2 : ℝ)},
      (∀ i, a.1.1.1 i ∈ Finset.Icc (-B) B) ∧
      (∀ j, a.1.1.2 j ∈ Finset.Icc (-B) B) ∧
      a.1.2 ∈ Finset.Icc 1 Q := by
    intro ⟨⟨⟨numx, numy⟩, q⟩, hq1, hqQ, hdist⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hq_leQ : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
    have hlt1 : Metric.infDist
        ((fun i => (numx i : ℝ) / (q : ℝ)), (fun j => (numy j : ℝ) / (q : ℝ)))
        (graph (openDomain (m + m)) (quadMap m)) < 1 := by
      calc Metric.infDist _ _ ≤ δ / (q : ℝ) := hdist
        _ < (1 / 4 : ℝ) / (q : ℝ) := div_lt_div_of_pos_right hδ1 hq_pos
        _ ≤ 1 / 4 := div_le_self (by norm_num) hq_ge1
        _ < 1 := by norm_num
    rcases (Metric.infDist_lt_iff hMne).mp hlt1 with ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
    dsimp only at hx hy
    have hx_abs : ∀ i : Fin (m + m), |x i| ≤ 2 := by
      intro i
      have hi := hx i (Set.mem_univ i)
      rw [abs_le]
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hy_abs : ∀ j : Fin 2, |y j| ≤ 8 * (m : ℝ) := by
      intro j
      rw [hy]
      fin_cases j
      · change |quadMap m x 0| ≤ 8 * (m : ℝ)
        rw [quadMap_zero]
        calc |∑ k : Fin m, (x (Fin.castAdd m k) * x (Fin.castAdd m k) -
              x (Fin.natAdd m k) * x (Fin.natAdd m k))|
            ≤ ∑ k : Fin m, |x (Fin.castAdd m k) * x (Fin.castAdd m k) -
              x (Fin.natAdd m k) * x (Fin.natAdd m k)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin m, (8 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have h1 := hx_abs (Fin.castAdd m k)
              have h2 := hx_abs (Fin.natAdd m k)
              calc |x (Fin.castAdd m k) * x (Fin.castAdd m k) -
                    x (Fin.natAdd m k) * x (Fin.natAdd m k)|
                  ≤ |x (Fin.castAdd m k) * x (Fin.castAdd m k)| +
                    |x (Fin.natAdd m k) * x (Fin.natAdd m k)| := abs_sub _ _
                _ = |x (Fin.castAdd m k)| * |x (Fin.castAdd m k)| +
                    |x (Fin.natAdd m k)| * |x (Fin.natAdd m k)| := by simp [abs_mul]
                _ ≤ 2 * 2 + 2 * 2 := by nlinarith [abs_nonneg (x (Fin.castAdd m k)), abs_nonneg (x (Fin.natAdd m k))]
                _ = 8 := by norm_num
          _ = 8 * (m : ℝ) := by simp [mul_comm]
      · change |quadMap m x 1| ≤ 8 * (m : ℝ)
        rw [quadMap_one]
        calc |∑ k : Fin m, 2 * (x (Fin.castAdd m k) * x (Fin.natAdd m k))|
            ≤ ∑ k : Fin m, |2 * (x (Fin.castAdd m k) * x (Fin.natAdd m k))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin m, (8 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have h1 := hx_abs (Fin.castAdd m k)
              have h2 := hx_abs (Fin.natAdd m k)
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              nlinarith [abs_nonneg (x (Fin.castAdd m k)), abs_nonneg (x (Fin.natAdd m k))]
          _ = 8 * (m : ℝ) := by simp [mul_comm]
    have hdx : dist (fun i => (numx i : ℝ) / (q : ℝ)) x < 1 :=
      lt_of_le_of_lt (le_max_left _ _) hxy
    have hdy : dist (fun j => (numy j : ℝ) / (q : ℝ)) y < 1 :=
      lt_of_le_of_lt (le_max_right _ _) hxy
    refine ⟨?_, ?_, Finset.mem_Icc.mpr ⟨hq1, hqQ⟩⟩
    · intro i
      have hdi : |(numx i : ℝ) / (q : ℝ) - x i| < 1 := by
        simpa [Real.dist_eq] using lt_of_le_of_lt (dist_le_pi_dist _ _ i) hdx
      have hnum : |(numx i : ℝ)| ≤ (B : ℝ) := by
        have h1 : |(numx i : ℝ) / (q : ℝ)| ≤ 3 := by
          have := abs_sub_abs_le_abs_sub ((numx i : ℝ) / (q : ℝ)) (x i)
          linarith [hx_abs i]
        rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at h1
        have hB : (B : ℝ) = (8 * (m : ℝ) + 3) * (Q : ℝ) := by push_cast [B]; ring
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      rw [Finset.mem_Icc, ← abs_le]
      exact_mod_cast hnum
    · intro j
      have hdj : |(numy j : ℝ) / (q : ℝ) - y j| < 1 := by
        simpa [Real.dist_eq] using lt_of_le_of_lt (dist_le_pi_dist _ _ j) hdy
      have hnum : |(numy j : ℝ)| ≤ (B : ℝ) := by
        have h1 : |(numy j : ℝ) / (q : ℝ)| ≤ 8 * (m : ℝ) + 1 := by
          have := abs_sub_abs_le_abs_sub ((numy j : ℝ) / (q : ℝ)) (y j)
          linarith [hy_abs j]
        rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at h1
        have hB : (B : ℝ) = (8 * (m : ℝ) + 3) * (Q : ℝ) := by push_cast [B]; ring
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      rw [Finset.mem_Icc, ← abs_le]
      exact_mod_cast hnum
  let f : {a : ((Fin (m + m) → ℤ) × (Fin 2 → ℤ)) × ℕ //
      1 ≤ a.2 ∧ a.2 ≤ Q ∧
        Metric.infDist
          ((fun i => (a.1.1 i : ℝ) / (a.2 : ℝ)),
           (fun i => (a.1.2 i : ℝ) / (a.2 : ℝ)))
          (graph (openDomain (m + m)) (quadMap m)) ≤ δ / (a.2 : ℝ)} → Target :=
    fun a =>
      (((fun i => ⟨a.1.1.1 i, (hbound a).1 i⟩),
        (fun j => ⟨a.1.1.2 j, (hbound a).2.1 j⟩)),
       ⟨a.1.2, (hbound a).2.2⟩)
  refine Finite.of_injective f ?_
  intro a b hab
  ext i
  · exact congrArg Subtype.val (congrFun (congrArg (fun t => t.1.1) hab) i)
  · exact congrArg Subtype.val (congrFun (congrArg (fun t => t.1.2) hab) i)
  · exact congrArg Subtype.val (congrArg Prod.snd hab)

/-! ### Section 4: Case m = 1 (n = 2) -/

private lemma rationalCount_ge_case_one (Q : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    Q ≤ rationalCount (graph (openDomain (1 + 1)) (quadMap 1)) Q δ := by
  have := finite_rationalSet 1 Q δ hδ1
  let g : Fin Q → {a : ((Fin (1 + 1) → ℤ) × (Fin 2 → ℤ)) × ℕ //
      1 ≤ a.2 ∧ a.2 ≤ Q ∧
        Metric.infDist
          ((fun i => (a.1.1 i : ℝ) / (a.2 : ℝ)),
           (fun i => (a.1.2 i : ℝ) / (a.2 : ℝ)))
          (graph (openDomain (1 + 1)) (quadMap 1)) ≤ δ / (a.2 : ℝ)} := fun k =>
    ⟨((0, 0), k.1 + 1), Nat.succ_le_succ (Nat.zero_le _), k.2, by
      have hmem : ((0 : Domain (1 + 1)), (0 : Values)) ∈
          graph (openDomain (1 + 1)) (quadMap 1) :=
        ⟨zero_mem_openDomain (1 + 1), (quadMap_apply_zero 1).symm⟩
      have heq :
          ((fun i : Fin (1 + 1) => (((0 : Fin (1 + 1) → ℤ) i : ℝ) / ((k.1 + 1 : ℕ) : ℝ))),
           (fun j : Fin 2 => (((0 : Fin 2 → ℤ) j : ℝ) / ((k.1 + 1 : ℕ) : ℝ)))) =
          ((0 : Domain (1 + 1)), (0 : Values)) := by
        ext <;> simp
      dsimp only
      rw [heq, Metric.infDist_zero_of_mem hmem]
      positivity⟩
  have hg : Function.Injective g := by
    intro a b hab
    ext
    have h2 : a.1 + 1 = b.1 + 1 := congrArg (fun t => t.1.2) hab
    omega
  calc Q = Nat.card (Fin Q) := (Nat.card_fin Q).symm
    _ ≤ rationalCount (graph (openDomain (1 + 1)) (quadMap 1)) Q δ :=
      Nat.card_le_card_of_injective g hg

private lemma not_admissible_two {e : ℝ} (he : 2 < e) : ¬ AdmissibleExponent (1 + 1) e := by
  intro hadm
  rcases hadm Set.univ (openDomain (1 + 1)) (quadMap 1) isOpen_univ (isOpen_openDomain 2)
      (nonempty_openDomain 2) (isCompact_closure_openDomain 2) (Set.subset_univ _)
      (contDiff_quadMap 1).contDiffOn
      (fun x _ θ hθ => hessian_quadMap_det_ne_zero 1 x θ hθ) with ⟨C, hC, hbound⟩
  let η : ℝ := min (e - 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  have hη_le_e : η ≤ e - 2 := min_le_left _ _
  have hgt : ∀ᶠ Q : ℕ in Filter.atTop, 2 * C < (Q : ℝ) ^ η := by
    have ht := (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (Filter.eventually_gt_atTop (2 * C))
  rcases (hgt.and (Filter.eventually_ge_atTop 3)).exists with ⟨Q, hQgt, hQ3⟩
  have hQ1 : 1 ≤ Q := by omega
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hQge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
  let δ : ℝ := 1 / (Q : ℝ) ^ (2 : ℕ)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 4 := by
    dsimp [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hQ3r : (3 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ3
    nlinarith
  have hlow : (Q : ℝ) ≤ (rationalCount (graph (openDomain (1 + 1)) (quadMap 1)) Q δ : ℝ) := by
    exact_mod_cast rationalCount_ge_case_one Q δ hδ0 hδ1
  have hup : (rationalCount (graph (openDomain (1 + 1)) (quadMap 1)) Q δ : ℝ) ≤
      C * (δ ^ 2 * (Q : ℝ) ^ (1 + 1 + 1) + (Q : ℝ) ^ (((1 + 1 : ℕ) : ℝ) + 1 - e)) :=
    hbound Q δ hQ1 hδ0 hδ1
  have hterm1 : δ ^ 2 * (Q : ℝ) ^ (1 + 1 + 1) ≤ (Q : ℝ) ^ (1 - η) := by
    have h1 : δ ^ 2 * (Q : ℝ) ^ (1 + 1 + 1) = 1 / (Q : ℝ) := by
      dsimp [δ]
      field_simp
    rw [h1]
    calc 1 / (Q : ℝ) ≤ 1 := div_le_one_of_le₀ hQge1 (by positivity)
      _ = (Q : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (Q : ℝ) ^ (1 - η) := Real.rpow_le_rpow_of_exponent_le hQge1 (by linarith)
  have hterm2 : (Q : ℝ) ^ (((1 + 1 : ℕ) : ℝ) + 1 - e) ≤ (Q : ℝ) ^ (1 - η) := by
    refine Real.rpow_le_rpow_of_exponent_le hQge1 ?_
    norm_num
    linarith
  have hcomb : (Q : ℝ) ≤ 2 * C * (Q : ℝ) ^ (1 - η) := by
    have hsum : δ ^ 2 * (Q : ℝ) ^ (1 + 1 + 1) + (Q : ℝ) ^ (((1 + 1 : ℕ) : ℝ) + 1 - e) ≤
        2 * (Q : ℝ) ^ (1 - η) := by linarith
    have hmul : C * (δ ^ 2 * (Q : ℝ) ^ (1 + 1 + 1) + (Q : ℝ) ^ (((1 + 1 : ℕ) : ℝ) + 1 - e)) ≤
        C * (2 * (Q : ℝ) ^ (1 - η)) := mul_le_mul_of_nonneg_left hsum hC.le
    linarith
  have hsplit : (Q : ℝ) = (Q : ℝ) ^ η * (Q : ℝ) ^ (1 - η) := by
    rw [← Real.rpow_add hQpos]
    simp
  have hpow_pos : 0 < (Q : ℝ) ^ (1 - η) := Real.rpow_pos_of_pos hQpos _
  conv_lhs at hcomb => rw [hsplit]
  have hle : (Q : ℝ) ^ η ≤ 2 * C := le_of_mul_le_mul_right hcomb hpow_pos
  linarith

/-! ### Section 5: Case m ≥ 2 — ZMod p quadratic system counting -/

private def Q1z (m : ℕ) (a : Fin (m + m) → ℤ) : ℤ :=
  ∑ k : Fin m, (a (Fin.castAdd m k) * a (Fin.castAdd m k) -
    a (Fin.natAdd m k) * a (Fin.natAdd m k))

private def Q2z (m : ℕ) (a : Fin (m + m) → ℤ) : ℤ :=
  ∑ k : Fin m, 2 * (a (Fin.castAdd m k) * a (Fin.natAdd m k))

private def Q1mod (m p : ℕ) (r : Fin (m + m) → ZMod p) : ZMod p :=
  ∑ k : Fin m, (r (Fin.castAdd m k) * r (Fin.castAdd m k) -
    r (Fin.natAdd m k) * r (Fin.natAdd m k))

private def Q2mod (m p : ℕ) (r : Fin (m + m) → ZMod p) : ZMod p :=
  ∑ k : Fin m, 2 * (r (Fin.castAdd m k) * r (Fin.natAdd m k))

private lemma sum_fin_split_two {α : Type*} [AddCommMonoid α] {m : ℕ} (hm : 2 ≤ m)
    (g : Fin m → α) :
    ∑ k : Fin m, g k =
      g ⟨0, by omega⟩ + g ⟨1, by omega⟩ +
      ∑ k : Fin m, if 2 ≤ k.1 then g k else 0 := by
  let k0 : Fin m := ⟨0, by omega⟩
  let k1 : Fin m := ⟨1, by omega⟩
  have h01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
  have hsplit : ∑ k : Fin m, g k =
      (∑ k ∈ ({k0, k1} : Finset (Fin m)), g k) +
      (∑ k ∈ (Finset.univ \ ({k0, k1} : Finset (Fin m))), g k) := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
  rw [hsplit, Finset.sum_pair h01]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, Finset.mem_filter, Fin.ext_iff, k0, k1]
  omega

private lemma card_goodU_ge {p : ℕ} [Fact p.Prime] :
    p * (p - 2) ≤ Fintype.card {u : ZMod p × ZMod p // u.1 ^ 2 + u.2 ^ 2 ≠ 0} := by
  rw [Fintype.card_subtype]
  have hrow : ∀ u₁ : ZMod p,
      p - 2 ≤ (Finset.univ.filter (fun u₂ : ZMod p => u₁ ^ 2 + u₂ ^ 2 ≠ 0)).card := by
    intro u₁
    have hbad : (Finset.univ.filter (fun u₂ : ZMod p => u₁ ^ 2 + u₂ ^ 2 = 0)).card ≤ 2 := by
      by_cases hne : (Finset.univ.filter (fun u₂ : ZMod p => u₁ ^ 2 + u₂ ^ 2 = 0)).Nonempty
      · rcases hne with ⟨a, ha⟩
        have ha' : u₁ ^ 2 + a ^ 2 = 0 := (Finset.mem_filter.mp ha).2
        calc (Finset.univ.filter (fun u₂ : ZMod p => u₁ ^ 2 + u₂ ^ 2 = 0)).card
            ≤ ({a, -a} : Finset (ZMod p)).card := by
              refine Finset.card_le_card fun b hb => ?_
              have hb' : u₁ ^ 2 + b ^ 2 = 0 := (Finset.mem_filter.mp hb).2
              have hsq : (b - a) * (b + a) = 0 := by linear_combination hb' - ha'
              rcases mul_eq_zero.mp hsq with h1 | h2
              · simp [sub_eq_zero.mp h1]
              · simp [eq_neg_of_add_eq_zero_left h2]
          _ ≤ 2 := Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (p := fun u₂ : ZMod p => u₁ ^ 2 + u₂ ^ 2 = 0)
    rw [Finset.card_univ, ZMod.card] at htot
    simp only [ne_eq]
    omega
  have hcard :
      (Finset.univ.filter (fun u : ZMod p × ZMod p => u.1 ^ 2 + u.2 ^ 2 ≠ 0)).card =
      ∑ u₁ : ZMod p, (Finset.univ.filter (fun u₂ : ZMod p => u₁ ^ 2 + u₂ ^ 2 ≠ 0)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun u _ => ⟨u.1, u.2⟩)
      (fun u hu => ?_)
      (fun u₁ _ u₂ _ h => by cases u₁; cases u₂; cases h; rfl)
      (fun b hb => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact hu
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hb
      exact ⟨(b.1, b.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  rw [hcard]
  calc p * (p - 2) = ∑ _u₁ : ZMod p, (p - 2) := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    _ ≤ ∑ u₁ : ZMod p, (Finset.univ.filter (fun u₂ : ZMod p => u₁ ^ 2 + u₂ ^ 2 ≠ 0)).card :=
        Finset.sum_le_sum fun u₁ _ => hrow u₁

private lemma card_rest_eq {m p : ℕ} (hm : 2 ≤ m) [NeZero p] :
    Fintype.card ({k : Fin m // 2 ≤ k.1} → ZMod p × ZMod p) = p ^ (m + m - 4) := by
  have hsub : Fintype.card {k : Fin m // 2 ≤ k.1} = m - 2 := by
    rw [Fintype.card_subtype]
    let k0 : Fin m := ⟨0, by omega⟩
    let k1 : Fin m := ⟨1, by omega⟩
    have h01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
    have hset : Finset.univ.filter (fun k : Fin m => 2 ≤ k.1) =
        Finset.univ \ ({k0, k1} : Finset (Fin m)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, k0, k1]
      omega
    rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair h01]
  rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, hsub, ← pow_two, ← pow_mul]
  congr 1
  omega

private def buildSol {m p : ℕ} [Fact p.Prime]
    (param : {u : ZMod p × ZMod p // u.1 ^ 2 + u.2 ^ 2 ≠ 0} ×
      ({k : Fin m // 2 ≤ k.1} → ZMod p × ZMod p)) :
    Fin (m + m) → ZMod p :=
  let u₁ := param.1.1.1
  let u₂ := param.1.1.2
  let rest := param.2
  let S₁ : ZMod p := ∑ k : Fin m,
    if h : 2 ≤ k.1 then (rest ⟨k, h⟩).1 * (rest ⟨k, h⟩).1 - (rest ⟨k, h⟩).2 * (rest ⟨k, h⟩).2 else 0
  let S₂ : ZMod p := ∑ k : Fin m,
    if h : 2 ≤ k.1 then 2 * ((rest ⟨k, h⟩).1 * (rest ⟨k, h⟩).2) else 0
  let d : ZMod p := u₁ ^ 2 + u₂ ^ 2
  let v₁ : ZMod p := (-u₁ * S₁ + u₂ * S₂) / d
  let v₂ : ZMod p := (-u₂ * S₁ - u₁ * S₂) / d
  fun i =>
    if h : i.1 < m then
      if h0 : i.1 = 0 then (u₁ + v₁) / 2
      else if h1 : i.1 = 1 then (v₂ + u₂) / 2
      else (rest ⟨⟨i.1, h⟩, by dsimp; omega⟩).1
    else
      if h0 : i.1 - m = 0 then (v₂ - u₂) / 2
      else if h1 : i.1 - m = 1 then (u₁ - v₁) / 2
      else (rest ⟨⟨i.1 - m, by omega⟩, by dsimp; omega⟩).2

private lemma two_ne_zero_zmod {p : ℕ} (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

private lemma buildSol_Q1_zero {m p : ℕ} (hm : 2 ≤ m) (hp5 : 5 ≤ p) [Fact p.Prime]
    (param : {u : ZMod p × ZMod p // u.1 ^ 2 + u.2 ^ 2 ≠ 0} ×
      ({k : Fin m // 2 ≤ k.1} → ZMod p × ZMod p)) :
    Q1mod m p (buildSol param) = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have hd : param.1.1.1 ^ 2 + param.1.1.2 ^ 2 ≠ 0 := param.1.2
  unfold Q1mod
  rw [sum_fin_split_two hm]
  have htail :
      (∑ k : Fin m, if 2 ≤ k.1 then
        buildSol param (Fin.castAdd m k) * buildSol param (Fin.castAdd m k) -
        buildSol param (Fin.natAdd m k) * buildSol param (Fin.natAdd m k) else 0) =
      (∑ k : Fin m, if h : 2 ≤ k.1 then
        (param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).1 - (param.2 ⟨k, h⟩).2 * (param.2 ⟨k, h⟩).2 else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : 2 ≤ k.1
    · have hk0 : k.1 ≠ 0 := by omega
      have hk1 : k.1 ≠ 1 := by omega
      have hsub : m + k.1 - m = k.1 := by omega
      have hnotlt : ¬ (m + k.1 < m) := by omega
      simp only [hk, ↓reduceIte, ↓reduceDIte, buildSol, Fin.val_castAdd, Fin.val_natAdd,
        k.2, hk0, hk1, hnotlt, hsub]
    · simp [hk]
  rw [htail]
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have h0 : buildSol param (Fin.castAdd m ⟨0, hm0⟩) =
      (param.1.1.1 + (-param.1.1.1 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        (param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).1 - (param.2 ⟨k, h⟩).2 * (param.2 ⟨k, h⟩).2 else 0) +
        param.1.1.2 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        2 * ((param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).2) else 0)) /
        (param.1.1.1 ^ 2 + param.1.1.2 ^ 2)) / 2 := by
    simp [buildSol, hm0]
  have h1 : buildSol param (Fin.natAdd m ⟨0, hm0⟩) =
      ((-param.1.1.2 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        (param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).1 - (param.2 ⟨k, h⟩).2 * (param.2 ⟨k, h⟩).2 else 0) -
        param.1.1.1 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        2 * ((param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).2) else 0)) /
        (param.1.1.1 ^ 2 + param.1.1.2 ^ 2) - param.1.1.2) / 2 := by
    simp [buildSol]
  have h2c : buildSol param (Fin.castAdd m ⟨1, hm1⟩) =
      ((-param.1.1.2 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        (param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).1 - (param.2 ⟨k, h⟩).2 * (param.2 ⟨k, h⟩).2 else 0) -
        param.1.1.1 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        2 * ((param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).2) else 0)) /
        (param.1.1.1 ^ 2 + param.1.1.2 ^ 2) + param.1.1.2) / 2 := by
    simp [buildSol, hm1]
  have h3 : buildSol param (Fin.natAdd m ⟨1, hm1⟩) =
      (param.1.1.1 - (-param.1.1.1 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        (param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).1 - (param.2 ⟨k, h⟩).2 * (param.2 ⟨k, h⟩).2 else 0) +
        param.1.1.2 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        2 * ((param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).2) else 0)) /
        (param.1.1.1 ^ 2 + param.1.1.2 ^ 2)) / 2 := by
    simp [buildSol]
  rw [h0, h1, h2c, h3]
  field_simp [h2, hd]
  ring

private lemma buildSol_Q2_zero {m p : ℕ} (hm : 2 ≤ m) (hp5 : 5 ≤ p) [Fact p.Prime]
    (param : {u : ZMod p × ZMod p // u.1 ^ 2 + u.2 ^ 2 ≠ 0} ×
      ({k : Fin m // 2 ≤ k.1} → ZMod p × ZMod p)) :
    Q2mod m p (buildSol param) = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have hd : param.1.1.1 ^ 2 + param.1.1.2 ^ 2 ≠ 0 := param.1.2
  unfold Q2mod
  rw [sum_fin_split_two hm]
  have htail :
      (∑ k : Fin m, if 2 ≤ k.1 then
        2 * (buildSol param (Fin.castAdd m k) * buildSol param (Fin.natAdd m k)) else 0) =
      (∑ k : Fin m, if h : 2 ≤ k.1 then
        2 * ((param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).2) else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : 2 ≤ k.1
    · have hk0 : k.1 ≠ 0 := by omega
      have hk1 : k.1 ≠ 1 := by omega
      have hsub : m + k.1 - m = k.1 := by omega
      have hnotlt : ¬ (m + k.1 < m) := by omega
      simp only [hk, ↓reduceIte, ↓reduceDIte, buildSol, Fin.val_castAdd, Fin.val_natAdd,
        k.2, hk0, hk1, hnotlt, hsub]
    · simp [hk]
  rw [htail]
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have h0 : buildSol param (Fin.castAdd m ⟨0, hm0⟩) =
      (param.1.1.1 + (-param.1.1.1 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        (param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).1 - (param.2 ⟨k, h⟩).2 * (param.2 ⟨k, h⟩).2 else 0) +
        param.1.1.2 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        2 * ((param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).2) else 0)) /
        (param.1.1.1 ^ 2 + param.1.1.2 ^ 2)) / 2 := by
    simp [buildSol, hm0]
  have h1 : buildSol param (Fin.natAdd m ⟨0, hm0⟩) =
      ((-param.1.1.2 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        (param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).1 - (param.2 ⟨k, h⟩).2 * (param.2 ⟨k, h⟩).2 else 0) -
        param.1.1.1 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        2 * ((param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).2) else 0)) /
        (param.1.1.1 ^ 2 + param.1.1.2 ^ 2) - param.1.1.2) / 2 := by
    simp [buildSol]
  have h2c : buildSol param (Fin.castAdd m ⟨1, hm1⟩) =
      ((-param.1.1.2 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        (param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).1 - (param.2 ⟨k, h⟩).2 * (param.2 ⟨k, h⟩).2 else 0) -
        param.1.1.1 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        2 * ((param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).2) else 0)) /
        (param.1.1.1 ^ 2 + param.1.1.2 ^ 2) + param.1.1.2) / 2 := by
    simp [buildSol, hm1]
  have h3 : buildSol param (Fin.natAdd m ⟨1, hm1⟩) =
      (param.1.1.1 - (-param.1.1.1 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        (param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).1 - (param.2 ⟨k, h⟩).2 * (param.2 ⟨k, h⟩).2 else 0) +
        param.1.1.2 * (∑ k : Fin m, if h : 2 ≤ k.1 then
        2 * ((param.2 ⟨k, h⟩).1 * (param.2 ⟨k, h⟩).2) else 0)) /
        (param.1.1.1 ^ 2 + param.1.1.2 ^ 2)) / 2 := by
    simp [buildSol]
  rw [h0, h1, h2c, h3]
  field_simp [h2, hd]
  ring

private lemma buildSol_injective {m p : ℕ} (hm : 2 ≤ m) (hp5 : 5 ≤ p) [Fact p.Prime] :
    Function.Injective (buildSol (m := m) (p := p)) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  intro x y hxy
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have hrec1 : ∀ z : {u : ZMod p × ZMod p // u.1 ^ 2 + u.2 ^ 2 ≠ 0} ×
      ({k : Fin m // 2 ≤ k.1} → ZMod p × ZMod p),
      buildSol z (Fin.castAdd m ⟨0, hm0⟩) + buildSol z (Fin.natAdd m ⟨1, hm1⟩) = z.1.1.1 := by
    intro z
    have hnot : ¬ (m + 1 < m) := by omega
    have hsub : m + 1 - m = 1 := by omega
    simp only [buildSol, Fin.val_castAdd, Fin.val_natAdd, hm0, ↓reduceDIte,
      hnot, hsub, one_ne_zero]
    field_simp [h2]
    ring
  have hrec2 : ∀ z : {u : ZMod p × ZMod p // u.1 ^ 2 + u.2 ^ 2 ≠ 0} ×
      ({k : Fin m // 2 ≤ k.1} → ZMod p × ZMod p),
      buildSol z (Fin.castAdd m ⟨1, hm1⟩) - buildSol z (Fin.natAdd m ⟨0, hm0⟩) = z.1.1.2 := by
    intro z
    have hnot : ¬ (m + 0 < m) := by omega
    have hsub : m + 0 - m = 0 := by omega
    simp only [buildSol, Fin.val_castAdd, Fin.val_natAdd, hm1, ↓reduceDIte,
      hnot, hsub, one_ne_zero]
    field_simp [h2]
    ring
  have hu1 : x.1.1.1 = y.1.1.1 := by
    rw [← hrec1 x, ← hrec1 y, hxy]
  have hu2 : x.1.1.2 = y.1.1.2 := by
    rw [← hrec2 x, ← hrec2 y, hxy]
  have hrest : x.2 = y.2 := by
    funext ⟨k, hk⟩
    have hk0 : k.1 ≠ 0 := by omega
    have hk1 : k.1 ≠ 1 := by omega
    have hsub : m + k.1 - m = k.1 := by omega
    have hnotlt : ¬ (m + k.1 < m) := by omega
    have hc := congrFun hxy (Fin.castAdd m k)
    have hn := congrFun hxy (Fin.natAdd m k)
    simp only [buildSol, Fin.val_castAdd, Fin.val_natAdd, k.2, hk0, hk1, hnotlt, hsub,
      ↓reduceDIte] at hc hn
    exact Prod.ext hc hn
  exact Prod.ext (Subtype.ext (Prod.ext hu1 hu2)) hrest

private lemma rationalCount_ge_sum_primes {m Q : ℕ} (hm : 2 ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ p ≤ Q) :
    ∑ p ∈ P, p * (p - 2) * p ^ (m + m - 4) ≤
      rationalCount (graph (openDomain (m + m)) (quadMap m)) Q δ := by
  have := finite_rationalSet m Q δ hδ1
  have _ : ∀ p : P, Fact p.1.Prime := fun p => ⟨(hP p.1 p.2).1⟩
  let ParamType := Σ p : P,
    {u : ZMod p.1 × ZMod p.1 // u.1 ^ 2 + u.2 ^ 2 ≠ 0} ×
    ({k : Fin m // 2 ≤ k.1} → ZMod p.1 × ZMod p.1)
  let emb : ParamType → {a : ((Fin (m + m) → ℤ) × (Fin 2 → ℤ)) × ℕ //
      1 ≤ a.2 ∧ a.2 ≤ Q ∧
        Metric.infDist
          ((fun i => (a.1.1 i : ℝ) / (a.2 : ℝ)),
           (fun i => (a.1.2 i : ℝ) / (a.2 : ℝ)))
          (graph (openDomain (m + m)) (quadMap m)) ≤ δ / (a.2 : ℝ)} := fun ⟨⟨p, hp⟩, param⟩ =>
    letI : Fact p.Prime := ⟨(hP p hp).1⟩
    let r : Fin (m + m) → ZMod p := buildSol param
    let a1 : Fin (m + m) → ℤ := fun i => ((r i).val : ℤ)
    let a2 : Fin 2 → ℤ := fun ℓ => if ℓ = 0 then Q1z m a1 / (p : ℤ) else Q2z m a1 / (p : ℤ)
    ⟨((a1, a2), p), by
      have hp_prime : p.Prime := (hP p hp).1
      have hp5 : 5 ≤ p := (hP p hp).2.1
      have hpQ : p ≤ Q := (hP p hp).2.2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hp1 : 1 ≤ p := by omega
      refine ⟨hp1, hpQ, ?_⟩
      have hcast_r : ∀ i : Fin (m + m), ((a1 i : ℤ) : ZMod p) = r i := by
        intro i
        simp only [a1, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hdvd1 : (p : ℤ) ∣ Q1z m a1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hq : ((Q1z m a1 : ℤ) : ZMod p) = Q1mod m p r := by
          unfold Q1z Q1mod
          push_cast
          simp_rw [hcast_r]
        rw [hq]
        exact buildSol_Q1_zero hm hp5 param
      have hdvd2 : (p : ℤ) ∣ Q2z m a1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hq : ((Q2z m a1 : ℤ) : ZMod p) = Q2mod m p r := by
          unfold Q2z Q2mod
          push_cast
          simp_rw [hcast_r]
        rw [hq]
        exact buildSol_Q2_zero hm hp5 param
      have hmem :
          ((fun i => (a1 i : ℝ) / (p : ℝ)), (fun ℓ => (a2 ℓ : ℝ) / (p : ℝ))) ∈
          graph (openDomain (m + m)) (quadMap m) := by
        refine ⟨?_, ?_⟩
        · intro i _
          have hval_lt : (r i).val < p := ZMod.val_lt (r i)
          have h0 : (0 : ℝ) ≤ (a1 i : ℝ) := by dsimp only [a1]; positivity
          have hlt : (a1 i : ℝ) < (p : ℝ) := by dsimp only [a1]; exact_mod_cast hval_lt
          constructor
          · have : (0 : ℝ) ≤ (a1 i : ℝ) / (p : ℝ) := div_nonneg h0 hp_pos.le
            linarith
          · have : (a1 i : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr hlt
            linarith
        · ext ℓ
          fin_cases ℓ
          · change (a2 0 : ℝ) / (p : ℝ) = quadMap m (fun i => (a1 i : ℝ) / (p : ℝ)) 0
            rw [quadMap_zero]
            have hdiv : ((Q1z m a1 / (p : ℤ) : ℤ) : ℝ) = (Q1z m a1 : ℝ) / (p : ℝ) := by
              rcases hdvd1 with ⟨t, ht⟩
              have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
              rw [ht, Int.mul_ediv_cancel_left t hpz]
              push_cast
              field_simp [hp_pos.ne']
            simp only [a2, ↓reduceIte, hdiv]
            rw [div_div, ← pow_two]
            unfold Q1z
            push_cast
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ => ?_
            field_simp [hp_pos.ne']
          · change (a2 1 : ℝ) / (p : ℝ) = quadMap m (fun i => (a1 i : ℝ) / (p : ℝ)) 1
            rw [quadMap_one]
            have hdiv : ((Q2z m a1 / (p : ℤ) : ℤ) : ℝ) = (Q2z m a1 : ℝ) / (p : ℝ) := by
              rcases hdvd2 with ⟨t, ht⟩
              have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
              rw [ht, Int.mul_ediv_cancel_left t hpz]
              push_cast
              field_simp [hp_pos.ne']
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [a2, h10, ↓reduceIte, hdiv]
            rw [div_div, ← pow_two]
            unfold Q2z
            push_cast
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ => ?_
            field_simp [hp_pos.ne']
      rw [Metric.infDist_zero_of_mem hmem]
      positivity⟩
  have hemb : Function.Injective emb := by
    rintro ⟨⟨p1, hp1⟩, param1⟩ ⟨⟨p2, hp2⟩, param2⟩ h
    have hp_eq : p1 = p2 := congrArg (fun t => t.1.2) h
    subst hp_eq
    have : Fact p1.Prime := ⟨(hP p1 hp1).1⟩
    have ha1_eq := congrArg (fun t => t.1.1.1) h
    dsimp only [emb] at ha1_eq
    have hr_eq : buildSol param1 = buildSol param2 := by
      funext i
      have hi : ((buildSol param1 i).val : ℤ) = ((buildSol param2 i).val : ℤ) :=
        congrFun ha1_eq i
      have hi' : (buildSol param1 i).val = (buildSol param2 i).val := Int.ofNat.inj hi
      exact ZMod.val_injective p1 hi'
    have hparam := buildSol_injective hm (hP p1 hp1).2.1 hr_eq
    subst hparam
    rfl
  calc ∑ p ∈ P, p * (p - 2) * p ^ (m + m - 4)
      ≤ ∑ p : P,
          Fintype.card {u : ZMod p.1 × ZMod p.1 // u.1 ^ 2 + u.2 ^ 2 ≠ 0} *
          Fintype.card ({k : Fin m // 2 ≤ k.1} → ZMod p.1 × ZMod p.1) := by
        rw [← Finset.sum_attach P]
        refine Finset.sum_le_sum fun p _ => ?_
        have : NeZero p.1 := ⟨(hP p.1 p.2).1.ne_zero⟩
        rw [card_rest_eq hm]
        exact Nat.mul_le_mul_right _ card_goodU_ge
    _ = Fintype.card ParamType := by
        simp [ParamType, Fintype.card_sigma, Fintype.card_prod]
    _ = Nat.card ParamType := (Nat.card_eq_fintype_card).symm
    _ ≤ rationalCount (graph (openDomain (m + m)) (quadMap m)) Q δ :=
        Nat.card_le_card_of_injective emb hemb

/-! ### Section 6: Chebyshev prime lower bound and final contradiction -/

private lemma not_admissible_ge_four {m : ℕ} (hm : 2 ≤ m) {e : ℝ} (he : 2 < e) :
    ¬ AdmissibleExponent (m + m) e := by
  intro hadm
  rcases hadm Set.univ (openDomain (m + m)) (quadMap m) isOpen_univ (isOpen_openDomain (m + m))
      (nonempty_openDomain (m + m)) (isCompact_closure_openDomain (m + m)) (Set.subset_univ _)
      (contDiff_quadMap m).contDiffOn
      (fun x _ θ hθ => hessian_quadMap_det_ne_zero m x θ hθ) with ⟨C, hC, hbound⟩
  let n : ℕ := m + m
  have hn4 : 4 ≤ n := by omega
  let η : ℝ := min (e - 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  have hη_le_e : η ≤ e - 2 := min_le_left _ _
  let cn : ℝ := (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ (n - 2)
  have hcn_pos : 0 < cn := by positivity
  have h1 : ∀ᶠ Q : ℕ in Filter.atTop, 3 ≤ Q := Filter.eventually_ge_atTop 3
  have h2 : ∀ᶠ Q : ℕ in Filter.atTop, Real.log ((Q : ℝ) + 1) ≤ (1 / 10 : ℝ) * (Q : ℝ) := by
    have hlog := Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 20)
    have ht : Filter.Tendsto (fun Q : ℕ => (Q : ℝ) + 1) Filter.atTop Filter.atTop :=
      (Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually hlog, Filter.eventually_ge_atTop 2] with Q hQ hQ2
    have hQpos : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
    have hlog0 : 0 ≤ Real.log ((Q : ℝ) + 1) := Real.log_nonneg (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg hlog0,
      abs_of_nonneg (by linarith : 0 ≤ (Q : ℝ) + 1)] at hQ
    linarith
  have h3 : ∀ᶠ Q : ℕ in Filter.atTop, Real.log (Q : ℝ) ≤ (1 / 32 : ℝ) * (Q : ℝ) := by
    have hlog := Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 32)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog, Filter.eventually_ge_atTop 2]
      with Q hQ hQ2
    have hQge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg (Real.log_nonneg hQge1),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (Q : ℝ))] at hQ
    exact hQ
  have h4 : ∀ᶠ Q : ℕ in Filter.atTop,
      (Real.log (Q : ℝ)) ^ (n - 1) ≤ (cn / (4 * C)) * (Q : ℝ) ^ η := by
    have hlo := isLittleO_log_rpow_rpow_atTop ((n - 1 : ℕ) : ℝ) hη_pos
    have hbd := hlo.bound (by positivity : 0 < cn / (4 * C))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hbd, Filter.eventually_ge_atTop 3]
      with Q hQ hQ3
    have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hQge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
    have hlog0 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQge1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog0 _),
      abs_of_nonneg (Real.rpow_nonneg hQpos.le _),
      Real.rpow_natCast] at hQ
    exact hQ
  rcases (h1.and (h2.and (h3.and h4))).exists with ⟨Q, hQ3, hQlog1, hQlog2, hQpow⟩
  have hQ1 : 1 ≤ Q := by omega
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hQge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
  have hQge3 : (3 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ3
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by linarith)
  have hq_div_log : 8 ≤ (1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ) := by
    rw [le_div_iff₀ hlogQ_pos]
    linarith
  let L : ℕ := ⌊(1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ)⌋₊
  have hL_ge8 : 8 ≤ L := Nat.le_floor hq_div_log
  have hL_le : (L : ℝ) ≤ (1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ) :=
    Nat.floor_le (by positivity)
  have hL_succ_gt : (1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ) < (L : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  let P : Finset ℕ := (Nat.primesLE Q).filter (fun p => L < p)
  have hP_spec : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ p ≤ Q := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpQ, hpL⟩
    exact ⟨Nat.prime_of_mem_primesLE hpQ, by omega, Nat.le_of_mem_primesLE hpQ⟩
  have hP_card_nat : (Nat.primesLE Q).card ≤ P.card + (L + 1) := by
    have hsub : Nat.primesLE Q ⊆ P ∪ Finset.range (L + 1) := by
      intro p hp
      rw [Finset.mem_union]
      by_cases hL : L < p
      · exact Or.inl (Finset.mem_filter.mpr ⟨hp, hL⟩)
      · exact Or.inr (Finset.mem_range.mpr (by omega))
    calc (Nat.primesLE Q).card ≤ (P ∪ Finset.range (L + 1)).card := Finset.card_le_card hsub
      _ ≤ P.card + (Finset.range (L + 1)).card := Finset.card_union_le _ _
      _ = P.card + (L + 1) := by rw [Finset.card_range]
  have hpi_ge : (1 / 2 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ) ≤ (π Q : ℝ) := by
    have hch := Chebyshev.pi_ge Q
    have hlog2 : (6 / 10 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hnum : (1 / 2 : ℝ) * (Q : ℝ) ≤ (Q : ℝ) * Real.log 2 - Real.log ((Q : ℝ) + 1) := by
      nlinarith
    have hdiv : (1 / 2 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ) ≤
        ((Q : ℝ) * Real.log 2 - Real.log ((Q : ℝ) + 1)) / Real.log (Q : ℝ) :=
      div_le_div_of_nonneg_right hnum hlogQ_pos.le
    exact hdiv.trans (by simpa [Nat.cast_add, Nat.cast_one] using hch)
  have hP_card_real : (1 / 8 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ) ≤ (P.card : ℝ) := by
    have h1r : ((π Q : ℕ) : ℝ) ≤ (P.card : ℝ) + (L : ℝ) + 1 := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast hP_card_nat
    have ha : (1 / 2 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ) = (1 / 2 : ℝ) * ((Q : ℝ) / Real.log (Q : ℝ)) :=
      mul_div_assoc _ _ _
    have hb : (1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ) = (1 / 4 : ℝ) * ((Q : ℝ) / Real.log (Q : ℝ)) :=
      mul_div_assoc _ _ _
    have hc : (1 / 8 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ) = (1 / 8 : ℝ) * ((Q : ℝ) / Real.log (Q : ℝ)) :=
      mul_div_assoc _ _ _
    linarith
  let δ : ℝ := 1 / (Q : ℝ) ^ n
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 4 := by
    dsimp [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hpow : (3 : ℝ) ^ (4 : ℕ) ≤ (Q : ℝ) ^ n := by
      calc (3 : ℝ) ^ (4 : ℕ) ≤ (3 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn4
        _ ≤ (Q : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) hQge3 n
    norm_num at hpow
    linarith
  have hlow_sum :
      cn * ((Q : ℝ) / Real.log (Q : ℝ)) ^ (n - 1) ≤
        (rationalCount (graph (openDomain (m + m)) (quadMap m)) Q δ : ℝ) := by
    have hnat := rationalCount_ge_sum_primes hm hδ0 hδ1 P hP_spec
    have hnat_r : (∑ p ∈ P, ((p * (p - 2) * p ^ (n - 4) : ℕ) : ℝ)) ≤
        (rationalCount (graph (openDomain (m + m)) (quadMap m)) Q δ : ℝ) := by
      exact_mod_cast hnat
    have hterm : ∀ p ∈ P,
        (1 / 2 : ℝ) * ((1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ)) ^ (n - 2) ≤
          ((p * (p - 2) * p ^ (n - 4) : ℕ) : ℝ) := by
      intro p hp
      have hp5 : 5 ≤ p := (hP_spec p hp).2.1
      have hpL : L + 1 ≤ p := (Finset.mem_filter.mp hp).2
      have hp_ge : (1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ) ≤ (p : ℝ) := by
        have hpLr : (L : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpL
        linarith
      have h2sub : (p : ℝ) ≤ 2 * ((p - 2 : ℕ) : ℝ) := by
        have : p ≤ 2 * (p - 2) := by omega
        exact_mod_cast this
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hexp : 1 + 1 + (n - 4) = n - 2 := by omega
      have hpr : (1 / 2 : ℝ) * (p : ℝ) ^ (n - 2) ≤ ((p * (p - 2) * p ^ (n - 4) : ℕ) : ℝ) := by
        push_cast
        have hpow_eq : (p : ℝ) ^ (n - 2) = (p : ℝ) * (p : ℝ) * (p : ℝ) ^ (n - 4) := by
          rw [← hexp, pow_add, pow_add, pow_one]
        rw [hpow_eq]
        have hpow0 : (0 : ℝ) ≤ (p : ℝ) ^ (n - 4) := by positivity
        have hsq : (1 / 2 : ℝ) * ((p : ℝ) * (p : ℝ)) ≤ (p : ℝ) * ((p - 2 : ℕ) : ℝ) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right hsq hpow0
        linarith
      have hmono : ((1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ)) ^ (n - 2) ≤ (p : ℝ) ^ (n - 2) :=
        pow_le_pow_left₀ (by positivity) hp_ge (n - 2)
      linarith
    have hsum_ge :
        (P.card : ℝ) * ((1 / 2 : ℝ) * ((1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ)) ^ (n - 2)) ≤
          ∑ p ∈ P, ((p * (p - 2) * p ^ (n - 4) : ℕ) : ℝ) := by
      calc (P.card : ℝ) * ((1 / 2 : ℝ) * ((1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ)) ^ (n - 2))
          = ∑ _p ∈ P, ((1 / 2 : ℝ) * ((1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ)) ^ (n - 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ P, ((p * (p - 2) * p ^ (n - 4) : ℕ) : ℝ) := Finset.sum_le_sum hterm
    have hcalc :
        cn * ((Q : ℝ) / Real.log (Q : ℝ)) ^ (n - 1) ≤
          (P.card : ℝ) * ((1 / 2 : ℝ) * ((1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ)) ^ (n - 2)) := by
      have hfactor :
          cn * ((Q : ℝ) / Real.log (Q : ℝ)) ^ (n - 1) =
            ((1 / 8 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ)) *
              ((1 / 2 : ℝ) * ((1 / 4 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ)) ^ (n - 2)) := by
        dsimp [cn]
        have hexp : n - 1 = (n - 2) + 1 := by omega
        simp_rw [mul_div_assoc]
        rw [hexp, pow_succ, mul_pow]
        ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_right hP_card_real (by positivity)
    exact hcalc.trans (hsum_ge.trans hnat_r)
  have hup : (rationalCount (graph (openDomain (m + m)) (quadMap m)) Q δ : ℝ) ≤
      C * (δ ^ 2 * (Q : ℝ) ^ (n + 1) + (Q : ℝ) ^ ((n : ℝ) + 1 - e)) :=
    hbound Q δ hQ1 hδ0 hδ1
  have hterm1 : δ ^ 2 * (Q : ℝ) ^ (n + 1) ≤ (Q : ℝ) ^ (((n - 1 : ℕ) : ℝ) - η) := by
    have hle1 : δ ^ 2 * (Q : ℝ) ^ (n + 1) ≤ 1 := by
      dsimp [δ]
      rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      rw [← pow_mul]
      exact pow_le_pow_right₀ hQge1 (by omega)
    have hexp0 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) - η := by
      have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
      linarith
    calc δ ^ 2 * (Q : ℝ) ^ (n + 1) ≤ 1 := hle1
      _ = (Q : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (Q : ℝ) ^ (((n - 1 : ℕ) : ℝ) - η) := Real.rpow_le_rpow_of_exponent_le hQge1 hexp0
  have hterm2 : (Q : ℝ) ^ ((n : ℝ) + 1 - e) ≤ (Q : ℝ) ^ (((n - 1 : ℕ) : ℝ) - η) := by
    refine Real.rpow_le_rpow_of_exponent_le hQge1 ?_
    have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith
  have hcomb : cn * ((Q : ℝ) / Real.log (Q : ℝ)) ^ (n - 1) ≤
      2 * C * (Q : ℝ) ^ (((n - 1 : ℕ) : ℝ) - η) := by
    have hsum : δ ^ 2 * (Q : ℝ) ^ (n + 1) + (Q : ℝ) ^ ((n : ℝ) + 1 - e) ≤
        2 * (Q : ℝ) ^ (((n - 1 : ℕ) : ℝ) - η) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hC.le
    linarith
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hlogQ_pos _)] at hcomb
  have hQpow_split : (Q : ℝ) ^ (n - 1) = (Q : ℝ) ^ η * (Q : ℝ) ^ (((n - 1 : ℕ) : ℝ) - η) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hQpos]
    congr 1
    ring
  rw [hQpow_split] at hcomb
  have hpos_r : 0 < (Q : ℝ) ^ (((n - 1 : ℕ) : ℝ) - η) := Real.rpow_pos_of_pos hQpos _
  have hcancel : cn * (Q : ℝ) ^ η ≤ 2 * C * (Real.log (Q : ℝ)) ^ (n - 1) := by
    have hcomb' : (cn * (Q : ℝ) ^ η) * (Q : ℝ) ^ (((n - 1 : ℕ) : ℝ) - η) ≤
        (2 * C * (Real.log (Q : ℝ)) ^ (n - 1)) * (Q : ℝ) ^ (((n - 1 : ℕ) : ℝ) - η) := by
      linarith
    exact le_of_mul_le_mul_right hcomb' hpos_r
  have hcontra : 2 * C * (Real.log (Q : ℝ)) ^ (n - 1) ≤ (cn / 2) * (Q : ℝ) ^ η := by
    have h1 := mul_le_mul_of_nonneg_left hQpow (by positivity : (0 : ℝ) ≤ 2 * C)
    have h2eq : 2 * C * (cn / (4 * C) * (Q : ℝ) ^ η) = (cn / 2) * (Q : ℝ) ^ η := by
      field_simp [hC.ne']
      ring
    linarith
  have hQη_pos : 0 < (Q : ℝ) ^ η := Real.rpow_pos_of_pos hQpos _
  nlinarith

end OMA.Proof_arxiv_2512_23204_R1_H1

theorem OMA.solution : OMA.R_arxiv_2512_23204_R1.H1 := by
  intro n hn heven e he
  by_contra hle
  have hgt : 2 < e := lt_of_not_ge hle
  rcases heven with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by omega
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · exact OMA.Proof_arxiv_2512_23204_R1_H1.not_admissible_two hgt he
  · exact OMA.Proof_arxiv_2512_23204_R1_H1.not_admissible_ge_four hm2 hgt he
