import OMAReductions.R_arxiv_2208_00577_R1

-- Credit: @dynamicwebpaige

/-!
# Explicit fiber bijection proof of `OMA.R_arxiv_2208_00577_R1.H1`

Proof of `OMA.R_arxiv_2208_00577_R1.H1`: for every `2 ≤ r` coprime to `3`, the rational
q,t-Catalan polynomial for `(r, 3)` decomposes as the sum of symmetric strings indexed by the
maximal Dyck paths in `maximalPaths r 3`.

Outline:
1. For `s = 3`, every Dyck path is determined by its first two entries `(a, b)`, and `degree x`
   reduces to the single `(i, j) = (1, 1)` term: `min a (k - b)` when `b ≤ k`, and `b - k - 1`
   when `k + 1 ≤ b`, where `k = r / 3`.
2. Split into the two coprime residue classes `r = 3 * k + 1` and `r = 3 * k + 2`.
3. In each class, `maximalPaths r 3` bijects with `m ∈ Finset.Icc 0 k`, and partitioning
   `paths r 3` by `m = k - degree x` yields exact fibers on which `area` maps bijectively onto
   the symmetric string interval of the `m`-th maximal path, with an explicit three-branch
   inverse `invMod1` / `invMod2`.
-/

open OMA.S_arxiv_2208_00577 OMA.R_arxiv_2208_00577_R1
open scoped BigOperators

private def mkStep3 (r a b : ℕ) (ha : a ≤ r) (hab : a + b ≤ r) : Steps r 3 :=
  fun i =>
    if i.val = 0 then ⟨a, by omega⟩
    else if i.val = 1 then ⟨b, by omega⟩
    else ⟨r - a - b, by omega⟩

private lemma mkStep3_zero (r a b : ℕ) (ha : a ≤ r) (hab : a + b ≤ r) :
    (mkStep3 r a b ha hab 0).val = a := by
  simp [mkStep3]

private lemma mkStep3_one (r a b : ℕ) (ha : a ≤ r) (hab : a + b ≤ r) :
    (mkStep3 r a b ha hab 1).val = b := by
  simp [mkStep3]

private lemma mkStep3_two (r a b : ℕ) (ha : a ≤ r) (hab : a + b ≤ r) :
    (mkStep3 r a b ha hab 2).val = r - a - b := by
  simp [mkStep3]

private lemma steps3_ext_of_sum {r : ℕ} {x y : Steps r 3}
    (hx : (x 0).val + (x 1).val + (x 2).val = r)
    (hy : (y 0).val + (y 1).val + (y 2).val = r)
    (h0 : (x 0).val = (y 0).val) (h1 : (x 1).val = (y 1).val) : x = y := by
  have h2 : (x 2).val = (y 2).val := by omega
  funext i
  fin_cases i
  · exact Fin.ext h0
  · exact Fin.ext h1
  · exact Fin.ext h2

private lemma heightThrough_three_zero {r : ℕ} (x : Steps r 3) :
    heightThrough x 0 = (x 0).val := by
  simp [heightThrough]

private lemma heightThrough_three_one {r : ℕ} (x : Steps r 3) :
    heightThrough x 1 = (x 0).val + (x 1).val := by
  simp [heightThrough, Fin.sum_univ_three, Fin.le_iff_val_le_val]

private lemma triangleCells_three_mod1 (k : ℕ) : triangleCells (3 * k + 1) 3 = 3 * k := by
  simp [triangleCells, Fin.sum_univ_three]
  omega

private lemma triangleCells_three_mod2 (k : ℕ) : triangleCells (3 * k + 2) 3 = 3 * k + 1 := by
  simp [triangleCells, Fin.sum_univ_three]
  omega

private lemma area_three {r : ℕ} (x : Steps r 3) :
    area x = triangleCells r 3 - (2 * (x 0).val + (x 1).val) := by
  simp only [area, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  congr 1
  omega

private lemma scaledExcess_three_one {r : ℕ} (x : Steps r 3) :
    scaledExcess x 1 1 = 3 * ((x 1).val : ℤ) - (r : ℤ) := by
  simp only [scaledExcess, Fin.sum_univ_three, Fin.le_iff_val_le_val, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  norm_num

private lemma degree_three {r : ℕ} (x : Steps r 3) :
    degree x =
      min (if (3 : ℤ) * ((x 1).val : ℤ) - (r : ℤ) < 0 then (x 0).val else (x 1).val)
        (((3 : ℤ) * ((x 1).val : ℤ) - (r : ℤ)).natAbs / 3) := by
  unfold degree
  rw [Finset.sum_eq_single (1 : Fin 3)]
  · rw [Finset.sum_eq_single (1 : Fin 3)]
    · have hcond : 0 < (1 : Fin 3).val ∧ (1 : Fin 3) ≤ 1 ∧ (1 : Fin 3).val + 1 < 3 := by
        decide
      rw [if_pos hcond, scaledExcess_three_one]
      rfl
    · intro j _ hj
      split_ifs with h
      · exfalso
        have hij : (1 : Fin 3).val ≤ j.val := h.2.1
        have hlt : j.val + 1 < 3 := h.2.2
        exact hj (Fin.ext (by simp only [Fin.val_one]; omega))
      · rfl
    · intro h1
      exact absurd (Finset.mem_univ (1 : Fin 3)) h1
  · intro i _ hi
    refine Finset.sum_eq_zero (fun j _ => ?_)
    split_ifs with h
    · exfalso
      have h0 : 0 < i.val := h.1
      have hij : i.val ≤ j.val := h.2.1
      have hlt : j.val + 1 < 3 := h.2.2
      exact hi (Fin.ext (by simp only [Fin.val_one]; omega))
    · rfl
  · intro h1
    exact absurd (Finset.mem_univ (1 : Fin 3)) h1

private lemma degree_three_eq {r k : ℕ} (hlo : 3 * k < r) (hhi : r < 3 * (k + 1))
    (x : Steps r 3) :
    degree x =
      if (x 1).val ≤ k then min (x 0).val (k - (x 1).val) else (x 1).val - k - 1 := by
  rw [degree_three]
  by_cases hb : (x 1).val ≤ k
  · rw [if_pos hb]
    have hneg : (3 : ℤ) * ((x 1).val : ℤ) - (r : ℤ) < 0 := by omega
    rw [if_pos hneg]
    have hsub : (3 : ℤ) * ((x 1).val : ℤ) - (r : ℤ) = -(((r - 3 * (x 1).val : ℕ) : ℤ)) := by
      omega
    rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
    have hdiv : (r - 3 * (x 1).val) / 3 = k - (x 1).val := by omega
    rw [hdiv]
  · rw [if_neg hb]
    have hnonneg : ¬ ((3 : ℤ) * ((x 1).val : ℤ) - (r : ℤ) < 0) := by omega
    rw [if_neg hnonneg]
    have hsub : (3 : ℤ) * ((x 1).val : ℤ) - (r : ℤ) = (((3 * (x 1).val - r : ℕ) : ℤ)) := by
      omega
    rw [hsub, Int.natAbs_natCast]
    have hdiv : (3 * (x 1).val - r) / 3 = (x 1).val - k - 1 := by omega
    rw [hdiv]
    omega

/-! ### Case 1: `r = 3 * k + 1` -/

private lemma isDyck_mod1_iff (k : ℕ) (x : Steps (3 * k + 1) 3) :
    IsDyck x ↔
      (x 0).val + (x 1).val + (x 2).val = 3 * k + 1 ∧
        (x 0).val ≤ k ∧ (x 0).val + (x 1).val ≤ 2 * k := by
  constructor
  · intro ⟨hsum, hlt⟩
    rw [Fin.sum_univ_three] at hsum
    have h0 := hlt 0 (by decide)
    have h1 := hlt 1 (by decide)
    rw [heightThrough_three_zero] at h0
    rw [heightThrough_three_one] at h1
    simp only [Fin.val_zero, Fin.val_one] at h0 h1
    exact ⟨hsum, by omega, by omega⟩
  · intro ⟨hsum, ha, hab⟩
    refine ⟨?_, ?_⟩
    · rw [Fin.sum_univ_three]
      exact hsum
    · intro i hi
      rcases (by omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
      · have heq0 : i = 0 := Fin.ext hi0
        subst heq0
        rw [heightThrough_three_zero]
        simp only [Fin.val_zero]
        omega
      · have heq1 : i = 1 := Fin.ext hi1
        subst heq1
        rw [heightThrough_three_one]
        simp only [Fin.val_one]
        omega

private lemma isMaximal_mod1_iff (k : ℕ) (x : Steps (3 * k + 1) 3) :
    IsMaximal x ↔ (x 0).val = k := by
  constructor
  · rintro ⟨i, hi, heq⟩
    rcases (by omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
    · have heq0 : i = 0 := Fin.ext hi0
      subst heq0
      rw [heightThrough_three_zero] at heq
      simp only [Fin.val_zero] at heq
      omega
    · have heq1 : i = 1 := Fin.ext hi1
      subst heq1
      rw [heightThrough_three_one] at heq
      simp only [Fin.val_one] at heq
      omega
  · intro h0
    refine ⟨0, by decide, ?_⟩
    rw [heightThrough_three_zero]
    simp only [Fin.val_zero]
    omega

private lemma degree_le_mod1 {k : ℕ} {x : Steps (3 * k + 1) 3} (hx : IsDyck x) :
    degree x ≤ k := by
  have hx' := (isDyck_mod1_iff k x).mp hx
  rw [degree_three_eq (k := k) (by omega) (by omega) x]
  split_ifs <;> omega

private lemma dinv_mod1 {k m : ℕ} {x : Steps (3 * k + 1) 3} (hm : m ≤ k)
    (hdeg : degree x = k - m) :
    dinv x = 2 * k + m - area x := by
  rw [dinv, triangleCells_three_mod1, hdeg]
  omega

private lemma area_mem_Icc_mod1 {k m : ℕ} {x : Steps (3 * k + 1) 3}
    (hm : m ≤ k) (hx : IsDyck x) (hdeg : degree x = k - m) :
    k - m ≤ area x ∧ area x ≤ k + 2 * m := by
  have hx' := (isDyck_mod1_iff k x).mp hx
  rw [degree_three_eq (k := k) (by omega) (by omega) x] at hdeg
  rw [area_three, triangleCells_three_mod1]
  by_cases hb : (x 1).val ≤ k
  · rw [if_pos hb] at hdeg
    omega
  · rw [if_neg hb] at hdeg
    omega

private def invMod1 (k m u : ℕ) (hm : m ≤ k) (hu1 : k - m ≤ u) (hu2 : u ≤ k + 2 * m) :
    Steps (3 * k + 1) 3 :=
  if _h1 : k + m ≤ u then
    mkStep3 (3 * k + 1) (k - m) (k + 2 * m - u) (by omega) (by omega)
  else if _h2 : (u - (k - m)) % 2 = 0 then
    mkStep3 (3 * k + 1) ((3 * k - m - u) / 2) m (by omega) (by omega)
  else
    mkStep3 (3 * k + 1) ((k + m - 1 - u) / 2) (2 * k - m + 1) (by omega) (by omega)

private lemma invMod1_isDyck (k m u : ℕ) (hm : m ≤ k) (hu1 : k - m ≤ u) (hu2 : u ≤ k + 2 * m) :
    IsDyck (invMod1 k m u hm hu1 hu2) := by
  rw [isDyck_mod1_iff]
  unfold invMod1
  split_ifs with h1 h2
  · rw [mkStep3_zero, mkStep3_one, mkStep3_two]; omega
  · rw [mkStep3_zero, mkStep3_one, mkStep3_two]; omega
  · rw [mkStep3_zero, mkStep3_one, mkStep3_two]; omega

private lemma invMod1_degree (k m u : ℕ) (hm : m ≤ k) (hu1 : k - m ≤ u) (hu2 : u ≤ k + 2 * m) :
    degree (invMod1 k m u hm hu1 hu2) = k - m := by
  unfold invMod1
  split_ifs with h1 h2
  · rw [degree_three_eq (k := k) (by omega) (by omega), mkStep3_zero, mkStep3_one,
      if_pos (by omega)]
    omega
  · rw [degree_three_eq (k := k) (by omega) (by omega), mkStep3_zero, mkStep3_one,
      if_pos (by omega)]
    omega
  · rw [degree_three_eq (k := k) (by omega) (by omega), mkStep3_one, if_neg (by omega)]
    omega

private lemma invMod1_area (k m u : ℕ) (hm : m ≤ k) (hu1 : k - m ≤ u) (hu2 : u ≤ k + 2 * m) :
    area (invMod1 k m u hm hu1 hu2) = u := by
  rw [area_three, triangleCells_three_mod1]
  unfold invMod1
  split_ifs with h1 h2
  · rw [mkStep3_zero, mkStep3_one]; omega
  · rw [mkStep3_zero, mkStep3_one]; omega
  · rw [mkStep3_zero, mkStep3_one]; omega

private lemma invMod1_left_inv {k m : ℕ} {x : Steps (3 * k + 1) 3}
    (hm : m ≤ k) (hx : IsDyck x) (hdeg : degree x = k - m)
    (hu1 : k - m ≤ area x) (hu2 : area x ≤ k + 2 * m) :
    invMod1 k m (area x) hm hu1 hu2 = x := by
  have hx' := (isDyck_mod1_iff k x).mp hx
  have hinv := (isDyck_mod1_iff k _).mp (invMod1_isDyck k m (area x) hm hu1 hu2)
  have harea : area x = 3 * k - (2 * (x 0).val + (x 1).val) := by
    rw [area_three, triangleCells_three_mod1]
  rw [degree_three_eq (k := k) (by omega) (by omega) x] at hdeg
  refine steps3_ext_of_sum hinv.1 hx'.1 ?_ ?_
  · unfold invMod1
    by_cases hb : (x 1).val ≤ k
    · rw [if_pos hb] at hdeg
      by_cases ha : (x 0).val = k - m
      · have h1 : k + m ≤ area x := by omega
        rw [dif_pos h1, mkStep3_zero]; omega
      · have h1 : ¬ (k + m ≤ area x) := by omega
        have h2 : (area x - (k - m)) % 2 = 0 := by omega
        rw [dif_neg h1, dif_pos h2, mkStep3_zero]; omega
    · rw [if_neg hb] at hdeg
      have h1 : ¬ (k + m ≤ area x) := by omega
      have h2 : ¬ ((area x - (k - m)) % 2 = 0) := by omega
      rw [dif_neg h1, dif_neg h2, mkStep3_zero]; omega
  · unfold invMod1
    by_cases hb : (x 1).val ≤ k
    · rw [if_pos hb] at hdeg
      by_cases ha : (x 0).val = k - m
      · have h1 : k + m ≤ area x := by omega
        rw [dif_pos h1, mkStep3_one]; omega
      · have h1 : ¬ (k + m ≤ area x) := by omega
        have h2 : (area x - (k - m)) % 2 = 0 := by omega
        rw [dif_neg h1, dif_pos h2, mkStep3_one]; omega
    · rw [if_neg hb] at hdeg
      have h1 : ¬ (k + m ≤ area x) := by omega
      have h2 : ¬ ((area x - (k - m)) % 2 = 0) := by omega
      rw [dif_neg h1, dif_neg h2, mkStep3_one]; omega

private lemma case_mod1 (k : ℕ) :
    (∑ x ∈ paths (3 * k + 1) 3, qtMonomial (area x) (dinv x)) =
      ∑ x ∈ maximalPaths (3 * k + 1) 3, symString (area x) (dinv x) := by
  classical
  have hrhs :
      (∑ x ∈ maximalPaths (3 * k + 1) 3, symString (area x) (dinv x)) =
        ∑ m ∈ Finset.Icc 0 k,
          ∑ u ∈ Finset.Icc (k - m) (k + 2 * m), qtMonomial u (2 * k + m - u) := by
    refine Finset.sum_bij (fun x _ => (x 1).val) ?_ ?_ ?_ ?_
    · intro x hx
      have hdx : IsDyck x := by
        unfold maximalPaths paths at hx
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hmx : IsMaximal x := by
        unfold maximalPaths at hx
        exact (Finset.mem_filter.mp hx).2
      have h1 := (isDyck_mod1_iff k x).mp hdx
      have h2 := (isMaximal_mod1_iff k x).mp hmx
      simp only [Finset.mem_Icc]
      omega
    · intro x hx y hy hxy
      have hdx : IsDyck x := by
        unfold maximalPaths paths at hx
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hmx : IsMaximal x := by
        unfold maximalPaths at hx
        exact (Finset.mem_filter.mp hx).2
      have hdy : IsDyck y := by
        unfold maximalPaths paths at hy
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      have hmy : IsMaximal y := by
        unfold maximalPaths at hy
        exact (Finset.mem_filter.mp hy).2
      have hx1 := (isDyck_mod1_iff k x).mp hdx
      have hx2 := (isMaximal_mod1_iff k x).mp hmx
      have hy1 := (isDyck_mod1_iff k y).mp hdy
      have hy2 := (isMaximal_mod1_iff k y).mp hmy
      exact steps3_ext_of_sum hx1.1 hy1.1 (by omega) hxy
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      let xm : Steps (3 * k + 1) 3 := mkStep3 (3 * k + 1) k m (by omega) (by omega)
      refine ⟨xm, ?_, mkStep3_one _ _ _ _ _⟩
      unfold maximalPaths paths
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isDyck_mod1_iff,
        isMaximal_mod1_iff, xm, mkStep3_zero, mkStep3_one, mkStep3_two]
      exact ⟨⟨by omega, by omega, by omega⟩, trivial⟩
    · intro x hx
      have hdx : IsDyck x := by
        unfold maximalPaths paths at hx
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hmx : IsMaximal x := by
        unfold maximalPaths at hx
        exact (Finset.mem_filter.mp hx).2
      have hx1 := (isDyck_mod1_iff k x).mp hdx
      have hx2 := (isMaximal_mod1_iff k x).mp hmx
      have harea : area x = k - (x 1).val := by
        rw [area_three, triangleCells_three_mod1]; omega
      have hdeg : degree x = k - (x 1).val := by
        rw [degree_three_eq (k := k) (by omega) (by omega) x]
        rw [if_pos (by omega)]; omega
      have hdinv : dinv x = k + 2 * (x 1).val := by
        rw [dinv, triangleCells_three_mod1, hdeg, harea]; omega
      rw [harea, hdinv, symString, if_pos (by omega)]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      congr 1
      omega
  rw [hrhs]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => k - degree x) (t := Finset.Icc 0 k)]
  · refine Finset.sum_congr rfl (fun m hm => ?_)
    simp only [Finset.mem_Icc] at hm
    refine Finset.sum_bij (fun x _ => area x) ?_ ?_ ?_ ?_
    · intro x hx
      have hx_mem := Finset.mem_filter.mp hx
      have hdx : IsDyck x := by
        unfold paths at hx_mem
        exact (Finset.mem_filter.mp hx_mem.1).2
      have hle := degree_le_mod1 hdx
      have hdeg : degree x = k - m := by omega
      have hIcc := area_mem_Icc_mod1 hm.2 hdx hdeg
      simp only [Finset.mem_Icc]
      exact hIcc
    · intro x hx y hy hxy
      have hx_mem := Finset.mem_filter.mp hx
      have hy_mem := Finset.mem_filter.mp hy
      have hdx : IsDyck x := by
        unfold paths at hx_mem
        exact (Finset.mem_filter.mp hx_mem.1).2
      have hdy : IsDyck y := by
        unfold paths at hy_mem
        exact (Finset.mem_filter.mp hy_mem.1).2
      have hlex := degree_le_mod1 hdx
      have hley := degree_le_mod1 hdy
      have hdegx : degree x = k - m := by omega
      have hdegy : degree y = k - m := by omega
      have hIccx := area_mem_Icc_mod1 hm.2 hdx hdegx
      have hIccy := area_mem_Icc_mod1 hm.2 hdy hdegy
      calc
        x = invMod1 k m (area x) hm.2 hIccx.1 hIccx.2 :=
          (invMod1_left_inv hm.2 hdx hdegx hIccx.1 hIccx.2).symm
        _ = invMod1 k m (area y) hm.2 hIccy.1 hIccy.2 := by
          congr 1
        _ = y := invMod1_left_inv hm.2 hdy hdegy hIccy.1 hIccy.2
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      refine ⟨invMod1 k m u hm.2 hu.1 hu.2, ?_, invMod1_area k m u hm.2 hu.1 hu.2⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · unfold paths
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, invMod1_isDyck k m u hm.2 hu.1 hu.2⟩
      · rw [invMod1_degree k m u hm.2 hu.1 hu.2]
        omega
    · intro x hx
      have hx_mem := Finset.mem_filter.mp hx
      have hdx : IsDyck x := by
        unfold paths at hx_mem
        exact (Finset.mem_filter.mp hx_mem.1).2
      have hle := degree_le_mod1 hdx
      have hdeg : degree x = k - m := by omega
      rw [dinv_mod1 hm.2 hdeg]
  · intro x hx
    have hdx : IsDyck x := by
      unfold paths at hx
      exact (Finset.mem_filter.mp hx).2
    have hle := degree_le_mod1 hdx
    simp only [Finset.mem_Icc]
    omega

/-! ### Case 2: `r = 3 * k + 2` -/

private lemma isDyck_mod2_iff (k : ℕ) (x : Steps (3 * k + 2) 3) :
    IsDyck x ↔
      (x 0).val + (x 1).val + (x 2).val = 3 * k + 2 ∧
        (x 0).val ≤ k ∧ (x 0).val + (x 1).val ≤ 2 * k + 1 := by
  constructor
  · intro ⟨hsum, hlt⟩
    rw [Fin.sum_univ_three] at hsum
    have h0 := hlt 0 (by decide)
    have h1 := hlt 1 (by decide)
    rw [heightThrough_three_zero] at h0
    rw [heightThrough_three_one] at h1
    simp only [Fin.val_zero, Fin.val_one] at h0 h1
    exact ⟨hsum, by omega, by omega⟩
  · intro ⟨hsum, ha, hab⟩
    refine ⟨?_, ?_⟩
    · rw [Fin.sum_univ_three]
      exact hsum
    · intro i hi
      rcases (by omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
      · have heq0 : i = 0 := Fin.ext hi0
        subst heq0
        rw [heightThrough_three_zero]
        simp only [Fin.val_zero]
        omega
      · have heq1 : i = 1 := Fin.ext hi1
        subst heq1
        rw [heightThrough_three_one]
        simp only [Fin.val_one]
        omega

private lemma isMaximal_mod2_iff (k : ℕ) (x : Steps (3 * k + 2) 3) :
    IsMaximal x ↔ (x 0).val + (x 1).val = 2 * k + 1 := by
  constructor
  · rintro ⟨i, hi, heq⟩
    rcases (by omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
    · have heq0 : i = 0 := Fin.ext hi0
      subst heq0
      rw [heightThrough_three_zero] at heq
      simp only [Fin.val_zero] at heq
      omega
    · have heq1 : i = 1 := Fin.ext hi1
      subst heq1
      rw [heightThrough_three_one] at heq
      simp only [Fin.val_one] at heq
      omega
  · intro h01
    refine ⟨1, by decide, ?_⟩
    rw [heightThrough_three_one]
    simp only [Fin.val_one]
    omega

private lemma degree_le_mod2 {k : ℕ} {x : Steps (3 * k + 2) 3} (hx : IsDyck x) :
    degree x ≤ k := by
  have hx' := (isDyck_mod2_iff k x).mp hx
  rw [degree_three_eq (k := k) (by omega) (by omega) x]
  split_ifs <;> omega

private lemma dinv_mod2 {k m : ℕ} {x : Steps (3 * k + 2) 3} (hm : m ≤ k)
    (hdeg : degree x = k - m) :
    dinv x = 2 * k + 1 + m - area x := by
  rw [dinv, triangleCells_three_mod2, hdeg]
  omega

private lemma area_mem_Icc_mod2 {k m : ℕ} {x : Steps (3 * k + 2) 3}
    (hm : m ≤ k) (hx : IsDyck x) (hdeg : degree x = k - m) :
    k - m ≤ area x ∧ area x ≤ k + 1 + 2 * m := by
  have hx' := (isDyck_mod2_iff k x).mp hx
  rw [degree_three_eq (k := k) (by omega) (by omega) x] at hdeg
  rw [area_three, triangleCells_three_mod2]
  by_cases hb : (x 1).val ≤ k
  · rw [if_pos hb] at hdeg
    omega
  · rw [if_neg hb] at hdeg
    omega

private def invMod2 (k m u : ℕ) (hm : m ≤ k) (hu1 : k - m ≤ u) (hu2 : u ≤ k + 1 + 2 * m) :
    Steps (3 * k + 2) 3 :=
  if _h1 : k + 1 + m ≤ u then
    mkStep3 (3 * k + 2) (k - m) (k + 1 + 2 * m - u) (by omega) (by omega)
  else if _h2 : (u - (k - m)) % 2 = 0 then
    mkStep3 (3 * k + 2) ((k + m - u) / 2) (2 * k + 1 - m) (by omega) (by omega)
  else
    mkStep3 (3 * k + 2) ((3 * k + 1 - m - u) / 2) m (by omega) (by omega)

private lemma invMod2_isDyck (k m u : ℕ) (hm : m ≤ k) (hu1 : k - m ≤ u)
    (hu2 : u ≤ k + 1 + 2 * m) :
    IsDyck (invMod2 k m u hm hu1 hu2) := by
  rw [isDyck_mod2_iff]
  unfold invMod2
  split_ifs with h1 h2
  · rw [mkStep3_zero, mkStep3_one, mkStep3_two]; omega
  · rw [mkStep3_zero, mkStep3_one, mkStep3_two]; omega
  · rw [mkStep3_zero, mkStep3_one, mkStep3_two]; omega

private lemma invMod2_degree (k m u : ℕ) (hm : m ≤ k) (hu1 : k - m ≤ u)
    (hu2 : u ≤ k + 1 + 2 * m) :
    degree (invMod2 k m u hm hu1 hu2) = k - m := by
  unfold invMod2
  split_ifs with h1 h2
  · rw [degree_three_eq (k := k) (by omega) (by omega), mkStep3_zero, mkStep3_one,
      if_pos (by omega)]
    omega
  · rw [degree_three_eq (k := k) (by omega) (by omega), mkStep3_one, if_neg (by omega)]
    omega
  · rw [degree_three_eq (k := k) (by omega) (by omega), mkStep3_zero, mkStep3_one,
      if_pos (by omega)]
    omega

private lemma invMod2_area (k m u : ℕ) (hm : m ≤ k) (hu1 : k - m ≤ u)
    (hu2 : u ≤ k + 1 + 2 * m) :
    area (invMod2 k m u hm hu1 hu2) = u := by
  rw [area_three, triangleCells_three_mod2]
  unfold invMod2
  split_ifs with h1 h2
  · rw [mkStep3_zero, mkStep3_one]; omega
  · rw [mkStep3_zero, mkStep3_one]; omega
  · rw [mkStep3_zero, mkStep3_one]; omega

private lemma invMod2_left_inv {k m : ℕ} {x : Steps (3 * k + 2) 3}
    (hm : m ≤ k) (hx : IsDyck x) (hdeg : degree x = k - m)
    (hu1 : k - m ≤ area x) (hu2 : area x ≤ k + 1 + 2 * m) :
    invMod2 k m (area x) hm hu1 hu2 = x := by
  have hx' := (isDyck_mod2_iff k x).mp hx
  have hinv := (isDyck_mod2_iff k _).mp (invMod2_isDyck k m (area x) hm hu1 hu2)
  have harea : area x = 3 * k + 1 - (2 * (x 0).val + (x 1).val) := by
    rw [area_three, triangleCells_three_mod2]
  rw [degree_three_eq (k := k) (by omega) (by omega) x] at hdeg
  refine steps3_ext_of_sum hinv.1 hx'.1 ?_ ?_
  · unfold invMod2
    by_cases hb : (x 1).val ≤ k
    · rw [if_pos hb] at hdeg
      by_cases ha : (x 0).val = k - m
      · have h1 : k + 1 + m ≤ area x := by omega
        rw [dif_pos h1, mkStep3_zero]; omega
      · have h1 : ¬ (k + 1 + m ≤ area x) := by omega
        have h2 : ¬ ((area x - (k - m)) % 2 = 0) := by omega
        rw [dif_neg h1, dif_neg h2, mkStep3_zero]; omega
    · rw [if_neg hb] at hdeg
      have h1 : ¬ (k + 1 + m ≤ area x) := by omega
      have h2 : (area x - (k - m)) % 2 = 0 := by omega
      rw [dif_neg h1, dif_pos h2, mkStep3_zero]; omega
  · unfold invMod2
    by_cases hb : (x 1).val ≤ k
    · rw [if_pos hb] at hdeg
      by_cases ha : (x 0).val = k - m
      · have h1 : k + 1 + m ≤ area x := by omega
        rw [dif_pos h1, mkStep3_one]; omega
      · have h1 : ¬ (k + 1 + m ≤ area x) := by omega
        have h2 : ¬ ((area x - (k - m)) % 2 = 0) := by omega
        rw [dif_neg h1, dif_neg h2, mkStep3_one]; omega
    · rw [if_neg hb] at hdeg
      have h1 : ¬ (k + 1 + m ≤ area x) := by omega
      have h2 : (area x - (k - m)) % 2 = 0 := by omega
      rw [dif_neg h1, dif_pos h2, mkStep3_one]; omega

private lemma case_mod2 (k : ℕ) :
    (∑ x ∈ paths (3 * k + 2) 3, qtMonomial (area x) (dinv x)) =
      ∑ x ∈ maximalPaths (3 * k + 2) 3, symString (area x) (dinv x) := by
  classical
  have hrhs :
      (∑ x ∈ maximalPaths (3 * k + 2) 3, symString (area x) (dinv x)) =
        ∑ m ∈ Finset.Icc 0 k,
          ∑ u ∈ Finset.Icc (k - m) (k + 1 + 2 * m), qtMonomial u (2 * k + 1 + m - u) := by
    refine Finset.sum_bij (fun x _ => (x 0).val) ?_ ?_ ?_ ?_
    · intro x hx
      have hdx : IsDyck x := by
        unfold maximalPaths paths at hx
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have h1 := (isDyck_mod2_iff k x).mp hdx
      simp only [Finset.mem_Icc]
      omega
    · intro x hx y hy hxy
      have hdx : IsDyck x := by
        unfold maximalPaths paths at hx
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hmx : IsMaximal x := by
        unfold maximalPaths at hx
        exact (Finset.mem_filter.mp hx).2
      have hdy : IsDyck y := by
        unfold maximalPaths paths at hy
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      have hmy : IsMaximal y := by
        unfold maximalPaths at hy
        exact (Finset.mem_filter.mp hy).2
      have hx1 := (isDyck_mod2_iff k x).mp hdx
      have hx2 := (isMaximal_mod2_iff k x).mp hmx
      have hy1 := (isDyck_mod2_iff k y).mp hdy
      have hy2 := (isMaximal_mod2_iff k y).mp hmy
      exact steps3_ext_of_sum hx1.1 hy1.1 hxy (by omega)
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      let xm : Steps (3 * k + 2) 3 :=
        mkStep3 (3 * k + 2) m (2 * k + 1 - m) (by omega) (by omega)
      refine ⟨xm, ?_, mkStep3_zero _ _ _ _ _⟩
      unfold maximalPaths paths
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isDyck_mod2_iff,
        isMaximal_mod2_iff, xm, mkStep3_zero, mkStep3_one, mkStep3_two]
      exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    · intro x hx
      have hdx : IsDyck x := by
        unfold maximalPaths paths at hx
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hmx : IsMaximal x := by
        unfold maximalPaths at hx
        exact (Finset.mem_filter.mp hx).2
      have hx1 := (isDyck_mod2_iff k x).mp hdx
      have hx2 := (isMaximal_mod2_iff k x).mp hmx
      have harea : area x = k - (x 0).val := by
        rw [area_three, triangleCells_three_mod2]; omega
      have hdeg : degree x = k - (x 0).val := by
        rw [degree_three_eq (k := k) (by omega) (by omega) x]
        rw [if_neg (by omega)]; omega
      have hdinv : dinv x = k + 1 + 2 * (x 0).val := by
        rw [dinv, triangleCells_three_mod2, hdeg, harea]; omega
      rw [harea, hdinv, symString, if_pos (by omega)]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      congr 1
      omega
  rw [hrhs]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => k - degree x) (t := Finset.Icc 0 k)]
  · refine Finset.sum_congr rfl (fun m hm => ?_)
    simp only [Finset.mem_Icc] at hm
    refine Finset.sum_bij (fun x _ => area x) ?_ ?_ ?_ ?_
    · intro x hx
      have hx_mem := Finset.mem_filter.mp hx
      have hdx : IsDyck x := by
        unfold paths at hx_mem
        exact (Finset.mem_filter.mp hx_mem.1).2
      have hle := degree_le_mod2 hdx
      have hdeg : degree x = k - m := by omega
      have hIcc := area_mem_Icc_mod2 hm.2 hdx hdeg
      simp only [Finset.mem_Icc]
      exact hIcc
    · intro x hx y hy hxy
      have hx_mem := Finset.mem_filter.mp hx
      have hy_mem := Finset.mem_filter.mp hy
      have hdx : IsDyck x := by
        unfold paths at hx_mem
        exact (Finset.mem_filter.mp hx_mem.1).2
      have hdy : IsDyck y := by
        unfold paths at hy_mem
        exact (Finset.mem_filter.mp hy_mem.1).2
      have hlex := degree_le_mod2 hdx
      have hley := degree_le_mod2 hdy
      have hdegx : degree x = k - m := by omega
      have hdegy : degree y = k - m := by omega
      have hIccx := area_mem_Icc_mod2 hm.2 hdx hdegx
      have hIccy := area_mem_Icc_mod2 hm.2 hdy hdegy
      calc
        x = invMod2 k m (area x) hm.2 hIccx.1 hIccx.2 :=
          (invMod2_left_inv hm.2 hdx hdegx hIccx.1 hIccx.2).symm
        _ = invMod2 k m (area y) hm.2 hIccy.1 hIccy.2 := by
          congr 1
        _ = y := invMod2_left_inv hm.2 hdy hdegy hIccy.1 hIccy.2
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      refine ⟨invMod2 k m u hm.2 hu.1 hu.2, ?_, invMod2_area k m u hm.2 hu.1 hu.2⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · unfold paths
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, invMod2_isDyck k m u hm.2 hu.1 hu.2⟩
      · rw [invMod2_degree k m u hm.2 hu.1 hu.2]
        omega
    · intro x hx
      have hx_mem := Finset.mem_filter.mp hx
      have hdx : IsDyck x := by
        unfold paths at hx_mem
        exact (Finset.mem_filter.mp hx_mem.1).2
      have hle := degree_le_mod2 hdx
      have hdeg : degree x = k - m := by omega
      rw [dinv_mod2 hm.2 hdeg]
  · intro x hx
    have hdx : IsDyck x := by
      unfold paths at hx
      exact (Finset.mem_filter.mp hx).2
    have hle := degree_le_mod2 hdx
    simp only [Finset.mem_Icc]
    omega

private lemma mod_three_of_coprime {r : ℕ} (hcop : Nat.Coprime r 3) :
    r % 3 = 1 ∨ r % 3 = 2 := by
  by_contra h
  have hzero : r % 3 = 0 := by omega
  have hdvd : 3 ∣ Nat.gcd r 3 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hzero) (dvd_refl 3)
  rw [hcop.gcd_eq_one] at hdvd
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd

theorem OMA.solution : OMA.R_arxiv_2208_00577_R1.H1 := by
  intro r _hr hcop
  set k : ℕ := r / 3
  rcases mod_three_of_coprime hcop with h1 | h2
  · have hr_eq : r = 3 * k + 1 := by omega
    rw [hr_eq]
    exact case_mod1 k
  · have hr_eq : r = 3 * k + 2 := by omega
    rw [hr_eq]
    exact case_mod2 k
