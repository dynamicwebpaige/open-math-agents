import OMAStatements.S_arxiv_2208_00577

-- Credit: @dynamicwebpaige

/-!
# Reduction of Conjecture 1 on signed symmetric strings for rational q,t-Catalan polynomials

Reduction of `OMA.S_arxiv_2208_00577.main` (arXiv:2208.00577).

Unconditional results established here:
* `case_r_eq_one`: complete resolution of the case `r = 1` for all `2 ≤ s`, showing every
  Dyck path is maximal and has `area = 0`, `dinv = 0`, with `symString 0 0 = qtMonomial 0 0`.
* `case_s_eq_two`: complete resolution of the case `s = 2` for all odd `r ≥ 1` (`Nat.Coprime r 2`),
  establishing an explicit bijection between `paths r 2` and `Finset.Icc 0 (r / 2)` matching the
  unique maximal path with `area = 0` and `dinv = r / 2`.

The remaining regime `2 ≤ r`, `3 ≤ s` is split into:
* `H1`: the case `s = 3` for all `2 ≤ r` coprime to `3`.
* `H2`: the general case `4 ≤ s` for all `2 ≤ r` coprime to `s`.
-/

namespace OMA.R_arxiv_2208_00577_R1

open OMA.S_arxiv_2208_00577
open scoped BigOperators

/-- The `s = 3` slice of Conjecture 1 for all `2 ≤ r` coprime to `3`. -/
def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → Nat.Coprime r 3 →
    (∑ x ∈ OMA.S_arxiv_2208_00577.paths r 3,
      OMA.S_arxiv_2208_00577.qtMonomial (OMA.S_arxiv_2208_00577.area x)
        (OMA.S_arxiv_2208_00577.dinv x)) =
      ∑ x ∈ OMA.S_arxiv_2208_00577.maximalPaths r 3,
        OMA.S_arxiv_2208_00577.symString (OMA.S_arxiv_2208_00577.area x)
          (OMA.S_arxiv_2208_00577.dinv x)

/-- The `4 ≤ s` regime of Conjecture 1 for all `2 ≤ r` coprime to `s`. -/
def H2 : Prop :=
  ∀ (r s : ℕ), 2 ≤ r → 4 ≤ s → Nat.Coprime r s →
    (∑ x ∈ OMA.S_arxiv_2208_00577.paths r s,
      OMA.S_arxiv_2208_00577.qtMonomial (OMA.S_arxiv_2208_00577.area x)
        (OMA.S_arxiv_2208_00577.dinv x)) =
      ∑ x ∈ OMA.S_arxiv_2208_00577.maximalPaths r s,
        OMA.S_arxiv_2208_00577.symString (OMA.S_arxiv_2208_00577.area x)
          (OMA.S_arxiv_2208_00577.dinv x)

lemma triangleCells_one (s : ℕ) : triangleCells 1 s = 0 := by
  unfold triangleCells
  refine Finset.sum_eq_zero (fun i _ => ?_)
  split_ifs with h
  · exact Nat.div_eq_of_lt (by omega)
  · rfl

lemma area_one {s : ℕ} (x : Steps 1 s) : area x = 0 := by
  simp [area, triangleCells_one]

lemma dinv_one {s : ℕ} (x : Steps 1 s) : dinv x = 0 := by
  simp [dinv, triangleCells_one]

lemma isMaximal_of_isDyck_one {s : ℕ} (hs : 2 ≤ s) {x : Steps 1 s}
    (hx : IsDyck x) : IsMaximal x := by
  let i0 : Fin s := ⟨0, by omega⟩
  have hi0 : i0.val = 0 := rfl
  have hlt : i0.val + 1 < s := by omega
  have hdyck : s * heightThrough x i0 < 1 * (i0.val + 1) := hx.2 i0 hlt
  refine ⟨i0, hlt, ?_⟩
  omega

lemma symString_zero_zero : symString 0 0 = qtMonomial 0 0 := by
  simp [symString]

/-- Unconditional resolution of the `r = 1` case for all `2 ≤ s`. -/
lemma case_r_eq_one {s : ℕ} (hs : 2 ≤ s) :
    (∑ x ∈ paths 1 s, qtMonomial (area x) (dinv x)) =
      ∑ x ∈ maximalPaths 1 s, symString (area x) (dinv x) := by
  have hmax : maximalPaths 1 s = paths 1 s := by
    classical
    unfold maximalPaths
    refine Finset.filter_true_of_mem (fun x hx => ?_)
    have hdyck : IsDyck x := by
      unfold paths at hx
      exact (Finset.mem_filter.mp hx).2
    exact isMaximal_of_isDyck_one hs hdyck
  rw [hmax]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [area_one, dinv_one, symString_zero_zero]

lemma mod_two_of_coprime {r : ℕ} (hcop : Nat.Coprime r 2) : r % 2 = 1 := by
  by_contra h
  have heven : r % 2 = 0 := by omega
  have hdvd : 2 ∣ Nat.gcd r 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero heven) (dvd_refl 2)
  rw [hcop.gcd_eq_one] at hdvd
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd

lemma heightThrough_two_zero {r : ℕ} (x : Steps r 2) :
    heightThrough x 0 = (x 0).val := by
  simp [heightThrough]

lemma triangleCells_two (r : ℕ) : triangleCells r 2 = r / 2 := by
  simp [triangleCells]

lemma area_two {r : ℕ} (x : Steps r 2) : area x = r / 2 - (x 0).val := by
  simp [area, triangleCells_two, Fin.sum_univ_two]

lemma degree_two {r : ℕ} (x : Steps r 2) : degree x = 0 := by
  unfold degree
  refine Finset.sum_eq_zero (fun i _ => ?_)
  refine Finset.sum_eq_zero (fun j _ => ?_)
  split_ifs with h
  · exfalso
    have hi : 0 < i.val := h.1
    have hij : i.val ≤ j.val := h.2.1
    have hj : j.val + 1 < 2 := h.2.2
    omega
  · rfl

lemma dinv_two {r : ℕ} {x : Steps r 2} (hx : (x 0).val ≤ r / 2) :
    dinv x = (x 0).val := by
  rw [dinv, triangleCells_two, degree_two, area_two]
  omega

lemma isDyck_two_iff {r : ℕ} (hmod : r % 2 = 1) (x : Steps r 2) :
    IsDyck x ↔ (x 0).val + (x 1).val = r ∧ (x 0).val ≤ r / 2 := by
  constructor
  · intro ⟨hsum, hlt⟩
    rw [Fin.sum_univ_two] at hsum
    have h0 := hlt 0 (by decide)
    rw [heightThrough_two_zero] at h0
    simp only [Fin.val_zero] at h0
    exact ⟨hsum, by omega⟩
  · intro ⟨hsum, hle⟩
    refine ⟨?_, ?_⟩
    · rw [Fin.sum_univ_two]
      exact hsum
    · intro i hi
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      rw [heightThrough_two_zero]
      simp only [Fin.val_zero]
      omega

lemma isMaximal_two_iff {r : ℕ} (hmod : r % 2 = 1) (x : Steps r 2) :
    IsMaximal x ↔ (x 0).val = r / 2 := by
  constructor
  · rintro ⟨i, hi, heq⟩
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    rw [heightThrough_two_zero] at heq
    simp only [Fin.val_zero] at heq
    omega
  · intro h0
    refine ⟨0, by decide, ?_⟩
    rw [heightThrough_two_zero]
    simp only [Fin.val_zero]
    omega

/-- Unconditional resolution of the `s = 2` case for all odd `r ≥ 1`. -/
lemma case_s_eq_two {r : ℕ} (hr : 1 ≤ r) (hcop : Nat.Coprime r 2) :
    (∑ x ∈ paths r 2, qtMonomial (area x) (dinv x)) =
      ∑ x ∈ maximalPaths r 2, symString (area x) (dinv x) := by
  classical
  have hmod : r % 2 = 1 := mod_two_of_coprime hcop
  set k : ℕ := r / 2
  have hk_def : k = r / 2 := rfl
  let xmax : Steps r 2 := fun i =>
    if i.val = 0 then ⟨k, by omega⟩ else ⟨r - k, by omega⟩
  have hmax_set : maximalPaths r 2 = {xmax} := by
    ext x
    simp only [maximalPaths, paths, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, isDyck_two_iff hmod, isMaximal_two_iff hmod]
    constructor
    · rintro ⟨⟨hsum, _⟩, h0⟩
      funext i
      fin_cases i
      · exact Fin.ext (by simpa [xmax, hk_def] using h0)
      · exact Fin.ext (by simp [xmax]; omega)
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [xmax]; omega
      · simp [xmax, hk_def]
      · simp [xmax, hk_def]
  have hxmax0 : (xmax 0).val = k := by simp [xmax]
  have hrhs :
      (∑ x ∈ maximalPaths r 2, symString (area x) (dinv x)) =
        ∑ u ∈ Finset.Icc 0 k, qtMonomial u (k - u) := by
    rw [hmax_set, Finset.sum_singleton]
    have harea : area xmax = 0 := by rw [area_two, hxmax0]; omega
    have hdinv : dinv xmax = k := by rw [dinv_two (by rw [hxmax0]), hxmax0]
    rw [harea, hdinv, symString, if_pos (Nat.zero_le k)]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp
  rw [hrhs]
  refine Finset.sum_bij (fun x _ => k - (x 0).val) ?_ ?_ ?_ ?_
  · intro x _
    simp only [Finset.mem_Icc]
    omega
  · intro x hx y hy hxy
    have hx' : (x 0).val + (x 1).val = r ∧ (x 0).val ≤ k := by
      have hdx : IsDyck x := by
        unfold paths at hx
        exact (Finset.mem_filter.mp hx).2
      exact (isDyck_two_iff hmod x).mp hdx
    have hy' : (y 0).val + (y 1).val = r ∧ (y 0).val ≤ k := by
      have hdy : IsDyck y := by
        unfold paths at hy
        exact (Finset.mem_filter.mp hy).2
      exact (isDyck_two_iff hmod y).mp hdy
    have h0eq : (x 0).val = (y 0).val := by omega
    have h1eq : (x 1).val = (y 1).val := by omega
    funext i
    fin_cases i
    · exact Fin.ext h0eq
    · exact Fin.ext h1eq
  · intro u hu
    simp only [Finset.mem_Icc] at hu
    let xu : Steps r 2 := fun i =>
      if i.val = 0 then ⟨k - u, by omega⟩ else ⟨r - (k - u), by omega⟩
    refine ⟨xu, ?_, ?_⟩
    · unfold paths
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isDyck_two_iff hmod]
      refine ⟨?_, ?_⟩
      · simp [xu]; omega
      · simp [xu, hk_def]
    · simp [xu]
      omega
  · intro x hx
    have hx' : (x 0).val + (x 1).val = r ∧ (x 0).val ≤ k := by
      have hdx : IsDyck x := by
        unfold paths at hx
        exact (Finset.mem_filter.mp hx).2
      exact (isDyck_two_iff hmod x).mp hdx
    have harea : area x = k - (x 0).val := by rw [area_two]
    have hdinv : dinv x = (x 0).val := dinv_two hx'.2
    rw [harea, hdinv]
    congr 1
    omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_00577.main := by
  intro h1 h2 r s hr hs hcop
  by_cases hr1 : r = 1
  · subst hr1
    exact case_r_eq_one hs
  have hr2 : 2 ≤ r := by omega
  by_cases hs2 : s = 2
  · subst hs2
    exact case_s_eq_two hr hcop
  by_cases hs3 : s = 3
  · subst hs3
    exact h1 r hr2 hcop
  have hs4 : 4 ≤ s := by omega
  exact h2 r s hr2 hs4 hcop

end OMA.R_arxiv_2208_00577_R1
