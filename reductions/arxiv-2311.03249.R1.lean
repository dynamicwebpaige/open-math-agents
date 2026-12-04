import OMAStatements.S_arxiv_2311_03249
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

-- Reduction R1 of arxiv-2311.03249 (Multicolour Erdős–Hajnal conjecture with a fixed labelled pattern)
-- Credit: @dynamicwebpaige
-- Unconditionally eliminates the vacuous cases k = 2 and (k = 3, t ≥ 4),
-- proves the complete k = 3, t = 2 theorem for all s ≥ 2 with ε = 1/2 and C = 1/2,
-- and splits the remaining cases into H1 (k = 3, t = 3, s = 3 Gallai colourings) and H2.

namespace OMA.R_arxiv_2311_03249_R1

open OMA.S_arxiv_2311_03249

/-- For `k = 2` and `t ≥ 2`, no symmetric edge colouring can use every colour,
because `Fin 2` has only a single unordered pair of distinct vertices. -/
lemma not_usesEveryColor_two {t : ℕ} (ht : 2 ≤ t)
    (pattern : EdgeColoring 2 t) (hsym : IsSymmetric pattern)
    (huse : UsesEveryColor pattern) : False := by
  have h0 : 0 < t := by omega
  have h1 : 1 < t := by omega
  obtain ⟨u0, v0, huv0, hcol0⟩ := huse ⟨0, h0⟩
  obtain ⟨u1, v1, huv1, hcol1⟩ := huse ⟨1, h1⟩
  have hpair : ∀ u v : Fin 2, u ≠ v → pattern u v = pattern 0 1 := by
    intro u v huv
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · rfl
    · exact hsym 1 0
    · exact absurd rfl huv
  have h0' : pattern 0 1 = ⟨0, h0⟩ := (hpair u0 v0 huv0).symm.trans hcol0
  have h1' : pattern 0 1 = ⟨1, h1⟩ := (hpair u1 v1 huv1).symm.trans hcol1
  have heq : (⟨0, h0⟩ : Fin t) = ⟨1, h1⟩ := h0'.symm.trans h1'
  have hval : (0 : ℕ) = 1 := congrArg Fin.val heq
  omega

/-- For `k = 3` and `t ≥ 4`, no symmetric edge colouring can use every colour,
because `Fin 3` has only three unordered pairs of distinct vertices. -/
lemma not_usesEveryColor_three_of_four_le {t : ℕ} (ht : 4 ≤ t)
    (pattern : EdgeColoring 3 t) (hsym : IsSymmetric pattern)
    (huse : UsesEveryColor pattern) : False := by
  classical
  let img : Finset (Fin t) := {pattern 0 1, pattern 0 2, pattern 1 2}
  have hsub : (Finset.univ : Finset (Fin t)) ⊆ img := by
    intro a _
    obtain ⟨u, v, huv, rfl⟩ := huse a
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · simp [img]
    · simp [img]
    · rw [hsym]; simp [img]
    · exact absurd rfl huv
    · simp [img]
    · rw [hsym]; simp [img]
    · rw [hsym]; simp [img]
    · exact absurd rfl huv
  have hcard1 : t ≤ img.card := by
    simpa using Finset.card_le_card hsub
  have hcard2 : img.card ≤ 3 := by
    calc img.card ≤ ({pattern 0 2, pattern 1 2} : Finset (Fin t)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ({pattern 1 2} : Finset (Fin t)).card + 1 + 1 := by
          linarith [Finset.card_insert_le (pattern 0 2) ({pattern 1 2} : Finset (Fin t))]
      _ = 3 := by simp
  omega

/-- Every symmetric 2-edge-colouring of `K_3` using both colours has one colour appearing
on two edges incident to a common apex and the other colour on the opposite edge. -/
lemma pattern_three_two_structure (pattern : EdgeColoring 3 2)
    (hsym : IsSymmetric pattern) (huse : UsesEveryColor pattern) :
    ∃ (σ : Fin 3 ≃ Fin 3) (a b : Fin 2), a ≠ b ∧
      pattern (σ 0) (σ 1) = a ∧ pattern (σ 0) (σ 2) = a ∧ pattern (σ 1) (σ 2) = b := by
  have hne_all : ¬ (pattern 0 1 = pattern 0 2 ∧ pattern 0 1 = pattern 1 2) := by
    rintro ⟨h1, h2⟩
    have hconst : ∀ u v : Fin 3, u ≠ v → pattern u v = pattern 0 1 := by
      intro u v huv
      fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · rfl
      · exact h1.symm
      · exact hsym 1 0
      · exact absurd rfl huv
      · exact h2.symm
      · exact (hsym 2 0).trans h1.symm
      · exact (hsym 2 1).trans h2.symm
      · exact absurd rfl huv
    obtain ⟨u0, v0, huv0, hc0⟩ := huse 0
    obtain ⟨u1, v1, huv1, hc1⟩ := huse 1
    have h01 : (0 : Fin 2) = 1 :=
      hc0.symm.trans ((hconst u0 v0 huv0).trans ((hconst u1 v1 huv1).symm.trans hc1))
    exact absurd h01 (by decide)
  have hcases : (pattern 0 1 = pattern 0 2 ∧ pattern 0 1 ≠ pattern 1 2) ∨
      (pattern 0 1 = pattern 1 2 ∧ pattern 0 1 ≠ pattern 0 2) ∨
      (pattern 0 2 = pattern 1 2 ∧ pattern 0 2 ≠ pattern 0 1) := by
    generalize pattern 0 1 = c01 at hne_all ⊢
    generalize pattern 0 2 = c02 at hne_all ⊢
    generalize pattern 1 2 = c12 at hne_all ⊢
    fin_cases c01 <;> fin_cases c02 <;> fin_cases c12 <;> simp_all
  rcases hcases with ⟨heq, hne⟩ | ⟨heq, hne⟩ | ⟨heq, hne⟩
  · exact ⟨Equiv.refl (Fin 3), pattern 0 1, pattern 1 2, hne, rfl, heq.symm, rfl⟩
  · refine ⟨Equiv.swap (0 : Fin 3) 1, pattern 0 1, pattern 0 2, hne, ?_, ?_, ?_⟩
    · simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hsym 1 0
    · simpa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne] using heq.symm
    · simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap (0 : Fin 3) 2, pattern 0 2, pattern 0 1, hne, ?_, ?_, ?_⟩
    · simpa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne] using (hsym 2 1).trans heq.symm
    · simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hsym 2 0
    · simpa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne] using hsym 1 0

/-- Greedy independent set bound: in a symmetric relation on `Fin n` where every vertex
in `A` has at most `d` related neighbours inside `A`, there is an independent subset
`S ⊆ A` with `A.card ≤ (d + 1) * S.card`. -/
lemma exists_indep_of_max_deg {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hRsym : ∀ u v, R u v → R v u) (d : ℕ) :
    ∀ A : Finset (Fin n),
      (∀ v ∈ A, (A.filter (fun u => u ≠ v ∧ R v u)).card ≤ d) →
      ∃ S : Finset (Fin n), S ⊆ A ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ R u v) ∧
        A.card ≤ (d + 1) * S.card := by
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h m ih =>
    intro hdeg
    by_cases hA : A.Nonempty
    · obtain ⟨v, hv⟩ := hA
      let N : Finset (Fin n) := A.filter (fun u => u ≠ v ∧ R v u)
      let B : Finset (Fin n) := A.filter (fun u => u ≠ v ∧ ¬ R v u)
      have hBsub : B ⊆ A := Finset.filter_subset _ A
      have hvB : v ∉ B := by simp [B]
      have hBcard_lt : B.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, fun h => hvB (h ▸ hv)⟩)
      have hBdeg : ∀ w ∈ B, (B.filter (fun u => u ≠ w ∧ R w u)).card ≤ d := by
        intro w hw
        have hsub : B.filter (fun u => u ≠ w ∧ R w u) ⊆ A.filter (fun u => u ≠ w ∧ R w u) := by
          intro u hu
          simp only [Finset.mem_filter] at hu ⊢
          exact ⟨hBsub hu.1, hu.2⟩
        exact (Finset.card_le_card hsub).trans (hdeg w (hBsub hw))
      obtain ⟨S', hS'B, hS'ind, hS'card⟩ := ih B.card hBcard_lt B rfl hBdeg
      refine ⟨insert v S', Finset.insert_subset hv (hS'B.trans hBsub), ?_, ?_⟩
      · intro u hu w hw huw
        simp only [Finset.mem_insert] at hu hw
        rcases hu with rfl | hu' <;> rcases hw with rfl | hw'
        · exact absurd rfl huw
        · exact ((Finset.mem_filter.mp (hS'B hw')).2).2
        · intro hrel
          exact ((Finset.mem_filter.mp (hS'B hu')).2).2 (hRsym u w hrel)
        · exact hS'ind u hu' w hw' huw
      · have hvS' : v ∉ S' := fun h => hvB (hS'B h)
        have hAcov : A ⊆ insert v (N ∪ B) := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, N, B]
          by_cases huv : u = v
          · exact Or.inl huv
          · by_cases hrel : R v u
            · exact Or.inr (Or.inl ⟨hu, huv, hrel⟩)
            · exact Or.inr (Or.inr ⟨hu, huv, hrel⟩)
        have hAcard_le : A.card ≤ 1 + N.card + B.card := by
          calc A.card ≤ (insert v (N ∪ B)).card := Finset.card_le_card hAcov
            _ ≤ (N ∪ B).card + 1 := Finset.card_insert_le _ _
            _ ≤ N.card + B.card + 1 := by linarith [Finset.card_union_le N B]
            _ = 1 + N.card + B.card := by omega
        have hNle : N.card ≤ d := hdeg v hv
        rw [Finset.card_insert_of_notMem hvS', ← hcard]
        calc A.card ≤ (d + 1) + B.card := by omega
          _ ≤ (d + 1) + (d + 1) * S'.card := by omega
          _ = (d + 1) * (S'.card + 1) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp [← hcard]⟩

/-- Complete multicolour Erdős–Hajnal theorem for `k = 3, t = 2` and every `s ≥ 2`,
with explicit parameters `ε = 1 / 2` and `C = 1 / 2`. -/
lemma case_k3_t2 {s : ℕ} (hs : 2 ≤ s)
    (pattern : EdgeColoring 3 2) (hpat_sym : IsSymmetric pattern)
    (hpat_use : UsesEveryColor pattern) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ n : ℕ, 3 ≤ n →
        ∀ c : EdgeColoring n s, IsSymmetric c → ¬ ContainsPattern c pattern →
          ∃ S : Finset (Fin n), MissesAColor c S ∧
            C * Real.rpow (n : ℝ) ε ≤ (S.card : ℝ) := by
  obtain ⟨σ, a, b, -, hp01, hp02, hp12⟩ := pattern_three_two_structure pattern hpat_sym hpat_use
  refine ⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, ?_⟩
  intro n hn c hcsym havoid
  let a' : Fin s := ⟨a.val, by omega⟩
  let b' : Fin s := ⟨b.val, by omega⟩
  -- No vertex v can have two distinct a'-neighbours joined by a b'-edge.
  have hno_tri : ∀ v u w : Fin n, u ≠ v → w ≠ v → u ≠ w →
      c v u = a' → c v w = a' → c u w ≠ b' := by
    intro v u w huv hwv huw hvu hvw huwb
    apply havoid
    let g : Fin 3 → Fin n := fun i =>
      match σ.symm i with
      | ⟨0, _⟩ => v
      | ⟨1, _⟩ => u
      | ⟨2, _⟩ => w
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hsym_eq : σ.symm i = σ.symm j := by
        generalize h1 : σ.symm i = x at hij
        generalize h2 : σ.symm j = y at hij
        fin_cases x <;> fin_cases y <;> simp [g, h1, h2] at hij
        · rfl
        · exact absurd hij huv.symm
        · exact absurd hij hwv.symm
        · exact absurd hij huv
        · rfl
        · exact absurd hij huw
        · exact absurd hij hwv
        · exact absurd hij huw.symm
        · rfl
      exact σ.symm.injective hsym_eq
    refine ⟨⟨g, hg_inj⟩, ?_⟩
    intro x y hxy
    have hσx : x = σ (σ.symm x) := (σ.apply_symm_apply x).symm
    have hσy : y = σ (σ.symm y) := (σ.apply_symm_apply y).symm
    have hne : σ.symm x ≠ σ.symm y := fun h => hxy (σ.symm.injective h)
    rw [hσx, hσy]
    generalize σ.symm x = i at hne
    generalize σ.symm y = j at hne
    change (c (g (σ i)) (g (σ j))).val = (pattern (σ i) (σ j)).val
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · change (c (g (σ 0)) (g (σ 1))).val = (pattern (σ 0) (σ 1)).val
      simp only [g, Equiv.symm_apply_apply]
      rw [hvu, hp01]
    · change (c (g (σ 0)) (g (σ 2))).val = (pattern (σ 0) (σ 2)).val
      simp only [g, Equiv.symm_apply_apply]
      rw [hvw, hp02]
    · change (c (g (σ 1)) (g (σ 0))).val = (pattern (σ 1) (σ 0)).val
      simp only [g, Equiv.symm_apply_apply]
      rw [hcsym u v, hpat_sym (σ 1) (σ 0), hvu, hp01]
    · exact absurd rfl hne
    · change (c (g (σ 1)) (g (σ 2))).val = (pattern (σ 1) (σ 2)).val
      simp only [g, Equiv.symm_apply_apply]
      rw [huwb, hp12]
    · change (c (g (σ 2)) (g (σ 0))).val = (pattern (σ 2) (σ 0)).val
      simp only [g, Equiv.symm_apply_apply]
      rw [hcsym w v, hpat_sym (σ 2) (σ 0), hvw, hp02]
    · change (c (g (σ 2)) (g (σ 1))).val = (pattern (σ 2) (σ 1)).val
      simp only [g, Equiv.symm_apply_apply]
      rw [hcsym w u, hpat_sym (σ 2) (σ 1), huwb, hp12]
    · exact absurd rfl hne
  let m : ℕ := Nat.sqrt n
  have hr_eq : Real.rpow (n : ℝ) ((1 : ℝ) / 2) = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
  have hr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  by_cases hbig : ∃ v : Fin n, m + 1 ≤ (Finset.univ.filter (fun u : Fin n => u ≠ v ∧ c v u = a')).card
  · obtain ⟨v, hv⟩ := hbig
    let S : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => u ≠ v ∧ c v u = a')
    refine ⟨S, ⟨b', ?_⟩, ?_⟩
    · intro u hu w hw huw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hu hw
      exact hno_tri v u w hu.1 hw.1 huw hu.2 hw.2
    · rw [hr_eq]
      have hlt : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
      have hsq : (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
        have hlt' : (n : ℝ) < ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        nlinarith
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        exact hsq
      have hS_ge : ((m + 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hv
      linarith
  · push Not at hbig
    have hdeg : ∀ v ∈ (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter (fun u : Fin n => u ≠ v ∧ c v u = a')).card ≤ m := by
      intro v _
      exact Nat.lt_succ_iff.mp (hbig v)
    obtain ⟨S, -, hSind, hScard⟩ :=
      exists_indep_of_max_deg (fun u v => c u v = a')
        (fun u v h => (hcsym v u).trans h) m Finset.univ hdeg
    refine ⟨S, ⟨a', ?_⟩, ?_⟩
    · intro u hu w hw huw
      exact hSind u hu w hw huw
    · rw [hr_eq]
      have hm_pos : 1 ≤ m := by
        have : 1 * 1 ≤ n := by omega
        exact Nat.le_sqrt.mpr this
      have hm_sq : m * m ≤ n := Nat.sqrt_le n
      have hm_le_r : (m : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have : ((m * m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_sq
        push_cast at this
        nlinarith
      have hScard_real : (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (S.card : ℝ) := by
        have h' : n ≤ (m + 1) * S.card := by simpa using hScard
        exact_mod_cast h'
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have hm1 : (m + 1 : ℕ) ≤ 2 * m := by omega
        have hm1' : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm1
        linarith
      have hr_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hS_nonneg : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
      have hprod : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) ≤
          (2 * Real.sqrt (n : ℝ)) * (S.card : ℝ) := by
        calc Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := hr_sq
          _ ≤ ((m + 1 : ℕ) : ℝ) * (S.card : ℝ) := hScard_real
          _ ≤ (2 * Real.sqrt (n : ℝ)) * (S.card : ℝ) :=
              mul_le_mul_of_nonneg_right hm1_le hS_nonneg
      nlinarith

/-- The Gallai-colouring (rainbow-triangle-free 3-edge-colouring) case `k = 3, t = 3, s = 3`
of the multicolour Erdős–Hajnal conjecture. -/
def H1 : Prop :=
  ∀ pattern : EdgeColoring 3 3, IsSymmetric pattern → UsesEveryColor pattern →
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ n : ℕ, 3 ≤ n →
        ∀ c : EdgeColoring n 3, IsSymmetric c → ¬ ContainsPattern c pattern →
          ∃ S : Finset (Fin n), MissesAColor c S ∧
            C * Real.rpow (n : ℝ) ε ≤ (S.card : ℝ)

/-- The remaining open cases of the multicolour Erdős–Hajnal conjecture:
a rainbow triangle forbidden in `s ≥ 4` colours (`k = 3, t = 3, 4 ≤ s`)
or a fixed labelled pattern on `k ≥ 4` vertices (`2 ≤ t ≤ s`). -/
def H2 : Prop :=
  ∀ (k t s : ℕ), 2 ≤ k → 2 ≤ t → t ≤ s → ((k = 3 ∧ t = 3 ∧ 4 ≤ s) ∨ 4 ≤ k) →
    ∀ pattern : EdgeColoring k t, IsSymmetric pattern → UsesEveryColor pattern →
      ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
        ∀ n : ℕ, k ≤ n →
          ∀ c : EdgeColoring n s, IsSymmetric c → ¬ ContainsPattern c pattern →
            ∃ S : Finset (Fin n), MissesAColor c S ∧
              C * Real.rpow (n : ℝ) ε ≤ (S.card : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2311_03249.main := by
  intro h1 h2 k t s hk ht hts pattern hpat_sym hpat_use
  by_cases hk2 : k = 2
  · subst hk2
    exact False.elim (not_usesEveryColor_two ht pattern hpat_sym hpat_use)
  · by_cases hk3 : k = 3
    · subst hk3
      by_cases ht2 : t = 2
      · subst ht2
        exact case_k3_t2 hts pattern hpat_sym hpat_use
      · by_cases ht3 : t = 3
        · subst ht3
          by_cases hs3 : s = 3
          · subst hs3
            exact h1 pattern hpat_sym hpat_use
          · exact h2 3 3 s (by omega) (by omega) hts (Or.inl ⟨rfl, rfl, by omega⟩)
              pattern hpat_sym hpat_use
        · exact False.elim (not_usesEveryColor_three_of_four_le (by omega) pattern hpat_sym hpat_use)
    · exact h2 k t s hk ht hts (Or.inr (by omega)) pattern hpat_sym hpat_use

end OMA.R_arxiv_2311_03249_R1
