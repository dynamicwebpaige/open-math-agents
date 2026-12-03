import OMAReductions.R_arxiv_2506_00360_R1_H2_R1

-- Proof of arxiv-2506.00360.R1.H2.R1.H1.
-- Credit: @dynamicwebpaige
--
-- Using 2-point double counting on any tiling `(transpositions n, Y)` of `S_n` (`n ≥ 6`),
-- we prove `n * (n - 1) ∣ 2 * (n - 2)!`, contradicting the hypothesis of `H1`.

namespace OMA.P_arxiv_2506_00360_R1_H2_R1_H1

open OMA.S_arxiv_2506_00360
open OMA.R_arxiv_2506_00360_R1_H2_R1

open Classical in
private lemma card_perm_apply_eq₂ {n : ℕ} {i₁ i₂ j₁ j₂ : Fin n} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    ((Finset.univ : Finset (SymmetricGroup n)).filter (fun σ => σ i₁ = j₁ ∧ σ i₂ = j₂)).card =
      Nat.factorial (n - 2) := by
  have hn2 : 2 ≤ n := by
    have hcard : ({i₁, i₂} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_univ _
    rw [Finset.card_pair hi, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hconst : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      ((Finset.univ : Finset (SymmetricGroup n)).filter
          (fun σ => σ i₁ = p.1 ∧ σ i₂ = p.2)).card =
      ((Finset.univ : Finset (SymmetricGroup n)).filter
          (fun σ => σ i₁ = j₁ ∧ σ i₂ = j₂)).card := by
    intro p hp
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    let π₁ : SymmetricGroup n := Equiv.swap p.1 j₁
    have hπ1_1 : π₁ p.1 = j₁ := Equiv.swap_apply_left p.1 j₁
    have hπ1_2ne : π₁ p.2 ≠ j₁ := by
      intro h
      exact hpne (π₁.injective (hπ1_1.trans h.symm))
    let π₂ : SymmetricGroup n := Equiv.swap (π₁ p.2) j₂
    let π : SymmetricGroup n := π₂ * π₁
    have hπ1 : π p.1 = j₁ := by
      change π₂ (π₁ p.1) = j₁
      rw [hπ1_1]
      exact Equiv.swap_apply_of_ne_of_ne hπ1_2ne.symm hj
    have hπ2 : π p.2 = j₂ := by
      change π₂ (π₁ p.2) = j₂
      exact Equiv.swap_apply_left _ _
    refine Finset.card_bij (fun σ _ => π * σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, hσ.2.1, hπ1]
      · rw [Equiv.Perm.mul_apply, hσ.2.2, hπ2]
    · intro a _ b _ hab
      exact mul_left_cancel hab
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      refine ⟨π⁻¹ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [Equiv.Perm.mul_apply, hτ.2.1, ← hπ1, ← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
      · rw [Equiv.Perm.mul_apply, hτ.2.2, ← hπ2, ← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
      · rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun σ : SymmetricGroup n => (σ i₁, σ i₂))
    (s := (Finset.univ : Finset (SymmetricGroup n)))
    (t := (Finset.univ : Finset (Fin n)).offDiag)
    (fun σ _ => Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, σ.injective.ne hi⟩)
  have hsum : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      ((Finset.univ : Finset (SymmetricGroup n)).filter (fun σ => (σ i₁, σ i₂) = p)).card =
      (Finset.univ : Finset (Fin n)).offDiag.card *
        ((Finset.univ : Finset (SymmetricGroup n)).filter
          (fun σ => σ i₁ = j₁ ∧ σ i₂ = j₂)).card := by
    rw [Finset.sum_congr rfl (fun p hp => by
      have hfilt : (Finset.univ : Finset (SymmetricGroup n)).filter (fun σ => (σ i₁, σ i₂) = p) =
          (Finset.univ : Finset (SymmetricGroup n)).filter (fun σ => σ i₁ = p.1 ∧ σ i₂ = p.2) := by
        ext σ; simp [Prod.ext_iff]
      rw [hfilt, hconst p hp])]
    rw [Finset.sum_const, smul_eq_mul]
  rw [hsum, Finset.offDiag_card, Finset.card_univ, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin] at hfib
  have hoff : n * n - n = n * (n - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hfac : Nat.factorial n = n * (n - 1) * Nat.factorial (n - 2) := by
    have h1' : Nat.factorial n = n * Nat.factorial (n - 1) :=
      (Nat.mul_factorial_pred (show n ≠ 0 by omega)).symm
    have h2' : Nat.factorial (n - 1) = (n - 1) * Nat.factorial (n - 2) := by
      have h := Nat.mul_factorial_pred (show n - 1 ≠ 0 by omega)
      simpa [Nat.sub_sub] using h.symm
    rw [h1', h2', mul_assoc]
  rw [hoff, hfac] at hfib
  have hpos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  exact (Nat.eq_of_mul_eq_mul_left hpos hfib).symm

open Classical in
private lemma two_point_eq_of_tiles_transpositions {n : ℕ} (hn : 5 ≤ n)
    {Y : Set (SymmetricGroup n)}
    (huniq : ∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
      ty.1 ∈ transpositions n ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g)
    {i₁ i₂ j₁ j₂ : Fin n} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    (2 : ℤ) * (n : ℤ) * (Nat.factorial (n - 2) : ℤ) =
      (n : ℤ) * (((Finset.univ : Finset (SymmetricGroup n)).filter
          (fun y => y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂)).card : ℤ) *
          (((n : ℤ) - 2) * ((n : ℤ) - 3) - 4) +
      2 * (n : ℤ) * (((Finset.univ : Finset (SymmetricGroup n)).filter
          (fun y => y ∈ Y ∧ y i₁ = j₂ ∧ y i₂ = j₁)).card : ℤ) +
      8 * (Nat.factorial (n - 2) : ℤ) := by
  let Tf := (Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ transpositions n)
  let Yf := (Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ Y)
  let S := (Tf ×ˢ Yf).filter (fun ty => (ty.1 * ty.2) i₁ = j₁ ∧ (ty.1 * ty.2) i₂ = j₂)
  have hS_lhs : S.card = Nat.factorial (n - 2) := by
    rw [← card_perm_apply_eq₂ hi hj]
    refine Finset.card_bij (fun ty _ => ty.1 * ty.2) ?_ ?_ ?_
    · intro ty hty
      rw [Finset.mem_filter] at hty ⊢
      exact ⟨Finset.mem_univ _, hty.2⟩
    · intro a ha b hb hab
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at ha hb
      rcases huniq (a.1 * a.2) with ⟨_, _, huniq'⟩
      exact (huniq' a ⟨ha.1.1.2, ha.1.2.2, rfl⟩).trans
        (huniq' b ⟨hb.1.1.2, hb.1.2.2, hab.symm⟩).symm
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      rcases huniq σ with ⟨ty, hty, _⟩
      refine ⟨ty, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hty.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hty.2.1⟩⟩, ?_⟩, hty.2.2⟩
      rw [hty.2.2]
      exact hσ.2
  have hS_rhs : S.card =
      ∑ y ∈ Yf, (Tf.filter (fun t => t (y i₁) = j₁ ∧ t (y i₂) = j₂)).card := by
    dsimp only [S]
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun t _ => if_congr (by simp only [Equiv.Perm.mul_apply]) rfl rfl
  have hfib : ∀ y ∈ Yf,
      (Tf.filter (fun t => t (y i₁) = j₁ ∧ t (y i₂) = j₂)).card =
        (if y i₁ = j₁ ∧ y i₂ = j₂ then (n - 2) * (n - 3) / 2 else 0) +
        (if y i₁ = j₂ ∧ y i₂ = j₁ then 1 else 0) +
        (if y i₁ = j₁ ∧ y i₂ ≠ j₂ then 1 else 0) +
        (if y i₁ ≠ j₁ ∧ y i₂ = j₂ then 1 else 0) := by
    intro y _
    have hyne : y i₁ ≠ y i₂ := y.injective.ne hi
    by_cases h1 : y i₁ = j₁
    · by_cases h2 : y i₂ = j₂
      · rw [if_pos ⟨h1, h2⟩, if_neg (fun ⟨hc, _⟩ => hj (h1.symm.trans hc)),
          if_neg (fun ⟨_, hc⟩ => hc h2), if_neg (fun ⟨hc, _⟩ => hc h1),
          add_zero, add_zero, add_zero, h1, h2]
        have hfilt : Tf.filter (fun t => t j₁ = j₁ ∧ t j₂ = j₂) =
            (Finset.univ : Finset (SymmetricGroup n)).filter
              (fun t => t ∈ transpositions n ∧ ∀ x ∈ ({j₁, j₂} : Finset (Fin n)), t x = x) := by
          ext t; simp [Tf]
        rw [hfilt, card_transpositions_fixing n {j₁, j₂}, Finset.card_pair hj]
        rfl
      · rw [if_neg (fun ⟨_, hc⟩ => h2 hc), if_neg (fun ⟨hc, _⟩ => hj (h1.symm.trans hc)),
          if_pos ⟨h1, h2⟩, if_neg (fun ⟨hc, _⟩ => hc h1), zero_add, zero_add, add_zero, h1]
        have hfilt : Tf.filter (fun t => t j₁ = j₁ ∧ t (y i₂) = j₂) = {Equiv.swap (y i₂) j₂} := by
          ext t
          simp only [Tf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨ht, _, ht2⟩
            have hmem : t ∈ (Finset.univ : Finset (SymmetricGroup n)).filter
                (fun s => s ∈ transpositions n ∧ s (y i₂) = j₂) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, ht2⟩
            rw [filter_transpositions_apply_eq_of_ne h2, Finset.mem_singleton] at hmem
            exact hmem
          · rintro rfl
            refine ⟨⟨y i₂, j₂, h2, rfl⟩, ?_, Equiv.swap_apply_left _ _⟩
            exact Equiv.swap_apply_of_ne_of_ne (by rw [← h1]; exact hyne) hj
        rw [hfilt, Finset.card_singleton]
    · by_cases h2 : y i₂ = j₂
      · rw [if_neg (fun ⟨hc, _⟩ => h1 hc), if_neg (fun ⟨_, hc⟩ => hj (hc.symm.trans h2)),
          if_neg (fun ⟨hc, _⟩ => h1 hc), if_pos ⟨h1, h2⟩, zero_add, zero_add, zero_add, h2]
        have hfilt : Tf.filter (fun t => t (y i₁) = j₁ ∧ t j₂ = j₂) = {Equiv.swap (y i₁) j₁} := by
          ext t
          simp only [Tf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨ht, ht1, _⟩
            have hmem : t ∈ (Finset.univ : Finset (SymmetricGroup n)).filter
                (fun s => s ∈ transpositions n ∧ s (y i₁) = j₁) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, ht1⟩
            rw [filter_transpositions_apply_eq_of_ne h1, Finset.mem_singleton] at hmem
            exact hmem
          · rintro rfl
            refine ⟨⟨y i₁, j₁, h1, rfl⟩, Equiv.swap_apply_left _ _, ?_⟩
            exact Equiv.swap_apply_of_ne_of_ne (by rw [← h2]; exact hyne.symm) hj.symm
        rw [hfilt, Finset.card_singleton]
      · by_cases hswap : y i₁ = j₂ ∧ y i₂ = j₁
        · rw [if_neg (fun ⟨hc, _⟩ => h1 hc), if_pos hswap, if_neg (fun ⟨hc, _⟩ => h1 hc),
            if_neg (fun ⟨_, hc⟩ => h2 hc), zero_add, add_zero, add_zero, hswap.1, hswap.2]
          have hfilt : Tf.filter (fun t => t j₂ = j₁ ∧ t j₁ = j₂) = {Equiv.swap j₂ j₁} := by
            ext t
            simp only [Tf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨ht, ht1, _⟩
              have hmem : t ∈ (Finset.univ : Finset (SymmetricGroup n)).filter
                  (fun s => s ∈ transpositions n ∧ s j₂ = j₁) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, ht1⟩
              rw [filter_transpositions_apply_eq_of_ne hj.symm, Finset.mem_singleton] at hmem
              exact hmem
            · rintro rfl
              exact ⟨⟨j₂, j₁, hj.symm, rfl⟩, Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _⟩
          rw [hfilt, Finset.card_singleton]
        · rw [if_neg (fun ⟨hc, _⟩ => h1 hc), if_neg hswap, if_neg (fun ⟨hc, _⟩ => h1 hc),
            if_neg (fun ⟨_, hc⟩ => h2 hc), add_zero, add_zero, add_zero]
          have hfilt : Tf.filter (fun t => t (y i₁) = j₁ ∧ t (y i₂) = j₂) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro t ht
            rw [Finset.mem_filter] at ht
            have htT : t ∈ transpositions n := (Finset.mem_filter.mp ht.1).2
            have hm1 : t ∈ (Finset.univ : Finset (SymmetricGroup n)).filter
                (fun s => s ∈ transpositions n ∧ s (y i₁) = j₁) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, htT, ht.2.1⟩
            have hm2 : t ∈ (Finset.univ : Finset (SymmetricGroup n)).filter
                (fun s => s ∈ transpositions n ∧ s (y i₂) = j₂) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, htT, ht.2.2⟩
            rw [filter_transpositions_apply_eq_of_ne h1, Finset.mem_singleton] at hm1
            rw [filter_transpositions_apply_eq_of_ne h2, Finset.mem_singleton] at hm2
            have heq : Equiv.swap (y i₁) j₁ = Equiv.swap (y i₂) j₂ := hm1.symm.trans hm2
            rw [swap_eq_swap_iff h1 h2] at heq
            have hy1_mem : y i₁ ∈ ({y i₂, j₂} : Finset (Fin n)) := by rw [← heq]; simp
            have hy2_mem : y i₂ ∈ ({y i₁, j₁} : Finset (Fin n)) := by rw [heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy1_mem hy2_mem
            have hy1_eq : y i₁ = j₂ := hy1_mem.resolve_left hyne
            have hy2_eq : y i₂ = j₁ := hy2_mem.resolve_left hyne.symm
            exact hswap ⟨hy1_eq, hy2_eq⟩
          rw [hfilt, Finset.card_empty]
  let a := (Yf.filter (fun y => y i₁ = j₁ ∧ y i₂ = j₂)).card
  let b := (Yf.filter (fun y => y i₁ = j₂ ∧ y i₂ = j₁)).card
  let c₁ := (Yf.filter (fun y => y i₁ = j₁ ∧ y i₂ ≠ j₂)).card
  let c₂ := (Yf.filter (fun y => y i₁ ≠ j₁ ∧ y i₂ = j₂)).card
  have hsum : Nat.factorial (n - 2) = a * ((n - 2) * (n - 3) / 2) + b + c₁ + c₂ := by
    rw [← hS_lhs, hS_rhs, Finset.sum_congr rfl hfib]
    simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_eq_mul,
      mul_zero, add_zero, mul_one, a, b, c₁, c₂]
  have hac1 : a + c₁ =
      ((Finset.univ : Finset (SymmetricGroup n)).filter (fun y => y ∈ Y ∧ y i₁ = j₁)).card := by
    have h1 : Yf.filter (fun y => y i₁ = j₁ ∧ y i₂ = j₂) =
        (Yf.filter (fun y => y i₁ = j₁)).filter (fun y => y i₂ = j₂) := by
      ext y; simp [and_assoc]
    have h2 : Yf.filter (fun y => y i₁ = j₁ ∧ y i₂ ≠ j₂) =
        (Yf.filter (fun y => y i₁ = j₁)).filter (fun y => ¬ y i₂ = j₂) := by
      ext y; simp [and_assoc]
    have h3 : Yf.filter (fun y => y i₁ = j₁) =
        (Finset.univ : Finset (SymmetricGroup n)).filter (fun y => y ∈ Y ∧ y i₁ = j₁) := by
      ext y; simp [Yf]
    simp only [a, c₁, h1, h2, Finset.card_filter_add_card_filter_not, h3]
  have hac2 : a + c₂ =
      ((Finset.univ : Finset (SymmetricGroup n)).filter (fun y => y ∈ Y ∧ y i₂ = j₂)).card := by
    have h1 : Yf.filter (fun y => y i₁ = j₁ ∧ y i₂ = j₂) =
        (Yf.filter (fun y => y i₂ = j₂)).filter (fun y => y i₁ = j₁) := by
      ext y; simp [and_comm, and_left_comm]
    have h2 : Yf.filter (fun y => y i₁ ≠ j₁ ∧ y i₂ = j₂) =
        (Yf.filter (fun y => y i₂ = j₂)).filter (fun y => ¬ y i₁ = j₁) := by
      ext y; simp [and_comm, and_left_comm]
    have h3 : Yf.filter (fun y => y i₂ = j₂) =
        (Finset.univ : Finset (SymmetricGroup n)).filter (fun y => y ∈ Y ∧ y i₂ = j₂) := by
      ext y; simp [Yf]
    simp only [a, c₂, h1, h2, Finset.card_filter_add_card_filter_not, h3]
  have hn_ac1 : n * (a + c₁) = 2 * Nat.factorial (n - 2) := by
    rw [hac1]; exact card_filter_apply_eq_of_tiles_transpositions hn huniq i₁ j₁
  have hn_ac2 : n * (a + c₂) = 2 * Nat.factorial (n - 2) := by
    rw [hac2]; exact card_filter_apply_eq_of_tiles_transpositions hn huniq i₂ j₂
  have h2even : 2 * ((n - 2) * (n - 3) / 2) = (n - 2) * (n - 3) := by
    have h := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (n - 2))
    simpa [Nat.sub_sub] using h
  have hsum2 : 2 * Nat.factorial (n - 2) = a * ((n - 2) * (n - 3)) + 2 * b + 2 * c₁ + 2 * c₂ := by
    calc 2 * Nat.factorial (n - 2)
        = 2 * (a * ((n - 2) * (n - 3) / 2) + b + c₁ + c₂) := by rw [hsum]
      _ = a * (2 * ((n - 2) * (n - 3) / 2)) + 2 * b + 2 * c₁ + 2 * c₂ := by ring
      _ = a * ((n - 2) * (n - 3)) + 2 * b + 2 * c₁ + 2 * c₂ := by rw [h2even]
  have hsum2_z : (2 : ℤ) * (Nat.factorial (n - 2) : ℤ) =
      (a : ℤ) * (((n : ℤ) - 2) * ((n : ℤ) - 3)) + 2 * (b : ℤ) + 2 * (c₁ : ℤ) + 2 * (c₂ : ℤ) := by
    have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have hn3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    have h := congrArg (fun k : ℕ => (k : ℤ)) hsum2
    push_cast at h
    rw [hn2, hn3] at h
    exact h
  have h1z : (n : ℤ) * ((a : ℤ) + (c₁ : ℤ)) = 2 * (Nat.factorial (n - 2) : ℤ) := by
    exact_mod_cast hn_ac1
  have h2z : (n : ℤ) * ((a : ℤ) + (c₂ : ℤ)) = 2 * (Nat.factorial (n - 2) : ℤ) := by
    exact_mod_cast hn_ac2
  have hmul_z : (2 : ℤ) * (n : ℤ) * (Nat.factorial (n - 2) : ℤ) =
      (n : ℤ) * (a : ℤ) * (((n : ℤ) - 2) * ((n : ℤ) - 3) - 4) +
      2 * (n : ℤ) * (b : ℤ) + 8 * (Nat.factorial (n - 2) : ℤ) := by
    have hmul := congrArg (fun x : ℤ => (n : ℤ) * x) hsum2_z
    linarith [hmul, h1z, h2z]
  have ha_eq : Yf.filter (fun y => y i₁ = j₁ ∧ y i₂ = j₂) =
      (Finset.univ : Finset (SymmetricGroup n)).filter
        (fun y => y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂) := by
    ext y; simp [Yf]
  have hb_eq : Yf.filter (fun y => y i₁ = j₂ ∧ y i₂ = j₁) =
      (Finset.univ : Finset (SymmetricGroup n)).filter
        (fun y => y ∈ Y ∧ y i₁ = j₂ ∧ y i₂ = j₁) := by
    ext y; simp [Yf]
  simpa only [a, b, ha_eq, hb_eq] using hmul_z

end OMA.P_arxiv_2506_00360_R1_H2_R1_H1

open OMA.S_arxiv_2506_00360 OMA.P_arxiv_2506_00360_R1_H2_R1_H1 in
open Classical in
theorem OMA.solution : OMA.R_arxiv_2506_00360_R1_H2_R1.H1 := by
  intro n hn6 _ hndvd hT
  rcases hT with ⟨_, Y, _, huniq⟩
  let i₁ : Fin n := ⟨0, by omega⟩
  let i₂ : Fin n := ⟨1, by omega⟩
  have hi : i₁ ≠ i₂ := by simp [i₁, i₂]
  have h1 := two_point_eq_of_tiles_transpositions (by omega) huniq hi hi
  have h2 := two_point_eq_of_tiles_transpositions (by omega) huniq hi hi.symm
  let a : ℕ := ((Finset.univ : Finset (SymmetricGroup n)).filter
      (fun y => y ∈ Y ∧ y i₁ = i₁ ∧ y i₂ = i₂)).card
  let b : ℕ := ((Finset.univ : Finset (SymmetricGroup n)).filter
      (fun y => y ∈ Y ∧ y i₁ = i₂ ∧ y i₂ = i₁)).card
  change (2 : ℤ) * (n : ℤ) * (Nat.factorial (n - 2) : ℤ) =
    (n : ℤ) * (a : ℤ) * (((n : ℤ) - 2) * ((n : ℤ) - 3) - 4) +
    2 * (n : ℤ) * (b : ℤ) + 8 * (Nat.factorial (n - 2) : ℤ) at h1
  change (2 : ℤ) * (n : ℤ) * (Nat.factorial (n - 2) : ℤ) =
    (n : ℤ) * (b : ℤ) * (((n : ℤ) - 2) * ((n : ℤ) - 3) - 4) +
    2 * (n : ℤ) * (a : ℤ) + 8 * (Nat.factorial (n - 2) : ℤ) at h2
  have hdiff : ((n : ℤ) * ((n : ℤ) - 5)) * ((n : ℤ) * ((a : ℤ) - (b : ℤ))) = 0 := by
    have hsub : ((n : ℤ) * (a : ℤ) * (((n : ℤ) - 2) * ((n : ℤ) - 3) - 4) +
        2 * (n : ℤ) * (b : ℤ) + 8 * (Nat.factorial (n - 2) : ℤ)) -
        ((n : ℤ) * (b : ℤ) * (((n : ℤ) - 2) * ((n : ℤ) - 3) - 4) +
        2 * (n : ℤ) * (a : ℤ) + 8 * (Nat.factorial (n - 2) : ℤ)) = 0 := by
      linarith
    linarith [show ((n : ℤ) * ((n : ℤ) - 5)) * ((n : ℤ) * ((a : ℤ) - (b : ℤ))) =
      ((n : ℤ) * (a : ℤ) * (((n : ℤ) - 2) * ((n : ℤ) - 3) - 4) +
        2 * (n : ℤ) * (b : ℤ) + 8 * (Nat.factorial (n - 2) : ℤ)) -
      ((n : ℤ) * (b : ℤ) * (((n : ℤ) - 2) * ((n : ℤ) - 3) - 4) +
        2 * (n : ℤ) * (a : ℤ) + 8 * (Nat.factorial (n - 2) : ℤ)) by ring]
  have hn_pos : (n : ℤ) ≠ 0 := by omega
  have hn5_pos : (n : ℤ) - 5 ≠ 0 := by omega
  have hab_z : (a : ℤ) = (b : ℤ) := by
    have h1' : (n : ℤ) * ((a : ℤ) - (b : ℤ)) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hn_pos hn5_pos)
    have h2' : (a : ℤ) - (b : ℤ) = 0 := (mul_eq_zero.mp h1').resolve_left hn_pos
    linarith
  rw [← hab_z] at h1
  have hfinal_z : ((n : ℤ) - 4) * ((n : ℤ) * ((n : ℤ) - 1) * (a : ℤ) -
      2 * (Nat.factorial (n - 2) : ℤ)) = 0 := by
    have hrew : ((n : ℤ) - 4) * ((n : ℤ) * ((n : ℤ) - 1) * (a : ℤ) -
        2 * (Nat.factorial (n - 2) : ℤ)) =
      ((n : ℤ) * (a : ℤ) * (((n : ℤ) - 2) * ((n : ℤ) - 3) - 4) +
        2 * (n : ℤ) * (a : ℤ) + 8 * (Nat.factorial (n - 2) : ℤ)) -
      (2 : ℤ) * (n : ℤ) * (Nat.factorial (n - 2) : ℤ) := by ring
    linarith
  have hn4_pos : (n : ℤ) - 4 ≠ 0 := by omega
  have hdiv_z : (n : ℤ) * ((n : ℤ) - 1) * (a : ℤ) = 2 * (Nat.factorial (n - 2) : ℤ) := by
    have h0 := (mul_eq_zero.mp hfinal_z).resolve_left hn4_pos
    linarith
  have hdiv : n * (n - 1) * a = 2 * Nat.factorial (n - 2) := by
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [← hn1] at hdiv_z
    exact_mod_cast hdiv_z
  exact hndvd ⟨a, hdiv.symm⟩
