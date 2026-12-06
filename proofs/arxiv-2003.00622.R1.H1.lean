import OMAReductions.R_arxiv_2003_00622_R1

-- Proof of step H1 of reduction R1 of arxiv-2003.00622 (Hypergraph blowups of even paths)
-- Credit: @dynamicwebpaige
-- Proves H1 unconditionally for all a, b, k with 1 <= a <= b, 3 <= a + b, 2 <= k:
-- (1) sharp Turan lower bound crosscutSize n (a + b) (k - 1) <= turanNumber n (2 * k) a b
--     via the crosscut family meeting {0, ..., k - 2} and a pigeonhole matching argument;
-- (2) positivity crosscutSize n (a + b) (k - 1) > 0 for all n >= a + b;
-- (3) exact Pascal telescoping identity and leading asymptotic
--     crosscutSize n (a + b) (k - 1) / ((k - 1) * (n - 1).choose (a + b - 1)) -> 1.

/-! ### Exact sharp lower bound via the crosscut family -/

private lemma card_filter_ge_fin (n t : ℕ) :
    (Finset.univ.filter (fun x : Fin n => t ≤ x.val)).card = n - t := by
  have himg : (Finset.univ.filter (fun x : Fin n => t ≤ x.val)).image Fin.val = Finset.Ico t n := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨m, h2⟩, h1, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

private lemma crosscutSize_le_turanNumber (a b k n : ℕ) (hk : 2 ≤ k) :
    OMA.S_arxiv_2003_00622.crosscutSize n (a + b) (k - 1) ≤
      OMA.S_arxiv_2003_00622.turanNumber n (2 * k) a b := by
  classical
  let r : ℕ := a + b
  let t : ℕ := k - 1
  let edges : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard r
  let high : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => t ≤ x.val)
  let avoid : Finset (Finset (Fin n)) := high.powersetCard r
  let Ψ : Finset (Finset (Fin n)) := edges \ avoid
  have havoid_sub : avoid ⊆ edges := Finset.powersetCard_mono (Finset.subset_univ high)
  have hΨ_sub : Ψ ⊆ edges := Finset.sdiff_subset
  have hΨ_card : Ψ.card = OMA.S_arxiv_2003_00622.crosscutSize n r t := by
    rw [Finset.card_sdiff_of_subset havoid_sub]
    simp only [edges, avoid, high, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      card_filter_ge_fin, OMA.S_arxiv_2003_00622.crosscutSize]
  have hΨ_hit : ∀ e ∈ Ψ, ∃ x : Fin n, x ∈ e ∧ x.val < t := by
    intro e he
    rw [Finset.mem_sdiff] at he
    have he_card : e.card = r := (Finset.mem_powersetCard.mp he.1).2
    have hnot_sub : ¬ e ⊆ high := fun hsub =>
      he.2 (Finset.mem_powersetCard.mpr ⟨hsub, he_card⟩)
    by_contra hall
    exact hnot_sub (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x,
      Nat.le_of_not_lt (fun hlt => hall ⟨x, hx, hlt⟩)⟩)
  have hno_path : ¬ OMA.S_arxiv_2003_00622.containsPath Ψ (2 * k) a b := by
    rintro ⟨A, _, hdisj, hedges⟩
    have hpick : ∀ j : Fin k, ∃ x : Fin n,
        x ∈ A (⟨2 * j.val, by omega⟩ : Fin (2 * k)).castSucc ∪
          A (⟨2 * j.val, by omega⟩ : Fin (2 * k)).succ ∧ x.val < t :=
      fun j => hΨ_hit _ (hedges ⟨2 * j.val, by omega⟩)
    let f : Fin k → Fin t := fun j =>
      ⟨(Classical.choose (hpick j)).val, (Classical.choose_spec (hpick j)).2⟩
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ hjeq
      by_contra hne
      have hval_ne : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
      have hval : (Classical.choose (hpick j₁)).val = (Classical.choose (hpick j₂)).val :=
        congrArg (fun x : Fin t => x.val) hjeq
      have hv_eq : Classical.choose (hpick j₁) = Classical.choose (hpick j₂) :=
        Fin.ext hval
      have hmem₁ := (Classical.choose_spec (hpick j₁)).1
      have hmem₂ := (Classical.choose_spec (hpick j₂)).1
      rw [← hv_eq] at hmem₂
      rcases Finset.mem_union.mp hmem₁ with h1 | h1 <;>
        rcases Finset.mem_union.mp hmem₂ with h2 | h2
      · exact Finset.disjoint_left.mp
          (hdisj _ _ (fun h => hval_ne (by have := congrArg Fin.val h; dsimp at this; omega))) h1 h2
      · exact Finset.disjoint_left.mp
          (hdisj _ _ (fun h => hval_ne (by have := congrArg Fin.val h; dsimp at this; omega))) h1 h2
      · exact Finset.disjoint_left.mp
          (hdisj _ _ (fun h => hval_ne (by have := congrArg Fin.val h; dsimp at this; omega))) h1 h2
      · exact Finset.disjoint_left.mp
          (hdisj _ _ (fun h => hval_ne (by have := congrArg Fin.val h; dsimp at this; omega))) h1 h2
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin] at hcard
    omega
  unfold OMA.S_arxiv_2003_00622.turanNumber
  dsimp only
  have hmem : Ψ ∈ edges.powerset.filter
      (fun H => ¬ OMA.S_arxiv_2003_00622.containsPath H (2 * k) a b) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΨ_sub, hno_path⟩
  exact le_trans (le_of_eq hΨ_card.symm) (Finset.le_sup (f := Finset.card) hmem)

/-! ### Positivity, Pascal telescoping, and leading asymptotic of crosscutSize -/

private lemma crosscutSize_pos (n r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) (hn : r ≤ n) :
    0 < OMA.S_arxiv_2003_00622.crosscutSize n r t := by
  unfold OMA.S_arxiv_2003_00622.crosscutSize
  have h1 : (n - t).choose r ≤ (n - 1).choose r := Nat.choose_le_choose r (by omega)
  have h2 : n.choose r = (n - 1).choose (r - 1) + (n - 1).choose r := by
    have hchoose := Nat.choose_succ_succ (n - 1) (r - 1)
    have hn1 : (n - 1).succ = n := by omega
    have hr1 : (r - 1).succ = r := by omega
    rwa [hn1, hr1] at hchoose
  have h3 : 0 < (n - 1).choose (r - 1) := Nat.choose_pos (by omega)
  omega

private lemma crosscutSize_eq_sum (n r t : ℕ) (hr : 1 ≤ r) (htn : t ≤ n) :
    OMA.S_arxiv_2003_00622.crosscutSize n r t =
      ∑ j ∈ Finset.range t, (n - 1 - j).choose (r - 1) := by
  induction t with
  | zero =>
    simp [OMA.S_arxiv_2003_00622.crosscutSize]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    unfold OMA.S_arxiv_2003_00622.crosscutSize
    have hstep : (n - t).choose r = (n - 1 - t).choose (r - 1) + (n - (t + 1)).choose r := by
      have hchoose := Nat.choose_succ_succ (n - 1 - t) (r - 1)
      have h1 : (n - 1 - t).succ = n - t := by omega
      have h2 : (r - 1).succ = r := by omega
      have h3 : n - 1 - t = n - (t + 1) := by omega
      rw [h1, h2] at hchoose
      rw [← h3]
      exact hchoose
    have hle1 : (n - (t + 1)).choose r ≤ (n - t).choose r := Nat.choose_le_choose r (by omega)
    have hle2 : (n - t).choose r ≤ n.choose r := Nat.choose_le_choose r (by omega)
    omega

private lemma tendsto_sub_div_sub (c d : ℕ) :
    Filter.Tendsto (fun n : ℕ => ((n - c : ℕ) : ℝ) / ((n - d : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
  have hc : Filter.Tendsto (fun n : ℕ => (c : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hd : Filter.Tendsto (fun n : ℕ => (d : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnum : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - (c : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hc
  have hden : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - (d : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hd
  have hq : Filter.Tendsto
      (fun n : ℕ => ((1 : ℝ) - (c : ℝ) / (n : ℝ)) / ((1 : ℝ) - (d : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 1) := by
    have h := hnum.div hden one_ne_zero
    rw [div_one] at h
    exact h
  refine hq.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max c d + 1)] with n hn
  have hcn : c ≤ n := le_trans (le_max_left c d) (by omega)
  have hdn : d ≤ n := le_trans (le_max_right c d) (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub hcn, Nat.cast_sub hdn]
  field_simp

private lemma tendsto_choose_ratio (j m : ℕ) :
    Filter.Tendsto (fun n : ℕ => ((n - 1 - j).choose m : ℝ) / ((n - 1).choose m : ℝ))
      Filter.atTop (nhds 1) := by
  have hprod : Filter.Tendsto
      (fun n : ℕ => ∏ i ∈ Finset.range m,
        (((n - (1 + j + i) : ℕ) : ℝ) / ((n - (1 + i) : ℕ) : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa only [Finset.prod_const_one] using
      tendsto_finsetProd (Finset.range m) (fun i _ => tendsto_sub_div_sub (1 + j + i) (1 + i))
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 + j + m)] with n _
  have hfac : ((m.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  calc ∏ i ∈ Finset.range m, (((n - (1 + j + i) : ℕ) : ℝ) / ((n - (1 + i) : ℕ) : ℝ))
      = (∏ i ∈ Finset.range m, ((n - (1 + j + i) : ℕ) : ℝ)) /
          (∏ i ∈ Finset.range m, ((n - (1 + i) : ℕ) : ℝ)) := by
        rw [Finset.prod_div_distrib]
    _ = (∏ i ∈ Finset.range m, ((n - 1 - j - i : ℕ) : ℝ)) /
          (∏ i ∈ Finset.range m, ((n - 1 - i : ℕ) : ℝ)) := by
        congr 1
        · refine Finset.prod_congr rfl (fun i _ => ?_)
          congr 1
          omega
        · refine Finset.prod_congr rfl (fun i _ => ?_)
          congr 1
          omega
    _ = ((n - 1 - j).descFactorial m : ℝ) / ((n - 1).descFactorial m : ℝ) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
          Nat.cast_prod, Nat.cast_prod]
    _ = (((m.factorial * (n - 1 - j).choose m : ℕ) : ℝ)) /
          (((m.factorial * (n - 1).choose m : ℕ) : ℝ)) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    _ = ((n - 1 - j).choose m : ℝ) / ((n - 1).choose m : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hfac]

private lemma tendsto_crosscutSize_div (r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    Filter.Tendsto
      (fun n : ℕ =>
        (OMA.S_arxiv_2003_00622.crosscutSize n r t : ℝ) /
          ((t : ℝ) * ((n - 1).choose (r - 1) : ℝ)))
      Filter.atTop (nhds 1) := by
  have hsum : Filter.Tendsto
      (fun n : ℕ =>
        ∑ j ∈ Finset.range t, (((n - 1 - j).choose (r - 1) : ℝ) / ((n - 1).choose (r - 1) : ℝ)))
      Filter.atTop (nhds (t : ℝ)) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
      tendsto_finsetSum (Finset.range t) (fun j _ => tendsto_choose_ratio j (r - 1))
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : Filter.Tendsto
      (fun n : ℕ =>
        (∑ j ∈ Finset.range t, (((n - 1 - j).choose (r - 1) : ℝ) / ((n - 1).choose (r - 1) : ℝ))) /
          (t : ℝ))
      Filter.atTop (nhds 1) := by
    simpa only [div_self ht0] using hsum.div_const (t : ℝ)
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop t] with n hn
  rw [crosscutSize_eq_sum n r t hr hn, Nat.cast_sum, ← Finset.sum_div, div_div, mul_comm]

theorem OMA.solution : OMA.R_arxiv_2003_00622_R1.H1 := by
  intro a b k _ _ hab _ hk
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact crosscutSize_le_turanNumber a b k n hk
  · intro n hn
    exact crosscutSize_pos n (a + b) (k - 1) (by omega) (by omega) hn
  · exact tendsto_crosscutSize_div (a + b) (k - 1) (by omega) (by omega)
