import OMAReductions.R_arxiv_2012_15502_R1

-- Credit: @dynamicwebpaige

/-!
# Bisection-averaging proof of `OMA.R_arxiv_2012_15502_R1.H1`

Proof of `OMA.R_arxiv_2012_15502_R1.H1`: for every `D ≥ 3` and every `ε > D / 2`, any finite
simple graph `G` on `Fin n` with maximum degree at most `D` and edge expansion strictly above `ε`
must satisfy the uniform vertex bound `n < 2 * D / (2 * ε - D) + 2`.

Outline:
1. For `n ≥ 2` and `m = n / 2`, average the edge-boundary size over all `m`-element subsets
   `S ∈ powersetCard m Finset.univ`.
2. Double-count directed edges crossing `S` against the directed edge set `E` of `G`: each directed
   edge `(u, v) ∈ E` crosses exactly `Nat.choose (n - 2) (m - 1)` subsets of size `m`, and
   `E.card ≤ D * n`.
3. Apply the exact binomial identity
   `n * (n - 1) * Nat.choose (n - 2) (m - 1) = m * (n - m) * Nat.choose n m`
   to deduce `ε * (n - 1) < D * (n - m) ≤ D * (n + 1) / 2`, yielding
   `n < 2 * D / (2 * ε - D) + 2`.
4. Take `H = G`, `κ = ε`, and `K = 2 * D / (2 * ε - D) + 2`, and conclude the diameter-girth
   inequality via `OMA.R_arxiv_2012_15502_R1.diam_lt_mul_length_of_card_le`.
-/

namespace OMA.Proof_arxiv_2012_15502_R1_H1

open scoped BigOperators

private lemma choose_bisection_identity {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    n * (n - 1) * Nat.choose (n - 2) (m - 1) = m * (n - m) * Nat.choose n m := by
  have hpos : 0 < (m - 1).factorial * (n - m - 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : (n - 2).choose (m - 1) * (m - 1).factorial * (n - m - 1).factorial =
      (n - 2).factorial := by
    have hsub : (n - 2) - (m - 1) = n - m - 1 := by omega
    rw [← hsub]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : n.choose m * m.factorial * (n - m).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hfn : n * (n - 1) * (n - 2).factorial = n.factorial := by
    have hstep1 : (n - 1) * (n - 2).factorial = (n - 1).factorial := by
      have heq : n - 1 = (n - 2) + 1 := by omega
      conv_rhs => rw [heq, Nat.factorial_succ]
      rw [← heq]
    have hstep2 : n * (n - 1).factorial = n.factorial := by
      have heq : n = (n - 1) + 1 := by omega
      conv_rhs => rw [heq, Nat.factorial_succ]
      rw [← heq]
    rw [mul_assoc, hstep1, hstep2]
  have hfm : m * (m - 1).factorial = m.factorial := by
    have heq : m = (m - 1) + 1 := by omega
    conv_rhs => rw [heq, Nat.factorial_succ]
    rw [← heq]
  have hfnm : (n - m) * (n - m - 1).factorial = (n - m).factorial := by
    have heq : n - m = (n - m - 1) + 1 := by omega
    conv_rhs => rw [heq, Nat.factorial_succ]
    rw [← heq]
  calc
    n * (n - 1) * (n - 2).choose (m - 1) * ((m - 1).factorial * (n - m - 1).factorial)
        = n * (n - 1) * ((n - 2).choose (m - 1) * (m - 1).factorial * (n - m - 1).factorial) := by
          ring
    _ = n * (n - 1) * (n - 2).factorial := by rw [h1]
    _ = n.factorial := hfn
    _ = n.choose m * m.factorial * (n - m).factorial := h2.symm
    _ = n.choose m * (m * (m - 1).factorial) * ((n - m) * (n - m - 1).factorial) := by
          rw [hfm, hfnm]
    _ = m * (n - m) * n.choose m * ((m - 1).factorial * (n - m - 1).factorial) := by ring

private lemma card_powersetCard_filter_mem_notMem {n m : ℕ} (hm1 : 1 ≤ m)
    {u v : Fin n} (huv : u ≠ v) :
    (((Finset.univ : Finset (Fin n)).powersetCard m).filter
      (fun S => u ∈ S ∧ v ∉ S)).card = Nat.choose (n - 2) (m - 1) := by
  set U : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ ({u, v} : Finset (Fin n))
  set A : Finset (Finset (Fin n)) := U.powersetCard (m - 1)
  have hUcard : U.card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair huv]
  have hAcard : A.card = Nat.choose (n - 2) (m - 1) := by
    rw [Finset.card_powersetCard, hUcard]
  rw [← hAcard]
  refine (Finset.card_bij (fun T _ => insert u T) ?_ ?_ ?_).symm
  · intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTU, hTcard⟩
    have huT : u ∉ T := fun hu => by
      have hmem := hTU hu
      simp [U] at hmem
    have hvT : v ∉ T := fun hv => by
      have hmem := hTU hv
      simp [U] at hmem
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.mem_insert_self u T, ?_⟩
    · rw [Finset.card_insert_of_notMem huT, hTcard]
      omega
    · intro hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact huv rfl
      · exact hvT hv'
  · intro T₁ hT₁ T₂ hT₂ hEq
    have hu1 : u ∉ T₁ := fun hu => by
      have hmem := (Finset.mem_powersetCard.mp hT₁).1 hu
      simp [U] at hmem
    have hu2 : u ∉ T₂ := fun hu => by
      have hmem := (Finset.mem_powersetCard.mp hT₂).1 hu
      simp [U] at hmem
    have her := congr_arg (fun S => S.erase u) hEq
    rwa [Finset.erase_insert hu1, Finset.erase_insert hu2] at her
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSpow, huS, hvS⟩
    have hScard : S.card = m := (Finset.mem_powersetCard.mp hSpow).2
    refine ⟨S.erase u, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.insert_erase huS⟩
    · intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxu, hxS⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      intro hpair
      rcases Finset.mem_insert.mp hpair with rfl | hx2
      · exact hxu rfl
      · rcases Finset.mem_singleton.mp hx2 with rfl
        exact hvS hxS
    · rw [Finset.card_erase_of_mem huS, hScard]

private lemma sum_boundarySize_powersetCard {n m : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hm1 : 1 ≤ m) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard =
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => G.Adj e.1 e.2)).card *
        Nat.choose (n - 2) (m - 1) := by
  set F : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard m
  set E : Finset (Fin n × Fin n) := Finset.univ.filter (fun e => G.Adj e.1 e.2)
  have hterm : ∀ S : Finset (Fin n),
      {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard =
        (E.filter (fun e => e.1 ∈ S ∧ e.2 ∉ S)).card := by
    intro S
    have hfin : {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ hfin]
    congr 1
    ext e
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, E, Finset.mem_univ,
      true_and]
    tauto
  calc
    ∑ S ∈ F, {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard
        = ∑ S ∈ F, (E.filter (fun e => e.1 ∈ S ∧ e.2 ∉ S)).card :=
          Finset.sum_congr rfl fun S _ => hterm S
    _ = ∑ S ∈ F, ∑ e ∈ E, if e.1 ∈ S ∧ e.2 ∉ S then 1 else 0 :=
          Finset.sum_congr rfl fun S _ => Finset.card_filter _ _
    _ = ∑ e ∈ E, ∑ S ∈ F, if e.1 ∈ S ∧ e.2 ∉ S then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ E, (F.filter (fun S => e.1 ∈ S ∧ e.2 ∉ S)).card :=
          Finset.sum_congr rfl fun e _ => (Finset.card_filter _ _).symm
    _ = ∑ _e ∈ E, Nat.choose (n - 2) (m - 1) := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hadj : G.Adj e.1 e.2 := (Finset.mem_filter.mp he).2
          exact card_powersetCard_filter_mem_notMem hm1 (G.ne_of_adj hadj)
    _ = E.card * Nat.choose (n - 2) (m - 1) := by
          rw [Finset.sum_const, smul_eq_mul]

private lemma card_lt_of_cheeger_above_half_deg {ε : ℝ} {D : ℕ}
    (hthr : (D : ℝ) / 2 < ε) {n : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ D)
    (hcheeg : ∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
      ε * (S.card : ℝ) <
        ({e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard : ℝ)) :
    (n : ℝ) < 2 * (D : ℝ) / (2 * ε - (D : ℝ)) + 2 := by
  classical
  set K : ℝ := 2 * (D : ℝ) / (2 * ε - (D : ℝ)) + 2
  have hgap : 0 < 2 * ε - (D : ℝ) := by linarith
  by_cases hn : n ≤ 1
  · have hnR : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    have hfrac : 0 ≤ 2 * (D : ℝ) / (2 * ε - (D : ℝ)) := by positivity
    linarith
  · have h2 : 2 ≤ n := by omega
    set m : ℕ := n / 2
    have hm1 : 1 ≤ m := by omega
    have h2m_le : 2 * m ≤ n := by omega
    have hmn : m ≤ n - 1 := by omega
    have hn_le : n ≤ 2 * m + 1 := by omega
    set F : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard m
    have hFcard : F.card = Nat.choose n m := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hchoose_pos : 0 < Nat.choose n m := Nat.choose_pos (by omega)
    have hFne : F.Nonempty := Finset.card_pos.mp (hFcard ▸ hchoose_pos)
    have hsum_lt :
        ∑ _S ∈ F, (ε * (m : ℝ)) <
          ∑ S ∈ F,
            ({e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty hFne fun S hS => ?_
      have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
      have hlt := hcheeg S (by omega) (by omega)
      simpa [hScard] using hlt
    have hlhs : ∑ _S ∈ F, (ε * (m : ℝ)) = (Nat.choose n m : ℝ) * (ε * (m : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hFcard]
    set E : Finset (Fin n × Fin n) := Finset.univ.filter (fun e => G.Adj e.1 e.2)
    have hrhs :
        ∑ S ∈ F,
            ({e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard : ℝ) =
          (E.card : ℝ) * (Nat.choose (n - 2) (m - 1) : ℝ) := by
      rw [← Nat.cast_sum, sum_boundarySize_powersetCard G hm1, Nat.cast_mul]
    have hE_eq :
        E = Finset.univ.filter (fun e : Fin n × Fin n => e.1 ∈ Finset.univ ∧ G.Adj e.1 e.2) := by
      ext e
      simp [E]
    have hE_le : E.card ≤ D * n := by
      rw [hE_eq, OMA.R_arxiv_2012_15502_R1.card_directed_edges_from G Finset.univ]
      calc
        ∑ v ∈ (Finset.univ : Finset (Fin n)), (G.neighborSet v).ncard
            ≤ ∑ _v ∈ (Finset.univ : Finset (Fin n)), D := Finset.sum_le_sum fun v _ => hdeg v
        _ = D * n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hE_leR : (E.card : ℝ) ≤ (D : ℝ) * (n : ℝ) := by exact_mod_cast hE_le
    have hmain_lt :
        ε * (m : ℝ) * (Nat.choose n m : ℝ) <
          (D : ℝ) * (n : ℝ) * (Nat.choose (n - 2) (m - 1) : ℝ) := by
      have h1 : (Nat.choose n m : ℝ) * (ε * (m : ℝ)) <
          (E.card : ℝ) * (Nat.choose (n - 2) (m - 1) : ℝ) := by
        simpa [hlhs, hrhs] using hsum_lt
      have h2' : (E.card : ℝ) * (Nat.choose (n - 2) (m - 1) : ℝ) ≤
          (D : ℝ) * (n : ℝ) * (Nat.choose (n - 2) (m - 1) : ℝ) :=
        mul_le_mul_of_nonneg_right hE_leR (Nat.cast_nonneg _)
      linarith
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - 1 by omega)
    have hmul_lt := mul_lt_mul_of_pos_left hmain_lt hn1_pos
    have hbinomR :
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) (m - 1) : ℝ) =
          (m : ℝ) * ((n - m : ℕ) : ℝ) * (Nat.choose n m : ℝ) := by
      exact_mod_cast choose_bisection_identity h2 hm1 hmn
    have hmul_lt2 :
        ε * ((n - 1 : ℕ) : ℝ) * ((m : ℝ) * (Nat.choose n m : ℝ)) <
          (D : ℝ) * ((n - m : ℕ) : ℝ) * ((m : ℝ) * (Nat.choose n m : ℝ)) := by
      calc
        ε * ((n - 1 : ℕ) : ℝ) * ((m : ℝ) * (Nat.choose n m : ℝ))
            = ((n - 1 : ℕ) : ℝ) * (ε * (m : ℝ) * (Nat.choose n m : ℝ)) := by ring
        _ < ((n - 1 : ℕ) : ℝ) * ((D : ℝ) * (n : ℝ) * (Nat.choose (n - 2) (m - 1) : ℝ)) := hmul_lt
        _ = (D : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) (m - 1) : ℝ)) := by ring
        _ = (D : ℝ) * ((m : ℝ) * ((n - m : ℕ) : ℝ) * (Nat.choose n m : ℝ)) := by rw [hbinomR]
        _ = (D : ℝ) * ((n - m : ℕ) : ℝ) * ((m : ℝ) * (Nat.choose n m : ℝ)) := by ring
    have hmC_pos : (0 : ℝ) < (m : ℝ) * (Nat.choose n m : ℝ) :=
      mul_pos (by exact_mod_cast hm1) (by exact_mod_cast hchoose_pos)
    have hstep : ε * ((n - 1 : ℕ) : ℝ) < (D : ℝ) * ((n - m : ℕ) : ℝ) :=
      lt_of_mul_lt_mul_right hmul_lt2 hmC_pos.le
    have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hsubm : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hsub1, hsubm] at hstep
    have hnR : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hn_le
    have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    have hlin : (2 * ε - (D : ℝ)) * (n : ℝ) < 2 * ε + (D : ℝ) := by nlinarith
    have hKeq : (2 * ε - (D : ℝ)) * K = 4 * ε := by
      dsimp only [K]
      rw [mul_add, mul_div_cancel₀ _ hgap.ne']
      ring
    have hprod_lt : (2 * ε - (D : ℝ)) * (n : ℝ) < (2 * ε - (D : ℝ)) * K := by
      rw [hKeq]
      linarith
    exact lt_of_mul_lt_mul_left hprod_lt hgap.le

end OMA.Proof_arxiv_2012_15502_R1_H1

theorem OMA.solution : OMA.R_arxiv_2012_15502_R1.H1 := by
  intro ε hε D _hD hthr
  have hgap : 0 < 2 * ε - (D : ℝ) := by linarith
  have hKpos : 0 < 2 * (D : ℝ) / (2 * ε - (D : ℝ)) + 2 := by
    have hfrac : 0 ≤ 2 * (D : ℝ) / (2 * ε - (D : ℝ)) := by positivity
    linarith
  refine ⟨ε, 2 * (D : ℝ) / (2 * ε - (D : ℝ)) + 2, hε, hKpos, fun n G hdeg hcheeg => ?_⟩
  refine ⟨G, le_rfl, hcheeg, fun v w hw => ?_⟩
  have hnlt : (n : ℝ) < 2 * (D : ℝ) / (2 * ε - (D : ℝ)) + 2 :=
    OMA.Proof_arxiv_2012_15502_R1_H1.card_lt_of_cheeger_above_half_deg hthr G hdeg hcheeg
  exact OMA.R_arxiv_2012_15502_R1.diam_lt_mul_length_of_card_le G hKpos hnlt.le hw
