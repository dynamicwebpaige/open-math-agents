import OMAStatements.S_arxiv_1905_02856
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for Conjecture 1.2 of Li and Mani (arXiv:1905.02856)

We establish unconditional combinatorial and probabilistic Max-Cut infrastructure for finite
graphs and `d`-degenerate graphs:

1. **Exact edge-counting and `cutSize` identities**:
   - `2 * G.edgeSet.ncard` equals the number of ordered adjacent vertex pairs `(u, v)`.
   - `2 * cutSize G side` equals the number of ordered adjacent vertex pairs crossing `side`
     (with no parity rounding loss).
   - `cutSize G side ≤ G.edgeSet.ncard`, with equality for every proper bipartition.
2. **Greedy `(d + 1)`-coloring of `d`-degenerate finite graphs**:
   - Monotonicity and hereditary stability under induced subgraphs of `IsDegenerate`.
   - Every `d`-degenerate finite graph admits a proper coloring `col : V → Fin (d + 1)`.
3. **Classical Balanced-Color-Class Max-Cut Theorem**:
   - Averaging `cutSize` over all `k.choose (k / 2)` balanced subsets `A ⊆ Fin k` of size
     `⌊k / 2⌋` yields, for every properly `k`-colorable finite graph (`2 ≤ k`), an explicit
     bipartition `side : V → Bool` satisfying
     `(k + 1) * G.edgeSet.ncard ≤ 2 * k * cutSize G side`, and hence
     `(1 / 2 + 1 / (2 * k)) * G.edgeSet.ncard ≤ cutSize G side`.
   - For `k = 2` (including all `1`-degenerate graphs / forests), there is a bipartition
     cutting all `G.edgeSet.ncard` edges.
4. **Max-Cut for `d`-degenerate graphs**:
   - Every `d`-degenerate finite graph (`1 ≤ d`) admits a cut of size at least
     `(1 / 2 + 1 / (2 * (d + 1))) * G.edgeSet.ncard`.
   - Consequently, any finite graph of bounded degeneracy `D ≥ 1` automatically satisfies the
     Li-Mani bound for all `d ≥ 1` with constant `c = 1 / (2 * (D + 1))`.

The conjecture splits cleanly into two hypotheses according to whether the forbidden graph `H`
is acyclic (a finite forest) or contains a cycle:
- `H1`: Li-Mani Conjecture 1.2 for all finite acyclic graphs `H` (`H.IsAcyclic`).
- `H2`: Li-Mani Conjecture 1.2 for all finite graphs `H` containing a cycle (`¬ H.IsAcyclic`).
-/

namespace OMA.R_arxiv_1905_02856_R1

open OMA.S_arxiv_1905_02856
open scoped BigOperators

/-! ### Section 1: Exact edge-counting and `cutSize` lemmas -/

/-- On a finite graph with decidable adjacency, `G.edgeSet.ncard` equals `G.edgeFinset.card`. -/
theorem edgeSet_ncard_eq_card_edgeFinset {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- Twice the number of edges equals the number of ordered adjacent vertex pairs. -/
theorem two_mul_edgeSet_ncard_eq_card_ordered_adj {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard =
      (Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2)).card := by
  have hdeg :
      (Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2)).card =
        ∑ u : V, G.degree u := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg, SimpleGraph.sum_degrees_eq_twice_card_edges, edgeSet_ncard_eq_card_edgeFinset]

/-- `Set.ncard` form of the ordered-pair edge count. -/
theorem two_mul_edgeSet_ncard_eq_ncard_ordered_adj {V : Type} [Fintype V] (G : SimpleGraph V) :
    2 * G.edgeSet.ncard = {e : V × V | G.Adj e.1 e.2}.ncard := by
  classical
  have hset :
      ((Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2) : Finset (V × V)) : Set (V × V)) =
        {e : V × V | G.Adj e.1 e.2} := by
    ext e
    simp
  rw [← hset, Set.ncard_coe_finset, two_mul_edgeSet_ncard_eq_card_ordered_adj]

/-- Twice `cutSize G side` equals the exact number of ordered adjacent pairs crossing `side`. -/
theorem two_mul_cutSize_eq_card_ordered_cut {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (side : V → Bool) :
    2 * cutSize G side =
      (Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2 ∧ side e.1 ≠ side e.2)).card := by
  classical
  let S : Finset (V × V) :=
    Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2 ∧ side e.1 ≠ side e.2)
  let S₀ : Finset (V × V) :=
    Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2 ∧ side e.1 = false ∧ side e.2 = true)
  let S₁ : Finset (V × V) :=
    Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2 ∧ side e.1 = true ∧ side e.2 = false)
  have hS_union : S = S₀ ∪ S₁ := by
    ext ⟨u, v⟩
    simp only [S, S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases side u <;> cases side v <;> simp
  have hS_disj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h0 h1
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact Bool.false_ne_true (h0.2.1.symm.trans h1.2.1)
  have hcard_eq : S₀.card = S₁.card := by
    refine Finset.card_bij (fun e _ => e.swap) ?_ ?_ ?_
    · intro ⟨u, v⟩ h0
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at h0 ⊢
      exact ⟨h0.1.symm, h0.2.2, h0.2.1⟩
    · intro e₁ _ e₂ _ h
      exact Prod.swap_injective h
    · intro ⟨u, v⟩ h1
      refine ⟨(v, u), ?_, rfl⟩
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
      exact ⟨h1.1.symm, h1.2.2, h1.2.1⟩
  have hS_even : S.card = 2 * S₀.card := by
    rw [hS_union, Finset.card_union_of_disjoint hS_disj, ← hcard_eq, two_mul]
  have hset : (S : Set (V × V)) = {e : V × V | G.Adj e.1 e.2 ∧ side e.1 ≠ side e.2} := by
    ext e
    simp [S]
  have hncard : {e : V × V | G.Adj e.1 e.2 ∧ side e.1 ≠ side e.2}.ncard = S.card := by
    rw [← hset, Set.ncard_coe_finset]
  unfold cutSize
  rw [hncard, hS_even]
  omega

/-- Every cut crosses at most `G.edgeSet.ncard` edges. -/
theorem cutSize_le_edgeSet_ncard {V : Type} [Fintype V] (G : SimpleGraph V) (side : V → Bool) :
    cutSize G side ≤ G.edgeSet.ncard := by
  classical
  have h2 : 2 * cutSize G side ≤ 2 * G.edgeSet.ncard := by
    rw [two_mul_cutSize_eq_card_ordered_cut, two_mul_edgeSet_ncard_eq_card_ordered_adj]
    refine Finset.card_le_card ?_
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he.1
  omega

/-- A bipartition separating every adjacent pair cuts all edges of `G`. -/
theorem cutSize_eq_edgeSet_ncard_of_proper_bipartition {V : Type} [Fintype V]
    (G : SimpleGraph V) (side : V → Bool)
    (hside : ∀ u v : V, G.Adj u v → side u ≠ side v) :
    cutSize G side = G.edgeSet.ncard := by
  classical
  have h2 : 2 * cutSize G side = 2 * G.edgeSet.ncard := by
    rw [two_mul_cutSize_eq_card_ordered_cut, two_mul_edgeSet_ncard_eq_card_ordered_adj]
    congr 1
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, hside u v h⟩⟩
  omega

/-! ### Section 2: Degeneracy and greedy `(d + 1)`-coloring -/

/-- Degeneracy is monotone in the bound `d`. -/
theorem isDegenerate_mono {V : Type} {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (hdeg : IsDegenerate G d₁) : IsDegenerate G d₂ := by
  intro S hS
  obtain ⟨v, hvS, hvdeg⟩ := hdeg S hS
  exact ⟨v, hvS, le_trans hvdeg hd⟩

/-- Degeneracy is inherited by every induced subgraph `G.induce T`. -/
theorem isDegenerate_induce {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hdeg : IsDegenerate G d) (T : Set V) : IsDegenerate (G.induce T) d := by
  intro S' hS'
  let S : Set V := Subtype.val '' S'
  have hS_ne : S.Nonempty := hS'.image Subtype.val
  obtain ⟨v, hvS, hvdeg⟩ := hdeg S hS_ne
  obtain ⟨w, hwS', rfl⟩ := hvS
  refine ⟨w, hwS', ?_⟩
  have hinj :
      Set.ncard (Subtype.val '' {u' : T | u' ∈ S' ∧ (G.induce T).Adj w u'}) =
        Set.ncard {u' : T | u' ∈ S' ∧ (G.induce T).Adj w u'} :=
    Set.ncard_image_of_injective _ Subtype.val_injective
  have hsub :
      Subtype.val '' {u' : T | u' ∈ S' ∧ (G.induce T).Adj w u'} ⊆
        {u : V | u ∈ S ∧ G.Adj w.1 u} := by
    rintro u ⟨u', ⟨hu'S', hadj⟩, rfl⟩
    exact ⟨⟨u', hu'S', rfl⟩, hadj⟩
  calc
    {u' : T | u' ∈ S' ∧ (G.induce T).Adj w u'}.ncard
        = (Subtype.val '' {u' : T | u' ∈ S' ∧ (G.induce T).Adj w u'}).ncard := hinj.symm
    _ ≤ {u : V | u ∈ S ∧ G.Adj w.1 u}.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ d := hvdeg

/-- Every `d`-degenerate finite graph admits a proper `(d + 1)`-coloring. -/
theorem exists_coloring_of_isDegenerate {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (hdeg : IsDegenerate G d) :
    ∃ col : V → Fin (d + 1), ∀ u v : V, G.Adj u v → col u ≠ col v := by
  suffices h :
      ∀ (n : ℕ) (U : Type) [Fintype U] (H : SimpleGraph U),
        Fintype.card U = n → IsDegenerate H d →
        ∃ col : U → Fin (d + 1), ∀ u v : U, H.Adj u v → col u ≠ col v from
    h (Fintype.card V) V G rfl hdeg
  intro n
  induction n with
  | zero =>
    intro U _ H hcard _
    have hempty : IsEmpty U := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨fun u => hempty.elim u, fun u => hempty.elim u⟩
  | succ n ih =>
    intro U _ H hcard hdegU
    classical
    have hne : (Set.univ : Set U).Nonempty := by
      have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
      exact Set.univ_nonempty
    obtain ⟨v₀, _, hv₀_deg⟩ := hdegU Set.univ hne
    let T : Set U := {u : U | u ≠ v₀}
    let H' : SimpleGraph T := H.induce T
    have hcardT : Fintype.card T = n := by
      have h1 := Fintype.card_subtype_compl (fun u : U => u = v₀)
      have h2 : Fintype.card {u : U // u = v₀} = 1 := Fintype.card_unique
      change Fintype.card {u : U // ¬ u = v₀} = n
      omega
    have hdegH' : IsDegenerate H' d := isDegenerate_induce hdegU T
    obtain ⟨col', hcol'⟩ := ih T H' hcardT hdegH'
    let nbrs : Finset T := Finset.univ.filter (fun u : T => H.Adj v₀ u.1)
    let used : Finset (Fin (d + 1)) := nbrs.image col'
    have hnbrs_le : nbrs.card ≤ d := by
      have hinj :
          (Subtype.val '' (nbrs : Set T)).ncard = (nbrs : Set T).ncard :=
        Set.ncard_image_of_injective _ Subtype.val_injective
      have hsub : Subtype.val '' (nbrs : Set T) ⊆ {u : U | u ∈ Set.univ ∧ H.Adj v₀ u} := by
        rintro u ⟨u', hu', rfl⟩
        have hu'' : H.Adj v₀ u'.1 := by
          simpa [nbrs] using hu'
        exact ⟨Set.mem_univ _, hu''⟩
      calc
        nbrs.card = (nbrs : Set T).ncard := (Set.ncard_coe_finset nbrs).symm
        _ = (Subtype.val '' (nbrs : Set T)).ncard := hinj.symm
        _ ≤ {u : U | u ∈ Set.univ ∧ H.Adj v₀ u}.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ d := hv₀_deg
    have hused_lt : used.card < Fintype.card (Fin (d + 1)) := by
      have h1 : used.card ≤ nbrs.card := Finset.card_image_le
      have h2 : Fintype.card (Fin (d + 1)) = d + 1 := Fintype.card_fin (d + 1)
      omega
    have hfree_ne : (Finset.univ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (Fin (d + 1))) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle : Fintype.card (Fin (d + 1)) ≤ used.card := by
        simpa using Finset.card_le_card hsub
      omega
    obtain ⟨c₀, hc₀⟩ := hfree_ne
    have hc₀_not_used : c₀ ∉ used := (Finset.mem_sdiff.mp hc₀).2
    refine ⟨fun u => if h : u = v₀ then c₀ else col' ⟨u, h⟩, ?_⟩
    intro u v hadj
    by_cases hu : u = v₀
    · subst hu
      have hv : v ≠ u := hadj.ne'
      simp only [↓reduceDIte, hv]
      intro heq
      apply hc₀_not_used
      rw [heq]
      refine Finset.mem_image.mpr ⟨⟨v, hv⟩, ?_, rfl⟩
      simp [nbrs, hadj]
    · by_cases hv : v = v₀
      · subst hv
        simp only [hu, ↓reduceDIte]
        intro heq
        apply hc₀_not_used
        rw [← heq]
        refine Finset.mem_image.mpr ⟨⟨u, hu⟩, ?_, rfl⟩
        simp [nbrs, hadj.symm]
      · simp only [hu, hv, ↓reduceDIte]
        exact hcol' ⟨u, hu⟩ ⟨v, hv⟩ hadj

/-! ### Section 3: Classical Balanced-Color-Class Max-Cut Theorem -/

private lemma choose_balanced_identity (k r : ℕ) (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hr2 : r < k) :
    k * (k - 1) * Nat.choose (k - 2) (r - 1) = r * (k - r) * Nat.choose k r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr1
  have hjm : j ≤ m := by omega
  have h1 : (2 + m) * Nat.choose (1 + m) j = (1 + j) * Nat.choose (2 + m) (1 + j) := by
    have hstep := Nat.add_one_mul_choose_eq (1 + m) j
    rw [show 1 + m + 1 = 2 + m by omega, show j + 1 = 1 + j by omega] at hstep
    linarith
  have h2 : (1 + m) * Nat.choose m j = (1 + m - j) * Nat.choose (1 + m) j := by
    have hs1 : Nat.choose m j = Nat.choose m (m - j) := (Nat.choose_symm hjm).symm
    have hs2 : Nat.choose (1 + m) j = Nat.choose (1 + m) (1 + m - j) :=
      (Nat.choose_symm (by omega : j ≤ 1 + m)).symm
    have hstep := Nat.add_one_mul_choose_eq m (m - j)
    have hsub : m - j + 1 = 1 + m - j := by omega
    have hadd : m + 1 = 1 + m := by omega
    rw [hs1, hs2, ← hsub, ← hadd]
    linarith
  have hsubk2 : 2 + m - 2 = m := by omega
  have hsubk1 : 2 + m - 1 = 1 + m := by omega
  have hsubr1 : 1 + j - 1 = j := by omega
  have hsubkr : 2 + m - (1 + j) = 1 + m - j := by omega
  rw [hsubk2, hsubk1, hsubr1, hsubkr]
  calc
    (2 + m) * (1 + m) * Nat.choose m j
        = (2 + m) * ((1 + m) * Nat.choose m j) := by ring
    _ = (2 + m) * ((1 + m - j) * Nat.choose (1 + m) j) := by rw [h2]
    _ = (1 + m - j) * ((2 + m) * Nat.choose (1 + m) j) := by ring
    _ = (1 + m - j) * ((1 + j) * Nat.choose (2 + m) (1 + j)) := by rw [h1]
    _ = (1 + j) * (1 + m - j) * Nat.choose (2 + m) (1 + j) := by ring

private lemma balanced_choose_ineq (k : ℕ) (hk : 2 ≤ k) :
    (k + 1) * Nat.choose k (k / 2) ≤ 2 * k * (2 * Nat.choose (k - 2) (k / 2 - 1)) := by
  set r := k / 2
  have hr1 : 1 ≤ r := by omega
  have hr2 : r < k := by omega
  have hk1_pos : 0 < k - 1 := by omega
  have h4r : (k + 1) * (k - 1) ≤ 4 * r * (k - r) := by
    have hmod : k = 2 * r ∨ k = 2 * r + 1 := by omega
    rcases hmod with h | h
    · have hkr : k - r = r := by omega
      have hkm1 : k - 1 = 2 * r - 1 := by omega
      rw [hkr, hkm1, h]
      zify [show 1 ≤ 2 * r by omega]
      nlinarith
    · have hkr : k - r = r + 1 := by omega
      have hkm1 : k - 1 = 2 * r := by omega
      rw [hkr, hkm1, h]
      ring_nf
      exact le_refl _
  have hid := choose_balanced_identity k r hk hr1 hr2
  have hmul :
      (k - 1) * ((k + 1) * Nat.choose k r) ≤
        (k - 1) * (2 * k * (2 * Nat.choose (k - 2) (r - 1))) := by
    calc
      (k - 1) * ((k + 1) * Nat.choose k r)
          = (k + 1) * (k - 1) * Nat.choose k r := by ring
      _ ≤ 4 * r * (k - r) * Nat.choose k r := Nat.mul_le_mul_right _ h4r
      _ = 4 * (r * (k - r) * Nat.choose k r) := by ring
      _ = 4 * (k * (k - 1) * Nat.choose (k - 2) (r - 1)) := by rw [hid]
      _ = (k - 1) * (2 * k * (2 * Nat.choose (k - 2) (r - 1))) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hk1_pos

private lemma card_powersetCard_mem_not_mem (k r : ℕ) (hr : 1 ≤ r) (a b : Fin k) (hab : a ≠ b) :
    (((Finset.univ : Finset (Fin k)).powersetCard r).filter (fun A => a ∈ A ∧ b ∉ A)).card =
      Nat.choose (k - 2) (r - 1) := by
  let U : Finset (Fin k) := ((Finset.univ : Finset (Fin k)).erase a).erase b
  have hU_card : U.card = k - 2 := by
    have hb : b ∈ (Finset.univ : Finset (Fin k)).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hbij :
      (((Finset.univ : Finset (Fin k)).powersetCard r).filter (fun A => a ∈ A ∧ b ∉ A)).card =
        (U.powersetCard (r - 1)).card := by
    refine Finset.card_bij (fun A _ => A.erase a) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
      refine ⟨?_, ?_⟩
      · intro x hx
        have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
        have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
        have hxb : x ≠ b := fun h => hA.2.2 (h ▸ hxA)
        exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩
      · rw [Finset.card_erase_of_mem hA.2.1, hA.1.2]
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [Finset.mem_filter] at hA₁ hA₂
      rw [← Finset.insert_erase hA₁.2.1, ← Finset.insert_erase hA₂.2.1, heq]
    · intro B hB
      simp only [Finset.mem_powersetCard] at hB
      have haB : a ∉ B := fun ha => (Finset.mem_erase.mp (Finset.mem_erase.mp (hB.1 ha)).2).1 rfl
      have hbB : b ∉ B := fun hb => (Finset.mem_erase.mp (hB.1 hb)).1 rfl
      refine ⟨insert a B, ?_, Finset.erase_insert haB⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self a B, ?_⟩
      · rw [Finset.card_insert_of_notMem haB, hB.2]
        omega
      · intro hb
        rcases Finset.mem_insert.mp hb with hba | hb'
        · exact hab hba.symm
        · exact hbB hb'
  rw [hbij, Finset.card_powersetCard, hU_card]

private lemma card_powersetCard_separating (k r : ℕ) (hr : 1 ≤ r) (a b : Fin k) (hab : a ≠ b) :
    (((Finset.univ : Finset (Fin k)).powersetCard r).filter
        (fun A => decide (a ∈ A) ≠ decide (b ∈ A))).card =
      2 * Nat.choose (k - 2) (r - 1) := by
  let 𝓑 := (Finset.univ : Finset (Fin k)).powersetCard r
  let S₁ := 𝓑.filter (fun A => a ∈ A ∧ b ∉ A)
  let S₂ := 𝓑.filter (fun A => b ∈ A ∧ a ∉ A)
  have hunion :
      𝓑.filter (fun A => decide (a ∈ A) ≠ decide (b ∈ A)) = S₁ ∪ S₂ := by
    ext A
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.1
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_powersetCard_mem_not_mem k r hr a b hab,
    card_powersetCard_mem_not_mem k r hr b a hab.symm, two_mul]

/-- Exact sum of `cutSize` over all balanced color subsets of size `r ≥ 1`. -/
theorem sum_cutSize_powersetCard {V : Type} [Fintype V] (G : SimpleGraph V) (k r : ℕ)
    (hr : 1 ≤ r) (col : V → Fin k) (hcol : ∀ u v : V, G.Adj u v → col u ≠ col v) :
    ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
        cutSize G (fun v => decide (col v ∈ A)) =
      G.edgeSet.ncard * (2 * Nat.choose (k - 2) (r - 1)) := by
  classical
  let 𝓑 := (Finset.univ : Finset (Fin k)).powersetCard r
  let E : Finset (V × V) := Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2)
  have h2 :
      2 * (∑ A ∈ 𝓑, cutSize G (fun v => decide (col v ∈ A))) =
        2 * (G.edgeSet.ncard * (2 * Nat.choose (k - 2) (r - 1))) := by
    rw [Finset.mul_sum]
    have hterm :
        ∀ A ∈ 𝓑,
          2 * cutSize G (fun v => decide (col v ∈ A)) =
            ∑ e ∈ E, if decide (col e.1 ∈ A) ≠ decide (col e.2 ∈ A) then 1 else 0 := by
      intro A _
      rw [two_mul_cutSize_eq_card_ordered_cut, ← Finset.card_filter]
      congr 1
      ext e
      simp [E]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hinner :
        ∀ e ∈ E,
          (∑ A ∈ 𝓑, if decide (col e.1 ∈ A) ≠ decide (col e.2 ∈ A) then 1 else 0) =
            2 * Nat.choose (k - 2) (r - 1) := by
      intro e he
      have hadj : G.Adj e.1 e.2 := (Finset.mem_filter.mp he).2
      rw [← Finset.card_filter]
      exact card_powersetCard_separating k r hr (col e.1) (col e.2) (hcol e.1 e.2 hadj)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have hE : E.card = 2 * G.edgeSet.ncard := (two_mul_edgeSet_ncard_eq_card_ordered_adj G).symm
    rw [hE, mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2

/-- Integer-exact Balanced-Color-Class Max-Cut Theorem: every properly `k`-colorable finite graph
(`2 ≤ k`) admits a bipartition `side` with `(k + 1) * |E(G)| ≤ 2 * k * cutSize G side`. -/
theorem exists_cut_nat_of_coloring {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hk : 2 ≤ k) (col : V → Fin k) (hcol : ∀ u v : V, G.Adj u v → col u ≠ col v) :
    ∃ side : V → Bool, (k + 1) * G.edgeSet.ncard ≤ 2 * k * cutSize G side := by
  let r := k / 2
  have hr1 : 1 ≤ r := by omega
  have hrk : r ≤ k := by omega
  let 𝓑 := (Finset.univ : Finset (Fin k)).powersetCard r
  have h𝓑_card : 𝓑.card = Nat.choose k r := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h𝓑_ne : 𝓑.Nonempty := by
    rw [← Finset.card_pos, h𝓑_card]
    exact Nat.choose_pos hrk
  have hsum :
      𝓑.card * ((k + 1) * G.edgeSet.ncard) ≤
        ∑ A ∈ 𝓑, (2 * k * cutSize G (fun v => decide (col v ∈ A))) := by
    rw [← Finset.mul_sum, sum_cutSize_powersetCard G k r hr1 col hcol, h𝓑_card]
    have hineq := balanced_choose_ineq k hk
    calc
      Nat.choose k r * ((k + 1) * G.edgeSet.ncard)
          = G.edgeSet.ncard * ((k + 1) * Nat.choose k r) := by ring
      _ ≤ G.edgeSet.ncard * (2 * k * (2 * Nat.choose (k - 2) (r - 1))) :=
          Nat.mul_le_mul_left _ hineq
      _ = 2 * k * (G.edgeSet.ncard * (2 * Nat.choose (k - 2) (r - 1))) := by ring
  by_contra hnone
  push Not at hnone
  have hlt :
      ∑ A ∈ 𝓑, (2 * k * cutSize G (fun v => decide (col v ∈ A))) <
        ∑ _A ∈ 𝓑, ((k + 1) * G.edgeSet.ncard) :=
    Finset.sum_lt_sum_of_nonempty h𝓑_ne fun A _ => hnone (fun v => decide (col v ∈ A))
  rw [Finset.sum_const, smul_eq_mul] at hlt
  omega

/-- Classical Balanced-Color-Class Max-Cut Theorem: every properly `k`-colorable finite graph
(`2 ≤ k`) admits a bipartition cutting at least `(1 / 2 + 1 / (2 * k)) * |E(G)|` edges. -/
theorem exists_cut_of_coloring {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hk : 2 ≤ k) (col : V → Fin k) (hcol : ∀ u v : V, G.Adj u v → col u ≠ col v) :
    ∃ side : V → Bool,
      (1 / 2 + 1 / (2 * (k : ℝ))) * (G.edgeSet.ncard : ℝ) ≤ (cutSize G side : ℝ) := by
  obtain ⟨side, hside⟩ := exists_cut_nat_of_coloring G k hk col hcol
  refine ⟨side, ?_⟩
  have hcast : ((k : ℝ) + 1) * (G.edgeSet.ncard : ℝ) ≤ 2 * (k : ℝ) * (cutSize G side : ℝ) := by
    exact_mod_cast hside
  have hkpos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hcoeff : (1 : ℝ) / 2 + 1 / (2 * (k : ℝ)) = ((k : ℝ) + 1) / (2 * (k : ℝ)) := by
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hcoeff, div_mul_eq_mul_div, div_le_iff₀ hkpos]
  linarith

/-- Every properly `2`-colorable finite graph admits a bipartition cutting all its edges. -/
theorem exists_cut_eq_edges_of_two_coloring {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 2) (hcol : ∀ u v : V, G.Adj u v → col u ≠ col v) :
    ∃ side : V → Bool, cutSize G side = G.edgeSet.ncard := by
  refine ⟨fun v => decide (col v = 0), cutSize_eq_edgeSet_ncard_of_proper_bipartition G _ ?_⟩
  intro u v hadj
  have hne := hcol u v hadj
  have hu := (col u).isLt
  have hv := (col v).isLt
  intro heq
  apply hne
  ext
  by_cases h0 : col u = 0
  · have h1 : col v = 0 := by
      simpa [h0] using heq.symm
    rw [h0, h1]
  · have h1 : col v ≠ 0 := by
      simpa [h0] using heq.symm
    have hu1 : (col u).val = 1 := by
      have : (col u).val ≠ 0 := fun h => h0 (Fin.ext h)
      omega
    have hv1 : (col v).val = 1 := by
      have : (col v).val ≠ 0 := fun h => h1 (Fin.ext h)
      omega
    omega

/-! ### Section 4: Max-Cut bounds for `d`-degenerate finite graphs -/

/-- Every `d`-degenerate finite graph (`1 ≤ d`) admits a cut of size at least
`(1 / 2 + 1 / (2 * (d + 1))) * |E(G)|`. -/
theorem exists_cut_of_isDegenerate {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (hd : 1 ≤ d) (hdeg : IsDegenerate G d) :
    ∃ side : V → Bool,
      (1 / 2 + 1 / (2 * ((d : ℝ) + 1))) * (G.edgeSet.ncard : ℝ) ≤ (cutSize G side : ℝ) := by
  obtain ⟨col, hcol⟩ := exists_coloring_of_isDegenerate G d hdeg
  obtain ⟨side, hside⟩ := exists_cut_of_coloring G (d + 1) (by omega) col hcol
  refine ⟨side, ?_⟩
  simpa [Nat.cast_add, Nat.cast_one] using hside

/-- Every `1`-degenerate finite graph (in particular every finite forest) admits a bipartition
cutting all its edges. -/
theorem exists_cut_eq_edges_of_one_degenerate {V : Type} [Fintype V] (G : SimpleGraph V)
    (hdeg : IsDegenerate G 1) :
    ∃ side : V → Bool, cutSize G side = G.edgeSet.ncard := by
  obtain ⟨col, hcol⟩ := exists_coloring_of_isDegenerate G 1 hdeg
  exact exists_cut_eq_edges_of_two_coloring G col hcol

/-- Any finite graph that is `D`-degenerate (`1 ≤ D`) satisfies the Li-Mani Max-Cut bound
uniformly over all `d ≥ 1` with constant `1 / (2 * (D + 1))`. -/
theorem exists_cut_of_isDegenerate_sqrt {V : Type} [Fintype V] (G : SimpleGraph V) (d D : ℕ)
    (hd : 1 ≤ d) (hD : 1 ≤ D) (hdeg : IsDegenerate G D) :
    ∃ side : V → Bool,
      (1 / 2 + (1 / (2 * ((D : ℝ) + 1))) / Real.sqrt (d : ℝ)) * (G.edgeSet.ncard : ℝ) ≤
        (cutSize G side : ℝ) := by
  obtain ⟨side, hside⟩ := exists_cut_of_isDegenerate G D hD hdeg
  refine ⟨side, le_trans ?_ hside⟩
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hdR
  have hc_nonneg : (0 : ℝ) ≤ 1 / (2 * ((D : ℝ) + 1)) := by positivity
  have hdiv : (1 / (2 * ((D : ℝ) + 1))) / Real.sqrt (d : ℝ) ≤ 1 / (2 * ((D : ℝ) + 1)) :=
    div_le_self hc_nonneg hsqrt
  have hm_nonneg : (0 : ℝ) ≤ (G.edgeSet.ncard : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (by linarith) hm_nonneg

/-! ### Section 5: Reduction hypotheses and main theorem -/

/-- Conjecture 1.2 of Li and Mani restricted to finite acyclic graphs (forests). -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), H.IsAcyclic →
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
        1 ≤ d → 1 ≤ G.edgeSet.ncard → OMA.S_arxiv_1905_02856.IsDegenerate G d →
        ¬ OMA.S_arxiv_1905_02856.ContainsSubgraph G H →
        ∃ side : V → Bool,
          (1 / 2 + c / Real.sqrt (d : ℝ)) * (G.edgeSet.ncard : ℝ) ≤
            (OMA.S_arxiv_1905_02856.cutSize G side : ℝ)

/-- Conjecture 1.2 of Li and Mani restricted to finite graphs containing a cycle. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), ¬ H.IsAcyclic →
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
        1 ≤ d → 1 ≤ G.edgeSet.ncard → OMA.S_arxiv_1905_02856.IsDegenerate G d →
        ¬ OMA.S_arxiv_1905_02856.ContainsSubgraph G H →
        ∃ side : V → Bool,
          (1 / 2 + c / Real.sqrt (d : ℝ)) * (G.edgeSet.ncard : ℝ) ≤
            (OMA.S_arxiv_1905_02856.cutSize G side : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1905_02856.main := by
  intro h1 h2 W _ H
  by_cases hacyc : H.IsAcyclic
  · exact h1 W H hacyc
  · exact h2 W H hacyc

end OMA.R_arxiv_1905_02856_R1
