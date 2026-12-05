import OMAStatements.S_arxiv_2012_15502

-- Credit: @dynamicwebpaige

/-!
# Reduction of Benjamini-Fraczyk-Kun Conjecture 1.1 on bounded-degree expanders

Reduction of `OMA.S_arxiv_2012_15502.main` (Benjamini, Fraczyk, and Kun, arXiv:2012.15502).

Unconditional results established here:
* `diam_lt_card` and `diam_lt_mul_length_of_card_le`: on `Fin n`, every graph has diameter
  strictly less than `n` whenever `0 < n`, and every cycle has length at least `3`, so any
  uniform bound `(n : ℝ) ≤ K` directly yields `(G.diam : ℝ) < K * (w.length : ℝ)`.
* `reachable_of_cheegerAbove`: every graph on `Fin n` with positive Cheeger constant `ε > 0`
  is connected.
* `card_le_one_of_deg_zero`, `card_le_two_of_deg_one`, `card_lt_of_deg_le_two`, and
  `case_deg_le_two`: complete resolution of all bounded-degree regimes `D ≤ 2` for every `ε > 0`,
  using the exact directed-edge partition identity `internal_add_boundary_eq_sum_deg` and
  inductive connected-subset growth `exists_finset_card_internal_ge`.

The remaining `3 ≤ D` regimes are split sharply at the random-bisection Cheeger barrier
`(D : ℝ) / 2`:
* `H1`: super-barrier expansion `(D : ℝ) / 2 < ε` for all `3 ≤ D`.
* `H2`: sub-barrier expansion `0 < ε ≤ (D : ℝ) / 2` for all `3 ≤ D`.
-/

namespace OMA.R_arxiv_2012_15502_R1

open scoped BigOperators

/-- Super-barrier Cheeger regime `(D : ℝ) / 2 < ε` for all `3 ≤ D`. -/
def H1 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ D : ℕ, 3 ≤ D → (D : ℝ) / 2 < ε →
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∀ v, (G.neighborSet v).ncard ≤ D) →
        (∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
          ε * (S.card : ℝ) <
            ({e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard : ℝ)) →
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧
          (∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
            κ * (S.card : ℝ) <
              ({e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ H.Adj e.1 e.2}.ncard : ℝ)) ∧
          ∀ (v : Fin n) (w : H.Walk v v), w.IsCycle →
            (H.diam : ℝ) < K * (w.length : ℝ)

/-- Sub-barrier Cheeger regime `0 < ε ≤ (D : ℝ) / 2` for all `3 ≤ D`. -/
def H2 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ D : ℕ, 3 ≤ D → ε ≤ (D : ℝ) / 2 →
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∀ v, (G.neighborSet v).ncard ≤ D) →
        (∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
          ε * (S.card : ℝ) <
            ({e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard : ℝ)) →
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧
          (∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
            κ * (S.card : ℝ) <
              ({e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ H.Adj e.1 e.2}.ncard : ℝ)) ∧
          ∀ (v : Fin n) (w : H.Walk v v), w.IsCycle →
            (H.diam : ℝ) < K * (w.length : ℝ)

/-- Every graph on a nonempty vertex set `Fin n` has diameter strictly less than `n`. -/
lemma diam_lt_card {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : G.diam < n := by
  by_cases h0 : G.diam = 0
  · omega
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    have hdist0 : G.dist u v ≠ 0 := huv ▸ h0
    obtain ⟨p, hp, hlen⟩ :=
      (SimpleGraph.Reachable.of_dist_ne_zero hdist0).exists_path_of_dist
    have hlt : p.length < Fintype.card (Fin n) := hp.length_lt
    rw [Fintype.card_fin] at hlt
    omega

/-- Any uniform vertex-count bound `(n : ℝ) ≤ K` implies the cycle-girth diameter bound. -/
lemma diam_lt_mul_length_of_card_le {n : ℕ} (G : SimpleGraph (Fin n)) {K : ℝ}
    (hK : 0 < K) (hnK : (n : ℝ) ≤ K) {v : Fin n} {w : G.Walk v v} (hw : w.IsCycle) :
    (G.diam : ℝ) < K * (w.length : ℝ) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le v.1) v.isLt
  have hdiam : (G.diam : ℝ) < (n : ℝ) := by
    exact_mod_cast diam_lt_card hn G
  have h3 : 3 ≤ w.length := hw.three_le_length
  have h1 : (1 : ℝ) ≤ (w.length : ℝ) := by
    exact_mod_cast (show 1 ≤ w.length by omega)
  calc
    (G.diam : ℝ) < (n : ℝ) := hdiam
    _ ≤ K := hnK
    _ = K * 1 := (mul_one K).symm
    _ ≤ K * (w.length : ℝ) := mul_le_mul_of_nonneg_left h1 hK.le

/-- The number of directed edges starting in `S` equals the sum of neighbor-set cardinalities
over `S`. -/
lemma card_directed_edges_from {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 ∈ S ∧ G.Adj e.1 e.2)).card =
      ∑ v ∈ S, (G.neighborSet v).ncard := by
  set E : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 ∈ S ∧ G.Adj e.1 e.2)
  have hmaps : (E : Set (Fin n × Fin n)).MapsTo Prod.fst S := by
    intro e he
    exact (Finset.mem_filter.mp he).2.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hfin : (G.neighborSet v).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
  · intro e he
    have heE : e ∈ E := (Finset.mem_filter.mp he).1
    have he1 : e.1 = v := (Finset.mem_filter.mp he).2
    have hadj : G.Adj v e.2 := he1 ▸ (Finset.mem_filter.mp heE).2.2
    exact hfin.mem_toFinset.mpr hadj
  · intro e₁ he₁ e₂ he₂ h2
    exact Prod.ext ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) h2
  · intro w hw
    have hadj : G.Adj v w := hfin.mem_toFinset.mp hw
    refine ⟨(v, w), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hadj⟩, rfl⟩

/-- Partition of directed edges leaving vertices of `S` into internal and boundary edges. -/
lemma internal_add_boundary_eq_sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    ((S ×ˢ S).filter (fun e => G.Adj e.1 e.2)).card +
        {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard =
      ∑ v ∈ S, (G.neighborSet v).ncard := by
  set E_in : Finset (Fin n × Fin n) := (S ×ˢ S).filter (fun e => G.Adj e.1 e.2)
  set E_out : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2)
  set E_from : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 ∈ S ∧ G.Adj e.1 e.2)
  have hfin : {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.Finite := Set.toFinite _
  have htoFin : hfin.toFinset = E_out := by
    ext e
    simp [E_out]
  rw [Set.ncard_eq_toFinset_card _ hfin, htoFin]
  have hdisj : Disjoint E_in E_out := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hmem : e.2 ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp he1).1).2
    have hnot : e.2 ∉ S := (Finset.mem_filter.mp he2).2.2.1
    exact hnot hmem
  have hunion : E_in ∪ E_out = E_from := by
    ext e
    simp only [E_in, E_out, E_from, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    by_cases h2 : e.2 ∈ S <;> tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  exact card_directed_edges_from G S

/-- Every walk from `u ∈ S` to `v ∉ S` crosses from `S` to `Sᶜ` along some edge. -/
lemma exists_adj_mem_notMem {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {u v : Fin n} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b, b ∉ S ∧ G.Adj a b := by
  induction p with
  | nil => exact (hv hu).elim
  | cons hadj q ih =>
    rename_i x y z
    by_cases hy : y ∈ S
    · exact ih hy hv
    · exact ⟨x, hu, y, hy, hadj⟩

/-- Positive edge expansion forces `G` to be connected (`∀ u v, G.Reachable u v`). -/
lemma reachable_of_cheegerAbove {n : ℕ} (G : SimpleGraph (Fin n)) {ε : ℝ} (hε : 0 < ε)
    (hcheeg : ∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
      ε * (S.card : ℝ) <
        ({e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard : ℝ))
    (u v : Fin n) : G.Reachable u v := by
  classical
  set C : Finset (Fin n) := Finset.univ.filter (fun w => G.Reachable u w)
  have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩
  have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨u, huC⟩
  have hbd_zero :
      ∀ T : Finset (Fin n), (∀ x y, x ∈ T → G.Adj x y → y ∈ T) →
        {e : Fin n × Fin n | e.1 ∈ T ∧ e.2 ∉ T ∧ G.Adj e.1 e.2}.ncard = 0 := by
    intro T hclosed
    have hempty : {e : Fin n × Fin n | e.1 ∈ T ∧ e.2 ∉ T ∧ G.Adj e.1 e.2} = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, hadj⟩
      exact h2 (hclosed e.1 e.2 h1 hadj)
    rw [hempty, Set.ncard_empty]
  have hCclosed : ∀ x y, x ∈ C → G.Adj x y → y ∈ C := by
    intro x y hx hadj
    have hrx : G.Reachable u x := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hrx.trans hadj.reachable⟩
  have hCcomp_closed : ∀ x y, x ∈ Cᶜ → G.Adj x y → y ∈ Cᶜ := by
    intro x y hx hadj
    rw [Finset.mem_compl] at hx ⊢
    intro hy
    exact hx (hCclosed y x hy hadj.symm)
  by_contra hnot
  have hvC : v ∉ C := by
    intro hv
    exact hnot (Finset.mem_filter.mp hv).2
  have hvcomp : v ∈ Cᶜ := Finset.mem_compl.mpr hvC
  have hcomp_pos : 0 < Cᶜ.card := Finset.card_pos.mpr ⟨v, hvcomp⟩
  have hsum : C.card + Cᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  by_cases hle : 2 * C.card ≤ n
  · have hlt := hcheeg C hCpos hle
    rw [hbd_zero C hCclosed, Nat.cast_zero] at hlt
    have hpos : (0 : ℝ) < ε * (C.card : ℝ) := mul_pos hε (by exact_mod_cast hCpos)
    linarith
  · have hcomp_le : 2 * Cᶜ.card ≤ n := by omega
    have hlt := hcheeg Cᶜ hcomp_pos hcomp_le
    rw [hbd_zero Cᶜ hCcomp_closed, Nat.cast_zero] at hlt
    have hpos : (0 : ℝ) < ε * (Cᶜ.card : ℝ) := mul_pos hε (by exact_mod_cast hcomp_pos)
    linarith

/-- In any connected graph on `Fin n`, for every `1 ≤ k ≤ n` there is a subset `S` of size `k`
spanning at least `2 * (k - 1)` internal directed edges. -/
lemma exists_finset_card_internal_ge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : ∀ u v : Fin n, G.Reachable u v) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ S : Finset (Fin n), S.card = k ∧
        2 * (k - 1) ≤ ((S ×ˢ S).filter (fun e => G.Adj e.1 e.2)).card := by
  intro k hk hkn
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨{⟨0, by omega⟩}, by simp, by simp⟩
    · obtain ⟨S, hScard, hSin⟩ := ih (by omega) (by omega)
      have hSlt : S.card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hSsub : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ S, fun heq => by rw [heq] at hSlt; exact lt_irrefl _ hSlt⟩
      obtain ⟨w, _, hwS⟩ := Finset.exists_of_ssubset hSsub
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u₀, hu₀⟩ := hSne
      obtain ⟨p⟩ := hconn u₀ w
      obtain ⟨a, haS, b, hbS, hab⟩ := exists_adj_mem_notMem p hu₀ hwS
      refine ⟨insert b S, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hbS, hScard]
      · set E_old : Finset (Fin n × Fin n) := (S ×ˢ S).filter (fun e => G.Adj e.1 e.2)
        set E_new : Finset (Fin n × Fin n) :=
          ((insert b S) ×ˢ (insert b S)).filter (fun e => G.Adj e.1 e.2)
        set P : Finset (Fin n × Fin n) := {(a, b), (b, a)}
        have hsub : E_old ∪ P ⊆ E_new := by
          intro e he
          rcases Finset.mem_union.mp he with he1 | he2
          · have hf := Finset.mem_filter.mp he1
            have hp := Finset.mem_product.mp hf.1
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr
                ⟨Finset.mem_insert_of_mem hp.1, Finset.mem_insert_of_mem hp.2⟩, hf.2⟩
          · rcases Finset.mem_insert.mp he2 with rfl | he3
            · exact Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_insert_of_mem haS, Finset.mem_insert_self b S⟩, hab⟩
            · rcases Finset.mem_singleton.mp he3 with rfl
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_insert_self b S, Finset.mem_insert_of_mem haS⟩, hab.symm⟩
        have hdisj : Disjoint E_old P := by
          rw [Finset.disjoint_right]
          intro e heP heOld
          have hp := Finset.mem_product.mp (Finset.mem_filter.mp heOld).1
          rcases Finset.mem_insert.mp heP with rfl | he3
          · exact hbS hp.2
          · rcases Finset.mem_singleton.mp he3 with rfl
            exact hbS hp.1
        have hPcard : P.card = 2 := by
          refine Finset.card_pair ?_
          intro heq
          exact G.ne_of_adj hab (Prod.mk.inj heq).1
        have hle : E_old.card + 2 ≤ E_new.card := by
          calc
            E_old.card + 2 = E_old.card + P.card := by rw [hPcard]
            _ = (E_old ∪ P).card := (Finset.card_union_of_disjoint hdisj).symm
            _ ≤ E_new.card := Finset.card_le_card hsub
        omega

/-- Every graph with maximum degree `0` and positive edge expansion has at most `1` vertex. -/
lemma card_le_one_of_deg_zero {n : ℕ} (G : SimpleGraph (Fin n)) {ε : ℝ} (hε : 0 < ε)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 0)
    (hcheeg : ∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
      ε * (S.card : ℝ) <
        ({e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard : ℝ)) :
    n ≤ 1 := by
  classical
  by_contra hgt
  have h2 : 2 ≤ n := by omega
  have hconn := reachable_of_cheegerAbove G hε hcheeg
  obtain ⟨S, hScard, hSin⟩ := exists_finset_card_internal_ge G hconn n (by omega) le_rfl
  have hpart := internal_add_boundary_eq_sum_deg G S
  have hsum_zero : ∑ v ∈ S, (G.neighborSet v).ncard = 0 :=
    Finset.sum_eq_zero fun v _ => Nat.le_zero.mp (hdeg v)
  omega

/-- Every graph with maximum degree `≤ 1` and positive edge expansion has at most `2` vertices. -/
lemma card_le_two_of_deg_one {n : ℕ} (G : SimpleGraph (Fin n)) {ε : ℝ} (hε : 0 < ε)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 1)
    (hcheeg : ∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
      ε * (S.card : ℝ) <
        ({e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard : ℝ)) :
    n ≤ 2 := by
  classical
  by_contra hgt
  have h3 : 3 ≤ n := by omega
  have hconn := reachable_of_cheegerAbove G hε hcheeg
  obtain ⟨S, hScard, hSin⟩ := exists_finset_card_internal_ge G hconn n (by omega) le_rfl
  have hpart := internal_add_boundary_eq_sum_deg G S
  have hsum_le : ∑ v ∈ S, (G.neighborSet v).ncard ≤ S.card := by
    calc
      ∑ v ∈ S, (G.neighborSet v).ncard ≤ ∑ _v ∈ S, 1 := Finset.sum_le_sum fun v _ => hdeg v
      _ = S.card := by simp
  omega

/-- Every graph with maximum degree `≤ 2` and positive Cheeger constant `ε > 0` has fewer than
`4 / ε + 2` vertices. -/
lemma card_lt_of_deg_le_two {n : ℕ} (G : SimpleGraph (Fin n)) {ε : ℝ} (hε : 0 < ε)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2)
    (hcheeg : ∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
      ε * (S.card : ℝ) <
        ({e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard : ℝ)) :
    (n : ℝ) < 4 / ε + 2 := by
  classical
  by_cases hn : n ≤ 1
  · have hnR : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    have hpos : (0 : ℝ) < 4 / ε := div_pos (by norm_num) hε
    linarith
  · have h2 : 2 ≤ n := by omega
    set m : ℕ := n / 2
    have hm1 : 1 ≤ m := by omega
    have h2m_le : 2 * m ≤ n := by omega
    have hn_le : n ≤ 2 * m + 1 := by omega
    have hconn := reachable_of_cheegerAbove G hε hcheeg
    obtain ⟨S, hScard, hSin⟩ := exists_finset_card_internal_ge G hconn m hm1 (by omega)
    have hpart := internal_add_boundary_eq_sum_deg G S
    have hsum_le : ∑ v ∈ S, (G.neighborSet v).ncard ≤ 2 * S.card := by
      calc
        ∑ v ∈ S, (G.neighborSet v).ncard ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum fun v _ => hdeg v
        _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hbd_le : {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard ≤ 2 := by
      omega
    have hlt := hcheeg S (by omega) (by omega)
    rw [hScard] at hlt
    have hbd_leR : ({e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard : ℝ) ≤ 2 := by
      exact_mod_cast hbd_le
    have hεm : ε * (m : ℝ) < 2 := lt_of_lt_of_le hlt hbd_leR
    have hnR : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hn_le
    have hεn : ε * ((n : ℝ) - 1) < 4 := by nlinarith
    have hmul : ε * (n : ℝ) < ε * (4 / ε + 2) := by
      have hcancel : ε * (4 / ε + 2) = 4 + 2 * ε := by
        field_simp
      rw [hcancel]
      linarith
    exact lt_of_mul_lt_mul_left hmul hε.le

/-- Unconditional resolution of all bounded-degree regimes `D ≤ 2` for every `ε > 0`. -/
lemma case_deg_le_two {ε : ℝ} (hε : 0 < ε) {D : ℕ} (hD : D ≤ 2) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∀ v, (G.neighborSet v).ncard ≤ D) →
        (∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
          ε * (S.card : ℝ) <
            ({e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard : ℝ)) →
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧
          (∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
            κ * (S.card : ℝ) <
              ({e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ H.Adj e.1 e.2}.ncard : ℝ)) ∧
          ∀ (v : Fin n) (w : H.Walk v v), w.IsCycle →
            (H.diam : ℝ) < K * (w.length : ℝ) := by
  have hKpos : 0 < 4 / ε + 2 := by
    have hpos : (0 : ℝ) < 4 / ε := div_pos (by norm_num) hε
    linarith
  refine ⟨ε, 4 / ε + 2, hε, hKpos, fun n G hdeg hcheeg => ?_⟩
  refine ⟨G, le_rfl, hcheeg, fun v w hw => ?_⟩
  have hdeg2 : ∀ u, (G.neighborSet u).ncard ≤ 2 := fun u => (hdeg u).trans hD
  have hnlt : (n : ℝ) < 4 / ε + 2 := card_lt_of_deg_le_two G hε hdeg2 hcheeg
  exact diam_lt_mul_length_of_card_le G hKpos hnlt.le hw

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2012_15502.main := by
  intro h1 h2 ε hε D
  by_cases hD : D ≤ 2
  · exact case_deg_le_two hε hD
  · have hD3 : 3 ≤ D := by omega
    by_cases hthr : (D : ℝ) / 2 < ε
    · exact h1 ε hε D hD3 hthr
    · exact h2 ε hε D hD3 (not_lt.mp hthr)

end OMA.R_arxiv_2012_15502_R1
