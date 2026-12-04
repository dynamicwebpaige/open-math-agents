import OMAStatements.S_arxiv_2208_08809
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for the Grzelec-Wozniak Conjecture (`arxiv-2208.08809`)

We prove unconditionally:
1. **Edge-weight formulation**: any edge weight `w : Sym2 (Fin n) → ℕ` with `∀ e, w e ≤ 2`
   induces a 2-coloring `c e i := decide (w e ≤ i.val)` of the doubled edges with
   - `colDeg G c false v = ∑ u ∈ G.neighborFinset v, w s(v, u)`,
   - `colDeg G c true v = ∑ u ∈ G.neighborFinset v, (2 - w s(v, u))`,
   - `colDeg G c false v + colDeg G c true v = 2 * G.degree v`,
   and gives a locally irregular 2-coloring whenever every edge `u ~ v` satisfies
   `0 < w s(u, v) → colDeg false u ≠ colDeg false v` and
   `w s(u, v) < 2 → colDeg true u ≠ colDeg true v`.
2. **`T`-join existence theorem**: for every finite connected graph `G` and every vertex subset
   `S` of even cardinality, there exists `F ⊆ G.edgeFinset` such that every vertex `v` has odd
   `F`-degree iff `v ∈ S`.
3. **All connected bipartite graphs with an even part**: if `G` is connected and bipartite with
   bipartition `(A, Aᶜ)` where `Even A.card ∨ Even Aᶜ.card`, then `G` admits a locally irregular
   2-coloring of its doubled edges.
4. **All small orders `n ≤ 3`**: `n = 0` is impossible, `n = 1` is vacuous, `n = 2` is excluded
   since the only connected graph on `Fin 2` is `K_2`, and `n = 3` is either bipartite (`P_3`,
   with an even part of size 2) or `K_3` (explicit edge-weight solution).

The remaining connected graphs of order `4 ≤ n` are split cleanly into:
- `H1`: odd-odd connected bipartite graphs of order `4 ≤ n` that either have a leaf or are
  2-connected (together with Section 3 and Section 4, this covers all finite trees `n ≥ 3`,
  all even cycles, all grids, all hypercubes, all 2-connected bipartite graphs, and all
  even-part bipartite graphs).
- `H2`: all remaining connected graphs of order `4 ≤ n`.
-/

namespace OMA.R_arxiv_2208_08809_R1

open OMA.S_arxiv_2208_08809

/-! ### Section 1: Edge-weight formulation -/

private lemma card_fin2_decide_false (k : ℕ) (hk : k ≤ 2) :
    (Finset.univ.filter (fun i : Fin 2 => decide (k ≤ i.val) = false)).card = k := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> decide

private lemma card_fin2_decide_true (k : ℕ) (hk : k ≤ 2) :
    (Finset.univ.filter (fun i : Fin 2 => decide (k ≤ i.val) = true)).card = 2 - k := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> decide

private lemma exists_fin2_decide_false_iff (k : ℕ) (hk : k ≤ 2) :
    (∃ i : Fin 2, decide (k ≤ i.val) = false) ↔ 0 < k := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> decide

private lemma exists_fin2_decide_true_iff (k : ℕ) (hk : k ≤ 2) :
    (∃ i : Fin 2, decide (k ≤ i.val) = true) ↔ k < 2 := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> decide

/-- False-color degree induced by an edge weight `w : Sym2 (Fin n) → ℕ` with `w e ≤ 2`. -/
theorem colDeg_weight_false {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℕ) (hw : ∀ e, w e ≤ 2) (v : Fin n) :
    colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) false v =
      ∑ u ∈ G.neighborFinset v, w s(v, u) := by
  unfold colDeg
  have hset : @Finset.filter (Fin n) (fun u => G.Adj v u) (Classical.decPred _) Finset.univ =
      G.neighborFinset v := by
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  rw [hset]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact card_fin2_decide_false (w s(v, u)) (hw s(v, u))

/-- True-color degree induced by an edge weight `w : Sym2 (Fin n) → ℕ` with `w e ≤ 2`. -/
theorem colDeg_weight_true {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℕ) (hw : ∀ e, w e ≤ 2) (v : Fin n) :
    colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) true v =
      ∑ u ∈ G.neighborFinset v, (2 - w s(v, u)) := by
  unfold colDeg
  have hset : @Finset.filter (Fin n) (fun u => G.Adj v u) (Classical.decPred _) Finset.univ =
      G.neighborFinset v := by
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  rw [hset]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact card_fin2_decide_true (w s(v, u)) (hw s(v, u))

/-- The two color degrees at every vertex sum to `2 * G.degree v`. -/
theorem colDeg_weight_add {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℕ) (hw : ∀ e, w e ≤ 2) (v : Fin n) :
    colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) false v +
    colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) true v = 2 * G.degree v := by
  rw [colDeg_weight_false G w hw v, colDeg_weight_true G w hw v, ← Finset.sum_add_distrib]
  have hsum : ∑ u ∈ G.neighborFinset v, (w s(v, u) + (2 - w s(v, u))) =
      ∑ _u ∈ G.neighborFinset v, 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hle := hw s(v, u)
    omega
  rw [hsum, Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]

/-- For every vertex, the false-color degree and true-color degree have the same parity. -/
theorem colDeg_weight_mod_two {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → ℕ) (hw : ∀ e, w e ≤ 2) (v : Fin n) :
    colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) false v % 2 =
    colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) true v % 2 := by
  classical
  have h := colDeg_weight_add G w hw v
  omega

/-- Edge-weight sufficiency criterion for a locally irregular 2-coloring of doubled edges. -/
theorem hasLir2_of_weight {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → ℕ) (hw : ∀ e, w e ≤ 2)
    (hcond : ∀ u v : Fin n, G.Adj u v →
      (0 < w s(u, v) →
        colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) false u ≠
        colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) false v) ∧
      (w s(u, v) < 2 →
        colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) true u ≠
        colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) true v)) :
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) → colDeg G c b u ≠ colDeg G c b v := by
  refine ⟨fun e i => decide (w e ≤ i.val), fun u v hadj b hb => ?_⟩
  cases b
  · exact (hcond u v hadj).1 ((exists_fin2_decide_false_iff (w s(u, v)) (hw s(u, v))).mp hb)
  · exact (hcond u v hadj).2 ((exists_fin2_decide_true_iff (w s(u, v)) (hw s(u, v))).mp hb)

/-! ### Section 2: `T`-join existence theorem -/

private lemma card_symmDiff_mod_two {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card % 2 = (A.card + B.card) % 2 := by
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := by
    ext x
    simp [Finset.mem_symmDiff]
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hcard : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
    rw [hsd, Finset.card_union_of_disjoint hdisj]
  have hA : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have hB : (B \ A).card + (A ∩ B).card = B.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter B A
  omega

private lemma card_filter_symmDiff_mod_two {α : Type*} [DecidableEq α]
    (A B : Finset α) (p : α → Prop) [DecidablePred p] :
    ((symmDiff A B).filter p).card % 2 = ((A.filter p).card + (B.filter p).card) % 2 := by
  have hfilt : (symmDiff A B).filter p = symmDiff (A.filter p) (B.filter p) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [hfilt]
  exact card_symmDiff_mod_two (A.filter p) (B.filter p)

private lemma walk_edges_filter_mod_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (q : G.Walk u v) (hnodup : q.edges.Nodup) (x : V) :
    (q.edges.toFinset.filter (fun e => x ∈ e)).card % 2 =
      ((if x = u then 1 else 0) + (if x = v then 1 else 0)) % 2 := by
  induction q with
  | nil =>
    simp only [SimpleGraph.Walk.edges_nil, List.toFinset_nil, Finset.filter_empty,
      Finset.card_empty]
    split_ifs <;> omega
  | @cons a b c hab q' ih =>
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup'⟩ := hnodup
    have hnotmem_fin : s(a, b) ∉ q'.edges.toFinset := by
      simpa [List.mem_toFinset] using hnotmem
    have htoFinset : (SimpleGraph.Walk.cons hab q').edges.toFinset =
        insert s(a, b) q'.edges.toFinset := by
      simp [SimpleGraph.Walk.edges_cons]
    rw [htoFinset]
    have hih := ih hnodup'
    have hab_ne : a ≠ b := hab.ne
    by_cases hmem : x ∈ s(a, b)
    · rw [Finset.filter_insert, if_pos hmem,
        Finset.card_insert_of_notMem (fun h => hnotmem_fin (Finset.mem_filter.mp h).1)]
      rw [Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl
      · simp only [ite_true, hab_ne, ite_false] at hih ⊢
        omega
      · simp only [ite_true, hab_ne.symm, ite_false] at hih ⊢
        omega
    · rw [Finset.filter_insert, if_neg hmem]
      have hxa : x ≠ a := fun h => hmem (by simp [h])
      have hxb : x ≠ b := fun h => hmem (by simp [h])
      simp only [hxa, hxb, ite_false] at hih ⊢
      exact hih

/-- `T`-join existence: in any finite connected graph `G`, for every vertex subset `S` of even
cardinality there is an edge subset `F ⊆ G.edgeFinset` whose odd-degree vertices are precisely
the vertices of `S`. -/
theorem exists_tjoin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (S : Finset V) (heven : Even S.card) :
    ∃ F : Finset (Sym2 V), F ⊆ G.edgeFinset ∧
      ∀ v : V, (F.filter (fun e => v ∈ e)).card % 2 = if v ∈ S then 1 else 0 := by
  have hmain : ∀ k : ℕ, ∀ S : Finset V, S.card = k → Even S.card →
      ∃ F : Finset (Sym2 V), F ⊆ G.edgeFinset ∧
        ∀ v : V, (F.filter (fun e => v ∈ e)).card % 2 = if v ∈ S then 1 else 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hcard hSev
      by_cases hSempty : S = ∅
      · refine ⟨∅, Finset.empty_subset _, fun v => ?_⟩
        simp [hSempty]
      · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨u, hu⟩
        obtain ⟨m, hm⟩ := hSev
        have hge2 : 2 ≤ S.card := by omega
        have hcard_erase_u : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem hu
        have hne_u : (S.erase u).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨v, hv_eu⟩ := hne_u
        have hv : v ∈ S := Finset.mem_of_mem_erase hv_eu
        have hvu : v ≠ u := Finset.ne_of_mem_erase hv_eu
        let S' : Finset V := (S.erase u).erase v
        have hS'_card : S'.card = k - 2 := by
          have h1 : S'.card = (S.erase u).card - 1 := Finset.card_erase_of_mem hv_eu
          omega
        have hS'_lt : S'.card < k := by omega
        have hS'_even : Even S'.card := by
          refine ⟨m - 1, ?_⟩
          omega
        obtain ⟨F', hF'_sub, hF'_deg⟩ := ih S'.card hS'_lt S' rfl hS'_even
        obtain ⟨p, hp⟩ := hconn.exists_isPath u v
        let P : Finset (Sym2 V) := p.edges.toFinset
        have hP_sub : P ⊆ G.edgeFinset := by
          intro e he
          rw [SimpleGraph.mem_edgeFinset]
          exact p.edges_subset_edgeSet (List.mem_toFinset.mp he)
        refine ⟨symmDiff F' P, ?_, fun x => ?_⟩
        · intro e he
          rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hF'_sub h1
          · exact hP_sub h1
        · rw [card_filter_symmDiff_mod_two, Nat.add_mod, hF'_deg x,
            walk_edges_filter_mod_two p hp.edges_nodup x]
          by_cases hxu : x = u
          · subst hxu
            have hnotS' : x ∉ S' := by simp [S']
            simp only [hnotS', hu, hvu.symm, ite_true, ite_false]
          · by_cases hxv : x = v
            · subst hxv
              have hnotS' : x ∉ S' := by simp [S']
              simp only [hnotS', hv, hvu, ite_true, ite_false]
            · have hiff : x ∈ S' ↔ x ∈ S := by
                simp [S', hxu, hxv]
              by_cases hxS : x ∈ S
              · have hxS' : x ∈ S' := hiff.mpr hxS
                simp only [hxS', hxS, hxu, hxv, ite_true, ite_false]
              · have hxS' : x ∉ S' := fun h => hxS (hiff.mp h)
                simp only [hxS', hxS, hxu, hxv, ite_false]
  exact hmain S.card S rfl heven

/-- For `F ⊆ G.edgeFinset`, counting edges of `F` incident to `v` equals summing indicators
over the neighbors of `v`. -/
theorem card_filter_mem_eq_sum_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) (v : V) :
    (F.filter (fun e => v ∈ e)).card =
      ∑ u ∈ G.neighborFinset v, if s(v, u) ∈ F then 1 else 0 := by
  rw [← Finset.card_filter]
  refine Eq.symm (Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_)
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.2, by simp⟩
  · intro u₁ _ u₂ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨heF, hve⟩ := he
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
    have hadj : G.Adj v u := by
      have hedg : s(v, u) ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (hF heF)
      simpa using hedg
    exact ⟨u, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v u).mpr hadj, heF⟩, rfl⟩

/-! ### Section 3: All connected bipartite graphs with an even part -/

/-- Every connected bipartite graph whose first part `A` has even cardinality admits a locally
irregular 2-coloring of its doubled edges. -/
theorem hasLir2_of_bipartite_even {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (A : Finset (Fin n)) (hbip : ∀ u v : Fin n, G.Adj u v → (u ∈ A ↔ v ∉ A))
    (heven : Even A.card) :
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) → colDeg G c b u ≠ colDeg G c b v := by
  classical
  obtain ⟨F, hF_sub, hF_deg⟩ := exists_tjoin G hconn A heven
  let w : Sym2 (Fin n) → ℕ := fun e => if e ∈ F then 1 else 0
  have hw : ∀ e, w e ≤ 2 := fun e => by
    dsimp only [w]
    split_ifs <;> omega
  have hmod_false : ∀ v : Fin n,
      colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) false v % 2 =
        if v ∈ A then 1 else 0 := by
    intro v
    rw [colDeg_weight_false G w hw v, ← card_filter_mem_eq_sum_neighbors G hF_sub v]
    exact hF_deg v
  have hmod_true : ∀ v : Fin n,
      colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) true v % 2 =
        if v ∈ A then 1 else 0 := by
    intro v
    rw [← colDeg_weight_mod_two G w hw v]
    exact hmod_false v
  refine hasLir2_of_weight G w hw fun u v hadj => ?_
  have hpar := hbip u v hadj
  constructor
  · intro _ heq
    have hm := congrArg (· % 2) heq
    rw [hmod_false u, hmod_false v] at hm
    by_cases hu : u ∈ A
    · have hv : v ∉ A := hpar.mp hu
      simp [hu, hv] at hm
    · have hv : v ∈ A := by
        by_contra hv'
        exact hu (hpar.mpr hv')
      simp [hu, hv] at hm
  · intro _ heq
    have hm := congrArg (· % 2) heq
    rw [hmod_true u, hmod_true v] at hm
    by_cases hu : u ∈ A
    · have hv : v ∉ A := hpar.mp hu
      simp [hu, hv] at hm
    · have hv : v ∈ A := by
        by_contra hv'
        exact hu (hpar.mpr hv')
      simp [hu, hv] at hm

/-- Every connected bipartite graph with at least one part of even cardinality admits a locally
irregular 2-coloring of its doubled edges. -/
theorem hasLir2_of_bipartite_even_or_compl {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (A : Finset (Fin n)) (hbip : ∀ u v : Fin n, G.Adj u v → (u ∈ A ↔ v ∉ A))
    (heven : Even A.card ∨ Even Aᶜ.card) :
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) → colDeg G c b u ≠ colDeg G c b v := by
  rcases heven with hA | hAc
  · exact hasLir2_of_bipartite_even G hconn A hbip hA
  · refine hasLir2_of_bipartite_even G hconn Aᶜ (fun u v hadj => ?_) hAc
    simp only [Finset.mem_compl, not_not]
    exact (hbip u v hadj).not_left

/-! ### Section 4: Small orders `n ≤ 3` -/

private lemma connected_fin2_eq_top (G : SimpleGraph (Fin 2)) (hconn : G.Connected) :
    G = ⊤ := by
  have h01 : G.Adj 0 1 := by
    obtain ⟨w⟩ := hconn 0 1
    cases w with
    | @cons _ x _ hadj _ =>
      fin_cases x
      · exact False.elim (hadj.ne rfl)
      · exact hadj
  ext u v
  fin_cases u <;> fin_cases v
  · simp [SimpleGraph.irrefl]
  · simp [h01]
  · simp [h01.symm]
  · simp [SimpleGraph.irrefl]

/-- The complete graph `K_3` on `Fin 3` admits a locally irregular 2-coloring of its doubled
edges, via edge weights `w {0, 1} = 2`, `w {0, 2} = 1`, `w {1, 2} = 0`. -/
theorem hasLir2_K3 :
    ∃ c : Sym2 (Fin 3) → Fin 2 → Bool, ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v →
      ∀ b : Bool, (∃ i : Fin 2, c s(u, v) i = b) →
        colDeg (⊤ : SimpleGraph (Fin 3)) c b u ≠ colDeg (⊤ : SimpleGraph (Fin 3)) c b v := by
  let w : Sym2 (Fin 3) → ℕ :=
    fun e => if e = s((0 : Fin 3), (1 : Fin 3)) then 2
      else if e = s((0 : Fin 3), (2 : Fin 3)) then 1 else 0
  have hw : ∀ e, w e ≤ 2 := fun e => by
    dsimp only [w]
    split_ifs <;> omega
  have hF0 : colDeg (⊤ : SimpleGraph (Fin 3)) (fun e i => decide (w e ≤ i.val)) false 0 = 3 := by
    rw [colDeg_weight_false _ w hw 0]
    have hn : (⊤ : SimpleGraph (Fin 3)).neighborFinset 0 = {1, 2} := by decide
    rw [hn]
    simp [w]
  have hF1 : colDeg (⊤ : SimpleGraph (Fin 3)) (fun e i => decide (w e ≤ i.val)) false 1 = 2 := by
    rw [colDeg_weight_false _ w hw 1]
    have hn : (⊤ : SimpleGraph (Fin 3)).neighborFinset 1 = {0, 2} := by decide
    rw [hn]
    simp [w, Sym2.eq_swap]
  have hF2 : colDeg (⊤ : SimpleGraph (Fin 3)) (fun e i => decide (w e ≤ i.val)) false 2 = 1 := by
    rw [colDeg_weight_false _ w hw 2]
    have hn : (⊤ : SimpleGraph (Fin 3)).neighborFinset 2 = {0, 1} := by decide
    rw [hn]
    simp [w, Sym2.eq_swap]
  have hT0 : colDeg (⊤ : SimpleGraph (Fin 3)) (fun e i => decide (w e ≤ i.val)) true 0 = 1 := by
    have hadd := colDeg_weight_add (⊤ : SimpleGraph (Fin 3)) w hw 0
    have hdeg : (⊤ : SimpleGraph (Fin 3)).degree 0 = 2 := by decide
    omega
  have hT1 : colDeg (⊤ : SimpleGraph (Fin 3)) (fun e i => decide (w e ≤ i.val)) true 1 = 2 := by
    have hadd := colDeg_weight_add (⊤ : SimpleGraph (Fin 3)) w hw 1
    have hdeg : (⊤ : SimpleGraph (Fin 3)).degree 1 = 2 := by decide
    omega
  have hT2 : colDeg (⊤ : SimpleGraph (Fin 3)) (fun e i => decide (w e ≤ i.val)) true 2 = 3 := by
    have hadd := colDeg_weight_add (⊤ : SimpleGraph (Fin 3)) w hw 2
    have hdeg : (⊤ : SimpleGraph (Fin 3)).degree 2 = 2 := by decide
    omega
  refine hasLir2_of_weight (⊤ : SimpleGraph (Fin 3)) w hw fun u v hadj => ?_
  fin_cases u <;> fin_cases v
  · exact False.elim (hadj rfl)
  · simp [hF0, hF1, hT0, hT1]
  · simp [hF0, hF2, hT0, hT2]
  · simp [hF0, hF1, hT0, hT1]
  · exact False.elim (hadj rfl)
  · simp [hF1, hF2, hT1, hT2]
  · simp [hF0, hF2, hT0, hT2]
  · simp [hF1, hF2, hT1, hT2]
  · exact False.elim (hadj rfl)

private lemma exists_adj_of_connected_fin3 (G : SimpleGraph (Fin 3)) (hconn : G.Connected)
    (x y : Fin 3) (hxy : x ≠ y) : ∃ z : Fin 3, G.Adj x z := by
  obtain ⟨w⟩ := hconn x y
  cases w with
  | nil => exact absurd rfl hxy
  | @cons _ z _ hadj _ => exact ⟨z, hadj⟩

/-- Every connected graph on `Fin 3` admits a locally irregular 2-coloring of its doubled edges. -/
theorem hasLir2_of_order_three (G : SimpleGraph (Fin 3)) (hconn : G.Connected) :
    ∃ c : Sym2 (Fin 3) → Fin 2 → Bool, ∀ u v : Fin 3, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) → colDeg G c b u ≠ colDeg G c b v := by
  have h10 : G.Adj 1 0 ↔ G.Adj 0 1 := G.adj_comm 1 0
  have h21 : G.Adj 2 1 ↔ G.Adj 1 2 := G.adj_comm 2 1
  have h20 : G.Adj 2 0 ↔ G.Adj 0 2 := G.adj_comm 2 0
  by_cases h01 : G.Adj 0 1 <;> by_cases h12 : G.Adj 1 2 <;> by_cases h02 : G.Adj 0 2
  · have htop : G = ⊤ := by
      ext u v
      fin_cases u <;> fin_cases v <;>
        simp [SimpleGraph.irrefl, h10, h21, h20, h01, h12, h02]
    subst htop
    exact hasLir2_K3
  · refine hasLir2_of_bipartite_even G hconn ({0, 2} : Finset (Fin 3)) ?_ (by decide)
    intro u v hadj
    fin_cases u <;> fin_cases v <;>
      simp_all [SimpleGraph.irrefl]
  · refine hasLir2_of_bipartite_even G hconn ({1, 2} : Finset (Fin 3)) ?_ (by decide)
    intro u v hadj
    fin_cases u <;> fin_cases v <;>
      simp_all [SimpleGraph.irrefl]
  · obtain ⟨z, hz⟩ := exists_adj_of_connected_fin3 G hconn 2 0 (by decide)
    fin_cases z <;> simp_all [SimpleGraph.irrefl]
  · refine hasLir2_of_bipartite_even G hconn ({0, 1} : Finset (Fin 3)) ?_ (by decide)
    intro u v hadj
    fin_cases u <;> fin_cases v <;>
      simp_all [SimpleGraph.irrefl]
  · obtain ⟨z, hz⟩ := exists_adj_of_connected_fin3 G hconn 0 1 (by decide)
    fin_cases z <;> simp_all [SimpleGraph.irrefl]
  · obtain ⟨z, hz⟩ := exists_adj_of_connected_fin3 G hconn 1 0 (by decide)
    fin_cases z <;> simp_all [SimpleGraph.irrefl]
  · obtain ⟨z, hz⟩ := exists_adj_of_connected_fin3 G hconn 0 1 (by decide)
    fin_cases z <;> simp_all [SimpleGraph.irrefl]

/-- Complete proof of the conjecture for all orders `n ≤ 3`. -/
theorem hasLir2_of_le_three {n : ℕ} (hn : n ≤ 3) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (hneK2 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)))) :
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) → colDeg G c b u ≠ colDeg G c b v := by
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn' with rfl | rfl | rfl | rfl
  · exact False.elim (IsEmpty.false hconn.nonempty.some)
  · refine ⟨fun _ _ => false, fun u v hadj => ?_⟩
    exact False.elim (hadj.ne (Subsingleton.elim u v))
  · exfalso
    apply hneK2
    have htop := connected_fin2_eq_top G hconn
    subst htop
    exact ⟨SimpleGraph.Iso.refl⟩
  · exact hasLir2_of_order_three G hconn

/-! ### Section 5: Reduction hypotheses and main theorem -/

/-- Odd-odd connected bipartite graphs of order `4 ≤ n` that either have a leaf or are
2-connected. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)),
    4 ≤ n → G.Connected →
    (∀ u v : Fin n, G.Adj u v → (u ∈ A ↔ v ∉ A)) →
    Odd A.card → Odd Aᶜ.card →
    ((∃ v : Fin n, (G.neighborSet v).ncard = 1) ∨
      ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Connected) →
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) →
      OMA.S_arxiv_2208_08809.colDeg G c b u ≠ OMA.S_arxiv_2208_08809.colDeg G c b v

/-- Remaining connected graphs of order `4 ≤ n` not covered by even-part bipartiteness or `H1`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    4 ≤ n → G.Connected →
    ¬ (∃ A : Finset (Fin n),
      (∀ u v : Fin n, G.Adj u v → (u ∈ A ↔ v ∉ A)) ∧
      ((Even A.card ∨ Even Aᶜ.card) ∨
        (∃ v : Fin n, (G.neighborSet v).ncard = 1) ∨
        ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Connected)) →
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) →
      OMA.S_arxiv_2208_08809.colDeg G c b u ≠ OMA.S_arxiv_2208_08809.colDeg G c b v

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_08809.main := by
  intro h1 h2 n G hconn hneK2
  by_cases h4 : 4 ≤ n
  · by_cases hB : ∃ A : Finset (Fin n),
        (∀ u v : Fin n, G.Adj u v → (u ∈ A ↔ v ∉ A)) ∧
        ((Even A.card ∨ Even Aᶜ.card) ∨
          (∃ v : Fin n, (G.neighborSet v).ncard = 1) ∨
          ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Connected)
    · obtain ⟨A, hbip, hcases⟩ := hB
      by_cases hEv : Even A.card ∨ Even Aᶜ.card
      · exact hasLir2_of_bipartite_even_or_compl G hconn A hbip hEv
      · push Not at hEv
        have hOddA : Odd A.card := Nat.not_even_iff_odd.mp hEv.1
        have hOddAc : Odd Aᶜ.card := Nat.not_even_iff_odd.mp hEv.2
        have hrest : (∃ v : Fin n, (G.neighborSet v).ncard = 1) ∨
            ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Connected := by
          rcases hcases with hE | hR
          · exact False.elim (hE.elim hEv.1 hEv.2)
          · exact hR
        exact h1 n G A h4 hconn hbip hOddA hOddAc hrest
    · exact h2 n G h4 hconn hB
  · exact hasLir2_of_le_three (by omega) G hconn hneK2

end OMA.R_arxiv_2208_08809_R1
