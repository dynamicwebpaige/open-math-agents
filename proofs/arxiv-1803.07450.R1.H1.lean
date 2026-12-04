import OMAReductions.R_arxiv_1803_07450_R1

-- Proof of step H1 of reduction R1 of arxiv-1803.07450 (Equitable choosability of total graphs)
-- Credit: @dynamicwebpaige
-- Proves H1: for every finite simple graph G with maxDegree = 2,
-- (1) if G is acyclic (a linear forest), every connected component is a path and interleaving
--     vertices and edges gives bandwidth <= 2 on T(G), hence equitable k-choosability for k >= 4;
-- (2) in general (disjoint union of isolated vertices, paths, and cycles), folding each
--     cycle component C_m gives bandwidth <= 4 on T(G), hence equitable k-choosability for k >= 5.

/-! ### Cycle folding bijection with step-1 stretch at most 2 -/

private def foldIdx (m t : ℕ) : ℕ :=
  if t = 0 then 0
  else if t ≤ m then 2 * t - 1
  else 2 * (2 * m - t)

private def unfoldIdx (m p : ℕ) : ℕ :=
  if p = 0 then 0
  else if p % 2 = 1 then (p + 1) / 2
  else 2 * m - p / 2

private lemma foldIdx_lt {m t : ℕ} (hm : 1 ≤ m) (ht : t < 2 * m) :
    foldIdx m t < 2 * m := by
  unfold foldIdx
  split_ifs <;> omega

private lemma unfoldIdx_lt {m p : ℕ} (hm : 1 ≤ m) (hp : p < 2 * m) :
    unfoldIdx m p < 2 * m := by
  unfold unfoldIdx
  split_ifs <;> omega

private lemma foldIdx_unfoldIdx {m p : ℕ} (hm : 1 ≤ m) (hp : p < 2 * m) :
    foldIdx m (unfoldIdx m p) = p := by
  unfold unfoldIdx foldIdx
  split_ifs <;> omega

private lemma unfoldIdx_foldIdx {m t : ℕ} (hm : 1 ≤ m) (ht : t < 2 * m) :
    unfoldIdx m (foldIdx m t) = t := by
  unfold foldIdx unfoldIdx
  split_ifs <;> omega

private lemma natAbs_sub_le_of_le {a b d : ℕ} (h1 : a ≤ b + d) (h2 : b ≤ a + d) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ d := by
  omega

private lemma natAbs_sub_comm (a b : ℤ) : Int.natAbs (a - b) = Int.natAbs (b - a) := by
  rw [← Int.natAbs_neg, neg_sub]

private lemma foldIdx_zero (m : ℕ) : foldIdx m 0 = 0 := rfl

private lemma foldIdx_le {m t : ℕ} (ht0 : t ≠ 0) (htm : t ≤ m) :
    foldIdx m t = 2 * t - 1 := by
  unfold foldIdx
  rw [if_neg ht0, if_pos htm]

private lemma foldIdx_gt {m t : ℕ} (htm : m < t) :
    foldIdx m t = 2 * (2 * m - t) := by
  unfold foldIdx
  rw [if_neg (by omega), if_neg (by omega)]

private lemma foldIdx_step_one {m t : ℕ} (hm : 2 ≤ m) (ht : t < 2 * m) :
    Int.natAbs ((foldIdx m t : ℤ) - (foldIdx m ((t + 1) % (2 * m)) : ℤ)) ≤ 2 := by
  by_cases hlast : t + 1 = 2 * m
  · rw [hlast, Nat.mod_self, foldIdx_gt (by omega), foldIdx_zero]
    apply natAbs_sub_le_of_le <;> omega
  · have hlt : t + 1 < 2 * m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    by_cases h0 : t = 0
    · rw [h0, foldIdx_zero, foldIdx_le (by omega) (by omega)]
      apply natAbs_sub_le_of_le <;> omega
    · by_cases hltm : t < m
      · rw [foldIdx_le h0 (by omega), foldIdx_le (by omega) (by omega)]
        apply natAbs_sub_le_of_le <;> omega
      · by_cases heqm : t = m
        · rw [heqm, foldIdx_le (by omega) le_rfl, foldIdx_gt (by omega)]
          apply natAbs_sub_le_of_le <;> omega
        · rw [foldIdx_gt (by omega), foldIdx_gt (by omega)]
          apply natAbs_sub_le_of_le <;> omega

private lemma foldIdx_step_two {m t : ℕ} (hm : 2 ≤ m) (ht : t < 2 * m) :
    Int.natAbs ((foldIdx m t : ℤ) - (foldIdx m ((t + 2) % (2 * m)) : ℤ)) ≤ 4 := by
  have ht1 : (t + 1) % (2 * m) < 2 * m := Nat.mod_lt _ (by omega)
  have hmod2 : ((t + 1) % (2 * m) + 1) % (2 * m) = (t + 2) % (2 * m) := by
    rw [Nat.mod_add_mod, add_assoc]
  have h1 := foldIdx_step_one hm ht
  have h2 := foldIdx_step_one hm ht1
  rw [hmod2] at h2
  have hsplit : ((foldIdx m t : ℤ) - (foldIdx m ((t + 2) % (2 * m)) : ℤ)) =
      ((foldIdx m t : ℤ) - (foldIdx m ((t + 1) % (2 * m)) : ℤ)) +
      ((foldIdx m ((t + 1) % (2 * m)) : ℤ) - (foldIdx m ((t + 2) % (2 * m)) : ℤ)) := by ring
  rw [hsplit]
  have htri := Int.natAbs_add_le
    ((foldIdx m t : ℤ) - (foldIdx m ((t + 1) % (2 * m)) : ℤ))
    ((foldIdx m ((t + 1) % (2 * m)) : ℤ) - (foldIdx m ((t + 2) % (2 * m)) : ℤ))
  exact le_trans htri (Nat.add_le_add h1 h2)

private lemma foldIdx_cyclic_diff {m x y : ℕ} (hm : 2 ≤ m) (hx : x < 2 * m) (hy : y < 2 * m)
    (hcyc : (x + 1) % (2 * m) = y ∨ (x + 2) % (2 * m) = y ∨
      (y + 1) % (2 * m) = x ∨ (y + 2) % (2 * m) = x) :
    Int.natAbs ((foldIdx m x : ℤ) - (foldIdx m y : ℤ)) ≤ 4 := by
  rcases hcyc with h | h | h | h
  · rw [← h]
    exact le_trans (foldIdx_step_one hm hx) (by omega)
  · rw [← h]
    exact foldIdx_step_two hm hx
  · rw [natAbs_sub_comm, ← h]
    exact le_trans (foldIdx_step_one hm hy) (by omega)
  · rw [natAbs_sub_comm, ← h]
    exact foldIdx_step_two hm hy

/-! ### Connected components of the total graph -/

private lemma sym2_exists_mem {V : Type} (e : Sym2 V) : ∃ v : V, v ∈ e := by
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, Sym2.mem_mk_left u v⟩

private noncomputable def compOf {V : Type} (G : SimpleGraph V) :
    V ⊕ G.edgeSet → G.ConnectedComponent
  | Sum.inl v => G.connectedComponentMk v
  | Sum.inr e => G.connectedComponentMk (Classical.choose (sym2_exists_mem (e : Sym2 V)))

private lemma compOf_inr_eq {V : Type} {G : SimpleGraph V} (e : G.edgeSet) (v : V)
    (hv : v ∈ (e : Sym2 V)) :
    compOf G (Sum.inr e) = G.connectedComponentMk v := by
  let u : V := Classical.choose (sym2_exists_mem (e : Sym2 V))
  have hu : u ∈ (e : Sym2 V) := Classical.choose_spec (sym2_exists_mem (e : Sym2 V))
  change G.connectedComponentMk u = G.connectedComponentMk v
  by_cases huv : u = v
  · rw [huv]
  · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hu
    have hvw : v ∈ s(u, w) := hw ▸ hv
    rw [Sym2.mem_iff] at hvw
    have hwv : w = v := by
      rcases hvw with rfl | rfl
      · exact absurd rfl huv
      · rfl
    have hadj : G.Adj u v := by
      have hm := e.2
      rw [hw, hwv] at hm
      exact hm
    exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable

private lemma compOf_eq_of_totalGraph_adj {V : Type} {G : SimpleGraph V}
    {x y : V ⊕ G.edgeSet} (h : (OMA.S_arxiv_1803_07450.totalGraph G).Adj x y) :
    compOf G x = compOf G y := by
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      rw [OMA.R_arxiv_1803_07450_R1.totalGraph_adj_inl_inl] at h
      exact SimpleGraph.ConnectedComponent.eq.mpr h.reachable
    | inr e =>
      rw [OMA.R_arxiv_1803_07450_R1.totalGraph_adj_inl_inr] at h
      exact (compOf_inr_eq e u h).symm
  | inr e =>
    cases y with
    | inl v =>
      rw [OMA.R_arxiv_1803_07450_R1.totalGraph_adj_inr_inl] at h
      exact compOf_inr_eq e v h
    | inr f =>
      rw [OMA.R_arxiv_1803_07450_R1.totalGraph_adj_inr_inr] at h
      rcases h with ⟨_, v, hve, hvf⟩
      exact (compOf_inr_eq e v hve).trans (compOf_inr_eq f v hvf).symm

/-! ### Structure of connected components with maximum degree at most 2 -/

private lemma exists_walk_of_chain {V : Type} {G : SimpleGraph V}
    (p : List V) (hp : 0 < p.length)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < p.length), G.Adj p[i] p[i + 1]) :
    ∀ (k : ℕ) (hk : k < p.length),
      ∃ w : G.Walk p[0] p[k], w.support = p.take (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨SimpleGraph.Walk.nil, ?_⟩
    simp only [SimpleGraph.Walk.support_nil]
    rw [List.take_succ_eq_append_getElem hp]
    simp
  | succ k ih =>
    intro hk
    obtain ⟨w, hw⟩ := ih (Nat.lt_of_succ_lt hk)
    refine ⟨w.concat (hchain k hk), ?_⟩
    rw [SimpleGraph.Walk.support_concat, hw, List.take_succ_eq_append_getElem hk]

private lemma not_adj_ends_of_isAcyclic {V : Type} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) (p : List V) (hp3 : 3 ≤ p.length) (hnodup : p.Nodup)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < p.length), G.Adj p[i] p[i + 1]) :
    ¬ G.Adj p[p.length - 1] p[0] := by
  intro hadj
  have hp0 : 0 < p.length := by omega
  have hplast : p.length - 1 < p.length := by omega
  obtain ⟨w2, hw2_supp⟩ := exists_walk_of_chain p hp0 hchain (p.length - 1) hplast
  have hw2_path : w2.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hw2_supp]
    exact hnodup.take
  have hw2_len : w2.length = p.length - 1 := by
    have hlen := SimpleGraph.Walk.length_support w2
    rw [hw2_supp, List.length_take, Nat.min_eq_left (by omega)] at hlen
    omega
  let w1 : G.Walk p[0] p[p.length - 1] := SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil
  have hw1_path : w1.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [w1, G.ne_of_adj hadj.symm]
  have heq : (⟨w1, hw1_path⟩ : G.Path p[0] p[p.length - 1]) = ⟨w2, hw2_path⟩ :=
    (hacyc.subsingleton_path p[0] p[p.length - 1]).elim _ _
  have hw_eq : w1 = w2 := congrArg Subtype.val heq
  have h1 : w1.length = 1 := rfl
  rw [hw_eq, hw2_len] at h1
  omega

private lemma exists_component_ordering {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 2) (C : G.ConnectedComponent) :
    ∃ p : List V,
      0 < p.length ∧
      p.Nodup ∧
      (∀ v : V, v ∈ p ↔ G.connectedComponentMk v = C) ∧
      (∀ (i : ℕ) (hi : i + 1 < p.length), G.Adj p[i] p[i + 1]) ∧
      (∀ (i j : Fin p.length), G.Adj p[i.val] p[j.val] →
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val = p.length - 1) ∨ (j.val = 0 ∧ i.val = p.length - 1)) := by
  classical
  let Good : List V → Prop := fun q =>
    0 < q.length ∧ q.Nodup ∧ (∀ v ∈ q, G.connectedComponentMk v = C) ∧
      ∀ (i : ℕ) (hi : i + 1 < q.length), G.Adj q[i] q[i + 1]
  have hGood_len : ∀ q : List V, Good q → q.length ≤ Fintype.card V := by
    intro q hq
    rw [← List.toFinset_card_of_nodup hq.2.1]
    exact Finset.card_le_univ _
  obtain ⟨v0, hv0⟩ := Quot.exists_rep C
  have hGood_sing : Good [v0] := by
    refine ⟨by simp, List.nodup_singleton v0, ?_, ?_⟩
    · intro v hv
      simp only [List.mem_singleton] at hv
      exact hv ▸ hv0
    · intro i hi
      simp at hi
  have hcard_pos : 1 ≤ Fintype.card V := by
    have h := hGood_len [v0] hGood_sing
    simpa using h
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter (fun n => ∃ q : List V, q.length = n ∧ Good q)
  have h1_mem : 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, [v0], rfl, hGood_sing⟩
  let M : ℕ := S.max' ⟨1, h1_mem⟩
  have hM_mem : M ∈ S := Finset.max'_mem S ⟨1, h1_mem⟩
  rw [Finset.mem_filter] at hM_mem
  obtain ⟨p, hp_len, hp_pos, hp_nodup, hp_comp, hp_chain⟩ := hM_mem.2
  have hp_max : ∀ q : List V, Good q → q.length ≤ p.length := by
    intro q hq
    have hq_mem : q.length ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hGood_len q hq), q, rfl, hq⟩
    rw [hp_len]
    exact Finset.le_max' S q.length hq_mem
  have hinterior : ∀ (i : ℕ) (hi0 : 0 < i) (hi1 : i + 1 < p.length) (u : V),
      G.Adj p[i] u → u = p[i - 1] ∨ u = p[i + 1] := by
    intro i hi0 hi1 u hu
    have hprev : G.Adj p[i] p[i - 1] := by
      have h := hp_chain (i - 1) (by omega)
      have heq : i - 1 + 1 = i := by omega
      simp only [heq] at h
      exact h.symm
    have hnext : G.Adj p[i] p[i + 1] := hp_chain i hi1
    have hne : p[i - 1] ≠ p[i + 1] := by
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp heq
      omega
    have hsub : ({p[i - 1], p[i + 1]} : Finset V) ⊆ G.neighborFinset p[i] := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [G.mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact hprev
      · exact hnext
    have hcard_le : (G.neighborFinset p[i]).card ≤ ({p[i - 1], p[i + 1]} : Finset V).card := by
      rw [G.card_neighborFinset_eq_degree, Finset.card_pair hne]
      exact hdeg p[i]
    have heq_set : ({p[i - 1], p[i + 1]} : Finset V) = G.neighborFinset p[i] :=
      Finset.eq_of_subset_of_card_le hsub hcard_le
    have humem : u ∈ ({p[i - 1], p[i + 1]} : Finset V) := by
      rw [heq_set, G.mem_neighborFinset]
      exact hu
    rwa [Finset.mem_insert, Finset.mem_singleton] at humem
  have hstart_closed : ∀ w : V, G.Adj p[0] w → w ∈ p := by
    intro w hadj
    by_contra hw
    have hGood_cons : Good (w :: p) := by
      refine ⟨by simp, List.nodup_cons.mpr ⟨hw, hp_nodup⟩, ?_, ?_⟩
      · intro v hv
        rw [List.mem_cons] at hv
        rcases hv with rfl | hvp
        · exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
            (hp_comp p[0] (List.getElem_mem hp_pos))
        · exact hp_comp v hvp
      · intro i hi
        cases i with
        | zero => exact hadj.symm
        | succ i =>
          simp only [List.length_cons] at hi
          exact hp_chain i (by omega)
    have hle := hp_max (w :: p) hGood_cons
    simp only [List.length_cons] at hle
    omega
  have hend_closed : ∀ w : V, G.Adj p[p.length - 1] w → w ∈ p := by
    intro w hadj
    by_contra hw
    have hGood_app : Good (p ++ [w]) := by
      refine ⟨by simp, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hp_nodup, List.nodup_singleton w, ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        subst hy
        subst hxy
        exact hw hx
      · intro v hv
        rw [List.mem_append, List.mem_singleton] at hv
        rcases hv with hvp | rfl
        · exact hp_comp v hvp
        · exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
            (hp_comp p[p.length - 1] (List.getElem_mem (by omega)))
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i + 1 < p.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
          exact hp_chain i hilt
        · have hi_eq : i = p.length - 1 := by omega
          rw [List.getElem_append_left (by omega),
            List.getElem_append_right (by omega)]
          have hidx0 : i + 1 - p.length = 0 := by omega
          simp only [hidx0, List.getElem_singleton]
          simpa only [hi_eq] using hadj
    have hle := hp_max (p ++ [w]) hGood_app
    simp only [List.length_append, List.length_singleton] at hle
    omega
  have hall_closed : ∀ u ∈ p, ∀ w : V, G.Adj u w → w ∈ p := by
    intro u hu w hadj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    by_cases hi0 : i = 0
    · subst hi0
      exact hstart_closed w hadj
    · by_cases hilast : i + 1 = p.length
      · have heq : i = p.length - 1 := by omega
        subst heq
        exact hend_closed w hadj
      · rcases hinterior i (by omega) (by omega) w hadj with rfl | rfl
        · exact List.getElem_mem (by omega)
        · exact List.getElem_mem (by omega)
  have hwalk_closed : ∀ {a b : V}, G.Walk a b → a ∈ p → b ∈ p := by
    intro a b walk
    induction walk with
    | nil => exact id
    | cons hadj rest ih =>
      intro ha
      exact ih (hall_closed _ ha _ hadj)
  refine ⟨p, hp_pos, hp_nodup, ?_, hp_chain, ?_⟩
  · intro v
    constructor
    · exact hp_comp v
    · intro hvC
      have hreach : G.Reachable p[0] v :=
        SimpleGraph.ConnectedComponent.eq.mp ((hp_comp p[0] (List.getElem_mem hp_pos)).trans hvC.symm)
      obtain ⟨walk⟩ := hreach
      exact hwalk_closed walk (List.getElem_mem hp_pos)
  · intro i j hadj
    by_cases hi : 0 < i.val ∧ i.val + 1 < p.length
    · rcases hinterior i.val hi.1 hi.2 p[j.val] hadj with heq | heq
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp heq
        omega
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp heq
        omega
    · by_cases hj : 0 < j.val ∧ j.val + 1 < p.length
      · rcases hinterior j.val hj.1 hj.2 p[i.val] hadj.symm with heq | heq
        · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp heq
          omega
        · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp heq
          omega
      · have hne : i.val ≠ j.val := by
          intro heq
          have hveq : p[i.val] = p[j.val] := by simp [heq]
          exact G.ne_of_adj hadj hveq
        omega

/-! ### Component total-graph blocks: paths (bandwidth <= 2) and folded cycles (bandwidth <= 4) -/

private lemma exists_path_block {V : Type} [Fintype V]
    (G : SimpleGraph V) (C : G.ConnectedComponent)
    (p : List V) (hp_pos : 0 < p.length) (hp_nodup : p.Nodup)
    (hp_mem : ∀ v : V, v ∈ p ↔ G.connectedComponentMk v = C)
    (hp_chain : ∀ (i : ℕ) (hi : i + 1 < p.length), G.Adj p[i] p[i + 1])
    (hp_adj : ∀ (i j : Fin p.length), G.Adj p[i.val] p[j.val] →
      i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ∃ B : List (V ⊕ G.edgeSet),
      B.Nodup ∧
      (∀ w : V ⊕ G.edgeSet, w ∈ B ↔ compOf G w = C) ∧
      ∀ (i j : Fin B.length),
        (OMA.S_arxiv_1803_07450.totalGraph G).Adj B[i.val] B[j.val] →
        Int.natAbs ((i.val : ℤ) - j.val) ≤ 2 := by
  let m : ℕ := p.length
  let f : Fin (2 * m - 1) → V ⊕ G.edgeSet := fun t =>
    if h : t.val % 2 = 0 then
      Sum.inl (GetElem.getElem p (t.val / 2) (by omega))
    else
      Sum.inr ⟨s(GetElem.getElem p (t.val / 2) (by omega),
          GetElem.getElem p (t.val / 2 + 1) (by omega)),
        hp_chain (t.val / 2) (by omega)⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · simp only [dif_pos ha, dif_pos hb, Sum.inl.injEq] at hab
      have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp hab
      exact Fin.ext (by omega)
    · simp only [dif_pos ha, dif_neg hb, reduceCtorEq] at hab
    · simp only [dif_neg ha, dif_pos hb, reduceCtorEq] at hab
    · simp only [dif_neg ha, dif_neg hb, Sum.inr.injEq] at hab
      have hsym := Sym2.eq_iff.mp (congrArg Subtype.val hab)
      rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h1
        exact Fin.ext (by omega)
      · have hidx1 := (List.Nodup.getElem_inj_iff hp_nodup).mp h1
        have hidx2 := (List.Nodup.getElem_inj_iff hp_nodup).mp h2
        omega
  let B : List (V ⊕ G.edgeSet) := List.ofFn f
  refine ⟨B, List.nodup_ofFn.mpr hf_inj, ?_, ?_⟩
  · intro w
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨t, rfl⟩
      dsimp [f]
      by_cases ht : t.val % 2 = 0
      · simp only [dif_pos ht]
        exact (hp_mem _).mp (List.getElem_mem _)
      · simp only [dif_neg ht]
        rw [compOf_inr_eq _ (GetElem.getElem p (t.val / 2) (by omega)) (Sym2.mem_mk_left _ _)]
        exact (hp_mem _).mp (List.getElem_mem _)
    · intro hwC
      cases w with
      | inl v =>
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hp_mem v).mpr hwC)
        refine ⟨⟨2 * i, by omega⟩, ?_⟩
        dsimp [f]
        have hmod : (2 * i) % 2 = 0 := by omega
        have hdiv : (2 * i) / 2 = i := by omega
        simp [hmod, hdiv]
      | inr e =>
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have huC : G.connectedComponentMk u = C :=
            (compOf_inr_eq ⟨s(u, v), he⟩ u (Sym2.mem_mk_left _ _)).symm.trans hwC
          have hvC : G.connectedComponentMk v = C :=
            (compOf_inr_eq ⟨s(u, v), he⟩ v (Sym2.mem_mk_right _ _)).symm.trans hwC
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hp_mem u).mpr huC)
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hp_mem v).mpr hvC)
          have hstep := hp_adj ⟨i, hi⟩ ⟨j, hj⟩ he
          dsimp at hstep
          rcases hstep with hij | hji
          · refine ⟨⟨2 * i + 1, by omega⟩, ?_⟩
            dsimp [f]
            have hmod : ¬ (2 * i + 1) % 2 = 0 := by omega
            have hdiv : (2 * i + 1) / 2 = i := by omega
            simp only [dif_neg hmod, Sum.inr.injEq]
            apply Subtype.ext
            simp only [hdiv, hij]
          · refine ⟨⟨2 * j + 1, by omega⟩, ?_⟩
            dsimp [f]
            have hmod : ¬ (2 * j + 1) % 2 = 0 := by omega
            have hdiv : (2 * j + 1) / 2 = j := by omega
            simp only [dif_neg hmod, Sum.inr.injEq]
            apply Subtype.ext
            simp only [hdiv, hji]
            exact Sym2.eq_swap
  · intro i j hij
    have hlen : B.length = 2 * m - 1 := List.length_ofFn
    let x : Fin (2 * m - 1) := ⟨i.val, by omega⟩
    let y : Fin (2 * m - 1) := ⟨j.val, by omega⟩
    have hadj : (OMA.S_arxiv_1803_07450.totalGraph G).Adj (f x) (f y) := by
      simpa only [B, List.getElem_ofFn] using hij
    dsimp [f] at hadj
    by_cases hx : x.val % 2 = 0 <;> by_cases hy : y.val % 2 = 0
    · simp only [dif_pos hx, dif_pos hy, OMA.R_arxiv_1803_07450_R1.totalGraph_adj_inl_inl] at hadj
      have hstep := hp_adj ⟨x.val / 2, by omega⟩ ⟨y.val / 2, by omega⟩ hadj
      dsimp [x, y] at hx hy hstep
      omega
    · simp only [dif_pos hx, dif_neg hy, OMA.R_arxiv_1803_07450_R1.totalGraph_adj_inl_inr,
        Sym2.mem_iff] at hadj
      rcases hadj with h1 | h1
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h1
        dsimp [x, y] at hx hy hidx
        omega
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h1
        dsimp [x, y] at hx hy hidx
        omega
    · simp only [dif_neg hx, dif_pos hy, OMA.R_arxiv_1803_07450_R1.totalGraph_adj_inr_inl,
        Sym2.mem_iff] at hadj
      rcases hadj with h1 | h1
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h1
        dsimp [x, y] at hx hy hidx
        omega
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h1
        dsimp [x, y] at hx hy hidx
        omega
    · simp only [dif_neg hx, dif_neg hy, OMA.R_arxiv_1803_07450_R1.totalGraph_adj_inr_inr,
        ne_eq, Sym2.mem_iff] at hadj
      rcases hadj with ⟨hne, v, hv1, hv2⟩
      have hne_div : x.val / 2 ≠ y.val / 2 := by
        intro heq
        apply hne
        simp [heq]
      rcases hv1 with rfl | rfl <;> rcases hv2 with h2 | h2
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h2
        exact absurd hidx hne_div
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h2
        dsimp [x, y] at hx hy hidx
        omega
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h2
        dsimp [x, y] at hx hy hidx
        omega
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h2
        dsimp [x, y] at hx hy hidx hne_div
        omega

private lemma exists_cycle_block {V : Type} [Fintype V]
    (G : SimpleGraph V) (C : G.ConnectedComponent)
    (p : List V) (hp3 : 3 ≤ p.length) (hp_nodup : p.Nodup)
    (hp_mem : ∀ v : V, v ∈ p ↔ G.connectedComponentMk v = C)
    (hp_chain : ∀ (i : ℕ) (hi : i + 1 < p.length), G.Adj p[i] p[i + 1])
    (hp_close : G.Adj p[p.length - 1] p[0])
    (hp_adj : ∀ (i j : Fin p.length), G.Adj p[i.val] p[j.val] →
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val = p.length - 1) ∨ (j.val = 0 ∧ i.val = p.length - 1)) :
    ∃ B : List (V ⊕ G.edgeSet),
      B.Nodup ∧
      (∀ w : V ⊕ G.edgeSet, w ∈ B ↔ compOf G w = C) ∧
      ∀ (i j : Fin B.length),
        (OMA.S_arxiv_1803_07450.totalGraph G).Adj B[i.val] B[j.val] →
        Int.natAbs ((i.val : ℤ) - j.val) ≤ 4 := by
  let m : ℕ := p.length
  have hm3 : 3 ≤ m := hp3
  have hm_pos : 0 < m := by omega
  have hcyc_adj : ∀ (a : ℕ) (ha : a < m), G.Adj p[a] (GetElem.getElem p ((a + 1) % m) (Nat.mod_lt _ hm_pos)) := by
    intro a ha
    by_cases hlast : a + 1 = m
    · have ha_eq : a = m - 1 := by omega
      have hmod : (a + 1) % m = 0 := by rw [hlast, Nat.mod_self]
      simp only [hmod]
      simpa only [ha_eq] using hp_close
    · have hlt : a + 1 < m := by omega
      have hmod : (a + 1) % m = a + 1 := Nat.mod_eq_of_lt hlt
      simp only [hmod]
      exact hp_chain a hlt
  let z : Fin (2 * m) → V ⊕ G.edgeSet := fun t =>
    if h : t.val % 2 = 0 then
      Sum.inl (GetElem.getElem p (t.val / 2) (by omega))
    else
      Sum.inr ⟨s(GetElem.getElem p (t.val / 2) (by omega),
          GetElem.getElem p ((t.val / 2 + 1) % m) (Nat.mod_lt _ hm_pos)),
        hcyc_adj (t.val / 2) (by omega)⟩
  have hz_inj : Function.Injective z := by
    intro a b hab
    dsimp [z] at hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · simp only [dif_pos ha, dif_pos hb, Sum.inl.injEq] at hab
      have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp hab
      exact Fin.ext (by omega)
    · simp only [dif_pos ha, dif_neg hb, reduceCtorEq] at hab
    · simp only [dif_neg ha, dif_pos hb, reduceCtorEq] at hab
    · simp only [dif_neg ha, dif_neg hb, Sum.inr.injEq] at hab
      have hsym := Sym2.eq_iff.mp (congrArg Subtype.val hab)
      rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h1
        exact Fin.ext (by omega)
      · have hidx1 := (List.Nodup.getElem_inj_iff hp_nodup).mp h1
        have hidx2 := (List.Nodup.getElem_inj_iff hp_nodup).mp h2
        have ha_lt : a.val / 2 < m := by omega
        have hb_lt : b.val / 2 < m := by omega
        by_cases h1lt : b.val / 2 + 1 < m
        · rw [Nat.mod_eq_of_lt h1lt] at hidx1
          by_cases h2lt : a.val / 2 + 1 < m
          · rw [Nat.mod_eq_of_lt h2lt] at hidx2
            omega
          · have hmod2 : (a.val / 2 + 1) % m = 0 := by
              have : a.val / 2 + 1 = m := by omega
              rw [this, Nat.mod_self]
            rw [hmod2] at hidx2
            omega
        · have hmod1 : (b.val / 2 + 1) % m = 0 := by
            have : b.val / 2 + 1 = m := by omega
            rw [this, Nat.mod_self]
          rw [hmod1] at hidx1
          have hmod2 : (a.val / 2 + 1) % m = 1 := by
            rw [hidx1]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmod2] at hidx2
          omega
  have hz_cyclic : ∀ (x y : Fin (2 * m)),
      (OMA.S_arxiv_1803_07450.totalGraph G).Adj (z x) (z y) →
      (x.val + 1) % (2 * m) = y.val ∨ (x.val + 2) % (2 * m) = y.val ∨
      (y.val + 1) % (2 * m) = x.val ∨ (y.val + 2) % (2 * m) = x.val := by
    intro x y hadj
    dsimp [z] at hadj
    by_cases hx : x.val % 2 = 0 <;> by_cases hy : y.val % 2 = 0
    · simp only [dif_pos hx, dif_pos hy, OMA.R_arxiv_1803_07450_R1.totalGraph_adj_inl_inl] at hadj
      have hstep := hp_adj ⟨x.val / 2, by omega⟩ ⟨y.val / 2, by omega⟩ hadj
      dsimp at hstep
      rcases hstep with h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left
        have hlt : x.val + 2 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      · right; right; right
        have hlt : y.val + 2 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      · right; right; right
        have hsum : y.val + 2 = 2 * m := by omega
        rw [hsum, Nat.mod_self]
        omega
      · right; left
        have hsum : x.val + 2 = 2 * m := by omega
        rw [hsum, Nat.mod_self]
        omega
    · simp only [dif_pos hx, dif_neg hy, OMA.R_arxiv_1803_07450_R1.totalGraph_adj_inl_inr,
        Sym2.mem_iff] at hadj
      rcases hadj with h1 | h1
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h1
        left
        have hlt : x.val + 1 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h1
        right; right; left
        by_cases hylast : y.val / 2 + 1 = m
        · have hmod : (y.val / 2 + 1) % m = 0 := by rw [hylast, Nat.mod_self]
          rw [hmod] at hidx
          have hsum : y.val + 1 = 2 * m := by omega
          rw [hsum, Nat.mod_self]
          omega
        · have hmod : (y.val / 2 + 1) % m = y.val / 2 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hidx
          have hlt : y.val + 1 < 2 * m := by omega
          rw [Nat.mod_eq_of_lt hlt]
          omega
    · simp only [dif_neg hx, dif_pos hy, OMA.R_arxiv_1803_07450_R1.totalGraph_adj_inr_inl,
        Sym2.mem_iff] at hadj
      rcases hadj with h1 | h1
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h1
        right; right; left
        have hlt : y.val + 1 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h1
        left
        by_cases hxlast : x.val / 2 + 1 = m
        · have hmod : (x.val / 2 + 1) % m = 0 := by rw [hxlast, Nat.mod_self]
          rw [hmod] at hidx
          have hsum : x.val + 1 = 2 * m := by omega
          rw [hsum, Nat.mod_self]
          omega
        · have hmod : (x.val / 2 + 1) % m = x.val / 2 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hidx
          have hlt : x.val + 1 < 2 * m := by omega
          rw [Nat.mod_eq_of_lt hlt]
          omega
    · simp only [dif_neg hx, dif_neg hy, OMA.R_arxiv_1803_07450_R1.totalGraph_adj_inr_inr,
        ne_eq, Sym2.mem_iff] at hadj
      rcases hadj with ⟨hne, v, hv1, hv2⟩
      have hne_div : x.val / 2 ≠ y.val / 2 := by
        intro heq
        apply hne
        simp [heq]
      rcases hv1 with rfl | rfl <;> rcases hv2 with h2 | h2
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h2
        exact absurd hidx hne_div
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h2
        right; right; right
        by_cases hylast : y.val / 2 + 1 = m
        · have hmod : (y.val / 2 + 1) % m = 0 := by rw [hylast, Nat.mod_self]
          rw [hmod] at hidx
          have hsum : y.val + 2 = 2 * m + 1 := by omega
          rw [hsum, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hmod : (y.val / 2 + 1) % m = y.val / 2 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hidx
          have hlt : y.val + 2 < 2 * m := by omega
          rw [Nat.mod_eq_of_lt hlt]
          omega
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h2
        right; left
        by_cases hxlast : x.val / 2 + 1 = m
        · have hmod : (x.val / 2 + 1) % m = 0 := by rw [hxlast, Nat.mod_self]
          rw [hmod] at hidx
          have hsum : x.val + 2 = 2 * m + 1 := by omega
          rw [hsum, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hmod : (x.val / 2 + 1) % m = x.val / 2 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hidx
          have hlt : x.val + 2 < 2 * m := by omega
          rw [Nat.mod_eq_of_lt hlt]
          omega
      · have hidx := (List.Nodup.getElem_inj_iff hp_nodup).mp h2
        exfalso
        by_cases hxlast : x.val / 2 + 1 = m <;> by_cases hylast : y.val / 2 + 1 = m
        · exact hne_div (by omega)
        · have hmx : (x.val / 2 + 1) % m = 0 := by rw [hxlast, Nat.mod_self]
          have hmy : (y.val / 2 + 1) % m = y.val / 2 + 1 := Nat.mod_eq_of_lt (by omega)
          omega
        · have hmx : (x.val / 2 + 1) % m = x.val / 2 + 1 := Nat.mod_eq_of_lt (by omega)
          have hmy : (y.val / 2 + 1) % m = 0 := by rw [hylast, Nat.mod_self]
          omega
        · have hmx : (x.val / 2 + 1) % m = x.val / 2 + 1 := Nat.mod_eq_of_lt (by omega)
          have hmy : (y.val / 2 + 1) % m = y.val / 2 + 1 := Nat.mod_eq_of_lt (by omega)
          exact hne_div (by omega)
  let g : Fin (2 * m) → V ⊕ G.edgeSet := fun pos =>
    z ⟨unfoldIdx m pos.val, unfoldIdx_lt (by omega) pos.isLt⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    have hfin := hz_inj hab
    have hu : unfoldIdx m a.val = unfoldIdx m b.val := congrArg Fin.val hfin
    have hfa := foldIdx_unfoldIdx (by omega) a.isLt
    have hfb := foldIdx_unfoldIdx (by omega) b.isLt
    exact Fin.ext (by rw [← hfa, ← hfb, hu])
  let B : List (V ⊕ G.edgeSet) := List.ofFn g
  refine ⟨B, List.nodup_ofFn.mpr hg_inj, ?_, ?_⟩
  · intro w
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨pos, rfl⟩
      dsimp [g, z]
      by_cases ht : unfoldIdx m pos.val % 2 = 0
      · simp only [dif_pos ht]
        exact (hp_mem _).mp (List.getElem_mem _)
      · simp only [dif_neg ht]
        rw [compOf_inr_eq _ (GetElem.getElem p (unfoldIdx m pos.val / 2)
            (by have := unfoldIdx_lt (by omega) pos.isLt; omega))
          (Sym2.mem_mk_left _ _)]
        exact (hp_mem _).mp (List.getElem_mem _)
    · intro hwC
      suffices ∃ t : Fin (2 * m), z t = w by
        obtain ⟨t, rfl⟩ := this
        refine ⟨⟨foldIdx m t.val, foldIdx_lt (by omega) t.isLt⟩, ?_⟩
        dsimp [g]
        congr 1
        exact Fin.ext (unfoldIdx_foldIdx (by omega) t.isLt)
      cases w with
      | inl v =>
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hp_mem v).mpr hwC)
        refine ⟨⟨2 * i, by omega⟩, ?_⟩
        dsimp [z]
        have hmod : (2 * i) % 2 = 0 := by omega
        have hdiv : (2 * i) / 2 = i := by omega
        simp [hmod, hdiv]
      | inr e =>
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have huC : G.connectedComponentMk u = C :=
            (compOf_inr_eq ⟨s(u, v), he⟩ u (Sym2.mem_mk_left _ _)).symm.trans hwC
          have hvC : G.connectedComponentMk v = C :=
            (compOf_inr_eq ⟨s(u, v), he⟩ v (Sym2.mem_mk_right _ _)).symm.trans hwC
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hp_mem u).mpr huC)
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hp_mem v).mpr hvC)
          have hstep := hp_adj ⟨i, hi⟩ ⟨j, hj⟩ he
          dsimp at hstep
          rcases hstep with hij | hji | ⟨hi0, hjl⟩ | ⟨hj0, hil⟩
          · refine ⟨⟨2 * i + 1, by omega⟩, ?_⟩
            dsimp [z]
            have hmod : ¬ (2 * i + 1) % 2 = 0 := by omega
            have hdiv : (2 * i + 1) / 2 = i := by omega
            have hnext : (i + 1) % m = j := by rw [hij]; exact Nat.mod_eq_of_lt hj
            simp only [dif_neg hmod, Sum.inr.injEq]
            apply Subtype.ext
            simp only [hdiv, hnext]
          · refine ⟨⟨2 * j + 1, by omega⟩, ?_⟩
            dsimp [z]
            have hmod : ¬ (2 * j + 1) % 2 = 0 := by omega
            have hdiv : (2 * j + 1) / 2 = j := by omega
            have hnext : (j + 1) % m = i := by rw [hji]; exact Nat.mod_eq_of_lt hi
            simp only [dif_neg hmod, Sum.inr.injEq]
            apply Subtype.ext
            simp only [hdiv, hnext]
            exact Sym2.eq_swap
          · refine ⟨⟨2 * j + 1, by omega⟩, ?_⟩
            dsimp [z]
            have hmod : ¬ (2 * j + 1) % 2 = 0 := by omega
            have hdiv : (2 * j + 1) / 2 = j := by omega
            have hnext : (j + 1) % m = i := by
              have : j + 1 = m := by omega
              rw [this, Nat.mod_self, hi0]
            simp only [dif_neg hmod, Sum.inr.injEq]
            apply Subtype.ext
            simp only [hdiv, hnext]
            exact Sym2.eq_swap
          · refine ⟨⟨2 * i + 1, by omega⟩, ?_⟩
            dsimp [z]
            have hmod : ¬ (2 * i + 1) % 2 = 0 := by omega
            have hdiv : (2 * i + 1) / 2 = i := by omega
            have hnext : (i + 1) % m = j := by
              have : i + 1 = m := by omega
              rw [this, Nat.mod_self, hj0]
            simp only [dif_neg hmod, Sum.inr.injEq]
            apply Subtype.ext
            simp only [hdiv, hnext]
  · intro i j hij
    have hlen : B.length = 2 * m := List.length_ofFn
    let pi : Fin (2 * m) := ⟨i.val, by omega⟩
    let pj : Fin (2 * m) := ⟨j.val, by omega⟩
    have hadj : (OMA.S_arxiv_1803_07450.totalGraph G).Adj (g pi) (g pj) := by
      simpa only [B, List.getElem_ofFn] using hij
    let x : Fin (2 * m) := ⟨unfoldIdx m pi.val, unfoldIdx_lt (by omega) pi.isLt⟩
    let y : Fin (2 * m) := ⟨unfoldIdx m pj.val, unfoldIdx_lt (by omega) pj.isLt⟩
    have hcyc := hz_cyclic x y hadj
    have hdiff := foldIdx_cyclic_diff (by omega) x.isLt y.isLt hcyc
    have hfx : foldIdx m x.val = i.val := foldIdx_unfoldIdx (by omega) pi.isLt
    have hfy : foldIdx m y.val = j.val := foldIdx_unfoldIdx (by omega) pj.isLt
    rwa [hfx, hfy] at hdiff

/-! ### Main proof of H1 -/

private lemma equitable_of_component_blocks {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b k : ℕ) (hbk : b + 1 ≤ k)
    (hblocks : ∀ C : G.ConnectedComponent,
      ∃ B : List (V ⊕ G.edgeSet),
        B.Nodup ∧
        (∀ w : V ⊕ G.edgeSet, w ∈ B ↔ compOf G w = C) ∧
        ∀ (i j : Fin B.length),
          (OMA.S_arxiv_1803_07450.totalGraph G).Adj B[i.val] B[j.val] →
          Int.natAbs ((i.val : ℤ) - j.val) ≤ b) :
    OMA.S_arxiv_1803_07450.IsEquitablyChoosable (OMA.S_arxiv_1803_07450.totalGraph G) k := by
  classical
  let instF : Fintype G.ConnectedComponent :=
    Fintype.ofSurjective G.connectedComponentMk (fun C => Quot.exists_rep C)
  let block : G.ConnectedComponent → List (V ⊕ G.edgeSet) :=
    fun C => Classical.choose (hblocks C)
  have hnodup : ∀ C, (block C).Nodup :=
    fun C => (Classical.choose_spec (hblocks C)).1
  have hmem : ∀ C w, w ∈ block C ↔ compOf G w = C :=
    fun C => (Classical.choose_spec (hblocks C)).2.1
  have hbw : ∀ C (i j : Fin (block C).length),
      (OMA.S_arxiv_1803_07450.totalGraph G).Adj (block C)[i.val] (block C)[j.val] →
      Int.natAbs ((i.val : ℤ) - j.val) ≤ b :=
    fun C => (Classical.choose_spec (hblocks C)).2.2
  refine @OMA.R_arxiv_1803_07450_R1.isEquitablyChoosable_of_partition_bandwidth
    (V ⊕ G.edgeSet) G.ConnectedComponent _ instF
    (OMA.S_arxiv_1803_07450.totalGraph G) b k hbk block hnodup ?_ ?_ hbw ?_
  · intro C1 C2 hne w hw1 hw2
    exact hne (((hmem C1 w).mp hw1).symm.trans ((hmem C2 w).mp hw2))
  · intro w
    exact ⟨compOf G w, (hmem (compOf G w) w).mpr rfl⟩
  · intro C1 C2 hne x hx y hy hadj
    exact hne (((hmem C1 x).mp hx).symm.trans
      ((compOf_eq_of_totalGraph_adj hadj).trans ((hmem C2 y).mp hy)))

theorem OMA.solution : OMA.R_arxiv_1803_07450_R1.H1 := by
  intro V _ G _ k hcase hk _
  rcases hcase with ⟨hacyc, hdeg2⟩ | ⟨hdeg2, hk5⟩
  · have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v => hdeg2 ▸ G.degree_le_maxDegree v
    refine equitable_of_component_blocks G 2 k (by omega) ?_
    intro C
    obtain ⟨p, hp_pos, hp_nodup, hp_mem, hp_chain, hp_adj⟩ :=
      exists_component_ordering G hdeg C
    refine exists_path_block G C p hp_pos hp_nodup hp_mem hp_chain ?_
    intro i j hij
    rcases hp_adj i j hij with h | h | ⟨hi0, hjl⟩ | ⟨hj0, hil⟩
    · exact Or.inl h
    · exact Or.inr h
    · by_cases hp3 : 3 ≤ p.length
      · exfalso
        have hclose : G.Adj p[p.length - 1] p[0] := by
          have h1 : p[i.val] = p[0] := by simp [hi0]
          have h2 : p[j.val] = p[p.length - 1] := by simp [hjl]
          rw [h1, h2] at hij
          exact hij.symm
        exact not_adj_ends_of_isAcyclic hacyc p hp3 hp_nodup hp_chain hclose
      · have hne : i.val ≠ j.val := by
          intro heq
          exact G.ne_of_adj hij (by simp [heq])
        omega
    · by_cases hp3 : 3 ≤ p.length
      · exfalso
        have hclose : G.Adj p[p.length - 1] p[0] := by
          have : p[i.val] = p[p.length - 1] := by simp [hil]
          have : p[j.val] = p[0] := by simp [hj0]
          rwa [‹p[i.val] = p[p.length - 1]›, ‹p[j.val] = p[0]›] at hij
        exact not_adj_ends_of_isAcyclic hacyc p hp3 hp_nodup hp_chain hclose
      · have hne : i.val ≠ j.val := by
          intro heq
          exact G.ne_of_adj hij (by simp [heq])
        omega
  · have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v => hdeg2 ▸ G.degree_le_maxDegree v
    refine equitable_of_component_blocks G 4 k (by omega) ?_
    intro C
    obtain ⟨p, hp_pos, hp_nodup, hp_mem, hp_chain, hp_adj⟩ :=
      exists_component_ordering G hdeg C
    by_cases hcyc : 3 ≤ p.length ∧ G.Adj p[p.length - 1] p[0]
    · exact exists_cycle_block G C p hcyc.1 hp_nodup hp_mem hp_chain hcyc.2 hp_adj
    · obtain ⟨B, hBn, hBm, hBbw⟩ := exists_path_block G C p hp_pos hp_nodup hp_mem hp_chain (by
        intro i j hij
        rcases hp_adj i j hij with h | h | ⟨hi0, hjl⟩ | ⟨hj0, hil⟩
        · exact Or.inl h
        · exact Or.inr h
        · by_cases hp3 : 3 ≤ p.length
          · exfalso
            apply hcyc
            refine ⟨hp3, ?_⟩
            have h1 : p[i.val] = p[0] := by simp [hi0]
            have h2 : p[j.val] = p[p.length - 1] := by simp [hjl]
            rw [h1, h2] at hij
            exact hij.symm
          · have hne : i.val ≠ j.val := by
              intro heq
              exact G.ne_of_adj hij (by simp [heq])
            omega
        · by_cases hp3 : 3 ≤ p.length
          · exfalso
            apply hcyc
            refine ⟨hp3, ?_⟩
            have h1 : p[i.val] = p[p.length - 1] := by simp [hil]
            have h2 : p[j.val] = p[0] := by simp [hj0]
            rwa [h1, h2] at hij
          · have hne : i.val ≠ j.val := by
              intro heq
              exact G.ne_of_adj hij (by simp [heq])
            omega)
      exact ⟨B, hBn, hBm, fun i j hij => le_trans (hBbw i j hij) (by omega)⟩
