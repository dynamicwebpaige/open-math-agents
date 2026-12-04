import OMAStatements.S_arxiv_1803_07450

-- Reduction R1 of arxiv-1803.07450 (Equitable choosability of total graphs)
-- Credit: @dynamicwebpaige
-- Unconditionally proves the universal bandwidth equitable list-coloring theorem
-- (every finite graph of bandwidth at most b is equitably k-choosable for all k >= b + 1),
-- a block-partition bandwidth theorem, the universal small-order case, and the complete
-- Delta(G) = 0 and Delta(G) = 1 regimes; splits the remaining cases into H1
-- (maximum-degree-2 linear forests for all k >= 4, and all maximum-degree-2 graphs for
-- all k >= 5) and H2 (maximum-degree-2 graphs with a cycle at k = 4, and Delta(G) >= 3).

namespace OMA.R_arxiv_1803_07450_R1

/-! ### Adjacency characterization of the total graph -/

lemma totalGraph_adj_inl_inl {V : Type} {G : SimpleGraph V} {u v : V} :
    (OMA.S_arxiv_1803_07450.totalGraph G).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := by
  simp only [OMA.S_arxiv_1803_07450.totalGraph, SimpleGraph.fromRel_adj,
    OMA.S_arxiv_1803_07450.totalRel, ne_eq, Sum.inl.injEq]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨G.ne_of_adj h, Or.inl h⟩

lemma totalGraph_adj_inl_inr {V : Type} {G : SimpleGraph V} {v : V} {e : G.edgeSet} :
    (OMA.S_arxiv_1803_07450.totalGraph G).Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ (e : Sym2 V) := by
  simp [OMA.S_arxiv_1803_07450.totalGraph, OMA.S_arxiv_1803_07450.totalRel]

lemma totalGraph_adj_inr_inl {V : Type} {G : SimpleGraph V} {e : G.edgeSet} {v : V} :
    (OMA.S_arxiv_1803_07450.totalGraph G).Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ (e : Sym2 V) := by
  simp [OMA.S_arxiv_1803_07450.totalGraph, OMA.S_arxiv_1803_07450.totalRel]

lemma totalGraph_adj_inr_inr {V : Type} {G : SimpleGraph V} {e f : G.edgeSet} :
    (OMA.S_arxiv_1803_07450.totalGraph G).Adj (Sum.inr e) (Sum.inr f) ↔
      e ≠ f ∧ ∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) := by
  simp only [OMA.S_arxiv_1803_07450.totalGraph, SimpleGraph.fromRel_adj,
    OMA.S_arxiv_1803_07450.totalRel, ne_eq, Sum.inr.injEq]
  constructor
  · rintro ⟨hne, ⟨v, hv1, hv2⟩ | ⟨v, hv1, hv2⟩⟩
    · exact ⟨hne, v, hv1, hv2⟩
    · exact ⟨hne, v, hv2, hv1⟩
  · rintro ⟨hne, v, hv1, hv2⟩
    exact ⟨hne, Or.inl ⟨v, hv1, hv2⟩⟩

/-! ### Universal bandwidth equitable list-coloring theorem -/

lemma exists_injective_list_coloring (m k : ℕ) (hmk : m ≤ k)
    (L : Fin m → Finset ℕ) (hL : ∀ i, (L i).card = k) :
    ∃ c : Fin m → ℕ, (∀ i, c i ∈ L i) ∧ Function.Injective c := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    have hmk' : m ≤ k := Nat.le_of_succ_le hmk
    obtain ⟨c', hc'L, hc'inj⟩ := ih hmk' (fun i => L i.castSucc) (fun i => hL i.castSucc)
    let used : Finset ℕ := Finset.univ.image c'
    have hused_card : used.card < (L (Fin.last m)).card := by
      rw [hL (Fin.last m)]
      calc used.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := Fintype.card_fin m
        _ < k := hmk
    obtain ⟨col, hcolL, hcol_not_used⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_card
    refine ⟨fun i => if h : i.val < m then c' ⟨i.val, h⟩ else col, ?_, ?_⟩
    · intro i
      by_cases h : i.val < m
      · simp only [dif_pos h]
        have hmem := hc'L ⟨i.val, h⟩
        have heq : L (⟨i.val, h⟩ : Fin m).castSucc = L i := congrArg L (Fin.ext rfl)
        rwa [heq] at hmem
      · simp only [dif_neg h]
        have heq : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [heq]
        exact hcolL
    · intro i j hij
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp only [dif_pos hi, dif_pos hj] at hij
        exact Fin.ext (Fin.mk.inj (hc'inj hij))
      · simp only [dif_pos hi, dif_neg hj] at hij
        exfalso
        exact hcol_not_used (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, hij⟩)
      · simp only [dif_neg hi, dif_pos hj] at hij
        exfalso
        exact hcol_not_used (Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, hij.symm⟩)
      · exact Fin.ext (by omega)

lemma reverse_prefix_extension (n b k : ℕ) (hbk : b + 1 ≤ k) (hkn : k < n)
    (H : SimpleGraph (Fin n))
    (hbw : ∀ i j : Fin n, H.Adj i j → Int.natAbs ((i.val : ℤ) - j.val) ≤ b)
    (L : Fin n → Finset ℕ) (hL : ∀ i, (L i).card = k)
    (c' : Fin (n - k) → ℕ) :
    ∀ r : ℕ, r ≤ k →
      ∃ f : Fin r → ℕ,
        (∀ i : Fin r, f i ∈ L ⟨k - 1 - i.val, by omega⟩) ∧
        Function.Injective f ∧
        ∀ (i : Fin r) (t : Fin (n - k)),
          H.Adj ⟨k - 1 - i.val, by omega⟩ ⟨t.val + k, by omega⟩ → f i ≠ c' t := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ r ih =>
    intro hr
    obtain ⟨f, hfL, hfinj, hfadj⟩ := ih (Nat.le_of_succ_le hr)
    let j : Fin n := ⟨k - 1 - r, by omega⟩
    let S : Finset (Fin (n - k)) := Finset.univ.filter (fun t : Fin (n - k) => t.val + (r + 1) ≤ b)
    let forb : Finset ℕ := (Finset.univ.image f) ∪ (S.image c')
    have hS_card : S.card ≤ b - r := by
      have hsub : S.image Fin.val ⊆ Finset.range (b - r) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        rw [Finset.mem_filter] at ht
        rw [Finset.mem_range]
        omega
      calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
        _ ≤ (Finset.range (b - r)).card := Finset.card_le_card hsub
        _ = b - r := Finset.card_range (b - r)
    have hforb_card : forb.card < (L j).card := by
      rw [hL j]
      have h1 : (Finset.univ.image f).card ≤ r := by
        calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
          _ = r := Fintype.card_fin r
      have h2 : (S.image c').card ≤ b - r := le_trans Finset.card_image_le hS_card
      have h3 : forb.card ≤ (Finset.univ.image f).card + (S.image c').card := Finset.card_union_le _ _
      omega
    obtain ⟨col, hcolL, hcol_not_forb⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb_card
    have hcol_not_f : col ∉ Finset.univ.image f := fun h => hcol_not_forb (Finset.mem_union_left _ h)
    have hcol_not_S : col ∉ S.image c' := fun h => hcol_not_forb (Finset.mem_union_right _ h)
    refine ⟨fun i => if h : i.val < r then f ⟨i.val, h⟩ else col, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i.val < r
      · simp only [dif_pos h]
        exact hfL ⟨i.val, h⟩
      · simp only [dif_neg h]
        have hi : i.val = r := by omega
        have hj : (⟨k - 1 - i.val, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [j]; omega)
        rw [hj]
        exact hcolL
    · intro a d had
      by_cases ha : a.val < r <;> by_cases hd : d.val < r
      · simp only [dif_pos ha, dif_pos hd] at had
        exact Fin.ext (Fin.mk.inj (hfinj had))
      · simp only [dif_pos ha, dif_neg hd] at had
        exfalso
        exact hcol_not_f (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, had⟩)
      · simp only [dif_neg ha, dif_pos hd] at had
        exfalso
        exact hcol_not_f (Finset.mem_image.mpr ⟨⟨d.val, hd⟩, Finset.mem_univ _, had.symm⟩)
      · exact Fin.ext (by omega)
    · intro i t hadj
      by_cases h : i.val < r
      · simp only [dif_pos h]
        exact hfadj ⟨i.val, h⟩ t hadj
      · simp only [dif_neg h]
        have hi : i.val = r := by omega
        have hdist := hbw ⟨k - 1 - i.val, by omega⟩ ⟨t.val + k, by omega⟩ hadj
        have htS : t ∈ S := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp at hdist
          omega
        intro heq
        exact hcol_not_S (Finset.mem_image.mpr ⟨t, htS, heq.symm⟩)

lemma fin_equitable_list_coloring_of_bandwidth (n b k : ℕ) (hbk : b + 1 ≤ k)
    (H : SimpleGraph (Fin n))
    (hbw : ∀ i j : Fin n, H.Adj i j → Int.natAbs ((i.val : ℤ) - j.val) ≤ b)
    (L : Fin n → Finset ℕ) (hL : ∀ i, (L i).card = k) :
    ∃ c : Fin n → ℕ, (∀ i, c i ∈ L i) ∧
      (∀ i j, H.Adj i j → c i ≠ c j) ∧
      ∀ col : ℕ, (Finset.univ.filter (fun i : Fin n => c i = col)).card ≤ (n + k - 1) / k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hk_pos : 0 < k := by omega
    by_cases hnk : n ≤ k
    · obtain ⟨c, hcL, hcinj⟩ := exists_injective_list_coloring n k hnk L hL
      refine ⟨c, hcL, fun i j hadj => fun heq => H.ne_of_adj hadj (hcinj heq), ?_⟩
      intro col
      by_cases hn0 : n = 0
      · subst hn0
        simp
      · have hle1 : (Finset.univ.filter (fun i : Fin n => c i = col)).card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro x hx y hy
          rw [Finset.mem_filter] at hx hy
          exact hcinj (hx.2.trans hy.2.symm)
        have hge1 : 1 ≤ (n + k - 1) / k := by
          rw [Nat.le_div_iff_mul_le hk_pos]
          omega
        omega
    · have hkn : k < n := by omega
      let m : ℕ := n - k
      have hm_lt : m < n := by omega
      let shift : Fin m → Fin n := fun t => ⟨t.val + k, by omega⟩
      let H' : SimpleGraph (Fin m) := H.comap shift
      have hbw' : ∀ i j : Fin m, H'.Adj i j → Int.natAbs ((i.val : ℤ) - j.val) ≤ b := by
        intro i j hij
        have h := hbw (shift i) (shift j) hij
        have heq : ((shift i).val : ℤ) - (shift j).val = (i.val : ℤ) - j.val := by
          dsimp [shift]
          omega
        rwa [heq] at h
      obtain ⟨c', hc'L, hc'prop, hc'eq⟩ :=
        ih m hm_lt H' hbw' (fun t => L (shift t)) (fun t => hL (shift t))
      obtain ⟨f, hfL, hfinj, hfadj⟩ :=
        reverse_prefix_extension n b k hbk hkn H hbw L hL c' k le_rfl
      let c0 : Fin k → ℕ := fun j => f ⟨k - 1 - j.val, by omega⟩
      have hc0L : ∀ j : Fin k, c0 j ∈ L ⟨j.val, by omega⟩ := by
        intro j
        have h := hfL ⟨k - 1 - j.val, by omega⟩
        have heq : (⟨k - 1 - (k - 1 - j.val), by omega⟩ : Fin n) = ⟨j.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [heq] at h
      have hc0inj : Function.Injective c0 := by
        intro a d had
        have hfin := hfinj had
        have hval : k - 1 - a.val = k - 1 - d.val := congrArg Fin.val hfin
        exact Fin.ext (by omega)
      have hc0adj : ∀ (j : Fin k) (t : Fin m),
          H.Adj ⟨j.val, by omega⟩ (shift t) → c0 j ≠ c' t := by
        intro j t hadj
        have h := hfadj ⟨k - 1 - j.val, by omega⟩ t
        have heq : (⟨k - 1 - (k - 1 - j.val), by omega⟩ : Fin n) = ⟨j.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq] at h
        exact h hadj
      let c : Fin n → ℕ := fun i =>
        if h : i.val < k then c0 ⟨i.val, h⟩ else c' ⟨i.val - k, by omega⟩
      refine ⟨c, ?_, ?_, ?_⟩
      · intro i
        by_cases h : i.val < k
        · simp only [c, dif_pos h]
          exact hc0L ⟨i.val, h⟩
        · simp only [c, dif_neg h]
          have hmem := hc'L ⟨i.val - k, by omega⟩
          have heq : shift ⟨i.val - k, by omega⟩ = i := Fin.ext (by dsimp [shift]; omega)
          rwa [heq] at hmem
      · intro i j hadj
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · simp only [c, dif_pos hi, dif_pos hj]
          intro heq
          exact H.ne_of_adj hadj (Fin.ext (Fin.mk.inj (hc0inj heq)))
        · simp only [c, dif_pos hi, dif_neg hj]
          have hsh : shift ⟨j.val - k, by omega⟩ = j := Fin.ext (by dsimp [shift]; omega)
          exact hc0adj ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩ (hsh.symm ▸ hadj)
        · simp only [c, dif_neg hi, dif_pos hj]
          have hsh : shift ⟨i.val - k, by omega⟩ = i := Fin.ext (by dsimp [shift]; omega)
          exact (hc0adj ⟨j.val, hj⟩ ⟨i.val - k, by omega⟩ (hsh.symm ▸ hadj.symm)).symm
        · simp only [c, dif_neg hi, dif_neg hj]
          have h1 : shift ⟨i.val - k, by omega⟩ = i := Fin.ext (by dsimp [shift]; omega)
          have h2 : shift ⟨j.val - k, by omega⟩ = j := Fin.ext (by dsimp [shift]; omega)
          have hadj' : H'.Adj ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩ := by
            change H.Adj (shift ⟨i.val - k, by omega⟩) (shift ⟨j.val - k, by omega⟩)
            rwa [h1, h2]
          exact hc'prop _ _ hadj'
      · intro col
        let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k ∧ c i = col)
        let B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => ¬ i.val < k ∧ c i = col)
        have hsub : Finset.univ.filter (fun i : Fin n => c i = col) ⊆ A ∪ B := by
          intro i hi
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_union]
          by_cases h : i.val < k
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hi.2⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hi.2⟩)
        have hA : A.card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro x hx y hy
          rw [Finset.mem_filter] at hx hy
          have hcx : c0 ⟨x.val, hx.2.1⟩ = col := by
            simpa only [c, dif_pos hx.2.1] using hx.2.2
          have hcy : c0 ⟨y.val, hy.2.1⟩ = col := by
            simpa only [c, dif_pos hy.2.1] using hy.2.2
          exact Fin.ext (Fin.mk.inj (hc0inj (hcx.trans hcy.symm)))
        have hB : B.card ≤ (Finset.univ.filter (fun t : Fin m => c' t = col)).card := by
          refine Finset.card_le_card_of_injOn (fun i : Fin n => (⟨i.val - k, by omega⟩ : Fin m)) ?_ ?_
          · intro i hi
            rw [Finset.mem_coe, Finset.mem_filter] at hi
            rw [Finset.mem_coe, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simpa only [c, dif_neg hi.2.1] using hi.2.2
          · intro x hx y hy hxy
            rw [Finset.mem_coe, Finset.mem_filter] at hx hy
            have hval : x.val - k = y.val - k := congrArg Fin.val hxy
            exact Fin.ext (by omega)
        have hdiv : (m + k - 1) / k + 1 = (n + k - 1) / k := by
          have hsum : n + k - 1 = (m + k - 1) + k := by omega
          rw [hsum, Nat.add_div_right _ hk_pos]
        calc (Finset.univ.filter (fun i : Fin n => c i = col)).card
            ≤ (A ∪ B).card := Finset.card_le_card hsub
          _ ≤ A.card + B.card := Finset.card_union_le A B
          _ ≤ 1 + (Finset.univ.filter (fun t : Fin m => c' t = col)).card := Nat.add_le_add hA hB
          _ ≤ 1 + (m + k - 1) / k := Nat.add_le_add_left (hc'eq col) 1
          _ = (n + k - 1) / k := by omega

/-- Universal bandwidth equitable list-coloring theorem: every finite simple graph
of bandwidth at most `b` is equitably `k`-choosable for every `k ≥ b + 1`. -/
theorem isEquitablyChoosable_of_bandwidth
    {W : Type} [Fintype W] (H : SimpleGraph W) (b k : ℕ)
    (hbk : b + 1 ≤ k)
    (e : Fin (Fintype.card W) ≃ W)
    (hbw : ∀ i j : Fin (Fintype.card W),
      H.Adj (e i) (e j) → Int.natAbs ((i.val : ℤ) - j.val) ≤ b) :
    OMA.S_arxiv_1803_07450.IsEquitablyChoosable H k := by
  intro L hL
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap e
  obtain ⟨c_fin, hcL, hcprop, hceq⟩ :=
    fin_equitable_list_coloring_of_bandwidth (Fintype.card W) b k hbk H' hbw
      (fun i => L (e i)) (fun i => hL (e i))
  refine ⟨fun w => c_fin (e.symm w), ?_, ?_, ?_⟩
  · intro w
    have h := hcL (e.symm w)
    simpa only [Equiv.apply_symm_apply] using h
  · intro a b' hab
    have hab' : H'.Adj (e.symm a) (e.symm b') := by
      change H.Adj (e (e.symm a)) (e (e.symm b'))
      simpa only [Equiv.apply_symm_apply] using hab
    exact hcprop _ _ hab'
  · intro col
    classical
    rw [Nat.card_eq_fintype_card]
    have hncard : Set.ncard {w : W | c_fin (e.symm w) = col} =
        (Finset.univ.filter (fun i : Fin (Fintype.card W) => c_fin i = col)).card := by
      rw [Set.ncard_eq_toFinset_card']
      refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
      · intro w hw
        rw [Set.mem_toFinset] at hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      · intro x _ y _ hxy
        exact e.symm.injective hxy
      · intro i hi
        rw [Finset.mem_filter] at hi
        refine ⟨e i, ?_, e.symm_apply_apply i⟩
        rw [Set.mem_toFinset]
        show c_fin (e.symm (e i)) = col
        simpa only [Equiv.symm_apply_apply] using hi.2
    rw [hncard]
    exact hceq col

/-! ### List-based and block-partition bandwidth criteria -/

lemma isEquitablyChoosable_of_list_bandwidth
    {W : Type} [Fintype W] (H : SimpleGraph W) (b k : ℕ)
    (hbk : b + 1 ≤ k)
    (l : List W) (hnodup : l.Nodup) (hmem : ∀ w : W, w ∈ l)
    (hbw : ∀ (i j : Fin l.length),
      H.Adj l[i.val] l[j.val] → Int.natAbs ((i.val : ℤ) - j.val) ≤ b) :
    OMA.S_arxiv_1803_07450.IsEquitablyChoosable H k := by
  classical
  have hlen : l.length = Fintype.card W := by
    have hset : l.toFinset = Finset.univ := by
      ext w
      simp [hmem w]
    rw [← List.toFinset_card_of_nodup hnodup, hset, Finset.card_univ]
  have hbij : Function.Bijective (fun i : Fin l.length => l[i.val]) := by
    constructor
    · intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
    · intro w
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hmem w)
      exact ⟨⟨idx, hidx⟩, rfl⟩
  let e0 : Fin l.length ≃ W := Equiv.ofBijective (fun i : Fin l.length => l[i.val]) hbij
  let e : Fin (Fintype.card W) ≃ W := (finCongr hlen.symm).trans e0
  refine isEquitablyChoosable_of_bandwidth H b k hbk e ?_
  intro i j hij
  have hij' : H.Adj l[(finCongr hlen.symm i).val] l[(finCongr hlen.symm j).val] := hij
  have h := hbw (finCongr hlen.symm i) (finCongr hlen.symm j) hij'
  simpa using h

lemma list_append_bandwidth {W : Type} (H : SimpleGraph W) (b : ℕ)
    (l1 l2 : List W)
    (h1 : ∀ (i j : Fin l1.length), H.Adj l1[i.val] l1[j.val] →
      Int.natAbs ((i.val : ℤ) - j.val) ≤ b)
    (h2 : ∀ (i j : Fin l2.length), H.Adj l2[i.val] l2[j.val] →
      Int.natAbs ((i.val : ℤ) - j.val) ≤ b)
    (hcross : ∀ x ∈ l1, ∀ y ∈ l2, ¬ H.Adj x y) :
    ∀ (i j : Fin (l1 ++ l2).length), H.Adj (l1 ++ l2)[i.val] (l1 ++ l2)[j.val] →
      Int.natAbs ((i.val : ℤ) - j.val) ≤ b := by
  intro i j hij
  have hlen : (l1 ++ l2).length = l1.length + l2.length := List.length_append
  by_cases hi : i.val < l1.length <;> by_cases hj : j.val < l1.length
  · rw [List.getElem_append_left hi, List.getElem_append_left hj] at hij
    exact h1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
  · rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)] at hij
    exact absurd hij (hcross _ (List.getElem_mem _) _ (List.getElem_mem _))
  · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj] at hij
    exact absurd hij.symm (hcross _ (List.getElem_mem _) _ (List.getElem_mem _))
  · rw [List.getElem_append_right (Nat.le_of_not_lt hi),
      List.getElem_append_right (Nat.le_of_not_lt hj)] at hij
    have h := h2 ⟨i.val - l1.length, by omega⟩ ⟨j.val - l1.length, by omega⟩ hij
    have heq : (((i.val - l1.length : ℕ) : ℤ) - ((j.val - l1.length : ℕ) : ℤ)) =
        (i.val : ℤ) - j.val := by omega
    rwa [heq] at h

lemma list_flatten_bandwidth {W : Type} (H : SimpleGraph W) (b : ℕ)
    (blocks : List (List W))
    (hblocks : ∀ B ∈ blocks, ∀ (i j : Fin B.length), H.Adj B[i.val] B[j.val] →
      Int.natAbs ((i.val : ℤ) - j.val) ≤ b)
    (hcross : blocks.Pairwise (fun B1 B2 => ∀ x ∈ B1, ∀ y ∈ B2, ¬ H.Adj x y)) :
    ∀ (i j : Fin blocks.flatten.length),
      H.Adj blocks.flatten[i.val] blocks.flatten[j.val] →
      Int.natAbs ((i.val : ℤ) - j.val) ≤ b := by
  induction blocks with
  | nil =>
    intro i
    exact Fin.elim0 i
  | cons B rest ih =>
    rw [List.pairwise_cons] at hcross
    have hB := hblocks B (List.mem_cons_self)
    have hrest := ih (fun B' hB' => hblocks B' (List.mem_cons_of_mem B hB')) hcross.2
    have hcross_flat : ∀ x ∈ B, ∀ y ∈ rest.flatten, ¬ H.Adj x y := by
      intro x hx y hy
      rw [List.mem_flatten] at hy
      rcases hy with ⟨B', hB', hyB'⟩
      exact hcross.1 B' hB' x hx y hyB'
    simpa only [List.flatten_cons] using list_append_bandwidth H b B rest.flatten hB hrest hcross_flat

/-- Block-partition bandwidth theorem: if a finite simple graph decomposes into
pairwise-disjoint non-interacting blocks each of bandwidth at most `b`, then it is
equitably `k`-choosable for every `k ≥ b + 1`. -/
theorem isEquitablyChoosable_of_partition_bandwidth
    {W ι : Type} [Fintype W] [Fintype ι] (H : SimpleGraph W) (b k : ℕ)
    (hbk : b + 1 ≤ k)
    (block : ι → List W)
    (hnodup : ∀ a : ι, (block a).Nodup)
    (hdisj : ∀ a c : ι, a ≠ c → ∀ w : W, w ∈ block a → w ∉ block c)
    (hcover : ∀ w : W, ∃ a : ι, w ∈ block a)
    (hbw : ∀ a : ι, ∀ (i j : Fin (block a).length),
      H.Adj (block a)[i.val] (block a)[j.val] →
      Int.natAbs ((i.val : ℤ) - j.val) ≤ b)
    (hcross : ∀ a c : ι, a ≠ c → ∀ x ∈ block a, ∀ y ∈ block c, ¬ H.Adj x y) :
    OMA.S_arxiv_1803_07450.IsEquitablyChoosable H k := by
  let idxs : List ι := (Finset.univ : Finset ι).toList
  have hidxs_nodup : idxs.Nodup := Finset.nodup_toList _
  let blocks : List (List W) := idxs.map block
  have hflat_nodup : blocks.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro B hB
      rcases List.mem_map.mp hB with ⟨a, _, rfl⟩
      exact hnodup a
    · exact List.Pairwise.map block (fun {a c} hac => fun w hwa hwc => hdisj a c hac w hwa hwc)
        hidxs_nodup
  have hflat_mem : ∀ w : W, w ∈ blocks.flatten := by
    intro w
    obtain ⟨a, hwa⟩ := hcover w
    rw [List.mem_flatten]
    refine ⟨block a, ?_, hwa⟩
    exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩
  have hflat_bw : ∀ (i j : Fin blocks.flatten.length),
      H.Adj blocks.flatten[i.val] blocks.flatten[j.val] →
      Int.natAbs ((i.val : ℤ) - j.val) ≤ b := by
    refine list_flatten_bandwidth H b blocks ?_ ?_
    · intro B hB
      rcases List.mem_map.mp hB with ⟨a, _, rfl⟩
      exact hbw a
    · exact List.Pairwise.map block (fun {a c} hac => hcross a c hac) hidxs_nodup
  exact isEquitablyChoosable_of_list_bandwidth H b k hbk blocks.flatten
    hflat_nodup hflat_mem hflat_bw

/-! ### Unconditional corollaries: small order, `Δ(G) = 0`, and `Δ(G) ≤ 1` -/

/-- Universal small-order theorem: any finite graph on at most `k` vertices is
equitably `k`-choosable. -/
theorem isEquitablyChoosable_of_card_le
    {W : Type} [Fintype W] (H : SimpleGraph W) (k : ℕ)
    (hcard : Nat.card W ≤ k) :
    OMA.S_arxiv_1803_07450.IsEquitablyChoosable H k := by
  rw [Nat.card_eq_fintype_card] at hcard
  by_cases hk0 : k = 0
  · subst hk0
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hcard)
    intro L _
    refine ⟨isEmptyElim, fun w => isEmptyElim w, fun a => isEmptyElim a, fun col => ?_⟩
    have hemp : {w : W | isEmptyElim w = col} = ∅ := Set.eq_empty_of_isEmpty _
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _
  · have hbk : (k - 1) + 1 ≤ k := by omega
    refine isEquitablyChoosable_of_bandwidth H (k - 1) k hbk (Fintype.equivFin W).symm ?_
    intro i j _
    omega

/-- Small-order corollary for total graphs: if `|V(G)| + |E(G)| ≤ k`, then `T(G)`
is equitably `k`-choosable. -/
theorem isEquitablyChoosable_totalGraph_of_card_le
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hcard : Nat.card (V ⊕ G.edgeSet) ≤ k) :
    OMA.S_arxiv_1803_07450.IsEquitablyChoosable (OMA.S_arxiv_1803_07450.totalGraph G) k :=
  isEquitablyChoosable_of_card_le (OMA.S_arxiv_1803_07450.totalGraph G) k hcard

/-- Complete `Δ(G) = 0` case: every edgeless finite graph has an edgeless total graph
of bandwidth `0`, hence is equitably `k`-choosable for all `k ≥ 1`. -/
theorem isEquitablyChoosable_totalGraph_of_maxDegree_zero
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hdeg : G.maxDegree = 0) (hk : 1 ≤ k) :
    OMA.S_arxiv_1803_07450.IsEquitablyChoosable (OMA.S_arxiv_1803_07450.totalGraph G) k := by
  have hno_adj : ∀ u v : V, ¬ G.Adj u v := by
    intro u v huv
    have hd : G.degree u ≤ 0 := hdeg ▸ G.degree_le_maxDegree u
    have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    have hpos : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  have hno_edge : IsEmpty G.edgeSet := by
    refine ⟨fun e => ?_⟩
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact hno_adj u v he
  refine isEquitablyChoosable_of_bandwidth (OMA.S_arxiv_1803_07450.totalGraph G) 0 k hk
    (Fintype.equivFin (V ⊕ G.edgeSet)).symm ?_
  intro i j hij
  cases ha : (Fintype.equivFin (V ⊕ G.edgeSet)).symm i with
  | inr e => exact isEmptyElim e
  | inl u =>
    cases hb : (Fintype.equivFin (V ⊕ G.edgeSet)).symm j with
    | inr e => exact isEmptyElim e
    | inl v =>
      rw [ha, hb, totalGraph_adj_inl_inl] at hij
      exact absurd hij (hno_adj u v)

/-- Complete `Δ(G) ≤ 1` case: when `G.maxDegree ≤ 1`, `G` is a disjoint union of
isolated vertices and isolated edges, so `T(G)` is a disjoint union of `K_1` and `K_3`
blocks of bandwidth at most `2`, hence equitably `k`-choosable for all `k ≥ 3`. -/
theorem isEquitablyChoosable_totalGraph_of_maxDegree_le_one
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hdeg : G.maxDegree ≤ 1) (hk : 3 ≤ k) :
    OMA.S_arxiv_1803_07450.IsEquitablyChoosable (OMA.S_arxiv_1803_07450.totalGraph G) k := by
  classical
  have huniq_nbr : ∀ u v w : V, G.Adj u v → G.Adj u w → v = w := by
    intro u v w huv huw
    have hcard : (G.neighborFinset u).card ≤ 1 := by
      rw [G.card_neighborFinset_eq_degree]
      exact le_trans (G.degree_le_maxDegree u) hdeg
    exact Finset.card_le_one.mp hcard
      v ((G.mem_neighborFinset u v).mpr huv) w ((G.mem_neighborFinset u w).mpr huw)
  have hedge_uniq : ∀ (e f : G.edgeSet) (v : V),
      v ∈ (e : Sym2 V) → v ∈ (f : Sym2 V) → e = f := by
    intro e f v hve hvf
    obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hve
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hvf
    have huv : G.Adj v u := by
      have hm := e.2
      rw [hu] at hm
      exact hm
    have hvw : G.Adj v w := by
      have hm := f.2
      rw [hw] at hm
      exact hm
    have huw : u = w := huniq_nbr v u w huv hvw
    apply Subtype.ext
    rw [hu, hw, huw]
  have hedge_exists_pair : ∀ e : G.edgeSet, ∃ p : V × V, (e : Sym2 V) = s(p.1, p.2) := by
    intro e
    rcases e with ⟨e, _⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨(u, v), rfl⟩
  let ep : G.edgeSet → V × V := fun e => Classical.choose (hedge_exists_pair e)
  have hep_eq : ∀ e : G.edgeSet, (e : Sym2 V) = s((ep e).1, (ep e).2) :=
    fun e => Classical.choose_spec (hedge_exists_pair e)
  have hep_adj : ∀ e : G.edgeSet, G.Adj (ep e).1 (ep e).2 := by
    intro e
    have hm := e.2
    rw [hep_eq e] at hm
    exact hm
  have hep_ne : ∀ e : G.edgeSet, (ep e).1 ≠ (ep e).2 :=
    fun e => G.ne_of_adj (hep_adj e)
  let block : G.edgeSet ⊕ {v : V // G.degree v = 0} → List (V ⊕ G.edgeSet)
    | Sum.inl e => [Sum.inl (ep e).1, Sum.inr e, Sum.inl (ep e).2]
    | Sum.inr v => [Sum.inl v.1]
  have hmem_inl_iff : ∀ (e : G.edgeSet) (w : V ⊕ G.edgeSet),
      w ∈ block (Sum.inl e) ↔
        (∃ v : V, w = Sum.inl v ∧ v ∈ (e : Sym2 V)) ∨ w = Sum.inr e := by
    intro e w
    simp only [block, List.mem_cons, List.not_mem_nil, or_false]
    rw [hep_eq e]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨(ep e).1, rfl, Sym2.mem_mk_left _ _⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨(ep e).2, rfl, Sym2.mem_mk_right _ _⟩
    · rintro (⟨v, rfl, hv⟩ | rfl)
      · rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
  have hdeg_pos_of_mem : ∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → 0 < G.degree v := by
    intro e v hv
    obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hv
    have huv : G.Adj v u := by
      have hm := e.2
      rw [hu] at hm
      exact hm
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv⟩
  refine isEquitablyChoosable_of_partition_bandwidth
    (OMA.S_arxiv_1803_07450.totalGraph G) 2 k (by omega) block ?_ ?_ ?_ ?_ ?_
  · intro a
    cases a with
    | inl e =>
      simp only [block, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, true_and, List.nodup_nil,
        and_true]
      exact hep_ne e
    | inr v =>
      simp [block]
  · intro a c hac w hwa hwc
    cases a with
    | inl e =>
      rw [hmem_inl_iff] at hwa
      cases c with
      | inl f =>
        rw [hmem_inl_iff] at hwc
        rcases hwa with ⟨v, rfl, hve⟩ | rfl
        · rcases hwc with ⟨v', hv', hvf⟩ | hcontra
          · cases hv'
            exact hac (congrArg Sum.inl (hedge_uniq e f v hve hvf))
          · cases hcontra
        · rcases hwc with ⟨_, hcontra, _⟩ | hfe
          · cases hcontra
          · cases hfe
            exact hac rfl
      | inr v =>
        simp only [block, List.mem_singleton] at hwc
        subst hwc
        rcases hwa with ⟨v', hv', hve⟩ | hcontra
        · cases hv'
          have hpos := hdeg_pos_of_mem e v.1 hve
          have hzero := v.2
          omega
        · cases hcontra
    | inr v =>
      simp only [block, List.mem_singleton] at hwa
      subst hwa
      cases c with
      | inl f =>
        rw [hmem_inl_iff] at hwc
        rcases hwc with ⟨v', hv', hvf⟩ | hcontra
        · cases hv'
          have hpos := hdeg_pos_of_mem f v.1 hvf
          have hzero := v.2
          omega
        · cases hcontra
      | inr u =>
        simp only [block, List.mem_singleton] at hwc
        have hvu : v.1 = u.1 := Sum.inl.inj hwc
        exact hac (congrArg Sum.inr (Subtype.ext hvu))
  · intro w
    cases w with
    | inr e =>
      exact ⟨Sum.inl e, (hmem_inl_iff e (Sum.inr e)).mpr (Or.inr rfl)⟩
    | inl v =>
      by_cases hv : G.degree v = 0
      · exact ⟨Sum.inr ⟨v, hv⟩, by simp [block]⟩
      · have hpos : 0 < (G.neighborFinset v).card := by
          rw [G.card_neighborFinset_eq_degree]
          omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        have huv : G.Adj v u := (G.mem_neighborFinset v u).mp hu
        let e : G.edgeSet := ⟨s(v, u), huv⟩
        exact ⟨Sum.inl e, (hmem_inl_iff e (Sum.inl v)).mpr (Or.inl ⟨v, rfl, Sym2.mem_mk_left _ _⟩)⟩
  · intro a i j _
    cases a with
    | inl e =>
      have hi : i.val < 3 := i.isLt
      have hj : j.val < 3 := j.isLt
      omega
    | inr v =>
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      omega
  · intro a c hac x hx y hy hadj
    have hno_iso : ∀ (u : {v : V // G.degree v = 0}) (z : V ⊕ G.edgeSet),
        ¬ (OMA.S_arxiv_1803_07450.totalGraph G).Adj (Sum.inl u.1) z := by
      intro u z hz
      cases z with
      | inl w =>
        rw [totalGraph_adj_inl_inl] at hz
        have hpos : 0 < G.degree u.1 := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u.1 w).mpr hz⟩
        have hzero := u.2
        omega
      | inr e =>
        rw [totalGraph_adj_inl_inr] at hz
        have hpos := hdeg_pos_of_mem e u.1 hz
        have hzero := u.2
        omega
    cases a with
    | inr u =>
      simp only [block, List.mem_singleton] at hx
      subst hx
      exact hno_iso u y hadj
    | inl e =>
      cases c with
      | inr u =>
        simp only [block, List.mem_singleton] at hy
        subst hy
        exact hno_iso u x hadj.symm
      | inl f =>
        have hef : e ≠ f := fun h => hac (congrArg Sum.inl h)
        rw [hmem_inl_iff] at hx hy
        rcases hx with ⟨u, rfl, hue⟩ | rfl
        · rcases hy with ⟨v, rfl, hvf⟩ | rfl
          · rw [totalGraph_adj_inl_inl] at hadj
            let g : G.edgeSet := ⟨s(u, v), hadj⟩
            have heg : e = g := hedge_uniq e g u hue (Sym2.mem_mk_left _ _)
            have hfg : f = g := hedge_uniq f g v hvf (Sym2.mem_mk_right _ _)
            exact hef (heg.trans hfg.symm)
          · rw [totalGraph_adj_inl_inr] at hadj
            exact hef (hedge_uniq e f u hue hadj)
        · rcases hy with ⟨v, rfl, hvf⟩ | rfl
          · rw [totalGraph_adj_inr_inl] at hadj
            exact hef (hedge_uniq e f v hadj hvf)
          · rw [totalGraph_adj_inr_inr] at hadj
            rcases hadj with ⟨_, v, hve, hvf⟩
            exact hef (hedge_uniq e f v hve hvf)

/-! ### Reduction split -/

/-- Equitable choosability of total graphs for all maximum-degree-2 linear forests
(`k ≥ 4`) and all maximum-degree-2 graphs with `k ≥ 5`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    ((G.IsAcyclic ∧ G.maxDegree = 2) ∨ (G.maxDegree = 2 ∧ 5 ≤ k)) →
    G.maxDegree + 2 ≤ k →
    OMA.S_arxiv_1803_07450.IsChoosable (OMA.S_arxiv_1803_07450.totalGraph G) k →
    OMA.S_arxiv_1803_07450.IsEquitablyChoosable (OMA.S_arxiv_1803_07450.totalGraph G) k

/-- Remaining open cases of the conjecture: maximum-degree-2 graphs containing a cycle
at `k = 4`, and all graphs with maximum degree at least `3`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    ((¬ G.IsAcyclic ∧ G.maxDegree = 2 ∧ k = 4) ∨ 3 ≤ G.maxDegree) →
    G.maxDegree + 2 ≤ k →
    OMA.S_arxiv_1803_07450.IsChoosable (OMA.S_arxiv_1803_07450.totalGraph G) k →
    OMA.S_arxiv_1803_07450.IsEquitablyChoosable (OMA.S_arxiv_1803_07450.totalGraph G) k

/-- Main reduction theorem for arxiv-1803.07450. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1803_07450.main := by
  intro h1 h2 V _ G _ k hk hch
  by_cases h0 : G.maxDegree = 0
  · exact isEquitablyChoosable_totalGraph_of_maxDegree_zero G k h0 (by omega)
  · by_cases h1deg : G.maxDegree = 1
    · exact isEquitablyChoosable_totalGraph_of_maxDegree_le_one G k (by omega) (by omega)
    · by_cases h2deg : G.maxDegree = 2
      · by_cases hacyc : G.IsAcyclic
        · exact h1 V G k (Or.inl ⟨hacyc, h2deg⟩) hk hch
        · by_cases hk5 : 5 ≤ k
          · exact h1 V G k (Or.inr ⟨h2deg, hk5⟩) hk hch
          · exact h2 V G k (Or.inl ⟨hacyc, h2deg, by omega⟩) hk hch
      · exact h2 V G k (Or.inr (by omega)) hk hch

end OMA.R_arxiv_1803_07450_R1
