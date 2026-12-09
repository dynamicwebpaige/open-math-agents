import OMAStatements.S_arxiv_2303_05723
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of `arxiv-2303.05723`

Every connected split graph `G` is 3-admissible.

Decompose the vertex set into a clique `K` and an independent set `Kᶜ`.
- If `K = ∅`, then `G` has no edges, so connectivity implies `Subsingleton V` and `⊥` is a
  spanning tree with vacuous distance bound.
- If `r ∈ K`, every `v ∉ K` has a neighbor `p v ∈ K` (by connectivity and independence of `Kᶜ`).
  Connecting each `k ∈ K \ {r}` to `r` and each `v ∉ K` to `p v` produces a rooted spanning tree `T`
  of `G` in which every vertex of `K` has distance at most `1` from `r` and every vertex of `V` has
  distance at most `2` from `r`. Acyclicity follows from a depth function `depth : V → ℕ`
  (`0` at `r`, `1` on `K \ {r}`, `2` on `Kᶜ`) along which every non-root vertex has a unique
  neighbor of strictly smaller depth. For any edge `G.Adj x y`, independence of `Kᶜ` ensures at
  least one endpoint lies in `K`, giving `T.dist x y ≤ 1 + 2 = 3`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_05723.main := by
  classical
  intro V _ G hconn hsplit
  rcases hsplit with ⟨K, hK_clique, hI_indep⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨r, hrK⟩
  · have hnoedge : ∀ x y : V, ¬ G.Adj x y := fun x y => hI_indep x (by simp) y (by simp)
    have : Nonempty V := hconn.nonempty
    have : Subsingleton V := ⟨fun x y => by
      obtain ⟨w⟩ := hconn x y
      cases w with
      | nil => rfl
      | cons hadj _ => exact (hnoedge _ _ hadj).elim⟩
    exact ⟨⊥, bot_le, SimpleGraph.IsTree.of_subsingleton, fun x y hadj => (hnoedge x y hadj).elim⟩
  · have hex_nbr : ∀ v : V, v ∉ K → ∃ k ∈ K, G.Adj v k := by
      intro v hv
      obtain ⟨w⟩ := hconn v r
      cases w with
      | nil => exact (hv hrK).elim
      | @cons _ u _ hadj _ =>
        refine ⟨u, ?_, hadj⟩
        by_contra hu
        exact hI_indep v hv u hu hadj
    let parent : V → V := fun v => if hv : v ∈ K then r else (hex_nbr v hv).choose
    have hparent_mem : ∀ v : V, parent v ∈ K := by
      intro v
      by_cases hv : v ∈ K
      · simp [parent, hv, hrK]
      · simp only [parent, hv, dite_false]
        exact (hex_nbr v hv).choose_spec.1
    have hparent_adj : ∀ {v : V}, v ≠ r → G.Adj v (parent v) := by
      intro v hvr
      by_cases hv : v ∈ K
      · simp only [parent, hv, dite_true]
        exact hK_clique hv hrK hvr
      · simp only [parent, hv, dite_false]
        exact (hex_nbr v hv).choose_spec.2
    let depth : V → ℕ := fun v => if v = r then 0 else if v ∈ K then 1 else 2
    have hdepth_parent : ∀ {v : V}, v ≠ r → depth (parent v) < depth v := by
      intro v hvr
      by_cases hv : v ∈ K
      · have hp : parent v = r := by simp [parent, hv]
        simp [depth, hp, hvr, hv]
      · have hpK : parent v ∈ K := hparent_mem v
        by_cases hpr : parent v = r
        · simp [depth, hpr, hvr, hv]
        · simp [depth, hpr, hpK, hvr, hv]
    let T : SimpleGraph V := {
      Adj := fun x y => (x ≠ r ∧ parent x = y) ∨ (y ≠ r ∧ parent y = x)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨by
        intro x hx
        rcases hx with ⟨hxr, hpx⟩ | ⟨hxr, hpx⟩
        · have hlt := hdepth_parent hxr
          rw [hpx] at hlt
          exact lt_irrefl _ hlt
        · have hlt := hdepth_parent hxr
          rw [hpx] at hlt
          exact lt_irrefl _ hlt⟩
    }
    have hT_le : T ≤ G := by
      intro x y hxy
      rcases hxy with ⟨hxr, rfl⟩ | ⟨hyr, rfl⟩
      · exact hparent_adj hxr
      · exact (hparent_adj hyr).symm
    have hT_adj_parent : ∀ {v : V}, v ≠ r → T.Adj v (parent v) :=
      fun hvr => Or.inl ⟨hvr, rfl⟩
    have hwalk_K : ∀ v ∈ K, ∃ w : T.Walk v r, w.length ≤ 1 := by
      intro v hv
      by_cases hvr : v = r
      · subst hvr
        exact ⟨.nil, by simp⟩
      · have hp : parent v = r := by simp [parent, hv]
        have hadj : T.Adj v r := hp ▸ hT_adj_parent hvr
        exact ⟨.cons hadj .nil, by simp⟩
    have hwalk_all : ∀ v : V, ∃ w : T.Walk v r, w.length ≤ 2 := by
      intro v
      by_cases hv : v ∈ K
      · obtain ⟨w, hw⟩ := hwalk_K v hv
        exact ⟨w, hw.trans (by decide)⟩
      · have hvr : v ≠ r := fun h => hv (h ▸ hrK)
        obtain ⟨w, hw⟩ := hwalk_K (parent v) (hparent_mem v)
        exact ⟨.cons (hT_adj_parent hvr) w, by simp; omega⟩
    have : Nonempty V := ⟨r⟩
    have hT_conn : T.Connected := SimpleGraph.Connected.mk fun x y => by
      obtain ⟨wx, _⟩ := hwalk_all x
      obtain ⟨wy, _⟩ := hwalk_all y
      exact wx.reachable.trans wy.reachable.symm
    have hparent_eq_of_adj : ∀ {x y : V}, T.Adj x y → depth y ≤ depth x → y = parent x := by
      intro x y hxy hle
      rcases hxy with ⟨_, rfl⟩ | ⟨hyr, rfl⟩
      · rfl
      · exfalso
        have hlt := hdepth_parent hyr
        omega
    have hT_acyc : T.IsAcyclic := by
      intro v c hc
      have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
      obtain ⟨u, hu_fin, hu_max⟩ := Finset.exists_max_image c.support.toFinset depth hne
      have hu : u ∈ c.support := List.mem_toFinset.mp hu_fin
      let c' : T.Walk u u := c.rotate u hu
      have hc' : c'.IsCycle := hc.rotate hu
      have hsnd_mem : c'.snd ∈ c.support :=
        (c.mem_support_rotate_iff u hu).mp
          (List.mem_of_mem_tail (c'.snd_mem_tail_support hc'.not_nil))
      have hpen_mem : c'.penultimate ∈ c.support :=
        (c.mem_support_rotate_iff u hu).mp (c'.getVert_mem_support (c'.length - 1))
      have hsnd_eq : c'.snd = parent u :=
        hparent_eq_of_adj (c'.adj_snd hc'.not_nil) (hu_max _ (List.mem_toFinset.mpr hsnd_mem))
      have hpen_eq : c'.penultimate = parent u :=
        hparent_eq_of_adj (c'.adj_penultimate hc'.not_nil).symm
          (hu_max _ (List.mem_toFinset.mpr hpen_mem))
      exact hc'.snd_ne_penultimate (hsnd_eq.trans hpen_eq.symm)
    refine ⟨T, hT_le, ⟨hT_conn, hT_acyc⟩, fun x y hxy => ?_⟩
    by_cases hx : x ∈ K
    · obtain ⟨wx, hwx⟩ := hwalk_K x hx
      obtain ⟨wy, hwy⟩ := hwalk_all y
      have hle := SimpleGraph.dist_le (wx.append wy.reverse)
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hle
      omega
    · have hy : y ∈ K := by
        by_contra hy
        exact hI_indep x hx y hy hxy
      obtain ⟨wx, hwx⟩ := hwalk_all x
      obtain ⟨wy, hwy⟩ := hwalk_K y hy
      have hle := SimpleGraph.dist_le (wx.append wy.reverse)
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hle
      omega
