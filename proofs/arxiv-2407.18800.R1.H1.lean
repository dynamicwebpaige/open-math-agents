import OMAReductions.R_arxiv_2407_18800_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of `H1` for `arxiv-2407.18800.R1`

We prove the Erdős–Rubin–Taylor / Vizing list-Brooks theorem for `Δ(G) ≤ 5`:
every finite 5-colorable graph of maximum degree at most 5 is 5-list-colorable.

Proof outline:
1. Reduce via `OMA.R_arxiv_2407_18800_R1.listColorable_iff_components` to a single
   connected component `S` of `G` with `∀ v ∈ S, deg_S(v) ≤ 5 = |L v|`.
2. If some vertex `r ∈ S` has `deg_S(r) < 5`, apply the strict-surplus greedy coloring
   lemma `OMA.R_arxiv_2407_18800_R1.listColorable_subset_of_strict_surplus`.
3. Otherwise `S` is 5-regular. Split on three cases:
   - **Constant lists on `S`**: transport the given proper 5-coloring `G.Colorable 5`
     through any bijection `Fin 5 ≃ L₀`.
   - **2-connected with an edge `u ~ v` of unequal lists**: pick `α ∈ L u \ L v`, color
     `u := α`, delete `u`, and color the connected set `S.erase u` via strict surplus at `v`.
   - **`S` has a cut-vertex**: choose a cut-vertex `c ∈ S` and connected component `C` of
     `S.erase c` minimizing `C.card`. Let `B = insert c C` and `S' = S \ B`.
     * Every vertex in `S'` can reach a neighbor of `c` inside `S'`, so `S'` is `L`-colored
       first by the strict-surplus greedy lemma.
     * Removing colors used on `N_{S'}(c)` from `L c` yields reduced lists `L_B` on `B`
       with `deg_B(v) ≤ |L_B v|` for all `v ∈ B` and `deg_B(c) ≤ 4`.
     * If `deg_B(c) < |L_B c|`, greedy coloring finishes `B`.
     * Otherwise `|L_B c| = deg_B(c) ≤ 4 < 5 = |L_B u|` for a neighbor `u ∈ C` of `c`;
       minimality of `C.card` implies `B.erase u` is connected, so coloring `u := α` for
       some `α ∈ L_B u \ L_B c` and greedy-coloring `B.erase u` from `c` finishes `B`.
-/

namespace TorusListH1

open OMA.R_arxiv_2407_18800_R1

/-- Reachability between `u` and `v` via a walk whose support stays inside `S`. -/
def ReachIn {V : Type*} (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ S

lemma reachIn_refl {V : Type*} {G : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    ReachIn G S u u :=
  ⟨.nil, fun w hw => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    rwa [hw]⟩

lemma reachIn_symm {V : Type*} {G : SimpleGraph V} {S : Finset V} {u v : V}
    (h : ReachIn G S u v) : ReachIn G S v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun w hw => hp w (by simpa using hw)⟩

lemma reachIn_trans {V : Type*} {G : SimpleGraph V} {S : Finset V} {u v w : V}
    (h1 : ReachIn G S u v) (h2 : ReachIn G S v w) : ReachIn G S u w := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  refine ⟨p.append q, ?_⟩
  induction p with
  | nil => exact hq
  | @cons a b c hab p ih =>
    intro z hz
    simp only [SimpleGraph.Walk.append, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hp z (by simp)
    · exact ih (fun x hx => hp x (by simp [hx])) q hq z hz

lemma reachIn_adj {V : Type*} {G : SimpleGraph V} {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) : ReachIn G S u v :=
  ⟨.cons huv .nil, fun w hw => by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons] at hw
    rcases hw with rfl | rfl | hw
    · exact hu
    · exact hv
    · nomatch hw⟩

lemma reachIn_mono {V : Type*} {G : SimpleGraph V} {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂)
    {u v : V} (h : ReachIn G S₁ u v) : ReachIn G S₂ u v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun w hw => hsub (hp w hw)⟩

/-- If `C ⊆ T` is closed under edges inside `T`, then any walk inside `T` starting in `C`
stays inside `C`. -/
lemma walk_stay_in_closed {V : Type*} {G : SimpleGraph V} {T C : Finset V}
    (hclosed : ∀ a ∈ C, ∀ b ∈ T, G.Adj a b → b ∈ C)
    {u v : V} (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ T) (hu : u ∈ C) :
    ∀ w ∈ p.support, w ∈ C := by
  induction p with
  | nil =>
    intro w hw
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    rwa [hw]
  | @cons a b c hab p ih =>
    have hbT : b ∈ T := hp b (by simp)
    have hbC : b ∈ C := hclosed a hu b hbT hab
    have hp' : ∀ w ∈ p.support, w ∈ T := fun w hw => hp w (by simp [hw])
    intro w hw
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hu
    · exact ih hp' hbC w hw

/-- Complement version: if `C ⊆ T` is closed under edges inside `T`, then any walk inside `T`
starting in `T \ C` stays inside `T \ C`. -/
lemma walk_stay_outside_closed {V : Type*} [DecidableEq V] {G : SimpleGraph V} {T C : Finset V}
    (hclosed : ∀ a ∈ C, ∀ b ∈ T, G.Adj a b → b ∈ C)
    {u v : V} (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ T) (hu : u ∈ T \ C) :
    ∀ w ∈ p.support, w ∈ T \ C := by
  apply walk_stay_in_closed (T := T) (C := T \ C) _ p hp hu
  intro a ha b hb hab
  refine Finset.mem_sdiff.mpr ⟨hb, fun hbC => ?_⟩
  have haT : a ∈ T := (Finset.mem_sdiff.mp ha).1
  exact (Finset.mem_sdiff.mp ha).2 (hclosed b hbC a haT hab.symm)

/-- If `L` is constant along every edge in `S` and `S` is connected from `v₀`, then `L` is
constant on `S`. -/
lemma list_const_of_reachIn {V : Type*} {G : SimpleGraph V} {S : Finset V} {L : V → Finset ℕ}
    (heq : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → L u = L v)
    {u v : V} (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ S) : L u = L v := by
  induction p with
  | nil => rfl
  | @cons a b c hab p ih =>
    have ha : a ∈ S := hp a (by simp)
    have hb : b ∈ S := hp b (by simp)
    exact (heq a ha b hb hab).trans (ih (fun w hw => hp w (by simp [hw])))

/-- Constant-list coloring from a proper 5-coloring `f : G.Coloring (Fin 5)`. -/
lemma listColorable_subset_of_const_list {V : Type*} {G : SimpleGraph V}
    (f : G.Coloring (Fin 5)) {S : Finset V} {L : V → Finset ℕ} {L₀ : Finset ℕ}
    (hcard : L₀.card = 5) (hconst : ∀ v ∈ S, L v = L₀) :
    ∃ c : V → ℕ, (∀ v ∈ S, c v ∈ L v) ∧
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) := by
  have he : Fintype.card (Fin 5) = Fintype.card L₀ := by
    rw [Fintype.card_fin, Fintype.card_coe, hcard]
  let e : Fin 5 ≃ L₀ := Fintype.equivOfCardEq he
  refine ⟨fun v => (e (f v)).val, ?_, ?_⟩
  · intro v hv
    rw [hconst v hv]
    exact (e (f v)).property
  · intro u _ v _ huv h_eq
    exact f.valid huv (e.injective (Subtype.ext h_eq))

/-- Deleting one vertex `u` with a color `α ∈ L u \ L c` adjacent to `c`: if `B.erase u`
is connected to `c` and `deg_B(v) ≤ |L v|` for all `v ∈ B`, then `B` admits a proper
`L`-coloring. -/
lemma listColorable_subset_of_unequal_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B : Finset V} {L : V → Finset ℕ} {u c : V}
    (hu : u ∈ B) (hc : c ∈ B) (huc : G.Adj u c)
    (hle : ∀ v ∈ B, (B.filter (G.Adj v)).card ≤ (L v).card)
    (hconn : ∀ x ∈ B.erase u, ReachIn G (B.erase u) x c)
    {α : ℕ} (hαu : α ∈ L u) (hαc : α ∉ L c) :
    ∃ col : V → ℕ, (∀ v ∈ B, col v ∈ L v) ∧
      (∀ x ∈ B, ∀ y ∈ B, G.Adj x y → col x ≠ col y) := by
  let B' : Finset V := B.erase u
  have hcu : c ≠ u := (G.ne_of_adj huc).symm
  have hc' : c ∈ B' := Finset.mem_erase.mpr ⟨hcu, hc⟩
  let L' : V → Finset ℕ := fun x => if G.Adj u x then (L x).erase α else L x
  have hfilter_erase : ∀ x : V, B'.filter (G.Adj x) = (B.filter (G.Adj x)).erase u := by
    intro x
    ext w
    simp only [B', Finset.mem_filter, Finset.mem_erase]
    tauto
  have hle' : ∀ x ∈ B', (B'.filter (G.Adj x)).card ≤ (L' x).card := by
    intro x hx
    have hxB : x ∈ B := Finset.mem_of_mem_erase hx
    by_cases hux : G.Adj u x
    · simp only [L', if_pos hux]
      rw [hfilter_erase x]
      have hu_in : u ∈ B.filter (G.Adj x) := Finset.mem_filter.mpr ⟨hu, hux.symm⟩
      rw [Finset.card_erase_of_mem hu_in]
      have h1 : (B.filter (G.Adj x)).card ≤ (L x).card := hle x hxB
      have h2 : (L x).card - 1 ≤ ((L x).erase α).card := by
        by_cases hαx : α ∈ L x
        · rw [Finset.card_erase_of_mem hαx]
        · rw [Finset.erase_eq_of_notMem hαx]
          omega
      omega
    · simp only [L', if_neg hux]
      have hsub : B'.filter (G.Adj x) ⊆ B.filter (G.Adj x) :=
        Finset.filter_subset_filter _ (Finset.erase_subset u B)
      exact le_trans (Finset.card_le_card hsub) (hle x hxB)
  have hlt_c : (B'.filter (G.Adj c)).card < (L' c).card := by
    simp only [L', if_pos huc, Finset.erase_eq_of_notMem hαc]
    rw [hfilter_erase c]
    have hu_in : u ∈ B.filter (G.Adj c) := Finset.mem_filter.mpr ⟨hu, huc.symm⟩
    exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem hu_in) (hle c hc)
  obtain ⟨col', hcol'_mem, hcol'_adj⟩ :=
    listColorable_subset_of_strict_surplus B'.card B' rfl hle'
      (fun x hx => ⟨c, hc', hconn x hx, hlt_c⟩)
  refine ⟨Function.update col' u α, ?_, ?_⟩
  · intro v hv
    by_cases hvu : v = u
    · subst hvu
      simpa using hαu
    · rw [Function.update_of_ne hvu]
      have hv' : v ∈ B' := Finset.mem_erase.mpr ⟨hvu, hv⟩
      have hmem := hcol'_mem v hv'
      by_cases huv : G.Adj u v
      · simp only [L', if_pos huv] at hmem
        exact Finset.mem_of_mem_erase hmem
      · simpa only [L', if_neg huv] using hmem
  · intro x hx y hy hxy
    by_cases hxu : x = u
    · subst hxu
      have hyu : y ≠ x := (G.ne_of_adj hxy).symm
      rw [Function.update_self, Function.update_of_ne hyu]
      have hmem := hcol'_mem y (Finset.mem_erase.mpr ⟨hyu, hy⟩)
      simp only [L', if_pos hxy] at hmem
      exact (Finset.mem_erase.mp hmem).1.symm
    · by_cases hyu : y = u
      · subst hyu
        rw [Function.update_self, Function.update_of_ne hxu]
        have hmem := hcol'_mem x (Finset.mem_erase.mpr ⟨hxu, hx⟩)
        simp only [L', if_pos hxy.symm] at hmem
        exact (Finset.mem_erase.mp hmem).1
      · rw [Function.update_of_ne hxu, Function.update_of_ne hyu]
        exact hcol'_adj x (Finset.mem_erase.mpr ⟨hxu, hx⟩)
          y (Finset.mem_erase.mpr ⟨hyu, hy⟩) hxy

/-- A cut-component `(c, C)` of `S`: `c ∈ S` separates the nonempty connected component `C`
of `S.erase c` from the nonempty remainder `S.erase c \ C`. -/
def IsCutComp {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (c : V) (C : Finset V) : Prop :=
  c ∈ S ∧
  C ⊆ S.erase c ∧
  C.Nonempty ∧
  (S.erase c \ C).Nonempty ∧
  (∀ x ∈ C, ∀ y ∈ C, ReachIn G C x y) ∧
  (∀ x ∈ C, ∀ y ∈ S.erase c, G.Adj x y → y ∈ C)

/-- Any cut-vertex witness yields a cut-component `(c, C)` of minimum cardinality `C.card`. -/
lemma exists_min_cutComp {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hcut : ∃ c ∈ S, ∃ a ∈ S.erase c, ∃ b ∈ S.erase c, ¬ ReachIn G (S.erase c) a b) :
    ∃ c C, IsCutComp G S c C ∧ ∀ c' C', IsCutComp G S c' C' → C.card ≤ C'.card := by
  classical
  have hex : ∃ k : ℕ, ∃ c C, IsCutComp G S c C ∧ C.card = k := by
    obtain ⟨c, hc, a, ha, b, hb, hnab⟩ := hcut
    let C : Finset V := (S.erase c).filter (fun x => ReachIn G (S.erase c) a x)
    refine ⟨C.card, c, C, ⟨hc, Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩, rfl⟩
    · exact ⟨a, Finset.mem_filter.mpr ⟨ha, reachIn_refl ha⟩⟩
    · refine ⟨b, Finset.mem_sdiff.mpr ⟨hb, fun hbC => ?_⟩⟩
      exact hnab (Finset.mem_filter.mp hbC).2
    · intro x hx y hy
      have hax : ReachIn G (S.erase c) a x := (Finset.mem_filter.mp hx).2
      have hay : ReachIn G (S.erase c) a y := (Finset.mem_filter.mp hy).2
      obtain ⟨p, hp⟩ := reachIn_trans (reachIn_symm hax) hay
      refine ⟨p, fun w hw => Finset.mem_filter.mpr ⟨hp w hw, ?_⟩⟩
      exact reachIn_trans hax ⟨p.takeUntil w hw, fun z hz =>
        hp z (SimpleGraph.Walk.support_takeUntil_subset_support p hw hz)⟩
    · intro x hx y hy hxy
      have hax : ReachIn G (S.erase c) a x := (Finset.mem_filter.mp hx).2
      have hxS : x ∈ S.erase c := (Finset.mem_filter.mp hx).1
      exact Finset.mem_filter.mpr ⟨hy, reachIn_trans hax (reachIn_adj hxS hy hxy)⟩
  let k := Nat.find hex
  obtain ⟨c, C, hcc, hcard⟩ := Nat.find_spec hex
  refine ⟨c, C, hcc, fun c' C' hcc' => ?_⟩
  rw [hcard]
  exact Nat.find_min' hex ⟨c', C', hcc', rfl⟩

/-- Minimality property of a minimum cut-component `(c, C)`: for `B = insert c C` and every
`u ∈ C`, deleting `u` leaves `B.erase u` connected to `c`. -/
lemma reachIn_erase_of_min_cutComp {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {c : V} {C : Finset V}
    (hcc : IsCutComp G S c C)
    (hmin : ∀ c' C', IsCutComp G S c' C' → C.card ≤ C'.card)
    {u : V} (hu : u ∈ C) :
    ∀ x ∈ (insert c C).erase u, ReachIn G ((insert c C).erase u) x c := by
  classical
  rcases hcc with ⟨hcS, hCsub, _, _, _, hCclosed⟩
  let B : Finset V := insert c C
  have hcu : c ≠ u := (Finset.mem_erase.mp (hCsub hu)).1.symm
  have huS : u ∈ S := Finset.mem_of_mem_erase (hCsub hu)
  have hBsub : B ⊆ S := Finset.insert_subset hcS (hCsub.trans (Finset.erase_subset c S))
  intro x hx
  by_contra hnx
  let K : Finset V := (B.erase u).filter (fun z => ReachIn G (B.erase u) x z)
  have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hx, reachIn_refl hx⟩
  have hc_not_K : c ∉ K := fun hcK => hnx (Finset.mem_filter.mp hcK).2
  have hKsubC : K ⊆ C.erase u := by
    intro z hz
    have hzBu : z ∈ B.erase u := (Finset.mem_filter.mp hz).1
    have hzu : z ≠ u := (Finset.mem_erase.mp hzBu).1
    have hzB : z ∈ insert c C := (Finset.mem_erase.mp hzBu).2
    rcases Finset.mem_insert.mp hzB with rfl | hzC
    · exact absurd hz hc_not_K
    · exact Finset.mem_erase.mpr ⟨hzu, hzC⟩
  have hKcut : IsCutComp G S u K := by
    refine ⟨huS, ?_, ⟨x, hxK⟩, ?_, ?_, ?_⟩
    · exact (Finset.filter_subset _ _).trans (Finset.erase_subset_erase u hBsub)
    · exact ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hcu, hcS⟩, hc_not_K⟩⟩
    · intro a ha b hb
      have hxa : ReachIn G (B.erase u) x a := (Finset.mem_filter.mp ha).2
      have hxb : ReachIn G (B.erase u) x b := (Finset.mem_filter.mp hb).2
      obtain ⟨p, hp⟩ := reachIn_trans (reachIn_symm hxa) hxb
      refine ⟨p, fun w hw => Finset.mem_filter.mpr ⟨hp w hw, ?_⟩⟩
      exact reachIn_trans hxa ⟨p.takeUntil w hw, fun z hz =>
        hp z (SimpleGraph.Walk.support_takeUntil_subset_support p hw hz)⟩
    · intro a ha b hb hab
      have haC : a ∈ C := Finset.mem_of_mem_erase (hKsubC ha)
      have haBu : a ∈ B.erase u := (Finset.mem_filter.mp ha).1
      have hxa : ReachIn G (B.erase u) x a := (Finset.mem_filter.mp ha).2
      have hbu : b ≠ u := (Finset.mem_erase.mp hb).1
      have hbS : b ∈ S := Finset.mem_of_mem_erase hb
      have hbB : b ∈ B := by
        by_cases hbc : b = c
        · subst hbc
          exact Finset.mem_insert_self b C
        · exact Finset.mem_insert_of_mem (hCclosed a haC b (Finset.mem_erase.mpr ⟨hbc, hbS⟩) hab)
      have hbBu : b ∈ B.erase u := Finset.mem_erase.mpr ⟨hbu, hbB⟩
      exact Finset.mem_filter.mpr ⟨hbBu, reachIn_trans hxa (reachIn_adj haBu hbBu hab)⟩
  have hle := hmin u K hKcut
  have hlt : K.card < C.card :=
    lt_of_le_of_lt (Finset.card_le_card hKsubC) (Finset.card_erase_lt_of_mem hu)
  omega

/-- Cut-vertex case for a connected 5-regular vertex set `S` with 5-lists `L`. -/
lemma listColorable_subset_of_cutVertex {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {L : V → Finset ℕ}
    (hconn : ∀ u ∈ S, ∀ v ∈ S, ReachIn G S u v)
    (hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card = 5)
    (hL : ∀ v ∈ S, (L v).card = 5)
    (hcut : ∃ c ∈ S, ∃ a ∈ S.erase c, ∃ b ∈ S.erase c, ¬ ReachIn G (S.erase c) a b) :
    ∃ col : V → ℕ, (∀ v ∈ S, col v ∈ L v) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → col x ≠ col y) := by
  obtain ⟨c, C, hcc, hmin⟩ := exists_min_cutComp hcut
  rcases hcc with ⟨hcS, hCsub, ⟨x₀, hx₀C⟩, ⟨y₀, hy₀S'⟩, hCconn, hCclosed⟩
  let B : Finset V := insert c C
  let S' : Finset V := S \ B
  have hBsub : B ⊆ S := Finset.insert_subset hcS (hCsub.trans (Finset.erase_subset c S))
  have hS'_eq : S' = S.erase c \ C := by
    ext v
    simp only [S', B, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    tauto
  have hS'_sub : S' ⊆ S := Finset.sdiff_subset
  have hdisj : Disjoint B S' := disjoint_sdiff_self_right
  have hunion : B ∪ S' = S := Finset.union_sdiff_of_subset hBsub
  -- Fact 1: No edge between `C` and `S'`.
  have hno_edge : ∀ a ∈ C, ∀ b ∈ S', ¬ G.Adj a b := by
    intro a ha b hb hab
    rw [hS'_eq] at hb
    exact (Finset.mem_sdiff.mp hb).2 (hCclosed a ha b (Finset.mem_sdiff.mp hb).1 hab)
  -- Fact 2: Every vertex in `C` keeps degree 5 inside `B`.
  have hdeg_C : ∀ v ∈ C, (B.filter (G.Adj v)).card = 5 := by
    intro v hv
    rw [← hdeg v (Finset.mem_of_mem_erase (hCsub hv))]
    congr 1
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hwB, hvw⟩
      exact ⟨hBsub hwB, hvw⟩
    · rintro ⟨hwS, hvw⟩
      refine ⟨?_, hvw⟩
      by_contra hw_not_B
      exact hno_edge v hv w (Finset.mem_sdiff.mpr ⟨hwS, hw_not_B⟩) hvw
  -- Fact 3a: `c` has a neighbor `u₀ ∈ C`.
  have hex_u₀ : ∃ u₀ ∈ C, G.Adj u₀ c := by
    obtain ⟨p, hp⟩ := hconn x₀ (Finset.mem_of_mem_erase (hCsub hx₀C)) c hcS
    have hx₀_ne : x₀ ≠ c := (Finset.mem_erase.mp (hCsub hx₀C)).1
    obtain ⟨u₀, hu₀_er, hu₀c, q, hq⟩ := exists_adj_walk_avoiding p hp hx₀_ne
    have hqC : ∀ w ∈ q.support, w ∈ C := walk_stay_in_closed hCclosed q hq hx₀C
    exact ⟨u₀, hqC u₀ (SimpleGraph.Walk.end_mem_support q), hu₀c⟩
  obtain ⟨u₀, hu₀C, hu₀c⟩ := hex_u₀
  -- Fact 3b: Every `y ∈ S'` can reach a neighbor `z ∈ S'` of `c` inside `S'`.
  have hreach_S' : ∀ y ∈ S', ∃ z ∈ S', G.Adj z c ∧ ReachIn G S' y z := by
    intro y hy
    have hyS : y ∈ S := hS'_sub hy
    have hy_ne : y ≠ c := by
      rw [hS'_eq] at hy
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1
    obtain ⟨p, hp⟩ := hconn y hyS c hcS
    obtain ⟨z, _, hzc, q, hq⟩ := exists_adj_walk_avoiding p hp hy_ne
    have hy' : y ∈ S.erase c \ C := hS'_eq ▸ hy
    have hqS' : ∀ w ∈ q.support, w ∈ S' := fun w hw =>
      hS'_eq ▸ walk_stay_outside_closed hCclosed q hq hy' w hw
    exact ⟨z, hqS' z (SimpleGraph.Walk.end_mem_support q), hzc, ⟨q, hqS'⟩⟩
  -- Fact 4: Color `S'` first via strict-surplus greedy coloring.
  obtain ⟨c_out, hc_out_mem, hc_out_adj⟩ :
      ∃ col : V → ℕ, (∀ v ∈ S', col v ∈ L v) ∧
        (∀ x ∈ S', ∀ y ∈ S', G.Adj x y → col x ≠ col y) := by
    apply listColorable_subset_of_strict_surplus S'.card S' rfl
    · intro v hv
      have hsub : S'.filter (G.Adj v) ⊆ S.filter (G.Adj v) :=
        Finset.filter_subset_filter _ hS'_sub
      rw [hL v (hS'_sub hv), ← hdeg v (hS'_sub hv)]
      exact Finset.card_le_card hsub
    · intro y hy
      obtain ⟨z, hz, hzc, hyz⟩ := hreach_S' y hy
      refine ⟨z, hz, hyz, ?_⟩
      have hssub : S'.filter (G.Adj z) ⊂ S.filter (G.Adj z) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset_filter _ hS'_sub, fun heq => ?_⟩
        have hc_in : c ∈ S.filter (G.Adj z) := Finset.mem_filter.mpr ⟨hcS, hzc⟩
        rw [← heq] at hc_in
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc_in).1).2 (Finset.mem_insert_self c C)
      rw [hL z (hS'_sub hz), ← hdeg z (hS'_sub hz)]
      exact Finset.card_lt_card hssub
  -- Degree partition at `c` and reduced lists `L_B` on `B`.
  have hdeg_c_sum : (B.filter (G.Adj c)).card + (S'.filter (G.Adj c)).card = 5 := by
    rw [← Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ← Finset.filter_union, hunion, hdeg c hcS]
  have hS'_c_pos : 0 < (S'.filter (G.Adj c)).card := by
    obtain ⟨z, hz, hzc, _⟩ := hreach_S' y₀ (hS'_eq.symm ▸ hy₀S')
    exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzc.symm⟩⟩
  have hdeg_Bc_le : (B.filter (G.Adj c)).card ≤ 4 := by omega
  let forb : Finset ℕ := (S'.filter (G.Adj c)).image c_out
  let L_B : V → Finset ℕ := fun v => if v = c then L c \ forb else L v
  have hLB_c_ge : (B.filter (G.Adj c)).card ≤ (L_B c).card := by
    simp only [L_B, if_pos rfl]
    have hcov : L c ⊆ (L c \ forb) ∪ forb := by
      intro a ha
      by_cases h : a ∈ forb
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, h⟩)
    have hcard_cov : (L c).card ≤ (L c \ forb).card + forb.card :=
      le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    have hforb_le : forb.card ≤ (S'.filter (G.Adj c)).card := Finset.card_image_le
    have hLc : (L c).card = 5 := hL c hcS
    omega
  have hLB_le : ∀ v ∈ B, (B.filter (G.Adj v)).card ≤ (L_B v).card := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvC
    · exact hLB_c_ge
    · have hvc : v ≠ c := (Finset.mem_erase.mp (hCsub hvC)).1
      simp only [L_B, if_neg hvc]
      rw [hdeg_C v hvC, hL v (Finset.mem_of_mem_erase (hCsub hvC))]
  -- Fact 6: Color `(B, L_B)`.
  obtain ⟨c_B, hc_B_mem, hc_B_adj⟩ :
      ∃ col : V → ℕ, (∀ v ∈ B, col v ∈ L_B v) ∧
        (∀ x ∈ B, ∀ y ∈ B, G.Adj x y → col x ≠ col y) := by
    by_cases hlt : (B.filter (G.Adj c)).card < (L_B c).card
    · apply listColorable_subset_of_strict_surplus B.card B rfl hLB_le
      intro x hx
      refine ⟨c, Finset.mem_insert_self c C, ?_, hlt⟩
      rcases Finset.mem_insert.mp hx with rfl | hxC
      · exact reachIn_refl (Finset.mem_insert_self x C)
      · exact reachIn_trans
          (reachIn_mono (Finset.subset_insert c C) (hCconn x hxC u₀ hu₀C))
          (reachIn_adj (Finset.mem_insert_of_mem hu₀C) (Finset.mem_insert_self c C) hu₀c)
    · have hLB_c_eq : (L_B c).card = (B.filter (G.Adj c)).card := by omega
      have hu₀_ne : u₀ ≠ c := (Finset.mem_erase.mp (hCsub hu₀C)).1
      have hLB_u₀ : (L_B u₀).card = 5 := by
        simp only [L_B, if_neg hu₀_ne]
        exact hL u₀ (Finset.mem_of_mem_erase (hCsub hu₀C))
      have hcard_lt : (L_B c).card < (L_B u₀).card := by omega
      obtain ⟨α, hαu₀, hαc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      have hconn_er : ∀ x ∈ B.erase u₀, ReachIn G (B.erase u₀) x c :=
        reachIn_erase_of_min_cutComp ⟨hcS, hCsub, ⟨x₀, hx₀C⟩, ⟨y₀, hy₀S'⟩, hCconn, hCclosed⟩
          hmin hu₀C
      exact listColorable_subset_of_unequal_adj
        (Finset.mem_insert_of_mem hu₀C) (Finset.mem_insert_self c C) hu₀c
        hLB_le hconn_er hαu₀ hαc
  -- Combine `c_B` on `B` and `c_out` on `S'`.
  refine ⟨fun v => if v ∈ B then c_B v else c_out v, ?_, ?_⟩
  · intro v hv
    by_cases hvB : v ∈ B
    · simp only [if_pos hvB]
      have hmem := hc_B_mem v hvB
      by_cases hvc : v = c
      · subst hvc
        simp only [L_B, if_pos rfl] at hmem
        exact (Finset.mem_sdiff.mp hmem).1
      · simpa only [L_B, if_neg hvc] using hmem
    · simp only [if_neg hvB]
      exact hc_out_mem v (Finset.mem_sdiff.mpr ⟨hv, hvB⟩)
  · intro x hx y hy hxy
    by_cases hxB : x ∈ B
    · by_cases hyB : y ∈ B
      · simp only [if_pos hxB, if_pos hyB]
        exact hc_B_adj x hxB y hyB hxy
      · simp only [if_pos hxB, if_neg hyB]
        have hyS' : y ∈ S' := Finset.mem_sdiff.mpr ⟨hy, hyB⟩
        rcases Finset.mem_insert.mp hxB with rfl | hxC
        · have hmem := hc_B_mem x (Finset.mem_insert_self x C)
          simp only [L_B, if_pos rfl, Finset.mem_sdiff] at hmem
          intro heq
          apply hmem.2
          rw [heq]
          exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS', hxy⟩, rfl⟩
        · exact absurd hxy (hno_edge x hxC y hyS')
    · by_cases hyB : y ∈ B
      · simp only [if_neg hxB, if_pos hyB]
        have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hx, hxB⟩
        rcases Finset.mem_insert.mp hyB with rfl | hyC
        · have hmem := hc_B_mem y (Finset.mem_insert_self y C)
          simp only [L_B, if_pos rfl, Finset.mem_sdiff] at hmem
          intro heq
          apply hmem.2
          rw [← heq]
          exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS', hxy.symm⟩, rfl⟩
        · exact absurd hxy.symm (hno_edge y hyC x hxS')
      · simp only [if_neg hxB, if_neg hyB]
        exact hc_out_adj x (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
          y (Finset.mem_sdiff.mpr ⟨hy, hyB⟩) hxy

end TorusListH1

open OMA.R_arxiv_2407_18800_R1 TorusListH1 in
theorem OMA.solution : OMA.R_arxiv_2407_18800_R1.H1 := by
  intro n G _ hdeg hcol
  obtain ⟨f⟩ := hcol
  rw [listColorable_iff_components]
  intro L hL v₀ S hS
  have hv₀S : v₀ ∈ S := (hS v₀).mpr (SimpleGraph.Reachable.refl v₀)
  have hS_conn : ∀ u ∈ S, ∀ v ∈ S, ReachIn G S u v := by
    intro u hu v hv
    have huv : G.Reachable u v := ((hS u).mp hu).symm.trans ((hS v).mp hv)
    obtain ⟨p⟩ := huv
    refine ⟨p, fun w hw => (hS w).mpr ?_⟩
    exact ((hS u).mp hu).trans (p.takeUntil w hw).reachable
  have hdeg_eq : ∀ u ∈ S, (S.filter (G.Adj u)).card = G.degree u := by
    intro u hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, hS]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨((hS u).mp hu).trans h.reachable, h⟩⟩
  have hS_le : ∀ u ∈ S, (S.filter (G.Adj u)).card ≤ (L u).card := by
    intro u hu
    rw [hdeg_eq u hu, hL u]
    exact hdeg u
  -- Case 1: `S` has a vertex of degree < 5.
  by_cases hlt : ∃ r ∈ S, (S.filter (G.Adj r)).card < 5
  · obtain ⟨r, hr, hdr⟩ := hlt
    exact listColorable_subset_of_strict_surplus S.card S rfl hS_le
      (fun x hx => ⟨r, hr, hS_conn x hx r hr, by rw [hL r]; exact hdr⟩)
  -- Otherwise `S` is 5-regular.
  have hreg : ∀ u ∈ S, (S.filter (G.Adj u)).card = 5 := by
    intro u hu
    have h1 := hS_le u hu
    rw [hL u] at h1
    have h2 : ¬ (S.filter (G.Adj u)).card < 5 := fun h => hlt ⟨u, hu, h⟩
    omega
  -- Case 2: `L` is constant along edges of `S`.
  by_cases hconst : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → L u = L v
  · apply listColorable_subset_of_const_list f (L₀ := L v₀) (hL v₀)
    intro v hv
    obtain ⟨p, hp⟩ := hS_conn v₀ hv₀S v hv
    exact (list_const_of_reachIn hconst p hp).symm
  -- Case 3: `S` has a cut-vertex.
  by_cases hcut : ∃ c ∈ S, ∃ a ∈ S.erase c, ∃ b ∈ S.erase c, ¬ ReachIn G (S.erase c) a b
  · exact listColorable_subset_of_cutVertex hS_conn hreg (fun v _ => hL v) hcut
  -- Case 4: `S` is 2-connected and has an adjacent pair `u ~ v` with `L u ≠ L v`.
  push Not at hconst hcut
  obtain ⟨u, hu, v, hv, huv, hLne⟩ := hconst
  have hex_α : ∃ α ∈ L u, α ∉ L v := by
    by_contra hsub
    push Not at hsub
    exact hLne (Finset.eq_of_subset_of_card_le hsub (by rw [hL u, hL v]))
  obtain ⟨α, hαu, hαv⟩ := hex_α
  have hv_er : v ∈ S.erase u :=
    Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, hv⟩
  exact listColorable_subset_of_unequal_adj hu hv huv hS_le
    (fun x hx => hcut u hu x hx v hv_er) hαu hαv
