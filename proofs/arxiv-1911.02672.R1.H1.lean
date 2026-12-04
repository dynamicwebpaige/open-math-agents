import OMAReductions.R_arxiv_1911_02672_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of `H1` for `arxiv-1911.02672.R1`

We prove the local list-coloring version of Reed's conjecture for every connected finite graph
`G` of maximum degree at most `4`: if every vertex `v` satisfies
`⌈(d(v) + 1 + ω(v)) / 2⌉ ≤ (L v).card`, then `G` admits a proper `L`-coloring.

Proof outline:
1. **Arithmetic for `Δ(G) ≤ 4`**: Using `natCeil_reed_eq`, every vertex `v` satisfies
   `G.degree v ≤ (L v).card`. Moreover, if `G.degree v ≤ 2`, or `G.degree v = 3 ∧ 3 ≤ ω(v)`, or
   `G.degree v = 4 ∧ 4 ≤ ω(v)`, then strictly `G.degree v < (L v).card`.
2. **Strict-surplus case**: If some vertex `r` has `G.degree r < (L r).card`, the connected
   graph `G` is colored immediately by `listColorable_subset_of_strict_surplus`.
3. **Critical case (`3 ≤ d(v) ≤ 4` and `ω(v) ≤ 3` everywhere, hence `K_4`-free)**:
   - If `G` has a cut-vertex, choose a minimum cut-component `(c, C)` minimizing `C.card`, let
     `B = insert c C` and `S' = univ \ B`. Color `S'` first via strict-surplus greedy coloring
     and delete colors used on `N_{S'}(c)` from `L c` to obtain reduced lists `L_B` on `B`.
     Minimality implies `B` is 2-connected, every `v ∈ C` keeps degree at least `3` inside `B`,
     and `K_4`-freeness implies `B` is not a clique.
   - If `G` is already 2-connected, `B = univ` directly satisfies the same hypotheses.
4. **2-connected degree-choosability (Erdős–Rubin–Taylor / Lovász)**:
   - If some edge `u ~ v` in `B` has `L u ≠ L v`, color one endpoint with a color missing from
     the other's list and finish the connected remainder by strict-surplus greedy coloring.
   - Otherwise `L` is constant on `B` with nonempty list `L₀`. Using Lovász's cherry lemma
     (splitting on whether a degree-`≥ 3` vertex `v₀` is universal in `B`, leaves `B.erase v₀`
     2-connected, or yields two disjoint minimal cut-components of `B.erase v₀`), find an
     induced cherry `x — z — y` with `B \ {x, y}` connected, assign the same color `α ∈ L₀` to
     `x` and `y`, and finish `B \ {x, y}` by strict-surplus greedy coloring rooted at `z`.
-/

namespace LocalReedH1

open OMA.R_arxiv_1911_02672_R1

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

/-- Any walk inside `S` from a vertex in `U` to a vertex outside `U` crosses an edge from `U`
to `S \ U`. -/
lemma exists_crossing_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S U : Finset V}
    {u v : V} (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ S) (hu : u ∈ U) (hv : v ∉ U) :
    ∃ a ∈ U, ∃ b ∈ S \ U, G.Adj a b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab p ih =>
    have hbS : b ∈ S := hp b (by simp)
    by_cases hbU : b ∈ U
    · exact ih (fun w hw => hp w (by simp [hw])) hbU hv
    · exact ⟨a, hu, b, Finset.mem_sdiff.mpr ⟨hbS, hbU⟩, hab⟩

/-- If `L` is constant along every edge in `S`, then `L` agrees on the endpoints of any walk
inside `S`. -/
lemma list_const_of_reachIn {V : Type*} {G : SimpleGraph V} {S : Finset V} {L : V → Finset ℕ}
    (heq : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → L u = L v)
    {u v : V} (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ S) : L u = L v := by
  induction p with
  | nil => rfl
  | @cons a b c hab p ih =>
    have ha : a ∈ S := hp a (by simp)
    have hb : b ∈ S := hp b (by simp)
    exact (heq a ha b hb hab).trans (ih (fun w hw => hp w (by simp [hw])))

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

/-- Cherry coloring lemma: given non-adjacent `x, y ∈ B` sharing a common neighbor `z ∈ B` such
that `(B.erase x).erase y` is connected to `z`, and a common color `α ∈ L x ∩ L y`, assigning
`x ↦ α` and `y ↦ α` leaves strict surplus at `z` and colors all of `B`. -/
lemma listColorable_subset_of_cherry {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B : Finset V} {L : V → Finset ℕ} {x y z : V}
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hle : ∀ v ∈ B, (B.filter (G.Adj v)).card ≤ (L v).card)
    (hconn : ∀ w ∈ (B.erase x).erase y, ReachIn G ((B.erase x).erase y) w z)
    {α : ℕ} (hαx : α ∈ L x) (hαy : α ∈ L y) :
    ∃ col : V → ℕ, (∀ v ∈ B, col v ∈ L v) ∧
      (∀ a ∈ B, ∀ b ∈ B, G.Adj a b → col a ≠ col b) := by
  let B' : Finset V := (B.erase x).erase y
  have hzx : z ≠ x := (G.ne_of_adj hxz).symm
  have hzy : z ≠ y := (G.ne_of_adj hyz).symm
  have hz' : z ∈ B' := Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
  let L' : V → Finset ℕ := fun w => if G.Adj x w ∨ G.Adj y w then (L w).erase α else L w
  have hfilter_eq : ∀ w : V, B'.filter (G.Adj w) = ((B.filter (G.Adj w)).erase x).erase y := by
    intro w
    ext u
    simp only [B', Finset.mem_filter, Finset.mem_erase]
    tauto
  have hcard_erase_ge : ∀ (s : Finset ℕ), s.card - 1 ≤ (s.erase α).card := by
    intro s
    by_cases hα : α ∈ s
    · rw [Finset.card_erase_of_mem hα]
    · rw [Finset.erase_eq_of_notMem hα]
      omega
  have hle' : ∀ w ∈ B', (B'.filter (G.Adj w)).card ≤ (L' w).card := by
    intro w hw
    have hwB : w ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
    by_cases hxyw : G.Adj x w ∨ G.Adj y w
    · simp only [L', if_pos hxyw]
      have h1 : (B.filter (G.Adj w)).card ≤ (L w).card := hle w hwB
      have h2 : (L w).card - 1 ≤ ((L w).erase α).card := hcard_erase_ge (L w)
      have hdeg_drop : (B'.filter (G.Adj w)).card ≤ (B.filter (G.Adj w)).card - 1 := by
        rw [hfilter_eq w]
        rcases hxyw with hxw | hyw
        · have hx_in : x ∈ B.filter (G.Adj w) := Finset.mem_filter.mpr ⟨hx, hxw.symm⟩
          have hsub : ((B.filter (G.Adj w)).erase x).erase y ⊆ (B.filter (G.Adj w)).erase x :=
            Finset.erase_subset y _
          exact le_trans (Finset.card_le_card hsub) (le_of_eq (Finset.card_erase_of_mem hx_in))
        · have hy_in : y ∈ B.filter (G.Adj w) := Finset.mem_filter.mpr ⟨hy, hyw.symm⟩
          have hsub : ((B.filter (G.Adj w)).erase x).erase y ⊆ (B.filter (G.Adj w)).erase y := by
            intro u hu
            have hu1 := Finset.mem_erase.mp hu
            exact Finset.mem_erase.mpr ⟨hu1.1, Finset.mem_of_mem_erase hu1.2⟩
          exact le_trans (Finset.card_le_card hsub) (le_of_eq (Finset.card_erase_of_mem hy_in))
      omega
    · simp only [L', if_neg hxyw]
      have hsub : B'.filter (G.Adj w) ⊆ B.filter (G.Adj w) :=
        Finset.filter_subset_filter _
          ((Finset.erase_subset y _).trans (Finset.erase_subset x B))
      exact le_trans (Finset.card_le_card hsub) (hle w hwB)
  have hlt_z : (B'.filter (G.Adj z)).card < (L' z).card := by
    simp only [L', if_pos (Or.inl hxz)]
    rw [hfilter_eq z]
    have hx_in : x ∈ B.filter (G.Adj z) := Finset.mem_filter.mpr ⟨hx, hxz.symm⟩
    have hy_in : y ∈ (B.filter (G.Adj z)).erase x :=
      Finset.mem_erase.mpr ⟨hxy_ne.symm, Finset.mem_filter.mpr ⟨hy, hyz.symm⟩⟩
    have hcard_er1 : (((B.filter (G.Adj z)).erase x).erase y).card =
        ((B.filter (G.Adj z)).erase x).card - 1 := Finset.card_erase_of_mem hy_in
    have hcard_er2 : ((B.filter (G.Adj z)).erase x).card = (B.filter (G.Adj z)).card - 1 :=
      Finset.card_erase_of_mem hx_in
    have hpos1 : 0 < ((B.filter (G.Adj z)).erase x).card := Finset.card_pos.mpr ⟨y, hy_in⟩
    have hle_z : (B.filter (G.Adj z)).card ≤ (L z).card := hle z hz
    have hL_er : (L z).card - 1 ≤ ((L z).erase α).card := hcard_erase_ge (L z)
    omega
  obtain ⟨col', hcol'_mem, hcol'_adj⟩ :=
    listColorable_subset_of_strict_surplus B'.card B' rfl hle'
      (fun w hw => ⟨z, hz', hconn w hw, hlt_z⟩)
  refine ⟨Function.update (Function.update col' x α) y α, ?_, ?_⟩
  · intro v hv
    by_cases hvy : v = y
    · subst hvy
      simpa using hαy
    · rw [Function.update_of_ne hvy]
      by_cases hvx : v = x
      · subst hvx
        simpa using hαx
      · rw [Function.update_of_ne hvx]
        have hv' : v ∈ B' := Finset.mem_erase.mpr ⟨hvy, Finset.mem_erase.mpr ⟨hvx, hv⟩⟩
        have hmem := hcol'_mem v hv'
        by_cases hxyv : G.Adj x v ∨ G.Adj y v
        · simp only [L', if_pos hxyv] at hmem
          exact Finset.mem_of_mem_erase hmem
        · simpa only [L', if_neg hxyv] using hmem
  · intro a ha b hb hab
    by_cases hay : a = y
    · subst hay
      have hby : b ≠ a := (G.ne_of_adj hab).symm
      have hbx : b ≠ x := fun h => hxy_nadj (h ▸ hab.symm)
      rw [Function.update_self, Function.update_of_ne hby, Function.update_of_ne hbx]
      have hb' : b ∈ B' := Finset.mem_erase.mpr ⟨hby, Finset.mem_erase.mpr ⟨hbx, hb⟩⟩
      have hmem := hcol'_mem b hb'
      simp only [L', if_pos (Or.inr hab)] at hmem
      exact (Finset.mem_erase.mp hmem).1.symm
    · by_cases hby : b = y
      · subst hby
        have hax : a ≠ x := fun h => hxy_nadj (h ▸ hab)
        rw [Function.update_self, Function.update_of_ne hay, Function.update_of_ne hax]
        have ha' : a ∈ B' := Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hax, ha⟩⟩
        have hmem := hcol'_mem a ha'
        simp only [L', if_pos (Or.inr hab.symm)] at hmem
        exact (Finset.mem_erase.mp hmem).1
      · rw [Function.update_of_ne hay, Function.update_of_ne hby]
        by_cases hax : a = x
        · subst hax
          have hbx : b ≠ a := (G.ne_of_adj hab).symm
          rw [Function.update_self, Function.update_of_ne hbx]
          have hb' : b ∈ B' := Finset.mem_erase.mpr ⟨hby, Finset.mem_erase.mpr ⟨hbx, hb⟩⟩
          have hmem := hcol'_mem b hb'
          simp only [L', if_pos (Or.inl hab)] at hmem
          exact (Finset.mem_erase.mp hmem).1.symm
        · by_cases hbx : b = x
          · subst hbx
            rw [Function.update_self, Function.update_of_ne hax]
            have ha' : a ∈ B' := Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hax, ha⟩⟩
            have hmem := hcol'_mem a ha'
            simp only [L', if_pos (Or.inl hab.symm)] at hmem
            exact (Finset.mem_erase.mp hmem).1
          · rw [Function.update_of_ne hax, Function.update_of_ne hbx]
            exact hcol'_adj a (Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hax, ha⟩⟩)
              b (Finset.mem_erase.mpr ⟨hby, Finset.mem_erase.mpr ⟨hbx, hb⟩⟩) hab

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

/-- Any cut-vertex witness inside `S` yields a cut-component `(c, C)` of `S`. -/
lemma exists_cutComp_of_cut {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hcut : ∃ c ∈ S, ∃ a ∈ S.erase c, ∃ b ∈ S.erase c, ¬ ReachIn G (S.erase c) a b) :
    ∃ c C, IsCutComp G S c C := by
  classical
  obtain ⟨c, hc, a, ha, b, hb, hnab⟩ := hcut
  let C : Finset V := (S.erase c).filter (fun x => ReachIn G (S.erase c) a x)
  refine ⟨c, C, hc, Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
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

/-- Given a cut-component of `S` contained in a target set `D`, there exists one of minimum
cardinality among all cut-components of `S` contained in `D`. -/
lemma exists_min_cutComp_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S D : Finset V}
    (hex : ∃ c C, IsCutComp G S c C ∧ C ⊆ D) :
    ∃ c C, IsCutComp G S c C ∧ C ⊆ D ∧
      ∀ c' C', IsCutComp G S c' C' → C' ⊆ D → C.card ≤ C'.card := by
  classical
  have hexk : ∃ k : ℕ, ∃ c C, IsCutComp G S c C ∧ C ⊆ D ∧ C.card = k := by
    obtain ⟨c, C, hcc, hCD⟩ := hex
    exact ⟨C.card, c, C, hcc, hCD, rfl⟩
  obtain ⟨c, C, hcc, hCD, hcard⟩ := Nat.find_spec hexk
  refine ⟨c, C, hcc, hCD, fun c' C' hcc' hC'D => ?_⟩
  rw [hcard]
  exact Nat.find_min' hexk ⟨c', C', hcc', hC'D, rfl⟩

/-- Minimality property of a cut-component `(c, C)` minimizing `C.card` among cut-components
contained in `D`: for `B = insert c C` and every `u ∈ C`, deleting `u` leaves `B.erase u`
connected to `c`. -/
lemma reachIn_erase_of_min_cutComp_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S D : Finset V} {c : V} {C : Finset V}
    (hcc : IsCutComp G S c C) (hCD : C ⊆ D)
    (hmin : ∀ c' C', IsCutComp G S c' C' → C' ⊆ D → C.card ≤ C'.card)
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
  have hKD : K ⊆ D := (hKsubC.trans (Finset.erase_subset u C)).trans hCD
  have hle := hmin u K hKcut hKD
  have hlt : K.card < C.card :=
    lt_of_le_of_lt (Finset.card_le_card hKsubC) (Finset.card_erase_lt_of_mem hu)
  omega

/-- Any simple path inside `H` between two vertices outside a cut-component `C` avoids `C`
completely. -/
lemma path_avoid_cutComp {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H C : Finset V} {c a b : V}
    (hcc : IsCutComp G H c C)
    (ha : a ∈ H \ C) (hb : b ∈ H \ C)
    (p : G.Walk a b) (hp_path : p.IsPath) (hp_mem : ∀ w ∈ p.support, w ∈ H) :
    ∀ w ∈ p.support, w ∉ C := by
  rcases hcc with ⟨_, hCsub, _, _, _, hCclosed⟩
  intro w hw hwC
  let p₁ : G.Walk a w := p.takeUntil w hw
  let p₂ : G.Walk w b := p.dropUntil w hw
  have hmem₁ : ∀ z ∈ p₁.support, z ∈ H := fun z hz =>
    hp_mem z (SimpleGraph.Walk.support_takeUntil_subset_support p hw hz)
  have hmem₂ : ∀ z ∈ p₂.support, z ∈ H := fun z hz =>
    hp_mem z (SimpleGraph.Walk.support_dropUntil_subset_support p hw hz)
  have hc_in_p₁ : c ∈ p₁.support := by
    by_contra hnc
    have hmem₁' : ∀ z ∈ p₁.support, z ∈ H.erase c := fun z hz =>
      Finset.mem_erase.mpr ⟨fun heq => hnc (heq ▸ hz), hmem₁ z hz⟩
    have ha' : a ∈ H.erase c \ C := Finset.mem_sdiff.mpr
      ⟨hmem₁' a (SimpleGraph.Walk.start_mem_support p₁), (Finset.mem_sdiff.mp ha).2⟩
    have hw_out := walk_stay_outside_closed hCclosed p₁ hmem₁' ha' w
      (SimpleGraph.Walk.end_mem_support p₁)
    exact (Finset.mem_sdiff.mp hw_out).2 hwC
  have hc_in_p₂ : c ∈ p₂.support := by
    by_contra hnc
    have hmem₂' : ∀ z ∈ p₂.reverse.support, z ∈ H.erase c := by
      intro z hz
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      exact Finset.mem_erase.mpr ⟨fun heq => hnc (heq ▸ hz), hmem₂ z hz⟩
    have hb' : b ∈ H.erase c \ C := Finset.mem_sdiff.mpr
      ⟨hmem₂' b (SimpleGraph.Walk.start_mem_support p₂.reverse), (Finset.mem_sdiff.mp hb).2⟩
    have hw_out := walk_stay_outside_closed hCclosed p₂.reverse hmem₂' hb' w
      (SimpleGraph.Walk.end_mem_support p₂.reverse)
    exact (Finset.mem_sdiff.mp hw_out).2 hwC
  have hcw : c ≠ w := (Finset.mem_erase.mp (hCsub hwC)).1.symm
  have hc_in_tail : c ∈ p₂.support.tail := by
    have hcons : p₂.support = w :: p₂.support.tail := (SimpleGraph.Walk.cons_tail_support p₂).symm
    rw [hcons, List.mem_cons] at hc_in_p₂
    rcases hc_in_p₂ with rfl | htail
    · exact absurd rfl hcw
    · exact htail
  have hnodup : (p₁.support ++ p₂.support.tail).Nodup := by
    rw [← SimpleGraph.Walk.support_append, SimpleGraph.Walk.take_spec p hw]
    exact hp_path.support_nodup
  exact (List.nodup_append.mp hnodup).2.2 c hc_in_p₁ c hc_in_tail rfl

/-- If `B` is 2-connected and `(c, C)` is a cut-component of `B.erase v₀`, then `v₀` has a
neighbor inside `C`. -/
lemma exists_adj_in_cutComp {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {B C : Finset V} {v₀ c : V}
    (h2conn : ∀ u ∈ B, ∀ a ∈ B.erase u, ∀ b ∈ B.erase u, ReachIn G (B.erase u) a b)
    (hcc : IsCutComp G (B.erase v₀) c C) :
    ∃ x ∈ C, G.Adj x v₀ := by
  rcases hcc with ⟨hcH, hCsub, ⟨a, haC⟩, ⟨b, hb_rem⟩, _, hCclosed⟩
  have hcB : c ∈ B := Finset.mem_of_mem_erase hcH
  have ha_er : a ∈ B.erase c := by
    have h1 := Finset.mem_erase.mp (hCsub haC)
    exact Finset.mem_erase.mpr ⟨h1.1, Finset.mem_of_mem_erase h1.2⟩
  have hb_er : b ∈ B.erase c := by
    have h1 := Finset.mem_erase.mp (Finset.mem_sdiff.mp hb_rem).1
    exact Finset.mem_erase.mpr ⟨h1.1, Finset.mem_of_mem_erase h1.2⟩
  have hb_notC : b ∉ C := (Finset.mem_sdiff.mp hb_rem).2
  obtain ⟨p, hp⟩ := h2conn c hcB a ha_er b hb_er
  obtain ⟨x, hxC, w, hw_diff, hxw⟩ := exists_crossing_edge p hp haC hb_notC
  have hwBc : w ∈ B.erase c := (Finset.mem_sdiff.mp hw_diff).1
  have hw_notC : w ∉ C := (Finset.mem_sdiff.mp hw_diff).2
  have hw_eq : w = v₀ := by
    by_contra hw_ne
    have hwHc : w ∈ (B.erase v₀).erase c :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwBc).1,
        Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_of_mem_erase hwBc⟩⟩
    exact hw_notC (hCclosed x hxC w hwHc hxw)
  exact ⟨x, hxC, hw_eq ▸ hxw⟩

/-- Lovász's cherry lemma: every 2-connected non-complete vertex subset `B` containing a vertex
`v₀` of degree at least `3` has an induced cherry `x — z — y` (`x ≠ y`, `¬ G.Adj x y`,
`G.Adj x z`, `G.Adj y z`) whose deletion leaves `(B.erase x).erase y` connected to `z`. -/
lemma exists_good_cherry {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {v₀ : V}
    (hv₀ : v₀ ∈ B)
    (hdeg₀ : 3 ≤ (B.filter (G.Adj v₀)).card)
    (h2conn : ∀ u ∈ B, ∀ a ∈ B.erase u, ∀ b ∈ B.erase u, ReachIn G (B.erase u) a b)
    (hnot_clique : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ¬ G.Adj a b) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B,
      x ≠ y ∧ ¬ G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
      ∀ w ∈ (B.erase x).erase y, ReachIn G ((B.erase x).erase y) w z := by
  classical
  let H : Finset V := B.erase v₀
  have hH_conn : ∀ a ∈ H, ∀ b ∈ H, ReachIn G H a b := h2conn v₀ hv₀
  -- Case 1: `v₀` is universal in `B`.
  by_cases huniv : ∀ w ∈ H, G.Adj v₀ w
  · obtain ⟨a, haB, b, hbB, hab_ne, hab_nadj⟩ := hnot_clique
    have ha_ne : a ≠ v₀ := by
      intro heq
      subst heq
      exact hab_nadj (huniv b (Finset.mem_erase.mpr ⟨hab_ne.symm, hbB⟩))
    have hb_ne : b ≠ v₀ := by
      intro heq
      subst heq
      exact hab_nadj (huniv a (Finset.mem_erase.mpr ⟨hab_ne, haB⟩)).symm
    have hav₀ : G.Adj a v₀ := (huniv a (Finset.mem_erase.mpr ⟨ha_ne, haB⟩)).symm
    have hbv₀ : G.Adj b v₀ := (huniv b (Finset.mem_erase.mpr ⟨hb_ne, hbB⟩)).symm
    refine ⟨a, haB, b, hbB, v₀, hv₀, hab_ne, hab_nadj, hav₀, hbv₀, ?_⟩
    intro w hw
    have hv₀_in : v₀ ∈ (B.erase a).erase b :=
      Finset.mem_erase.mpr ⟨hb_ne.symm, Finset.mem_erase.mpr ⟨ha_ne.symm, hv₀⟩⟩
    by_cases hwv₀ : w = v₀
    · subst hwv₀
      exact reachIn_refl hw
    · have hwH : w ∈ H :=
        Finset.mem_erase.mpr ⟨hwv₀, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)⟩
      exact reachIn_adj hw hv₀_in (huniv w hwH).symm
  -- Case 2: `v₀` is not universal in `B`, and `H = B.erase v₀` is 2-connected.
  by_cases hH2 : ∀ u ∈ H, ∀ a ∈ H.erase u, ∀ b ∈ H.erase u, ReachIn G (H.erase u) a b
  · push Not at huniv
    obtain ⟨w₀, hw₀H, hw₀_nadj⟩ := huniv
    let U : Finset V := H.filter (G.Adj v₀)
    have hU_nonempty : U.Nonempty := by
      have hpos : (B.filter (G.Adj v₀)).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u₀, hu₀⟩ := hpos
      have hu₀B : u₀ ∈ B := (Finset.mem_filter.mp hu₀).1
      have hv₀u₀ : G.Adj v₀ u₀ := (Finset.mem_filter.mp hu₀).2
      exact ⟨u₀, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨(G.ne_of_adj hv₀u₀).symm, hu₀B⟩, hv₀u₀⟩⟩
    obtain ⟨u₀, hu₀U⟩ := hU_nonempty
    have hu₀H : u₀ ∈ H := (Finset.mem_filter.mp hu₀U).1
    have hw₀_notU : w₀ ∉ U := fun h => hw₀_nadj (Finset.mem_filter.mp h).2
    obtain ⟨p, hp⟩ := hH_conn u₀ hu₀H w₀ hw₀H
    obtain ⟨z, hzU, y, hy_diff, hzy⟩ := exists_crossing_edge p hp hu₀U hw₀_notU
    have hzH : z ∈ H := (Finset.mem_filter.mp hzU).1
    have hv₀z : G.Adj v₀ z := (Finset.mem_filter.mp hzU).2
    have hyH : y ∈ H := (Finset.mem_sdiff.mp hy_diff).1
    have hy_notU : y ∉ U := (Finset.mem_sdiff.mp hy_diff).2
    have hv₀y_ne : v₀ ≠ y := (Finset.mem_erase.mp hyH).1.symm
    have hv₀y_nadj : ¬ G.Adj v₀ y := fun h => hy_notU (Finset.mem_filter.mpr ⟨hyH, h⟩)
    have hz_er : z ∈ H.erase y := Finset.mem_erase.mpr ⟨G.ne_of_adj hzy, hzH⟩
    refine ⟨v₀, hv₀, y, Finset.mem_of_mem_erase hyH, z, Finset.mem_of_mem_erase hzH,
      hv₀y_ne, hv₀y_nadj, hv₀z, hzy.symm, ?_⟩
    intro w hw
    exact hH2 y hyH w hw z hz_er
  -- Case 3: `H = B.erase v₀` has a cut-vertex; construct two disjoint minimal cut-components.
  push Not at hH2
  obtain ⟨c₁, C₁, hcc₁, -, hmin₁⟩ :=
    exists_min_cutComp_subset (D := H) (by
      obtain ⟨c, C, hcc⟩ := exists_cutComp_of_cut hH2
      exact ⟨c, C, hcc, hcc.2.1.trans (Finset.erase_subset c H)⟩)
  let D₂ : Finset V := H \ insert c₁ C₁
  have hex₂ : ∃ c C, IsCutComp G H c C ∧ C ⊆ D₂ := by
    rcases hcc₁ with ⟨hc₁H, hC₁sub, ⟨a₁, ha₁C₁⟩, ⟨b₀, hb₀_rem⟩, _, hC₁closed⟩
    let D : Finset V := (H.erase c₁).filter (fun w => ReachIn G (H.erase c₁) b₀ w)
    have hD_sub : D ⊆ D₂ := by
      intro w hw
      have hw_er : w ∈ H.erase c₁ := (Finset.mem_filter.mp hw).1
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
      have hw_out := walk_stay_outside_closed hC₁closed p hp hb₀_rem w
        (SimpleGraph.Walk.end_mem_support p)
      have hwc₁ : w ≠ c₁ := (Finset.mem_erase.mp hw_er).1
      have hwH : w ∈ H := Finset.mem_of_mem_erase hw_er
      have hw_notC₁ : w ∉ C₁ := (Finset.mem_sdiff.mp hw_out).2
      refine Finset.mem_sdiff.mpr ⟨hwH, ?_⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨hwc₁, hw_notC₁⟩
    refine ⟨c₁, D, ⟨hc₁H, Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩, hD_sub⟩
    · have hb₀_er : b₀ ∈ H.erase c₁ := (Finset.mem_sdiff.mp hb₀_rem).1
      exact ⟨b₀, Finset.mem_filter.mpr ⟨hb₀_er, reachIn_refl hb₀_er⟩⟩
    · refine ⟨a₁, Finset.mem_sdiff.mpr ⟨hC₁sub ha₁C₁, fun ha₁D => ?_⟩⟩
      exact (Finset.mem_sdiff.mp (hD_sub ha₁D)).2 (Finset.mem_insert_of_mem ha₁C₁)
    · intro u hu w hw
      have hbu : ReachIn G (H.erase c₁) b₀ u := (Finset.mem_filter.mp hu).2
      have hbw : ReachIn G (H.erase c₁) b₀ w := (Finset.mem_filter.mp hw).2
      obtain ⟨p, hp⟩ := reachIn_trans (reachIn_symm hbu) hbw
      refine ⟨p, fun z hz => Finset.mem_filter.mpr ⟨hp z hz, ?_⟩⟩
      exact reachIn_trans hbu ⟨p.takeUntil z hz, fun t ht =>
        hp t (SimpleGraph.Walk.support_takeUntil_subset_support p hz ht)⟩
    · intro u hu w hw huw
      have hbu : ReachIn G (H.erase c₁) b₀ u := (Finset.mem_filter.mp hu).2
      have hu_er : u ∈ H.erase c₁ := (Finset.mem_filter.mp hu).1
      exact Finset.mem_filter.mpr ⟨hw, reachIn_trans hbu (reachIn_adj hu_er hw huw)⟩
  obtain ⟨c₂, C₂, hcc₂, hC₂D₂, hmin₂⟩ := exists_min_cutComp_subset hex₂
  have hc₁H : c₁ ∈ H := hcc₁.1
  have hC₁sub : C₁ ⊆ H.erase c₁ := hcc₁.2.1
  have hC₁closed : ∀ a ∈ C₁, ∀ b ∈ H.erase c₁, G.Adj a b → b ∈ C₁ := hcc₁.2.2.2.2.2
  have hc₂H : c₂ ∈ H := hcc₂.1
  have hC₂sub : C₂ ⊆ H.erase c₂ := hcc₂.2.1
  have hC₂closed : ∀ a ∈ C₂, ∀ b ∈ H.erase c₂, G.Adj a b → b ∈ C₂ := hcc₂.2.2.2.2.2
  -- `c₂` cannot belong to `C₁`, because `c₂` has a neighbor inside `C₂ ⊆ H \ insert c₁ C₁`.
  have hc₂_notC₁ : c₂ ∉ C₁ := by
    intro hc₂C₁
    obtain ⟨b₂, hb₂C₂⟩ := hcc₂.2.2.1
    have hb₂H : b₂ ∈ H := Finset.mem_of_mem_erase (hC₂sub hb₂C₂)
    have hb₂_ne : b₂ ≠ c₂ := (Finset.mem_erase.mp (hC₂sub hb₂C₂)).1
    obtain ⟨p, hp⟩ := hH_conn b₂ hb₂H c₂ hc₂H
    obtain ⟨u₂, _, hu₂c₂, q, hq⟩ := exists_adj_walk_avoiding p hp hb₂_ne
    have hu₂C₂ : u₂ ∈ C₂ :=
      walk_stay_in_closed hC₂closed q hq hb₂C₂ u₂ (SimpleGraph.Walk.end_mem_support q)
    have hu₂D₂ : u₂ ∈ H \ insert c₁ C₁ := hC₂D₂ hu₂C₂
    have hu₂_not_ins : u₂ ∉ insert c₁ C₁ := (Finset.mem_sdiff.mp hu₂D₂).2
    have hu₂_ne_c₁ : u₂ ≠ c₁ := fun heq => hu₂_not_ins (heq ▸ Finset.mem_insert_self c₁ C₁)
    have hu₂_er₁ : u₂ ∈ H.erase c₁ :=
      Finset.mem_erase.mpr ⟨hu₂_ne_c₁, (Finset.mem_sdiff.mp hu₂D₂).1⟩
    exact hu₂_not_ins (Finset.mem_insert_of_mem (hC₁closed c₂ hc₂C₁ u₂ hu₂_er₁ hu₂c₂.symm))
  -- Find neighbors `x ∈ C₁` and `y ∈ C₂` of `v₀`.
  obtain ⟨x, hxC₁, hxv₀⟩ := exists_adj_in_cutComp h2conn hcc₁
  obtain ⟨y, hyC₂, hyv₀⟩ := exists_adj_in_cutComp h2conn hcc₂
  have hyD₂ : y ∈ H \ insert c₁ C₁ := hC₂D₂ hyC₂
  have hy_not_ins : y ∉ insert c₁ C₁ := (Finset.mem_sdiff.mp hyD₂).2
  have hy_notC₁ : y ∉ C₁ := fun h => hy_not_ins (Finset.mem_insert_of_mem h)
  have hy_ne_c₁ : y ≠ c₁ := fun h => hy_not_ins (h ▸ Finset.mem_insert_self c₁ C₁)
  have hxy_ne : x ≠ y := fun h => hy_notC₁ (h ▸ hxC₁)
  have hxy_nadj : ¬ G.Adj x y := by
    intro hxy
    have hy_er₁ : y ∈ H.erase c₁ := Finset.mem_erase.mpr ⟨hy_ne_c₁, (Finset.mem_sdiff.mp hyD₂).1⟩
    exact hy_notC₁ (hC₁closed x hxC₁ y hy_er₁ hxy)
  have hxH : x ∈ H := Finset.mem_of_mem_erase (hC₁sub hxC₁)
  have hyH : y ∈ H := Finset.mem_of_mem_erase (hC₂sub hyC₂)
  let H'' : Finset V := (H.erase x).erase y
  -- Any two vertices in `H \ (C₁ ∪ C₂)` are joined by a simple path staying inside `H''`.
  have hreach_core : ∀ a ∈ H, a ∉ C₁ → a ∉ C₂ → ∀ b ∈ H, b ∉ C₁ → b ∉ C₂ →
      ReachIn G H'' a b := by
    intro a haH ha₁ ha₂ b hbH hb₁ hb₂
    obtain ⟨p, hp⟩ := hH_conn a haH b hbH
    let q : G.Walk a b := p.toPath.val
    have hq_path : q.IsPath := p.toPath.property
    have hq_H : ∀ w ∈ q.support, w ∈ H := fun w hw =>
      hp w (SimpleGraph.Walk.support_toPath_subset_support p hw)
    have hq_not₁ : ∀ w ∈ q.support, w ∉ C₁ :=
      path_avoid_cutComp hcc₁ (Finset.mem_sdiff.mpr ⟨haH, ha₁⟩)
        (Finset.mem_sdiff.mpr ⟨hbH, hb₁⟩) q hq_path hq_H
    have hq_not₂ : ∀ w ∈ q.support, w ∉ C₂ :=
      path_avoid_cutComp hcc₂ (Finset.mem_sdiff.mpr ⟨haH, ha₂⟩)
        (Finset.mem_sdiff.mpr ⟨hbH, hb₂⟩) q hq_path hq_H
    refine ⟨q, fun w hw => Finset.mem_erase.mpr
      ⟨fun heq => hq_not₂ w hw (heq ▸ hyC₂),
        Finset.mem_erase.mpr ⟨fun heq => hq_not₁ w hw (heq ▸ hxC₁), hq_H w hw⟩⟩⟩
  have hc₁_notC₁ : c₁ ∉ C₁ := fun h => (Finset.mem_erase.mp (hC₁sub h)).1 rfl
  have hc₁_notC₂ : c₁ ∉ C₂ := fun h =>
    (Finset.mem_sdiff.mp (hC₂D₂ h)).2 (Finset.mem_insert_self c₁ C₁)
  have hc₂_notC₂ : c₂ ∉ C₂ := fun h => (Finset.mem_erase.mp (hC₂sub h)).1 rfl
  -- Every vertex in `H''` reaches `c₁` inside `H''`.
  have hH''_to_c₁ : ∀ w ∈ H'', ReachIn G H'' w c₁ := by
    intro w hw
    have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
    have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
    have hwH : w ∈ H := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
    by_cases hwC₁ : w ∈ C₁
    · have hw_in : w ∈ (insert c₁ C₁).erase x :=
        Finset.mem_erase.mpr ⟨hwx, Finset.mem_insert_of_mem hwC₁⟩
      have hreach := reachIn_erase_of_min_cutComp_subset hcc₁
        (hC₁sub.trans (Finset.erase_subset c₁ H))
        (fun c' C' hcc' _ => hmin₁ c' C' hcc' (hcc'.2.1.trans (Finset.erase_subset c' H)))
        hxC₁ w hw_in
      refine reachIn_mono ?_ hreach
      intro u hu
      have hux : u ≠ x := (Finset.mem_erase.mp hu).1
      have hu_ins : u ∈ insert c₁ C₁ := Finset.mem_of_mem_erase hu
      have huy : u ≠ y := fun heq => hy_not_ins (heq ▸ hu_ins)
      have huH : u ∈ H := by
        rcases Finset.mem_insert.mp hu_ins with rfl | huC₁
        · exact hc₁H
        · exact Finset.mem_of_mem_erase (hC₁sub huC₁)
      exact Finset.mem_erase.mpr ⟨huy, Finset.mem_erase.mpr ⟨hux, huH⟩⟩
    · by_cases hwC₂ : w ∈ C₂
      · have hw_in : w ∈ (insert c₂ C₂).erase y :=
          Finset.mem_erase.mpr ⟨hwy, Finset.mem_insert_of_mem hwC₂⟩
        have hreach := reachIn_erase_of_min_cutComp_subset hcc₂ hC₂D₂ hmin₂ hyC₂ w hw_in
        have hsub₂ : (insert c₂ C₂).erase y ⊆ H'' := by
          intro u hu
          have huy : u ≠ y := (Finset.mem_erase.mp hu).1
          have hu_ins : u ∈ insert c₂ C₂ := Finset.mem_of_mem_erase hu
          have hux : u ≠ x := by
            intro heq
            subst heq
            rcases Finset.mem_insert.mp hu_ins with rfl | hxC₂
            · exact hc₂_notC₁ hxC₁
            · exact (Finset.mem_sdiff.mp (hC₂D₂ hxC₂)).2 (Finset.mem_insert_of_mem hxC₁)
          have huH : u ∈ H := by
            rcases Finset.mem_insert.mp hu_ins with rfl | huC₂
            · exact hc₂H
            · exact Finset.mem_of_mem_erase (hC₂sub huC₂)
          exact Finset.mem_erase.mpr ⟨huy, Finset.mem_erase.mpr ⟨hux, huH⟩⟩
        exact reachIn_trans (reachIn_mono hsub₂ hreach)
          (hreach_core c₂ hc₂H hc₂_notC₁ hc₂_notC₂ c₁ hc₁H hc₁_notC₁ hc₁_notC₂)
      · exact hreach_core w hwH hwC₁ hwC₂ c₁ hc₁H hc₁_notC₁ hc₁_notC₂
  -- Because `deg_B(v₀) ≥ 3`, `v₀` has at least one neighbor `u₀ ∈ H''`.
  have hex_u₀ : ∃ u₀ ∈ H'', G.Adj u₀ v₀ := by
    have hcov : B.filter (G.Adj v₀) ⊆ insert x (insert y (H''.filter (G.Adj v₀))) := by
      intro u hu
      have huB : u ∈ B := (Finset.mem_filter.mp hu).1
      have hv₀u : G.Adj v₀ u := (Finset.mem_filter.mp hu).2
      have huv₀ : u ≠ v₀ := (G.ne_of_adj hv₀u).symm
      by_cases hux : u = x
      · subst hux
        exact Finset.mem_insert_self u _
      · by_cases huy : u = y
        · subst huy
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self u _)
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨huy, Finset.mem_erase.mpr ⟨hux,
              Finset.mem_erase.mpr ⟨huv₀, huB⟩⟩⟩, hv₀u⟩
    have hcard_le : (B.filter (G.Adj v₀)).card ≤ (H''.filter (G.Adj v₀)).card + 2 :=
      le_trans (Finset.card_le_card hcov)
        (le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
    have hpos : (H''.filter (G.Adj v₀)).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u₀, hu₀⟩ := hpos
    exact ⟨u₀, (Finset.mem_filter.mp hu₀).1, (Finset.mem_filter.mp hu₀).2.symm⟩
  obtain ⟨u₀, hu₀H'', hu₀v₀⟩ := hex_u₀
  refine ⟨x, Finset.mem_of_mem_erase hxH, y, Finset.mem_of_mem_erase hyH, v₀, hv₀,
    hxy_ne, hxy_nadj, hxv₀, hyv₀, ?_⟩
  have hH''_sub : H'' ⊆ (B.erase x).erase y :=
    Finset.erase_subset_erase y (Finset.erase_subset_erase x (Finset.erase_subset v₀ B))
  have hv₀_in : v₀ ∈ (B.erase x).erase y :=
    Finset.mem_erase.mpr ⟨(G.ne_of_adj hyv₀).symm,
      Finset.mem_erase.mpr ⟨(G.ne_of_adj hxv₀).symm, hv₀⟩⟩
  intro w hw
  by_cases hwv₀ : w = v₀
  · subst hwv₀
    exact reachIn_refl hw
  · have hwH'' : w ∈ H'' := by
      have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
      have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
      have hwB : w ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
      exact Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, Finset.mem_erase.mpr ⟨hwv₀, hwB⟩⟩⟩
    have hwu₀ : ReachIn G H'' w u₀ :=
      reachIn_trans (hH''_to_c₁ w hwH'') (reachIn_symm (hH''_to_c₁ u₀ hu₀H''))
    exact reachIn_trans (reachIn_mono hH''_sub hwu₀)
      (reachIn_adj (hH''_sub hu₀H'') hv₀_in hu₀v₀)

/-- 2-connected degree-choosability: every 2-connected non-complete vertex subset `B` containing a
vertex of degree at least `3` admits a proper `L`-coloring whenever `deg_B(v) ≤ (L v).card` for
every `v ∈ B`. -/
lemma listColorable_of_twoConnected {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B : Finset V} {L : V → Finset ℕ} {v₀ : V}
    (hv₀ : v₀ ∈ B)
    (hdeg₀ : 3 ≤ (B.filter (G.Adj v₀)).card)
    (hle : ∀ v ∈ B, (B.filter (G.Adj v)).card ≤ (L v).card)
    (h2conn : ∀ u ∈ B, ∀ a ∈ B.erase u, ∀ b ∈ B.erase u, ReachIn G (B.erase u) a b)
    (hnot_clique : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ¬ G.Adj a b) :
    ∃ col : V → ℕ, (∀ v ∈ B, col v ∈ L v) ∧
      (∀ x ∈ B, ∀ y ∈ B, G.Adj x y → col x ≠ col y) := by
  -- First check whether `L` differs across some edge of `B`.
  by_cases hconst : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → L u = L v
  · -- Constant lists on `B`: first show `B` is connected (since `B.card ≥ 4`).
    have hB_card : 4 ≤ B.card := by
      have hsub : B.filter (G.Adj v₀) ⊆ B.erase v₀ := by
        intro u hu
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hu).2).symm,
          (Finset.mem_filter.mp hu).1⟩
      have h1 : (B.filter (G.Adj v₀)).card ≤ (B.erase v₀).card := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv₀] at h1
      omega
    have hB_conn : ∀ a ∈ B, ∀ b ∈ B, ReachIn G B a b := by
      intro a ha b hb
      have hpos : ((B.erase a).erase b).Nonempty := by
        apply Finset.card_pos.mp
        have h1 : (B.erase a).card = B.card - 1 := Finset.card_erase_of_mem ha
        have h2 : (B.erase a).card - 1 ≤ ((B.erase a).erase b).card := by
          by_cases hba : b ∈ B.erase a
          · rw [Finset.card_erase_of_mem hba]
          · rw [Finset.erase_eq_of_notMem hba]
            omega
        omega
      obtain ⟨u, hu⟩ := hpos
      have hub : u ≠ b := (Finset.mem_erase.mp hu).1
      have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
      have huB : u ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
      exact reachIn_mono (Finset.erase_subset u B)
        (h2conn u huB a (Finset.mem_erase.mpr ⟨hua.symm, ha⟩)
          b (Finset.mem_erase.mpr ⟨hub.symm, hb⟩))
    have hL_const : ∀ v ∈ B, L v = L v₀ := by
      intro v hv
      obtain ⟨p, hp⟩ := hB_conn v hv v₀ hv₀
      exact list_const_of_reachIn hconst p hp
    have hL₀_ne : (L v₀).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (by omega) (le_trans hdeg₀ (hle v₀ hv₀)))
    obtain ⟨α, hα₀⟩ := hL₀_ne
    obtain ⟨x, hx, y, hy, z, hz, hxy_ne, hxy_nadj, hxz, hyz, hcherry⟩ :=
      exists_good_cherry hv₀ hdeg₀ h2conn hnot_clique
    exact listColorable_subset_of_cherry hx hy hz hxy_ne hxy_nadj hxz hyz hle hcherry
      (hL_const x hx ▸ hα₀) (hL_const y hy ▸ hα₀)
  · -- Unequal lists along an edge `u ~ v` in the 2-connected set `B`.
    push Not at hconst
    obtain ⟨u, hu, v, hv, huv, hLne⟩ := hconst
    by_cases hsub : L u ⊆ L v
    · have hex : ∃ α ∈ L v, α ∉ L u := by
        by_contra hsub'
        push Not at hsub'
        exact hLne (Finset.Subset.antisymm hsub hsub')
      obtain ⟨α, hαv, hαu⟩ := hex
      have hu_er : u ∈ B.erase v := Finset.mem_erase.mpr ⟨G.ne_of_adj huv, hu⟩
      exact listColorable_subset_of_unequal_adj hv hu huv.symm hle
        (fun x hx => h2conn v hv x hx u hu_er) hαv hαu
    · rw [Finset.not_subset] at hsub
      obtain ⟨α, hαu, hαv⟩ := hsub
      have hv_er : v ∈ B.erase u := Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, hv⟩
      exact listColorable_subset_of_unequal_adj hu hv huv hle
        (fun x hx => h2conn u hu x hx v hv_er) hαu hαv

/-- Cut-vertex case: if `S` is connected, `3 ≤ deg_S(v) ≤ (L v).card` for all `v ∈ S`, `S` is
`K_4`-free, and `S` has a cut-vertex, then `S` admits a proper `L`-coloring. -/
lemma listColorable_of_cutVertex {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {L : V → Finset ℕ}
    (hconn : ∀ u ∈ S, ∀ v ∈ S, ReachIn G S u v)
    (hmin_deg : ∀ v ∈ S, 3 ≤ (S.filter (G.Adj v)).card)
    (hle : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ (L v).card)
    (hnoK4 : ∀ K : Finset V, K ⊆ S → G.IsClique (K : Set V) → K.card ≤ 3)
    (hcut : ∃ c ∈ S, ∃ a ∈ S.erase c, ∃ b ∈ S.erase c, ¬ ReachIn G (S.erase c) a b) :
    ∃ col : V → ℕ, (∀ v ∈ S, col v ∈ L v) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → col x ≠ col y) := by
  obtain ⟨c, C, hcc, -, hmin⟩ :=
    exists_min_cutComp_subset (D := S) (by
      obtain ⟨c, C, hcc⟩ := exists_cutComp_of_cut hcut
      exact ⟨c, C, hcc, hcc.2.1.trans (Finset.erase_subset c S)⟩)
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
  -- No edge between `C` and `S'`.
  have hno_edge : ∀ a ∈ C, ∀ b ∈ S', ¬ G.Adj a b := by
    intro a ha b hb hab
    rw [hS'_eq] at hb
    exact (Finset.mem_sdiff.mp hb).2 (hCclosed a ha b (Finset.mem_sdiff.mp hb).1 hab)
  -- Every vertex in `C` retains all its `S`-neighbors inside `B`.
  have hdeg_C_eq : ∀ v ∈ C, B.filter (G.Adj v) = S.filter (G.Adj v) := by
    intro v hv
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hwB, hvw⟩
      exact ⟨hBsub hwB, hvw⟩
    · rintro ⟨hwS, hvw⟩
      refine ⟨?_, hvw⟩
      by_contra hw_not_B
      exact hno_edge v hv w (Finset.mem_sdiff.mpr ⟨hwS, hw_not_B⟩) hvw
  -- Every vertex in `S'` can reach a neighbor of `c` inside `S'`.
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
  -- Color `S'` first via strict-surplus greedy coloring.
  obtain ⟨c_out, hc_out_mem, hc_out_adj⟩ :
      ∃ col : V → ℕ, (∀ v ∈ S', col v ∈ L v) ∧
        (∀ x ∈ S', ∀ y ∈ S', G.Adj x y → col x ≠ col y) := by
    apply listColorable_subset_of_strict_surplus S'.card S' rfl
    · intro v hv
      have hsub : S'.filter (G.Adj v) ⊆ S.filter (G.Adj v) :=
        Finset.filter_subset_filter _ hS'_sub
      exact le_trans (Finset.card_le_card hsub) (hle v (hS'_sub hv))
    · intro y hy
      obtain ⟨z, hz, hzc, hyz⟩ := hreach_S' y hy
      refine ⟨z, hz, hyz, ?_⟩
      have hssub : S'.filter (G.Adj z) ⊂ S.filter (G.Adj z) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset_filter _ hS'_sub, fun heq => ?_⟩
        have hc_in : c ∈ S.filter (G.Adj z) := Finset.mem_filter.mpr ⟨hcS, hzc⟩
        rw [← heq] at hc_in
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc_in).1).2 (Finset.mem_insert_self c C)
      exact lt_of_lt_of_le (Finset.card_lt_card hssub) (hle z (hS'_sub hz))
  -- Reduced list assignment `L_B` on `B`.
  have hdeg_c_sum : (B.filter (G.Adj c)).card + (S'.filter (G.Adj c)).card =
      (S.filter (G.Adj c)).card := by
    rw [← Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ← Finset.filter_union, hunion]
  let forb : Finset ℕ := (S'.filter (G.Adj c)).image c_out
  let L_B : V → Finset ℕ := fun v => if v = c then L c \ forb else L v
  have hLB_le : ∀ v ∈ B, (B.filter (G.Adj v)).card ≤ (L_B v).card := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvC
    · simp only [L_B, if_pos rfl]
      have hcov : L v ⊆ (L v \ forb) ∪ forb := by
        intro a ha
        by_cases h : a ∈ forb
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, h⟩)
      have hcard_cov : (L v).card ≤ (L v \ forb).card + forb.card :=
        le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
      have hforb_le : forb.card ≤ (S'.filter (G.Adj v)).card := Finset.card_image_le
      have hLc : (S.filter (G.Adj v)).card ≤ (L v).card := hle v hcS
      omega
    · have hvc : v ≠ c := (Finset.mem_erase.mp (hCsub hvC)).1
      simp only [L_B, if_neg hvc, hdeg_C_eq v hvC]
      exact hle v (Finset.mem_of_mem_erase (hCsub hvC))
  -- Verify `B` is 2-connected.
  have hB_2conn : ∀ u ∈ B, ∀ a ∈ B.erase u, ∀ b ∈ B.erase u, ReachIn G (B.erase u) a b := by
    intro u hu a ha b hb
    rcases Finset.mem_insert.mp hu with rfl | huC
    · have hBc : B.erase u = C := by
        have hc_notC : u ∉ C := fun h => (Finset.mem_erase.mp (hCsub h)).1 rfl
        exact Finset.erase_insert hc_notC
      rw [hBc] at ha hb ⊢
      exact hCconn a ha b hb
    · have hcc_full : IsCutComp G S c C :=
        ⟨hcS, hCsub, ⟨x₀, hx₀C⟩, ⟨y₀, hy₀S'⟩, hCconn, hCclosed⟩
      have hreach := reachIn_erase_of_min_cutComp_subset hcc_full
        (hCsub.trans (Finset.erase_subset c S))
        (fun c' C' hcc' _ => hmin c' C' hcc' (hcc'.2.1.trans (Finset.erase_subset c' S))) huC
      exact reachIn_trans (hreach a ha) (reachIn_symm (hreach b hb))
  -- Verify `x₀ ∈ B` has degree at least `3` inside `B`, and `B` is not a clique.
  have hx₀B : x₀ ∈ B := Finset.mem_insert_of_mem hx₀C
  have hdeg_x₀ : 3 ≤ (B.filter (G.Adj x₀)).card := by
    rw [hdeg_C_eq x₀ hx₀C]
    exact hmin_deg x₀ (Finset.mem_of_mem_erase (hCsub hx₀C))
  have hB_not_clique : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra hclq
    push Not at hclq
    have hB_clq : G.IsClique (B : Set V) := fun a ha b hb hab => hclq a ha b hb hab
    have hB_le3 : B.card ≤ 3 := hnoK4 B hBsub hB_clq
    have hsub : B.filter (G.Adj x₀) ⊆ B.erase x₀ := fun u hu =>
      Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hu).2).symm,
        (Finset.mem_filter.mp hu).1⟩
    have h1 : (B.filter (G.Adj x₀)).card ≤ (B.erase x₀).card := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx₀B] at h1
    omega
  -- Color `(B, L_B)` by 2-connected degree-choosability and combine with `c_out`.
  obtain ⟨c_B, hc_B_mem, hc_B_adj⟩ :=
    listColorable_of_twoConnected hx₀B hdeg_x₀ hLB_le hB_2conn hB_not_clique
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

end LocalReedH1

open OMA.R_arxiv_1911_02672_R1 LocalReedH1 in
theorem OMA.solution : OMA.R_arxiv_1911_02672_R1.H1 := by
  intro V _ G _ L hconn hmax hreed
  classical
  let S : Finset V := Finset.univ
  have hdeg_univ : ∀ v : V, (S.filter (G.Adj v)).card = G.degree v := by
    intro v
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [S, SimpleGraph.mem_neighborFinset]
  have hS_conn : ∀ u ∈ S, ∀ v ∈ S, ReachIn G S u v := by
    intro u _ v _
    obtain ⟨p⟩ := hconn.preconnected u v
    exact ⟨p, fun _ _ => Finset.mem_univ _⟩
  -- Step 1: Under `G.maxDegree ≤ 4`, every vertex satisfies `G.degree v ≤ (L v).card`.
  have hdeg_le_L : ∀ v : V, G.degree v ≤ (L v).card := by
    intro v
    have hdv : G.degree v ≤ 4 := le_trans (G.degree_le_maxDegree v) hmax
    have hr := hreed v
    rw [natCeil_reed_eq] at hr
    by_cases h0 : G.degree v = 0
    · omega
    · have h2 := two_le_localOmega_of_degree_pos (G := G) (v := v) (by omega)
      omega
  have hS_le : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ (L v).card := fun v _ => by
    rw [hdeg_univ v]
    exact hdeg_le_L v
  -- Step 2: If some vertex `r` has strict surplus `G.degree r < (L r).card`, color greedily.
  by_cases hsurp : ∃ r : V, G.degree r < (L r).card
  · obtain ⟨r, hr⟩ := hsurp
    obtain ⟨col, hcol_mem, hcol_adj⟩ :=
      listColorable_subset_of_strict_surplus S.card S rfl hS_le
        (fun x hx => ⟨r, Finset.mem_univ r, hS_conn x hx r (Finset.mem_univ r), by
          rw [hdeg_univ r]; exact hr⟩)
    exact ⟨col, fun v => hcol_mem v (Finset.mem_univ v),
      fun u v huv => hcol_adj u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩
  -- Step 3: Otherwise every vertex has `3 ≤ d(v) ≤ 4` and `ω(v) ≤ 3`, so `G` is `K_4`-free.
  push Not at hsurp
  have hmin_deg : ∀ v : V, 3 ≤ G.degree v := by
    intro v
    by_contra hlt
    have hlt_L := degree_lt_list_of_degree_le_two (by omega) (hreed v)
    have hle_L := hsurp v
    omega
  have homega_le3 : ∀ v : V, OMA.S_arxiv_1911_02672.localOmega G v ≤ 3 := by
    intro v
    have hdv_le : G.degree v ≤ 4 := le_trans (G.degree_le_maxDegree v) hmax
    have hdv_ge : 3 ≤ G.degree v := hmin_deg v
    have hr := hreed v
    rw [natCeil_reed_eq] at hr
    have hle_L := hsurp v
    omega
  have hnoK4 : ∀ K : Finset V, K ⊆ S → G.IsClique (K : Set V) → K.card ≤ 3 := by
    intro K _ hK
    by_contra hgt
    have hne : K.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvK⟩ := hne
    have hle_om := card_le_localOmega hvK hK
    have hom := homega_le3 v
    omega
  -- Step 4: Split on whether `S` has a cut-vertex or is 2-connected.
  obtain ⟨col, hcol_mem, hcol_adj⟩ :
      ∃ col : V → ℕ, (∀ v ∈ S, col v ∈ L v) ∧
        (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → col x ≠ col y) := by
    by_cases hcut : ∃ c ∈ S, ∃ a ∈ S.erase c, ∃ b ∈ S.erase c, ¬ ReachIn G (S.erase c) a b
    · exact listColorable_of_cutVertex hS_conn
        (fun v _ => by rw [hdeg_univ v]; exact hmin_deg v) hS_le hnoK4 hcut
    · push Not at hcut
      obtain ⟨v₀⟩ := hconn.nonempty
      have hv₀S : v₀ ∈ S := Finset.mem_univ v₀
      have hdeg₀ : 3 ≤ (S.filter (G.Adj v₀)).card := by
        rw [hdeg_univ v₀]
        exact hmin_deg v₀
      have hnot_clique : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b := by
        by_contra hclq
        push Not at hclq
        have hS_clq : G.IsClique (S : Set V) := fun a ha b hb hab => hclq a ha b hb hab
        have hS_le3 : S.card ≤ 3 := hnoK4 S Finset.Subset.rfl hS_clq
        have hsub : S.filter (G.Adj v₀) ⊆ S.erase v₀ := fun u hu =>
          Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hu).2).symm,
            (Finset.mem_filter.mp hu).1⟩
        have h1 : (S.filter (G.Adj v₀)).card ≤ (S.erase v₀).card := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv₀S] at h1
        omega
      exact listColorable_of_twoConnected hv₀S hdeg₀ hS_le hcut hnot_clique
  exact ⟨col, fun v => hcol_mem v (Finset.mem_univ v),
    fun u v huv => hcol_adj u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩
