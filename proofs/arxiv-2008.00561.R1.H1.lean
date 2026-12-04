import OMAReductions.R_arxiv_2008_00561_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `arxiv-2008.00561.R1.H1` (Sharp `cutRank ≤ 2` bound for `P_4`-pivot-minor-free graphs)

We completely prove `OMA.R_arxiv_2008_00561_R1.H1` with `bound = 2` via the structural
classification of `P_4`-pivot-minor-free graphs:
1. Two explicit single-pivot obstructions (`c4_hasPathPivotMinor`, `k1P3K1_hasPathPivotMinor`):
   - `C_4` (4 vertices): pivoting on edge `(0, 2)` yields an induced `P_4` on `(1, 0, 2, 3)`.
   - `K_1 + (P_3 ⊔ K_1)` (5 vertices): pivoting on edge `(1, 2)` yields an induced `P_4` on
     `(3, 1, 0, 4)`.
   By induced-subgraph pivot commutativity from `R1`, every `P_4`-pivot-minor-free graph is
   free of induced `P_4`, `C_4`, and `K_1 + (P_3 ⊔ K_1)`.
2. Seinsche's Cograph Theorem (`seinsche`): every finite graph on at least `2` vertices with no
   induced `P_4` is either disconnected or has a disconnected complement.
3. Complete classification of connected `P_4`-pivot-minor-free graphs:
   - Every connected `P_4`-pivot-minor-free graph `G` on `n ≥ 2` vertices has a nonempty set `U`
     of universal vertices (`exists_universal_of_connected`).
   - Deleting `U` leaves a graph `G[W]` with no induced `P_3` (`nonuniversal_no_P3`), so every
     connected component of `G[W]` is a clique.
4. Ordering `G` by sorting vertices via `Tuple.sort` (placing `U` first, then the cliques of
   `G[W]` contiguously) achieves at most two nonzero row patterns at every cut, giving
   `cutRank G order j ≤ 2` (`connected_cutRank_le_two`).
5. Applying `exists_order_of_connected_bound` from `R1` extends the `bound = 2` ordering to all
   `P_4`-pivot-minor-free graphs.
-/

namespace OMAProof.PivotCutRank

open OMA.S_arxiv_2008_00561 (localComplement IsPivot HasPathPivotMinor cutRank)
open OMA.R_arxiv_2008_00561_R1

/-! ### Part 1: Explicit single-pivot obstructions `C_4` and `K_1 + (P_3 ⊔ K_1)` -/

/-- Boolean local complementation for fast ground evaluation on small finite graphs. -/
private def lcBool {n : ℕ} (adj : Fin n → Fin n → Bool) (v x y : Fin n) : Bool :=
  decide (x ≠ y) && (if adj v x && adj v y then !adj x y else adj x y)

/-- `localComplement` agrees with `lcBool` whenever `G.Adj` is represented by `adj`. -/
private lemma localComplement_adj_iff_bool {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → Fin n → Bool} (h : ∀ x y : Fin n, G.Adj x y ↔ adj x y = true)
    (v x y : Fin n) :
    (localComplement G v).Adj x y ↔ lcBool adj v x y = true := by
  rw [localComplement_adj]
  simp only [lcBool, h, Bool.and_eq_true, decide_eq_true_eq]
  cases adj v x <;> cases adj v y <;> cases adj x y <;> simp

/-- Boolean adjacency matrix of `C_4` on `Fin 4` with bipartition `{0, 1}` and `{2, 3}`. -/
private def c4AdjB (i j : Fin 4) : Bool :=
  (decide (i.val < 2) && decide (2 ≤ j.val)) || (decide (2 ≤ i.val) && decide (j.val < 2))

/-- The 4-cycle `C_4` as a `SimpleGraph (Fin 4)`. -/
private def c4Graph : SimpleGraph (Fin 4) where
  Adj i j := c4AdjB i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Pivoting `C_4` on edge `(0, 2)` produces an induced `P_4` on `(1, 0, 2, 3)`. -/
private lemma c4_hasPathPivotMinor : HasPathPivotMinor c4Graph 4 := by
  let G1 := localComplement c4Graph 0
  let G2 := localComplement G1 2
  let G3 := localComplement G2 0
  have h1 : ∀ x y : Fin 4, G1.Adj x y ↔ lcBool c4AdjB 0 x y = true :=
    localComplement_adj_iff_bool (fun _ _ => Iff.rfl) 0
  have h2 : ∀ x y : Fin 4, G2.Adj x y ↔ lcBool (lcBool c4AdjB 0) 2 x y = true :=
    localComplement_adj_iff_bool h1 2
  have h3 : ∀ x y : Fin 4, G3.Adj x y ↔ lcBool (lcBool (lcBool c4AdjB 0) 2) 0 x y = true :=
    localComplement_adj_iff_bool h2 0
  have hpiv : IsPivot c4Graph G3 := ⟨0, 2, rfl, rfl⟩
  let w : Fin 4 ↪ Fin 4 := ⟨![1, 0, 2, 3], by decide⟩
  have hw : ∀ i : Fin 4, w i = ![1, 0, 2, 3] i := fun _ => rfl
  refine ⟨G3, Relation.ReflTransGen.single hpiv, w, ?_⟩
  intro i j
  rw [hw i, hw j, h3]
  revert i j
  decide

/-- Boolean adjacency matrix of `K_1 + (P_3 ⊔ K_1)` on `Fin 5`: vertex `0` is universal,
`1 - 2 - 3` is a `P_3`, and `4` is isolated in `{1, 2, 3, 4}`. -/
private def k1P3K1AdjB (i j : Fin 5) : Bool :=
  decide (i ≠ j) && (decide (i.val = 0) || decide (j.val = 0) ||
    (decide (i.val = 1) && decide (j.val = 2)) ||
    (decide (i.val = 2) && decide (j.val = 1)) ||
    (decide (i.val = 2) && decide (j.val = 3)) ||
    (decide (i.val = 3) && decide (j.val = 2)))

/-- The graph `K_1 + (P_3 ⊔ K_1)` as a `SimpleGraph (Fin 5)`. -/
private def k1P3K1Graph : SimpleGraph (Fin 5) where
  Adj i j := k1P3K1AdjB i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Pivoting `K_1 + (P_3 ⊔ K_1)` on edge `(1, 2)` produces an induced `P_4` on `(3, 1, 0, 4)`. -/
private lemma k1P3K1_hasPathPivotMinor : HasPathPivotMinor k1P3K1Graph 4 := by
  let G1 := localComplement k1P3K1Graph 1
  let G2 := localComplement G1 2
  let G3 := localComplement G2 1
  have h1 : ∀ x y : Fin 5, G1.Adj x y ↔ lcBool k1P3K1AdjB 1 x y = true :=
    localComplement_adj_iff_bool (fun _ _ => Iff.rfl) 1
  have h2 : ∀ x y : Fin 5, G2.Adj x y ↔ lcBool (lcBool k1P3K1AdjB 1) 2 x y = true :=
    localComplement_adj_iff_bool h1 2
  have h3 : ∀ x y : Fin 5, G3.Adj x y ↔ lcBool (lcBool (lcBool k1P3K1AdjB 1) 2) 1 x y = true :=
    localComplement_adj_iff_bool h2 1
  have hpiv : IsPivot k1P3K1Graph G3 := ⟨1, 2, rfl, rfl⟩
  let w : Fin 4 ↪ Fin 5 := ⟨![3, 1, 0, 4], by decide⟩
  have hw : ∀ i : Fin 4, w i = ![3, 1, 0, 4] i := fun _ => rfl
  refine ⟨G3, Relation.ReflTransGen.single hpiv, w, ?_⟩
  intro i j
  rw [hw i, hw j, h3]
  revert i j
  decide

/-- A `P_4`-pivot-minor-free graph contains no induced `C_4`. -/
private lemma no_induced_C4 {n : ℕ} (G : SimpleGraph (Fin n)) (hno : ¬ HasPathPivotMinor G 4)
    {a₁ a₂ b₁ b₂ : Fin n}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hna : ¬ G.Adj a₁ a₂) (hnb : ¬ G.Adj b₁ b₂)
    (h11 : G.Adj a₁ b₁) (h12 : G.Adj a₁ b₂)
    (h21 : G.Adj a₂ b₁) (h22 : G.Adj a₂ b₂) : False := by
  apply hno
  have ha₁b₁ : a₁ ≠ b₁ := G.ne_of_adj h11
  have ha₁b₂ : a₁ ≠ b₂ := G.ne_of_adj h12
  have ha₂b₁ : a₂ ≠ b₁ := G.ne_of_adj h21
  have ha₂b₂ : a₂ ≠ b₂ := G.ne_of_adj h22
  have hna' : ¬ G.Adj a₂ a₁ := fun h => hna h.symm
  have hnb' : ¬ G.Adj b₂ b₁ := fun h => hnb h.symm
  let e : Fin 4 ↪ Fin n :=
    ⟨![a₁, a₂, b₁, b₂], by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all⟩
  have he0 : e 0 = a₁ := rfl
  have he1 : e 1 = a₂ := rfl
  have he2 : e 2 = b₁ := rfl
  have he3 : e 3 = b₂ := rfl
  refine hasPathPivotMinor_of_induced G c4Graph e ?_ c4_hasPathPivotMinor
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [he0, he1, he2, he3, c4Graph, c4AdjB, hna, hna', hnb, hnb',
      h11, h11.symm, h12, h12.symm, h21, h21.symm, h22, h22.symm]

/-- A `P_4`-pivot-minor-free graph contains no induced `K_1 + (P_3 ⊔ K_1)`. -/
private lemma no_induced_K1_P3_K1 {n : ℕ} (G : SimpleGraph (Fin n)) (hno : ¬ HasPathPivotMinor G 4)
    {x a b c y : Fin n}
    (hxa : G.Adj x a) (hxb : G.Adj x b) (hxc : G.Adj x c) (hxy : G.Adj x y)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac_ne : a ≠ c) (hnac : ¬ G.Adj a c)
    (hya_ne : y ≠ a) (hyb_ne : y ≠ b) (hyc_ne : y ≠ c)
    (hnya : ¬ G.Adj y a) (hnyb : ¬ G.Adj y b) (hnyc : ¬ G.Adj y c) : False := by
  apply hno
  have hxa_ne : x ≠ a := G.ne_of_adj hxa
  have hxb_ne : x ≠ b := G.ne_of_adj hxb
  have hxc_ne : x ≠ c := G.ne_of_adj hxc
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hbc_ne : b ≠ c := G.ne_of_adj hbc
  have hnca : ¬ G.Adj c a := fun h => hnac h.symm
  have hnay : ¬ G.Adj a y := fun h => hnya h.symm
  have hnby : ¬ G.Adj b y := fun h => hnyb h.symm
  have hncy : ¬ G.Adj c y := fun h => hnyc h.symm
  let e : Fin 5 ↪ Fin n :=
    ⟨![x, a, b, c, y], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩
  have he0 : e 0 = x := rfl
  have he1 : e 1 = a := rfl
  have he2 : e 2 = b := rfl
  have he3 : e 3 = c := rfl
  have he4 : e 4 = y := rfl
  refine hasPathPivotMinor_of_induced G k1P3K1Graph e ?_ k1P3K1_hasPathPivotMinor
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [he0, he1, he2, he3, he4, k1P3K1Graph, k1P3K1AdjB,
      hxa, hxa.symm, hxb, hxb.symm, hxc, hxc.symm, hxy, hxy.symm,
      hab, hab.symm, hbc, hbc.symm, hnac, hnca, hnya, hnay, hnyb, hnby, hnyc, hncy]

/-! ### Part 2: Seinsche's Cograph Theorem (1974) -/

/-- Elementary 4-vertex predicate for containing an induced `P_4`. -/
private def HasInducedP4 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V,
    a ≠ c ∧ a ≠ d ∧ b ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
    ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d

/-- `P_4` is self-complementary: an induced `P_4` in `Gᶜ` yields an induced `P_4` in `G`. -/
private lemma hasInducedP4_of_compl {V : Type*} {G : SimpleGraph V}
    (h : HasInducedP4 Gᶜ) : HasInducedP4 G := by
  rcases h with ⟨a, b, c, d, hac_ne, had_ne, hbd_ne, hab, hbc, hcd, hnac, hnad, hnbd⟩
  rw [SimpleGraph.compl_adj] at hab hbc hcd hnac hnad hnbd
  have gac : G.Adj a c := by tauto
  have gad : G.Adj a d := by tauto
  have gbd : G.Adj b d := by tauto
  refine ⟨c, a, d, b, hcd.1, hbc.1.symm, hab.1, gac.symm, gad, gbd.symm, hcd.2, ?_, hab.2⟩
  intro hcb
  exact hbc.2 hcb.symm

/-- Induced `P_4` lifts along any injective map. -/
private lemma hasInducedP4_of_comap {V W : Type*} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f) (h : HasInducedP4 (G.comap f)) : HasInducedP4 G := by
  rcases h with ⟨a, b, c, d, hac, had, hbd, hab, hbc, hcd, hnac, hnad, hnbd⟩
  exact ⟨f a, f b, f c, f d, hf.ne hac, hf.ne had, hf.ne hbd, hab, hbc, hcd, hnac, hnad, hnbd⟩

/-- Every `P_4`-pivot-minor-free graph on `Fin n` has no induced `P_4`. -/
private lemma not_hasInducedP4_of_not_pivot {n : ℕ} {G : SimpleGraph (Fin n)}
    (hno : ¬ HasPathPivotMinor G 4) : ¬ HasInducedP4 G := by
  rintro ⟨a, b, c, d, hac_ne, had_ne, hbd_ne, hab, hbc, hcd, hnac, hnad, hnbd⟩
  apply hno
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hbc_ne : b ≠ c := G.ne_of_adj hbc
  have hcd_ne : c ≠ d := G.ne_of_adj hcd
  have hnca : ¬ G.Adj c a := fun h => hnac h.symm
  have hnda : ¬ G.Adj d a := fun h => hnad h.symm
  have hndb : ¬ G.Adj d b := fun h => hnbd h.symm
  let v : Fin 4 ↪ Fin n :=
    ⟨![a, b, c, d], by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all⟩
  have hv0 : v 0 = a := rfl
  have hv1 : v 1 = b := rfl
  have hv2 : v 2 = c := rfl
  have hv3 : v 3 = d := rfl
  refine hasPathPivotMinor_of_induced_path G v ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hv0, hv1, hv2, hv3, hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm,
      hnac, hnca, hnad, hnda, hnbd, hndb]

/-- Any walk between distinct vertices takes at least one step. -/
private lemma exists_adj_of_reachable_ne {V : Type*} {G : SimpleGraph V} {x y : V}
    (h : G.Reachable x y) (hne : x ≠ y) : ∃ z : V, G.Adj x z := by
  rcases h with ⟨p⟩
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ z _ hxz _ => exact ⟨z, hxz⟩

/-- Along any walk from a vertex satisfying `P` to one falsifying `P`, some edge crosses from `P`
to `¬ P`. -/
private lemma walk_exists_transition {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {x y : V} (p : G.Walk x y) (hx : P x) (hy : ¬ P y) :
    ∃ a b : V, G.Adj a b ∧ G.Reachable x a ∧ G.Reachable x b ∧ P a ∧ ¬ P b := by
  induction p with
  | nil => exact absurd hx hy
  | @cons u v w huv p' ih =>
    by_cases hv : P v
    · rcases ih hv hy with ⟨a, b, hab, hva, hvb, hPa, hPb⟩
      exact ⟨a, b, hab, huv.reachable.trans hva, huv.reachable.trans hvb, hPa, hPb⟩
    · exact ⟨u, v, huv, SimpleGraph.Reachable.refl u, huv.reachable, hx, hv⟩

/-- In a connected graph, any nonempty set `S ⊆ V \ {v}` closed under edges outside `v` contains a
neighbor of `v`. -/
private lemma exists_neighbor_in_closed_set {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (v : V) (S : Set V) (hv : v ∉ S)
    {s₀ : V} (hs₀ : s₀ ∈ S)
    (hclosed : ∀ x ∈ S, ∀ y : V, y ≠ v → G.Adj x y → y ∈ S) :
    ∃ a ∈ S, G.Adj v a := by
  rcases hconn.preconnected s₀ v with ⟨p⟩
  rcases walk_exists_transition p hs₀ hv with ⟨a, b, hab, _, _, haS, hbS⟩
  have hbv : b = v := by
    by_contra hne
    exact hbS (hclosed a haS b hne hab)
  subst hbv
  exact ⟨a, haS, hab.symm⟩

/-- Key step of Seinsche's theorem: if `G` and `Gᶜ` are both connected while `G - v` is
disconnected (on a nonempty vertex set), then `G` contains an induced `P_4`. -/
private lemma exists_inducedP4_of_delete_disconnected {V : Type*} (G : SimpleGraph V)
    (hG : G.Connected) (hGc : Gᶜ.Connected) (v : V)
    (hne : Nonempty {x : V // x ≠ v})
    (hdisc : ¬ (G.comap (Subtype.val : {x : V // x ≠ v} → V)).Connected) :
    HasInducedP4 G := by
  let W := {x : V // x ≠ v}
  let H : SimpleGraph W := G.comap Subtype.val
  have hnot_univ : ∃ b₀ : W, ¬ G.Adj v b₀.val := by
    by_contra hall
    push Not at hall
    rcases hne with ⟨w₀⟩
    rcases exists_adj_of_reachable_ne (hGc.preconnected v w₀.val) w₀.property.symm with ⟨u, hvu⟩
    rw [SimpleGraph.compl_adj] at hvu
    exact hvu.2 (hall ⟨u, hvu.1.symm⟩)
  rcases hnot_univ with ⟨b₀, hb₀⟩
  let S : Set V := {x : V | ∃ hx : x ≠ v, H.Reachable b₀ ⟨x, hx⟩}
  have hvS : v ∉ S := fun ⟨hx, _⟩ => hx rfl
  have hb₀S : b₀.val ∈ S := ⟨b₀.property, SimpleGraph.Reachable.refl b₀⟩
  have hSclosed : ∀ x ∈ S, ∀ y : V, y ≠ v → G.Adj x y → y ∈ S := by
    rintro x ⟨hx, hrx⟩ y hy hxy
    refine ⟨hy, hrx.trans ?_⟩
    exact SimpleGraph.Adj.reachable hxy
  rcases exists_neighbor_in_closed_set hG v S hvS hb₀S hSclosed with ⟨a₀, ⟨ha₀_ne, ha₀_reach⟩, hva₀⟩
  rcases ha₀_reach.symm with ⟨p⟩
  rcases walk_exists_transition (P := fun w : W => G.Adj v w.val) p hva₀ hb₀ with
    ⟨a, b, hab, ha_reach, hb_reach, hva, hvb⟩
  have hb₀a : H.Reachable b₀ a := ha₀_reach.trans ha_reach
  have hb₀b : H.Reachable b₀ b := ha₀_reach.trans hb_reach
  have hex_out : ∃ d₀ : W, ¬ H.Reachable b₀ d₀ := by
    by_contra hall
    push Not at hall
    apply hdisc
    have : Nonempty W := hne
    exact SimpleGraph.Connected.mk fun x y => (hall x).symm.trans (hall y)
  rcases hex_out with ⟨d₀, hd₀⟩
  let T : Set V := {x : V | ∃ hx : x ≠ v, ¬ H.Reachable b₀ ⟨x, hx⟩}
  have hvT : v ∉ T := fun ⟨hx, _⟩ => hx rfl
  have hd₀T : d₀.val ∈ T := ⟨d₀.property, hd₀⟩
  have hTclosed : ∀ x ∈ T, ∀ y : V, y ≠ v → G.Adj x y → y ∈ T := by
    rintro x ⟨hx, hnrx⟩ y hy hxy
    refine ⟨hy, fun hry => hnrx (hry.trans ?_)⟩
    exact SimpleGraph.Adj.reachable hxy.symm
  rcases exists_neighbor_in_closed_set hG v T hvT hd₀T hTclosed with ⟨c, ⟨hc_ne, hnc_reach⟩, hvc⟩
  have hca_ne : c ≠ a.val := by
    intro h
    have heq : (⟨c, hc_ne⟩ : W) = a := Subtype.ext h
    rw [heq] at hnc_reach
    exact hnc_reach hb₀a
  have hcb_ne : c ≠ b.val := by
    intro h
    have heq : (⟨c, hc_ne⟩ : W) = b := Subtype.ext h
    rw [heq] at hnc_reach
    exact hnc_reach hb₀b
  have hca_nadj : ¬ G.Adj c a.val := fun hadj =>
    hnc_reach (hb₀a.trans (SimpleGraph.Adj.reachable hadj.symm))
  have hcb_nadj : ¬ G.Adj c b.val := fun hadj =>
    hnc_reach (hb₀b.trans (SimpleGraph.Adj.reachable hadj.symm))
  exact ⟨c, v, a.val, b.val, hca_ne, hcb_ne, b.property.symm, hvc.symm, hva, hab,
    hca_nadj, hcb_nadj, hvb⟩

/-- Seinsche's Theorem (1974): every finite `P_4`-free graph on at least `2` vertices is either
disconnected or has a disconnected complement. -/
private lemma seinsche : ∀ (m : ℕ), 2 ≤ m →
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = m → ¬ HasInducedP4 G → ¬ G.Connected ∨ ¬ Gᶜ.Connected := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro V _ G hcard _
    classical
    have hpos : 0 < Fintype.card V := by omega
    rcases Fintype.card_pos_iff.mp hpos with ⟨x⟩
    have hex_ne : ∃ y : V, y ≠ x := by
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      exact exists_ne x
    rcases hex_ne with ⟨y, hyx⟩
    have huniv : ∀ z : V, z = x ∨ z = y := by
      have hcard2 : ({x, y} : Finset V).card = Fintype.card V := by
        rw [Finset.card_pair hyx.symm, hcard]
      have heq : ({x, y} : Finset V) = Finset.univ := Finset.eq_univ_of_card _ hcard2
      intro z
      have hz : z ∈ ({x, y} : Finset V) := by
        rw [heq]
        exact Finset.mem_univ z
      simpa using hz
    by_cases hxy : G.Adj x y
    · right
      intro hGc
      rcases exists_adj_of_reachable_ne (hGc.preconnected x y) hyx.symm with ⟨z, hxz⟩
      rw [SimpleGraph.compl_adj] at hxz
      rcases huniv z with rfl | rfl
      · exact hxz.1 rfl
      · exact hxz.2 hxy
    · left
      intro hG
      rcases exists_adj_of_reachable_ne (hG.preconnected x y) hyx.symm with ⟨z, hxz⟩
      rcases huniv z with rfl | rfl
      · exact G.ne_of_adj hxz rfl
      · exact hxy hxz
  | succ m hm ih =>
    intro V _ G hcard hnoP4
    classical
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hG, hGc⟩
    have hpos : 0 < Fintype.card V := by omega
    rcases Fintype.card_pos_iff.mp hpos with ⟨v⟩
    let W := {x : V // x ≠ v}
    have hcardW : Fintype.card W = m := by
      have h1 : Fintype.card {x : V // x = v} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨v, rfl⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩
      change Fintype.card {x : V // ¬ x = v} = m
      rw [Fintype.card_subtype_compl (fun x : V => x = v), hcard, h1]
      omega
    have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    let H : SimpleGraph W := G.comap Subtype.val
    have hnoP4H : ¬ HasInducedP4 H := fun h => hnoP4 (hasInducedP4_of_comap Subtype.val_injective h)
    rcases ih H hcardW hnoP4H with hHdisc | hHcdisc
    · exact hnoP4 (exists_inducedP4_of_delete_disconnected G hG hGc v hneW hHdisc)
    · have hHc_eq : Hᶜ = Gᶜ.comap (Subtype.val : W → V) := by
        ext a b
        simp [H, SimpleGraph.compl_adj, Subtype.coe_inj]
      rw [hHc_eq] at hHcdisc
      have hGcc : (Gᶜ)ᶜ.Connected := by
        rw [compl_compl]
        exact hG
      exact hnoP4 (hasInducedP4_of_compl
        (exists_inducedP4_of_delete_disconnected Gᶜ hGc hGcc v hneW hHcdisc))

/-! ### Part 3: Structural classification of connected `P_4`-pivot-minor-free graphs -/

/-- If `G` is connected on `n ≥ 2` vertices and `P_4`-pivot-minor-free, then `G` has a universal
vertex (adjacent to every other vertex). -/
private lemma exists_universal_of_connected {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 2 ≤ n) (hconn : G.Connected) (hno : ¬ HasPathPivotMinor G 4) :
    ∃ u : Fin n, ∀ y : Fin n, y ≠ u → G.Adj u y := by
  have hnoP4 : ¬ HasInducedP4 G := not_hasInducedP4_of_not_pivot hno
  have hGc_disc : ¬ Gᶜ.Connected :=
    (seinsche n hn G (Fintype.card_fin n) hnoP4).resolve_left (not_not.mpr hconn)
  let v₀ : Fin n := ⟨0, by omega⟩
  let S : Set (Fin n) := {x : Fin n | Gᶜ.Reachable v₀ x}
  have hv₀S : v₀ ∈ S := SimpleGraph.Reachable.refl v₀
  have hex_out : ∃ w₀ : Fin n, w₀ ∉ S := by
    by_contra hall
    push Not at hall
    apply hGc_disc
    have : Nonempty (Fin n) := ⟨v₀⟩
    exact SimpleGraph.Connected.mk fun x y => (hall x).symm.trans (hall y)
  rcases hex_out with ⟨w₀, hw₀S⟩
  have hcomplete : ∀ s ∈ S, ∀ t ∉ S, G.Adj s t := by
    intro s hs t ht
    have hst_ne : s ≠ t := fun h => ht (h ▸ hs)
    by_contra hnst
    have hcadj : Gᶜ.Adj s t := (SimpleGraph.compl_adj G s t).mpr ⟨hst_ne, hnst⟩
    exact ht (hs.trans hcadj.reachable)
  by_contra hno_univ
  push Not at hno_univ
  rcases hno_univ v₀ with ⟨s₂, hs₂_ne, hs₂_nadj⟩
  have hs₂S : s₂ ∈ S := by
    by_contra hnot
    exact hs₂_nadj (hcomplete v₀ hv₀S s₂ hnot)
  rcases hno_univ w₀ with ⟨t₂, ht₂_ne, ht₂_nadj⟩
  have ht₂S : t₂ ∉ S := by
    intro hin
    exact ht₂_nadj (hcomplete t₂ hin w₀ hw₀S).symm
  exact no_induced_C4 G hno hs₂_ne.symm ht₂_ne.symm hs₂_nadj ht₂_nadj
    (hcomplete v₀ hv₀S w₀ hw₀S) (hcomplete v₀ hv₀S t₂ ht₂S)
    (hcomplete s₂ hs₂S w₀ hw₀S) (hcomplete s₂ hs₂S t₂ ht₂S)

/-- Deleting the universal vertices of a connected `P_4`-pivot-minor-free graph leaves a `P_3`-free
graph (hence a disjoint union of cliques). -/
private lemma nonuniversal_no_P3 {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 2 ≤ n) (hconn : G.Connected) (hno : ¬ HasPathPivotMinor G 4) :
    let U : Fin n → Prop := fun x => ∀ y : Fin n, y ≠ x → G.Adj x y
    let W := {x : Fin n // ¬ U x}
    let GW : SimpleGraph W := G.comap Subtype.val
    ∀ a b c : W, GW.Adj a b → GW.Adj b c → a ≠ c → GW.Adj a c := by
  classical
  intro U W GW a b c hab hbc hac
  by_contra hnac
  have hGW_disc : ¬ GW.Connected := by
    intro hGW_conn
    have hcardW : 2 ≤ Fintype.card W := by
      have : Nontrivial W := ⟨⟨a, c, hac⟩⟩
      exact Fintype.one_lt_card
    have hnoP4W : ¬ HasInducedP4 GW := fun h =>
      not_hasInducedP4_of_not_pivot hno (hasInducedP4_of_comap Subtype.val_injective h)
    have hGWc_disc : ¬ GWᶜ.Connected :=
      (seinsche (Fintype.card W) hcardW GW rfl hnoP4W).resolve_left (not_not.mpr hGW_conn)
    let S : Set W := {w : W | GWᶜ.Reachable a w}
    have haS : a ∈ S := SimpleGraph.Reachable.refl a
    have hex_out : ∃ d : W, d ∉ S := by
      by_contra hall
      push Not at hall
      apply hGWc_disc
      have : Nonempty W := ⟨a⟩
      exact SimpleGraph.Connected.mk fun x y => (hall x).symm.trans (hall y)
    rcases hex_out with ⟨d, hdS⟩
    have hcomplete : ∀ s ∈ S, ∀ t ∉ S, GW.Adj s t := by
      intro s hs t ht
      have hst_ne : s ≠ t := fun h => ht (h ▸ hs)
      by_contra hnst
      have hcadj : GWᶜ.Adj s t := (SimpleGraph.compl_adj GW s t).mpr ⟨hst_ne, hnst⟩
      exact ht (hs.trans hcadj.reachable)
    have hno_univ_W : ∀ w : W, ∃ w' : W, w' ≠ w ∧ ¬ GW.Adj w w' := by
      intro w
      by_contra hall
      push Not at hall
      apply w.property
      intro y hyw
      by_cases hyU : U y
      · exact (hyU w.val hyw.symm).symm
      · exact hall ⟨y, hyU⟩ (fun heq => hyw (congrArg Subtype.val heq))
    rcases hno_univ_W a with ⟨s₂, hs₂_ne, hs₂_nadj⟩
    have hs₂S : s₂ ∈ S := by
      by_contra hnot
      exact hs₂_nadj (hcomplete a haS s₂ hnot)
    rcases hno_univ_W d with ⟨t₂, ht₂_ne, ht₂_nadj⟩
    have ht₂S : t₂ ∉ S := by
      intro hin
      exact ht₂_nadj (hcomplete t₂ hin d hdS).symm
    exact no_induced_C4 G hno
      (Subtype.coe_ne_coe.mpr hs₂_ne.symm) (Subtype.coe_ne_coe.mpr ht₂_ne.symm)
      hs₂_nadj ht₂_nadj
      (hcomplete a haS d hdS) (hcomplete a haS t₂ ht₂S)
      (hcomplete s₂ hs₂S d hdS) (hcomplete s₂ hs₂S t₂ ht₂S)
  have hex_unreach : ∃ y : W, ¬ GW.Reachable a y := by
    by_contra hall
    push Not at hall
    apply hGW_disc
    have : Nonempty W := ⟨a⟩
    exact SimpleGraph.Connected.mk fun x y => (hall x).symm.trans (hall y)
  rcases hex_unreach with ⟨y, hy⟩
  have hrb : GW.Reachable a b := hab.reachable
  have hrc : GW.Reachable a c := hrb.trans hbc.reachable
  have hya_ne : y ≠ a := by
    intro h
    subst h
    exact hy (SimpleGraph.Reachable.refl y)
  have hyb_ne : y ≠ b := by
    intro h
    subst h
    exact hy hrb
  have hyc_ne : y ≠ c := by
    intro h
    subst h
    exact hy hrc
  have hnya : ¬ G.Adj y.val a.val := fun hadj => hy (SimpleGraph.Adj.reachable hadj.symm)
  have hnyb : ¬ G.Adj y.val b.val := fun hadj => hy (hrb.trans (SimpleGraph.Adj.reachable hadj.symm))
  have hnyc : ¬ G.Adj y.val c.val := fun hadj => hy (hrc.trans (SimpleGraph.Adj.reachable hadj.symm))
  rcases exists_universal_of_connected G hn hconn hno with ⟨x, hxU⟩
  have hxa_ne : x ≠ a.val := fun h => a.property (h ▸ hxU)
  have hxb_ne : x ≠ b.val := fun h => b.property (h ▸ hxU)
  have hxc_ne : x ≠ c.val := fun h => c.property (h ▸ hxU)
  have hxy_ne : x ≠ y.val := fun h => y.property (h ▸ hxU)
  exact no_induced_K1_P3_K1 G hno
    (hxU a.val hxa_ne.symm) (hxU b.val hxb_ne.symm)
    (hxU c.val hxc_ne.symm) (hxU y.val hxy_ne.symm)
    hab hbc (Subtype.coe_ne_coe.mpr hac) hnac
    (Subtype.coe_ne_coe.mpr hya_ne) (Subtype.coe_ne_coe.mpr hyb_ne) (Subtype.coe_ne_coe.mpr hyc_ne)
    hnya hnyb hnyc

/-! ### Part 4: Sharp `cutRank ≤ 2` ordering for connected `P_4`-pivot-minor-free graphs -/

/-- Every connected `P_4`-pivot-minor-free graph admits a vertex ordering with `cutRank ≤ 2`
at every cut. -/
private lemma connected_cutRank_le_two (n : ℕ) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (hno : ¬ HasPathPivotMinor G 4) :
    ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G order j ≤ 2 := by
  classical
  by_cases hn : n ≤ 1
  · refine ⟨Equiv.refl (Fin n), fun j _ => ?_⟩
    have h0 : cutRank G (Equiv.refl (Fin n)) j = 0 := by
      refine cutRank_eq_zero_of_no_cross G (Equiv.refl (Fin n)) j ?_
      intro a b ha hb
      omega
    omega
  · have hn2 : 2 ≤ n := by omega
    let U : Fin n → Prop := fun x => ∀ y : Fin n, y ≠ x → G.Adj x y
    let W := {x : Fin n // ¬ U x}
    let GW : SimpleGraph W := G.comap Subtype.val
    have hnoP3W : ∀ a b c : W, GW.Adj a b → GW.Adj b c → a ≠ c → GW.Adj a c :=
      nonuniversal_no_P3 G hn2 hconn hno
    have hreach_iff : ∀ a b : W, GW.Reachable a b ↔ a = b ∨ G.Adj a.val b.val := by
      intro a b
      constructor
      · intro hr
        by_cases hab : a = b
        · exact Or.inl hab
        · exact Or.inr (adj_of_reachable_of_no_P3 hnoP3W hr hab)
      · rintro (rfl | hadj)
        · exact SimpleGraph.Reachable.refl a
        · exact SimpleGraph.Adj.reachable hadj
    let compSet : Fin n → Finset (Fin n) := fun v =>
      Finset.univ.filter fun w => ¬ U w ∧ (w = v ∨ G.Adj w v)
    have hmem_comp : ∀ v : Fin n, ¬ U v → v ∈ compSet v := by
      intro v hv
      simp [compSet, hv]
    let f : Fin n → ℕ := fun v =>
      if hv : U v then 0 else 1 + ((compSet v).min' ⟨v, hmem_comp v hv⟩).val
    have hf_zero : ∀ v : Fin n, f v = 0 ↔ U v := by
      intro v
      by_cases hv : U v
      · simp [f, hv]
      · simp [f, hv]
    have hf_eq_iff : ∀ v w : Fin n, ¬ U v → ¬ U w → (f v = f w ↔ v = w ∨ G.Adj v w) := by
      intro v w hv hw
      constructor
      · intro hfv
        simp only [f, hv, hw, ↓reduceDIte] at hfv
        set mv := (compSet v).min' ⟨v, hmem_comp v hv⟩
        set mw := (compSet w).min' ⟨w, hmem_comp w hw⟩
        have hmv_eq : mv = mw := Fin.ext (by omega)
        have hmv_mem : mv ∈ compSet v := Finset.min'_mem _ _
        have hmw_mem : mw ∈ compSet w := Finset.min'_mem _ _
        simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmv_mem hmw_mem
        rw [← hmv_eq] at hmw_mem
        have hrmv : GW.Reachable ⟨mv, hmv_mem.1⟩ ⟨v, hv⟩ :=
          (hreach_iff _ _).mpr (hmv_mem.2.imp Subtype.ext id)
        have hrmw : GW.Reachable ⟨mv, hmv_mem.1⟩ ⟨w, hw⟩ :=
          (hreach_iff _ _).mpr (hmw_mem.2.imp Subtype.ext id)
        have hrvw : GW.Reachable ⟨v, hv⟩ ⟨w, hw⟩ := hrmv.symm.trans hrmw
        rcases (hreach_iff ⟨v, hv⟩ ⟨w, hw⟩).mp hrvw with heq | hadj
        · exact Or.inl (congrArg Subtype.val heq)
        · exact Or.inr hadj
      · intro hvw
        have hrvw : GW.Reachable ⟨v, hv⟩ ⟨w, hw⟩ :=
          (hreach_iff ⟨v, hv⟩ ⟨w, hw⟩).mpr (hvw.imp Subtype.ext id)
        have hset_eq : compSet v = compSet w := by
          ext z
          simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hz, hzv⟩
            refine ⟨hz, ?_⟩
            have hrzv : GW.Reachable ⟨z, hz⟩ ⟨v, hv⟩ :=
              (hreach_iff _ _).mpr (hzv.imp Subtype.ext id)
            rcases (hreach_iff ⟨z, hz⟩ ⟨w, hw⟩).mp (hrzv.trans hrvw) with heq | hadj
            · exact Or.inl (congrArg Subtype.val heq)
            · exact Or.inr hadj
          · rintro ⟨hz, hzw⟩
            refine ⟨hz, ?_⟩
            have hrzw : GW.Reachable ⟨z, hz⟩ ⟨w, hw⟩ :=
              (hreach_iff _ _).mpr (hzw.imp Subtype.ext id)
            rcases (hreach_iff ⟨z, hz⟩ ⟨v, hv⟩).mp (hrzw.trans hrvw.symm) with heq | hadj
            · exact Or.inl (congrArg Subtype.val heq)
            · exact Or.inr hadj
        simp only [f, hv, hw, ↓reduceDIte]
        congr 1
        simp only [hset_eq]
    let order : Equiv.Perm (Fin n) := Tuple.sort f
    have hmono : Monotone (f ∘ order) := Tuple.monotone_sort f
    refine ⟨order, fun j hj => ?_⟩
    by_cases hjn : j = n
    · have h0 : cutRank G order j = 0 :=
        cutRank_eq_zero_of_no_cross G order j (fun _ l _ hl => by omega)
      omega
    · have hjlt : j < n := by omega
      let c₀ : ℕ := f (order ⟨j, hjlt⟩)
      refine cutRank_le_two_of_row_patterns G order j (fun _ => True) (fun l => f (order l) = c₀) ?_
      intro i hi
      by_cases hiU : U (order i)
      · right; left
        intro l hl
        have hil : order i ≠ order l := by
          intro h
          have heq := order.injective h
          have : i.val = l.val := congrArg Fin.val heq
          omega
        simp [hiU (order l) hil.symm]
      · have hfi_pos : 0 < f (order i) := Nat.pos_of_ne_zero (fun h => hiU ((hf_zero _).mp h))
        have hfi_le : f (order i) ≤ c₀ := hmono (show i ≤ ⟨j, hjlt⟩ from by exact Nat.le_of_lt hi)
        by_cases hlt : f (order i) < c₀
        · left
          intro l hl hadj
          have hfl_ge : c₀ ≤ f (order l) := hmono (show ⟨j, hjlt⟩ ≤ l from hl)
          have hfl_pos : 0 < f (order l) := by omega
          have hlU : ¬ U (order l) := fun h => by
            have := (hf_zero (order l)).mpr h
            omega
          have hfeq : f (order i) = f (order l) := (hf_eq_iff _ _ hiU hlU).mpr (Or.inr hadj)
          omega
        · have hfi_eq : f (order i) = c₀ := by omega
          right; right
          intro l hl
          have hfl_ge : c₀ ≤ f (order l) := hmono (show ⟨j, hjlt⟩ ≤ l from hl)
          have hlU : ¬ U (order l) := fun h => by
            have := (hf_zero (order l)).mpr h
            omega
          have hil : order i ≠ order l := by
            intro h
            have heq := order.injective h
            have : i.val = l.val := congrArg Fin.val heq
            omega
          constructor
          · intro hadj
            have hfeq := (hf_eq_iff _ _ hiU hlU).mpr (Or.inr hadj)
            omega
          · intro hfl
            have hfeq : f (order i) = f (order l) := by omega
            rcases (hf_eq_iff _ _ hiU hlU).mp hfeq with heq | hadj
            · exact absurd heq hil
            · exact hadj

end OMAProof.PivotCutRank

/-- Proof of `OMA.R_arxiv_2008_00561_R1.H1`: every `P_4`-pivot-minor-free graph has linear
rank-width at most `2`. -/
theorem OMA.solution : OMA.R_arxiv_2008_00561_R1.H1 :=
  ⟨2, OMA.R_arxiv_2008_00561_R1.exists_order_of_connected_bound 2
    (fun G => ¬ OMA.S_arxiv_2008_00561.HasPathPivotMinor G 4)
    (fun G e hno hcomap => hno (OMA.R_arxiv_2008_00561_R1.hasPathPivotMinor_comap G e hcomap))
    OMAProof.PivotCutRank.connected_cutRank_le_two⟩
