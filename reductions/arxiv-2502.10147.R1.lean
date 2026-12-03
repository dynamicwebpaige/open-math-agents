import OMAStatements.S_arxiv_2502_10147

-- Credit: @dynamicwebpaige

/-!
Reduction of Conjectures 2 and 3 on Kempe recolorability (`arxiv-2502.10147`) into:

* `H1`: the Las Vergnas–Meyniel super-`Δ` theorem (`Δ(G) + 1 ≤ k → IsRecolorable G k`),
  which holds universally for every finite graph `G`; and
* `H2`: the remaining sub-`Δ` regime (`4 ≤ k ≤ Δ(G)`) of Conjectures 2 and 3.

This file also provides reusable Kempe-recoloring infrastructure:
* existence of a valid Kempe-swap coloring (`exists_kempeSwap`) and single-vertex
  recoloring (`exists_singleton_kempeSwap`),
* symmetry of `IsKempeChange` and equivalence of its reflexive-transitive closure,
* trivial recolorability cases (`k ≤ 1`, `n ≤ 1`, and `Δ(G) = 0`), and
* basic clique-number bounds relating `G.cliqueNum` and `G.maxDegree` that eliminate
  the `k ≤ 3` and `Δ(G) ≤ 3` regimes in the sub-`Δ` case.
-/

namespace OMA.R_arxiv_2502_10147_R1

open OMA.S_arxiv_2502_10147

private lemma induce_reachable_congr {n : ℕ} (G : SimpleGraph (Fin n))
    {s₁ s₂ : Set (Fin n)} (hs : s₁ = s₂)
    {r₁ u₁ : s₁} {r₂ u₂ : s₂} (hr : (r₁ : Fin n) = r₂) (hu : (u₁ : Fin n) = u₂) :
    (G.induce s₁).Reachable r₁ u₁ ↔ (G.induce s₂).Reachable r₂ u₂ := by
  subst hs
  have hr' : r₁ = r₂ := Subtype.ext hr
  have hu' : u₁ = u₂ := Subtype.ext hu
  subst hr'
  subst hu'
  exact Iff.rfl

/-- Performing a Kempe swap of colors `a` and `b` on the `(a, b)`-component of `root`
yields a valid `k`-coloring related to `source` by `IsKempeChange`. -/
lemma exists_kempeSwap {n k : ℕ} (G : SimpleGraph (Fin n))
    (source : G.Coloring (Fin k)) (a b : Fin k) (hab : a ≠ b)
    (root : {v : Fin n | source v = a ∨ source v = b}) :
    ∃ target : G.Coloring (Fin k),
      IsKempeChange G source target ∧
      ∀ v : Fin n,
        let allowed : Set (Fin n) := {u | source u = a ∨ source u = b}
        let onComponent := ∃ hv : v ∈ allowed, (G.induce allowed).Reachable root ⟨v, hv⟩
        (onComponent → target v = Equiv.swap a b (source v)) ∧
        (¬ onComponent → target v = source v) := by
  classical
  let allowed : Set (Fin n) := {u | source u = a ∨ source u = b}
  let onComponent (v : Fin n) : Prop :=
    ∃ hv : v ∈ allowed, (G.induce allowed).Reachable root ⟨v, hv⟩
  let f : Fin n → Fin k := fun v =>
    if onComponent v then Equiv.swap a b (source v) else source v
  have hswap_mem : ∀ {x : Fin k}, x = a ∨ x = b → Equiv.swap a b x = a ∨ Equiv.swap a b x = b := by
    intro x hx
    rcases hx with hx | hx
    · rw [hx, Equiv.swap_apply_left]
      exact Or.inr rfl
    · rw [hx, Equiv.swap_apply_right]
      exact Or.inl rfl
  have hvalid : ∀ {u v : Fin n}, G.Adj u v → f u ≠ f v := by
    intro u v huv heq
    by_cases hu : onComponent u <;> by_cases hv : onComponent v
    · simp only [f, hu, hv, ↓reduceIte] at heq
      exact source.valid huv ((Equiv.swap a b).injective heq)
    · simp only [f, hu, hv, ↓reduceIte] at heq
      obtain ⟨hu_mem, hreach_u⟩ := hu
      have hv_mem : v ∈ allowed := by
        change source v = a ∨ source v = b
        rw [← heq]
        exact hswap_mem hu_mem
      have hadj : (G.induce allowed).Adj ⟨u, hu_mem⟩ ⟨v, hv_mem⟩ := huv
      exact hv ⟨hv_mem, hreach_u.trans hadj.reachable⟩
    · simp only [f, hu, hv, ↓reduceIte] at heq
      obtain ⟨hv_mem, hreach_v⟩ := hv
      have hu_mem : u ∈ allowed := by
        change source u = a ∨ source u = b
        rw [heq]
        exact hswap_mem hv_mem
      have hadj : (G.induce allowed).Adj ⟨v, hv_mem⟩ ⟨u, hu_mem⟩ := huv.symm
      exact hu ⟨hu_mem, hreach_v.trans hadj.reachable⟩
    · simp only [f, hu, hv, ↓reduceIte] at heq
      exact source.valid huv heq
  let target : G.Coloring (Fin k) := SimpleGraph.Coloring.mk f hvalid
  have hspec : ∀ v : Fin n,
      (onComponent v → target v = Equiv.swap a b (source v)) ∧
      (¬ onComponent v → target v = source v) := by
    intro v
    constructor
    · intro h
      change f v = Equiv.swap a b (source v)
      simp only [f, h, ↓reduceIte]
    · intro h
      change f v = source v
      simp only [f, h, ↓reduceIte]
  exact ⟨target, ⟨a, b, hab, root, hspec⟩, hspec⟩

/-- `IsKempeChange` is symmetric: repeating the same two-color swap on the same
component recovers the original coloring. -/
lemma isKempeChange_symm {n k : ℕ} (G : SimpleGraph (Fin n))
    {source target : G.Coloring (Fin k)} (h : IsKempeChange G source target) :
    IsKempeChange G target source := by
  obtain ⟨a, b, hab, root, hspec⟩ := h
  let allowed₁ : Set (Fin n) := {v | source v = a ∨ source v = b}
  let allowed₂ : Set (Fin n) := {v | target v = a ∨ target v = b}
  have hallowed : allowed₂ = allowed₁ := by
    ext v
    change (target v = a ∨ target v = b) ↔ (source v = a ∨ source v = b)
    by_cases hv : ∃ hv' : v ∈ allowed₁, (G.induce allowed₁).Reachable root ⟨v, hv'⟩
    · have htv : target v = Equiv.swap a b (source v) := (hspec v).1 hv
      rw [htv]
      obtain ⟨hv_mem, _⟩ := hv
      constructor
      · intro _
        exact hv_mem
      · intro hsrc
        rcases hsrc with hs | hs
        · rw [hs, Equiv.swap_apply_left]; exact Or.inr rfl
        · rw [hs, Equiv.swap_apply_right]; exact Or.inl rfl
    · have htv : target v = source v := (hspec v).2 hv
      rw [htv]
  let root₂ : allowed₂ := ⟨root.1, hallowed.symm ▸ root.2⟩
  refine ⟨a, b, hab, root₂, ?_⟩
  intro v
  have hcomp_iff :
      (∃ hv : v ∈ allowed₂, (G.induce allowed₂).Reachable root₂ ⟨v, hv⟩) ↔
      (∃ hv : v ∈ allowed₁, (G.induce allowed₁).Reachable root ⟨v, hv⟩) := by
    constructor
    · rintro ⟨hv₂, hr₂⟩
      have hv₁ : v ∈ allowed₁ := hallowed ▸ hv₂
      exact ⟨hv₁, (induce_reachable_congr G hallowed rfl rfl).mp hr₂⟩
    · rintro ⟨hv₁, hr₁⟩
      have hv₂ : v ∈ allowed₂ := hallowed.symm ▸ hv₁
      exact ⟨hv₂, (induce_reachable_congr G hallowed rfl rfl).mpr hr₁⟩
  constructor
  · intro hv₂
    have hv₁ := hcomp_iff.mp hv₂
    have htv : target v = Equiv.swap a b (source v) := (hspec v).1 hv₁
    rw [htv, Equiv.swap_apply_self]
  · intro hnv₂
    have hnv₁ : ¬ (∃ hv : v ∈ allowed₁, (G.induce allowed₁).Reachable root ⟨v, hv⟩) :=
      fun h1 => hnv₂ (hcomp_iff.mpr h1)
    exact ((hspec v).2 hnv₁).symm

/-- The reflexive-transitive closure of `IsKempeChange` is symmetric. -/
lemma reflTransGen_isKempeChange_symm {n k : ℕ} (G : SimpleGraph (Fin n))
    {c₁ c₂ : G.Coloring (Fin k)} (h : Relation.ReflTransGen (IsKempeChange G) c₁ c₂) :
    Relation.ReflTransGen (IsKempeChange G) c₂ c₁ := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (isKempeChange_symm G hstep) ih

/-- Kempe equivalence (`Relation.ReflTransGen (IsKempeChange G)`) is an equivalence relation
on `G.Coloring (Fin k)`. -/
lemma equivalence_reflTransGen_isKempeChange {n k : ℕ} (G : SimpleGraph (Fin n)) :
    Equivalence (Relation.ReflTransGen (IsKempeChange G (k := k))) :=
  ⟨fun _ => .refl, fun h => reflTransGen_isKempeChange_symm G h, fun h₁ h₂ => h₁.trans h₂⟩

/-- If `d ≠ c v` does not appear on any neighbor of `v`, recoloring only `v` to `d` is a
single Kempe change. -/
lemma exists_singleton_kempeSwap {n k : ℕ} (G : SimpleGraph (Fin n))
    (c : G.Coloring (Fin k)) (v : Fin n) (d : Fin k)
    (hcd : c v ≠ d) (hfree : ∀ u : Fin n, G.Adj v u → c u ≠ d) :
    ∃ c' : G.Coloring (Fin k),
      IsKempeChange G c c' ∧ c' v = d ∧ ∀ u : Fin n, u ≠ v → c' u = c u := by
  let allowed : Set (Fin n) := {u | c u = c v ∨ c u = d}
  let root : allowed := ⟨v, Or.inl rfl⟩
  obtain ⟨c', hc', hspec⟩ := exists_kempeSwap G c (c v) d hcd root
  have hwalk_eq : ∀ x : allowed, (G.induce allowed).Walk root x → x.1 = v := by
    intro x w
    cases w with
    | nil => rfl
    | @cons _ next _ hadj _ =>
      have huv : G.Adj v next.1 := hadj
      rcases next.2 with hsame | hcol
      · exact False.elim (c.valid huv hsame.symm)
      · exact False.elim (hfree next.1 huv hcol)
  have hcomp_eq : ∀ u : Fin n,
      (∃ hu : u ∈ allowed, (G.induce allowed).Reachable root ⟨u, hu⟩) → u = v := by
    intro u ⟨hu, hreach⟩
    obtain ⟨w⟩ := hreach
    exact hwalk_eq ⟨u, hu⟩ w
  refine ⟨c', hc', ?_, ?_⟩
  · have hv_comp : ∃ hv : v ∈ allowed, (G.induce allowed).Reachable root ⟨v, hv⟩ :=
      ⟨root.2, SimpleGraph.Reachable.refl root⟩
    rw [(hspec v).1 hv_comp, Equiv.swap_apply_left]
  · intro u huv
    have hnu : ¬ (∃ hu : u ∈ allowed, (G.induce allowed).Reachable root ⟨u, hu⟩) :=
      fun h => huv (hcomp_eq u h)
    exact (hspec u).2 hnu

/-- Any graph with `Δ(G) = 0` (edgeless) is Kempe `k`-recolorable for all `k`. -/
lemma isRecolorable_of_maxDegree_eq_zero {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : G.maxDegree = 0) :
    IsRecolorable G k := by
  have hno_adj : ∀ u v : Fin n, ¬ G.Adj u v := by
    intro u v huv
    have hpos : 0 < G.degree u := huv.degree_pos_left
    have hle : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
    omega
  have hprefix : ∀ (m : ℕ), m ≤ n → ∀ source target : G.Coloring (Fin k),
      (∀ i : Fin n, m ≤ i.val → source i = target i) →
      Relation.ReflTransGen (IsKempeChange G) source target := by
    intro m
    induction m with
    | zero =>
      intro _ source target hagree
      have heq : source = target := DFunLike.ext _ _ fun i => hagree i (Nat.zero_le _)
      rw [heq]
    | succ m ih =>
      intro hm source target hagree
      let v : Fin n := ⟨m, by omega⟩
      by_cases hcv : source v = target v
      · apply ih (by omega) source target
        intro i hi
        by_cases him : i.val = m
        · have hiv : i = v := Fin.ext him
          rw [hiv, hcv]
        · exact hagree i (by omega)
      · obtain ⟨mid, hstep, hmidv, hmidother⟩ :=
          exists_singleton_kempeSwap G source v (target v) hcv
            (fun u huv => False.elim (hno_adj v u huv))
        refine Relation.ReflTransGen.head hstep ?_
        apply ih (by omega) mid target
        intro i hi
        by_cases him : i.val = m
        · have hiv : i = v := Fin.ext him
          rw [hiv, hmidv]
        · have hiv : i ≠ v := fun h => him (congrArg Fin.val h)
          rw [hmidother i hiv]
          exact hagree i (by omega)
  intro source target
  exact hprefix n le_rfl source target (fun i hi => False.elim (by omega))

/-- Every graph is trivially Kempe `k`-recolorable for `k ≤ 1`. -/
lemma isRecolorable_of_le_one_colors {n k : ℕ} (G : SimpleGraph (Fin n)) (hk : k ≤ 1) :
    IsRecolorable G k := by
  intro source target
  have heq : source = target := DFunLike.ext _ _ fun i => Fin.ext (by omega)
  rw [heq]

/-- Every graph on at most one vertex is trivially Kempe `k`-recolorable for all `k`. -/
lemma isRecolorable_of_le_one_vertices {n k : ℕ} (G : SimpleGraph (Fin n)) (hn : n ≤ 1) :
    IsRecolorable G k := by
  let _ : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  have _ : Subsingleton (Fin n) := ⟨fun a b => Fin.ext (by omega)⟩
  exact isRecolorable_of_maxDegree_eq_zero G G.maxDegree_of_subsingleton

/-- For every finite graph `G`, `ω(G) ≤ Δ(G) + 1`. -/
lemma cliqueNum_le_maxDegree_add_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.cliqueNum ≤ G.maxDegree + 1 := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · have hzero : G.cliqueNum = 0 := by simpa using hs.card_eq.symm
    omega
  · have hsub : s.erase v ⊆ G.neighborFinset v := by
      intro u hu
      rw [Finset.mem_erase] at hu
      rw [SimpleGraph.mem_neighborFinset]
      exact hs.isClique hv hu.2 hu.1.symm
    have hcard : (s.erase v).card ≤ G.degree v := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_le_card hsub
    have hcard_erase : (s.erase v).card = G.cliqueNum - 1 := by
      rw [Finset.card_erase_of_mem hv, hs.card_eq]
    have hpos : 1 ≤ G.cliqueNum := by
      rw [← hs.card_eq]
      exact Finset.one_le_card.mpr ⟨v, hv⟩
    have hdeg : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    omega

/-- Any graph with positive maximum degree contains an edge and thus satisfies `2 ≤ ω(G)`. -/
lemma two_le_cliqueNum_of_pos_maxDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hpos : 0 < G.maxDegree) :
    2 ≤ G.cliqueNum := by
  have _ : Nonempty (Fin n) := by
    by_contra hempty
    have _ : IsEmpty (Fin n) := not_nonempty_iff.mp hempty
    have hzero : G.maxDegree = 0 := G.maxDegree_of_subsingleton
    omega
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hdeg : 0 < G.degree v := by omega
  obtain ⟨u, huv⟩ := (G.degree_pos_iff_exists_adj v).mp hdeg
  have hclique : G.IsClique ({v, u} : Finset (Fin n)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact False.elim (hxy rfl)
    · exact huv
    · exact huv.symm
    · exact False.elim (hxy rfl)
  have hle := hclique.card_le_cliqueNum
  rw [Finset.card_pair huv.ne] at hle
  exact hle

/-- Las Vergnas–Meyniel theorem: every finite graph is Kempe `k`-recolorable for `k ≥ Δ(G) + 1`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.maxDegree + 1 ≤ k → IsRecolorable G k

/-- Conjectures 2 and 3 in the remaining sub-`Δ` regime (`4 ≤ k ≤ Δ(G)`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    4 ≤ k → k ≤ G.maxDegree →
    (G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k → IsRecolorable G k) ∧
    (G.CliqueFree 3 → 8 + 5 * (G.maxDegree + 1) ≤ 9 * k → IsRecolorable G k)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_10147.main := by
  intro h1 h2 n G k
  let _ : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  by_cases hk : G.maxDegree + 1 ≤ k
  · exact ⟨fun _ => h1 n G k hk, fun _ _ => h1 n G k hk⟩
  · have hk_le : k ≤ G.maxDegree := by omega
    refine ⟨fun hbound => ?_, fun htf hbound => ?_⟩
    · have hpos : 0 < G.maxDegree := by omega
      have hclq : 2 ≤ G.cliqueNum := two_le_cliqueNum_of_pos_maxDegree G hpos
      have hk4 : 4 ≤ k := by omega
      exact (h2 n G k hk4 hk_le).1 hbound
    · have hk4 : 4 ≤ k := by omega
      exact (h2 n G k hk4 hk_le).2 htf hbound

end OMA.R_arxiv_2502_10147_R1
