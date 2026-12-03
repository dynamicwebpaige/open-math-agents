import OMAReductions.R_arxiv_2502_10147_R1

-- Credit: @dynamicwebpaige

/-!
Complete proof of `OMA.R_arxiv_2502_10147_R1.H1` (Las Vergnas–Meyniel Kempe recolorability
in the super-`Δ` regime): for every finite graph `G` on `Fin n` and every `k ≥ Δ(G) + 1`,
any two proper `k`-colorings of `G` are connected by a finite sequence of Kempe changes.

Proof outline (4-case vertex-deletion induction on `n`):
* Base case `n = 0`: the coloring is unique.
* Inductive step `n + 1`: delete `v = Fin.last n` to obtain `G' = G.comap Fin.castSucc`
  with `Δ(G') ≤ Δ(G) ≤ k - 1`. By induction, the restricted source and target colorings are
  connected by Kempe changes in `G'`.
* Lifting a single Kempe swap `(a, b)` on a component `C` in `G'` to at most two Kempe
  swaps in `G`:
  1. `c v ∉ {a, b}`: `C` is unchanged in `G`, so one Kempe swap lifts it directly.
  2. `c v = a` (symmetrically `c v = b`):
     - (2a) `v` has no `b`-neighbor in `C`: `C` stays disjoint from `v` in `G` (1 swap).
     - (2b) every `b`-neighbor of `v` lies in `C`: the component in `G` is `C ∪ {v}`, whose
       restriction to `G'` is still `C` (1 swap).
     - (2c) `v` has a `b`-neighbor in `C` and a `b`-neighbor outside `C`: since two distinct
       neighbors share color `b` and `deg_G(v) ≤ k - 1`, some color `d ≠ c v` is unused on
       `N_G(v)`. First do the singleton `(a, d)` Kempe swap at `{v}`, then apply Case 1
       (2 swaps total).
* After lifting the entire chain, `c_end` agrees with `target` on `G'`; if `c_end v ≠ target v`,
  a single singleton Kempe swap at `{v}` completes the recoloring to `target`.
-/

namespace OMA.Proof_arxiv_2502_10147_R1_H1

open OMA.S_arxiv_2502_10147
open OMA.R_arxiv_2502_10147_R1

private def restrictColoring {n k : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (c : G.Coloring (Fin k)) : (G.comap Fin.castSucc).Coloring (Fin k) :=
  SimpleGraph.Coloring.mk (fun i => c i.castSucc) (fun h => c.valid h)

private lemma exists_castSucc_of_ne_last {n : ℕ} {u : Fin (n + 1)} (hu : u ≠ Fin.last n) :
    ∃ i : Fin n, i.castSucc = u := by
  have hlt : u.val < n := by
    have hle : u.val ≤ n := Nat.lt_succ_iff.mp u.isLt
    have hne : u.val ≠ n := fun h => hu (Fin.ext h)
    omega
  exact ⟨⟨u.val, hlt⟩, Fin.ext rfl⟩

private lemma maxDegree_comap_castSucc_le {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] [DecidableRel (G.comap Fin.castSucc).Adj] :
    (G.comap Fin.castSucc).maxDegree ≤ G.maxDegree := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro i
  have hsub : ((G.comap Fin.castSucc).neighborFinset i).map
      ⟨Fin.castSucc, Fin.castSucc_injective n⟩ ⊆ G.neighborFinset i.castSucc := by
    intro u hu
    rw [Finset.mem_map] at hu
    obtain ⟨j, hj, rfl⟩ := hu
    rw [SimpleGraph.mem_neighborFinset] at hj ⊢
    exact hj
  have hcard : (G.comap Fin.castSucc).degree i ≤ G.degree i.castSucc := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    calc
      ((G.comap Fin.castSucc).neighborFinset i).card
          = (((G.comap Fin.castSucc).neighborFinset i).map
              ⟨Fin.castSucc, Fin.castSucc_injective n⟩).card :=
            (Finset.card_map _).symm
      _ ≤ (G.neighborFinset i.castSucc).card := Finset.card_le_card hsub
  exact hcard.trans (G.degree_le_maxDegree i.castSucc)

private lemma reachable_castSucc_of_reachable {n k : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {c : G.Coloring (Fin k)} {a b : Fin k}
    {r' u' : {i : Fin n | restrictColoring c i = a ∨ restrictColoring c i = b}}
    (h : ((G.comap Fin.castSucc).induce
      {i : Fin n | restrictColoring c i = a ∨ restrictColoring c i = b}).Reachable r' u') :
    (G.induce {v : Fin (n + 1) | c v = a ∨ c v = b}).Reachable
      ⟨r'.1.castSucc, r'.2⟩ ⟨u'.1.castSucc, u'.2⟩ := by
  let f : ((G.comap Fin.castSucc).induce
      {i : Fin n | restrictColoring c i = a ∨ restrictColoring c i = b}) →g
      (G.induce {v : Fin (n + 1) | c v = a ∨ c v = b}) :=
    ⟨fun x => ⟨x.1.castSucc, x.2⟩, fun hadj => hadj⟩
  obtain ⟨w⟩ := h
  exact ⟨w.map f⟩

private lemma reachable_of_walk_avoid_last {n k : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {c : G.Coloring (Fin k)} {a b : Fin k}
    {x y : {v : Fin (n + 1) | c v = a ∨ c v = b}}
    (w : (G.induce {v : Fin (n + 1) | c v = a ∨ c v = b}).Walk x y)
    (havoid : ∀ z ∈ w.support, z.1 ≠ Fin.last n)
    {x' y' : {i : Fin n | restrictColoring c i = a ∨ restrictColoring c i = b}}
    (hx : x'.1.castSucc = x.1) (hy : y'.1.castSucc = y.1) :
    ((G.comap Fin.castSucc).induce
      {i : Fin n | restrictColoring c i = a ∨ restrictColoring c i = b}).Reachable x' y' := by
  induction w generalizing x' with
  | nil =>
    have heq : x' = y' := Subtype.ext (Fin.castSucc_injective n (hx.trans hy.symm))
    rw [heq]
  | @cons u m z hadj rest ih =>
    have hm_ne : m.1 ≠ Fin.last n :=
      havoid m (List.mem_cons_of_mem u rest.start_mem_support)
    obtain ⟨mi, hmi⟩ := exists_castSucc_of_ne_last hm_ne
    have hm_mem : mi ∈ {i : Fin n | restrictColoring c i = a ∨ restrictColoring c i = b} := by
      change c mi.castSucc = a ∨ c mi.castSucc = b
      rw [hmi]
      exact m.2
    let m' : {i : Fin n | restrictColoring c i = a ∨ restrictColoring c i = b} := ⟨mi, hm_mem⟩
    have hadj' : ((G.comap Fin.castSucc).induce
        {i : Fin n | restrictColoring c i = a ∨ restrictColoring c i = b}).Adj x' m' := by
      change G.Adj x'.1.castSucc mi.castSucc
      rw [hx, hmi]
      exact hadj
    have hrest : ∀ q ∈ rest.support, q.1 ≠ Fin.last n :=
      fun q hq => havoid q (List.mem_cons_of_mem u hq)
    exact hadj'.reachable.trans (ih hrest hmi hy)

private lemma exists_avoiding_or_from_last {n k : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {c : G.Coloring (Fin k)} {a b : Fin k}
    {x y : {v : Fin (n + 1) | c v = a ∨ c v = b}}
    (w : (G.induce {v : Fin (n + 1) | c v = a ∨ c v = b}).Walk x y)
    (hy : y.1 ≠ Fin.last n) :
    (∀ z ∈ w.support, z.1 ≠ Fin.last n) ∨
    ∃ p : {v : Fin (n + 1) | c v = a ∨ c v = b},
      p.1 ≠ Fin.last n ∧ G.Adj (Fin.last n) p.1 ∧
      ∃ w₁ : (G.induce {v : Fin (n + 1) | c v = a ∨ c v = b}).Walk p y,
        ∀ z ∈ w₁.support, z.1 ≠ Fin.last n := by
  induction w with
  | nil =>
    left
    intro q hq
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
    rw [hq]
    exact hy
  | @cons u m z hadj rest ih =>
    rcases ih hy with havoid | ⟨p, hp_ne, hp_adj, w₁, hw₁⟩
    · by_cases hu : u.1 = Fin.last n
      · right
        have hm_ne : m.1 ≠ Fin.last n := havoid m rest.start_mem_support
        have hadj_last : G.Adj (Fin.last n) m.1 := by
          have h1 : G.Adj u.1 m.1 := hadj
          rw [hu] at h1
          exact h1
        exact ⟨m, hm_ne, hadj_last, rest, havoid⟩
      · left
        intro q hq
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact hu
        · exact havoid q hq'
    · right
      exact ⟨p, hp_ne, hp_adj, w₁, hw₁⟩

private lemma exists_free_color_of_two_same_neighbors {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hk : G.maxDegree + 1 ≤ k)
    (c : G.Coloring (Fin k)) (v u₁ u₂ : Fin n)
    (hu₁ : G.Adj v u₁) (hu₂ : G.Adj v u₂) (hne : u₁ ≠ u₂) (hcol : c u₁ = c u₂) :
    ∃ d : Fin k, c v ≠ d ∧ ∀ u : Fin n, G.Adj v u → c u ≠ d := by
  let N : Finset (Fin n) := G.neighborFinset v
  have hu₁N : u₁ ∈ N := (SimpleGraph.mem_neighborFinset G v u₁).mpr hu₁
  have hu₂N : u₂ ∈ N := (SimpleGraph.mem_neighborFinset G v u₂).mpr hu₂
  let S : Finset (Fin k) := (N.erase u₂).image c
  let used : Finset (Fin k) := insert (c v) S
  have hcard_S : S.card ≤ N.card - 1 := by
    calc
      S.card ≤ (N.erase u₂).card := Finset.card_image_le
      _ = N.card - 1 := Finset.card_erase_of_mem hu₂N
  have hposN : 1 ≤ N.card := Finset.one_le_card.mpr ⟨u₂, hu₂N⟩
  have hN_le : N.card ≤ G.maxDegree := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree v
  have hcard_used : used.card < (Finset.univ : Finset (Fin k)).card := by
    have h1 : used.card ≤ S.card + 1 := Finset.card_insert_le (c v) S
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hex : ∃ d : Fin k, d ∉ used := by
    by_contra hall
    have hall' : ∀ d : Fin k, d ∈ used :=
      fun d => Classical.byContradiction fun hd => hall ⟨d, hd⟩
    have huniv : used = Finset.univ := Finset.eq_univ_iff_forall.mpr hall'
    rw [huniv] at hcard_used
    exact lt_irrefl _ hcard_used
  obtain ⟨d, hd_notMem⟩ := hex
  refine ⟨d, ?_, ?_⟩
  · intro hEq
    exact hd_notMem (by rw [← hEq]; exact Finset.mem_insert_self _ _)
  · intro u hvu hcu
    have huN : u ∈ N := (SimpleGraph.mem_neighborFinset G v u).mpr hvu
    have hd_in_S : d ∈ S := by
      by_cases hu2 : u = u₂
      · rw [← hcu, hu2, ← hcol]
        exact Finset.mem_image_of_mem c (Finset.mem_erase.mpr ⟨hne, hu₁N⟩)
      · rw [← hcu]
        exact Finset.mem_image_of_mem c (Finset.mem_erase.mpr ⟨hu2, huN⟩)
    exact hd_notMem (Finset.mem_insert_of_mem hd_in_S)

/-- Case 1 of the lifting lemma: when `c (Fin.last n) ∉ {a, b}`, the `(a, b)`-component of `root'`
in `G'` is identical to the `(a, b)`-component of `root'.castSucc` in `G`, so one Kempe swap
lifts the step directly. -/
private lemma lift_step_of_ne_both {n k : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (c : G.Coloring (Fin k)) (c' : (G.comap Fin.castSucc).Coloring (Fin k))
    (a b : Fin k) (hab : a ≠ b)
    (root' : {i : Fin n | restrictColoring c i = a ∨ restrictColoring c i = b})
    (hspec' : ∀ i : Fin n,
      let allowed' : Set (Fin n) := {j | restrictColoring c j = a ∨ restrictColoring c j = b}
      let onComp' := ∃ hi : i ∈ allowed',
        ((G.comap Fin.castSucc).induce allowed').Reachable root' ⟨i, hi⟩
      (onComp' → c' i = Equiv.swap a b (restrictColoring c i)) ∧
      (¬ onComp' → c' i = restrictColoring c i))
    (hna : c (Fin.last n) ≠ a) (hnb : c (Fin.last n) ≠ b) :
    ∃ c₁ : G.Coloring (Fin k),
      IsKempeChange G c c₁ ∧ restrictColoring c₁ = c' := by
  let allowed : Set (Fin (n + 1)) := {v | c v = a ∨ c v = b}
  let allowed' : Set (Fin n) := {i | restrictColoring c i = a ∨ restrictColoring c i = b}
  let root : allowed := ⟨root'.1.castSucc, root'.2⟩
  obtain ⟨c₁, hc₁, hspec₁⟩ := exists_kempeSwap G c a b hab root
  refine ⟨c₁, hc₁, DFunLike.ext _ _ fun i => ?_⟩
  have hcomp_iff :
      (∃ hi : i.castSucc ∈ allowed, (G.induce allowed).Reachable root ⟨i.castSucc, hi⟩) ↔
      (∃ hi : i ∈ allowed', ((G.comap Fin.castSucc).induce allowed').Reachable root' ⟨i, hi⟩) := by
    constructor
    · rintro ⟨hi, ⟨w⟩⟩
      have havoid : ∀ z ∈ w.support, z.1 ≠ Fin.last n := by
        intro z _ hz
        rcases z.2 with ha | hb
        · rw [hz] at ha; exact hna ha
        · rw [hz] at hb; exact hnb hb
      exact ⟨hi, reachable_of_walk_avoid_last w havoid rfl rfl⟩
    · rintro ⟨hi, hr⟩
      exact ⟨hi, reachable_castSucc_of_reachable hr⟩
  by_cases hi : ∃ h : i ∈ allowed',
      ((G.comap Fin.castSucc).induce allowed').Reachable root' ⟨i, h⟩
  · have hiG := hcomp_iff.mpr hi
    change c₁ i.castSucc = c' i
    rw [(hspec₁ i.castSucc).1 hiG, (hspec' i).1 hi]
    rfl
  · have hniG : ¬ (∃ h : i.castSucc ∈ allowed,
        (G.induce allowed).Reachable root ⟨i.castSucc, h⟩) :=
      fun h => hi (hcomp_iff.mp h)
    change c₁ i.castSucc = c' i
    rw [(hspec₁ i.castSucc).2 hniG, (hspec' i).2 hi]
    rfl

/-- Case 2 of the lifting lemma when `c (Fin.last n) = a` (Subcases 2a, 2b, and 2c). -/
private lemma lift_step_of_eq_left {n k : ℕ} {G : SimpleGraph (Fin (n + 1))}
    [DecidableRel G.Adj] (hk : G.maxDegree + 1 ≤ k)
    (c : G.Coloring (Fin k)) (c' : (G.comap Fin.castSucc).Coloring (Fin k))
    (a b : Fin k) (hab : a ≠ b)
    (root' : {i : Fin n | restrictColoring c i = a ∨ restrictColoring c i = b})
    (hspec' : ∀ i : Fin n,
      let allowed' : Set (Fin n) := {j | restrictColoring c j = a ∨ restrictColoring c j = b}
      let onComp' := ∃ hi : i ∈ allowed',
        ((G.comap Fin.castSucc).induce allowed').Reachable root' ⟨i, hi⟩
      (onComp' → c' i = Equiv.swap a b (restrictColoring c i)) ∧
      (¬ onComp' → c' i = restrictColoring c i))
    (hlast : c (Fin.last n) = a) :
    ∃ c₁ : G.Coloring (Fin k),
      Relation.ReflTransGen (IsKempeChange G) c c₁ ∧ restrictColoring c₁ = c' := by
  let allowed : Set (Fin (n + 1)) := {v | c v = a ∨ c v = b}
  let allowed' : Set (Fin n) := {i | restrictColoring c i = a ∨ restrictColoring c i = b}
  let onComp' (i : Fin n) : Prop :=
    ∃ hi : i ∈ allowed', ((G.comap Fin.castSucc).induce allowed').Reachable root' ⟨i, hi⟩
  let root : allowed := ⟨root'.1.castSucc, root'.2⟩
  by_cases h2a : ∀ j : Fin n, G.Adj (Fin.last n) j.castSucc → c j.castSucc = b → ¬ onComp' j
  · -- Subcase 2a: `v` has no `b`-neighbor in `C`; swapping `(a, b)` at `root` in `G` lifts directly.
    obtain ⟨c₁, hc₁, hspec₁⟩ := exists_kempeSwap G c a b hab root
    refine ⟨c₁, Relation.ReflTransGen.single hc₁, DFunLike.ext _ _ fun i => ?_⟩
    have hcomp_iff :
        (∃ hi : i.castSucc ∈ allowed, (G.induce allowed).Reachable root ⟨i.castSucc, hi⟩) ↔
        onComp' i := by
      constructor
      · rintro ⟨hi, ⟨w⟩⟩
        rcases exists_avoiding_or_from_last w.reverse (Fin.castSucc_ne_last root'.1) with
          havoid | ⟨p, hp_ne, hp_adj, w₁, hw₁⟩
        · exact ⟨hi, (reachable_of_walk_avoid_last w.reverse havoid rfl rfl).symm⟩
        · obtain ⟨j, hj⟩ := exists_castSucc_of_ne_last hp_ne
          have hadj_j : G.Adj (Fin.last n) j.castSucc := by rwa [hj]
          have hcj : c j.castSucc = b := by
            have hmem : c j.castSucc = a ∨ c j.castSucc = b := by
              rw [hj]
              exact p.2
            rcases hmem with ha | hb
            · exact False.elim (c.valid hadj_j (hlast.trans ha.symm))
            · exact hb
          have hj_mem : j ∈ allowed' := Or.inr hcj
          have hreach_j : ((G.comap Fin.castSucc).induce allowed').Reachable root' ⟨j, hj_mem⟩ :=
            (reachable_of_walk_avoid_last w₁ hw₁ hj rfl).symm
          exact False.elim (h2a j hadj_j hcj ⟨hj_mem, hreach_j⟩)
      · rintro ⟨hi, hr⟩
        exact ⟨hi, reachable_castSucc_of_reachable hr⟩
    by_cases hi : onComp' i
    · have hiG := hcomp_iff.mpr hi
      change c₁ i.castSucc = c' i
      rw [(hspec₁ i.castSucc).1 hiG, (hspec' i).1 hi]
      rfl
    · have hniG : ¬ (∃ h : i.castSucc ∈ allowed,
          (G.induce allowed).Reachable root ⟨i.castSucc, h⟩) :=
        fun h => hi (hcomp_iff.mp h)
      change c₁ i.castSucc = c' i
      rw [(hspec₁ i.castSucc).2 hniG, (hspec' i).2 hi]
      rfl
  · by_cases h2b : ∀ j : Fin n, G.Adj (Fin.last n) j.castSucc → c j.castSucc = b → onComp' j
    · -- Subcase 2b: every `b`-neighbor of `v` lies in `C`; the component in `G` is `C ∪ {v}`.
      obtain ⟨c₁, hc₁, hspec₁⟩ := exists_kempeSwap G c a b hab root
      refine ⟨c₁, Relation.ReflTransGen.single hc₁, DFunLike.ext _ _ fun i => ?_⟩
      have hcomp_iff :
          (∃ hi : i.castSucc ∈ allowed, (G.induce allowed).Reachable root ⟨i.castSucc, hi⟩) ↔
          onComp' i := by
        constructor
        · rintro ⟨hi, ⟨w⟩⟩
          rcases exists_avoiding_or_from_last w (Fin.castSucc_ne_last i) with
            havoid | ⟨p, hp_ne, hp_adj, w₁, hw₁⟩
          · exact ⟨hi, reachable_of_walk_avoid_last w havoid rfl rfl⟩
          · obtain ⟨j, hj⟩ := exists_castSucc_of_ne_last hp_ne
            have hadj_j : G.Adj (Fin.last n) j.castSucc := by rwa [hj]
            have hcj : c j.castSucc = b := by
              have hmem : c j.castSucc = a ∨ c j.castSucc = b := by
                rw [hj]
                exact p.2
              rcases hmem with ha | hb
              · exact False.elim (c.valid hadj_j (hlast.trans ha.symm))
              · exact hb
            obtain ⟨hj_mem, hr_j⟩ := h2b j hadj_j hcj
            have hji : ((G.comap Fin.castSucc).induce allowed').Reachable ⟨j, hj_mem⟩ ⟨i, hi⟩ :=
              reachable_of_walk_avoid_last w₁ hw₁ hj rfl
            exact ⟨hi, hr_j.trans hji⟩
        · rintro ⟨hi, hr⟩
          exact ⟨hi, reachable_castSucc_of_reachable hr⟩
      by_cases hi : onComp' i
      · have hiG := hcomp_iff.mpr hi
        change c₁ i.castSucc = c' i
        rw [(hspec₁ i.castSucc).1 hiG, (hspec' i).1 hi]
        rfl
      · have hniG : ¬ (∃ h : i.castSucc ∈ allowed,
            (G.induce allowed).Reachable root ⟨i.castSucc, h⟩) :=
          fun h => hi (hcomp_iff.mp h)
        change c₁ i.castSucc = c' i
        rw [(hspec₁ i.castSucc).2 hniG, (hspec' i).2 hi]
        rfl
    · -- Subcase 2c: `v` has two distinct `b`-neighbors; recolor `v` to a free color `d`, then Case 1.
      have h1 : ∃ j₁ : Fin n, G.Adj (Fin.last n) j₁.castSucc ∧ c j₁.castSucc = b ∧ onComp' j₁ := by
        by_contra hnone
        apply h2a
        intro j hadj hcb hon
        exact hnone ⟨j, hadj, hcb, hon⟩
      have h2 : ∃ j₂ : Fin n, G.Adj (Fin.last n) j₂.castSucc ∧ c j₂.castSucc = b ∧ ¬ onComp' j₂ := by
        by_contra hnone
        apply h2b
        intro j hadj hcb
        exact Classical.byContradiction fun hnot => hnone ⟨j, hadj, hcb, hnot⟩
      obtain ⟨j₁, hadj₁, hcb₁, hon₁⟩ := h1
      obtain ⟨j₂, hadj₂, hcb₂, hnot₂⟩ := h2
      have hj_ne : j₁.castSucc ≠ j₂.castSucc := by
        intro hEq
        have hEq' : j₁ = j₂ := Fin.castSucc_injective n hEq
        rw [hEq'] at hon₁
        exact hnot₂ hon₁
      obtain ⟨d, hcd, hfree⟩ := exists_free_color_of_two_same_neighbors G hk c
        (Fin.last n) j₁.castSucc j₂.castSucc hadj₁ hadj₂ hj_ne (hcb₁.trans hcb₂.symm)
      obtain ⟨c_mid, hstep_mid, hmid_last, hmid_other⟩ :=
        exists_singleton_kempeSwap G c (Fin.last n) d hcd hfree
      have hres_mid : restrictColoring c_mid = restrictColoring c :=
        DFunLike.ext _ _ fun i => hmid_other i.castSucc (Fin.castSucc_ne_last i)
      have hda : c_mid (Fin.last n) ≠ a := by
        rw [hmid_last, ← hlast]
        exact hcd.symm
      have hdb : c_mid (Fin.last n) ≠ b := by
        rw [hmid_last, ← hcb₁]
        exact (hfree j₁.castSucc hadj₁).symm
      have htrans : ∀ (cm : (G.comap Fin.castSucc).Coloring (Fin k)),
          cm = restrictColoring c →
          ∃ r : {i : Fin n | cm i = a ∨ cm i = b},
            ∀ i : Fin n,
              let allowed_m : Set (Fin n) := {j | cm j = a ∨ cm j = b}
              let onComp_m := ∃ hi : i ∈ allowed_m,
                ((G.comap Fin.castSucc).induce allowed_m).Reachable r ⟨i, hi⟩
              (onComp_m → c' i = Equiv.swap a b (cm i)) ∧
              (¬ onComp_m → c' i = cm i) := by
        intro cm hcm
        subst hcm
        exact ⟨root', hspec'⟩
      obtain ⟨r_mid, hspec_mid⟩ := htrans (restrictColoring c_mid) hres_mid
      obtain ⟨c₁, hstep₁, hres₁⟩ :=
        lift_step_of_ne_both c_mid c' a b hab r_mid hspec_mid hda hdb
      exact ⟨c₁, Relation.ReflTransGen.head hstep_mid (Relation.ReflTransGen.single hstep₁), hres₁⟩

/-- Lifting any single Kempe change in `G' = G.comap Fin.castSucc` to at most two Kempe changes
in `G`. -/
private lemma lift_kempe_step {n k : ℕ} {G : SimpleGraph (Fin (n + 1))}
    [DecidableRel G.Adj] (hk : G.maxDegree + 1 ≤ k)
    (c : G.Coloring (Fin k)) (c' : (G.comap Fin.castSucc).Coloring (Fin k))
    (hstep : IsKempeChange (G.comap Fin.castSucc) (restrictColoring c) c') :
    ∃ c₁ : G.Coloring (Fin k),
      Relation.ReflTransGen (IsKempeChange G) c c₁ ∧ restrictColoring c₁ = c' := by
  obtain ⟨a, b, hab, root', hspec'⟩ := hstep
  by_cases ha : c (Fin.last n) = a
  · exact lift_step_of_eq_left hk c c' a b hab root' hspec' ha
  · by_cases hb : c (Fin.last n) = b
    · have hset : {j : Fin n | restrictColoring c j = b ∨ restrictColoring c j = a} =
          {j : Fin n | restrictColoring c j = a ∨ restrictColoring c j = b} := by
        ext j
        exact Or.comm
      let root'' : {j : Fin n | restrictColoring c j = b ∨ restrictColoring c j = a} :=
        ⟨root'.1, hset.symm ▸ root'.2⟩
      have hspec'' : ∀ i : Fin n,
          let allowed'' : Set (Fin n) :=
            {j | restrictColoring c j = b ∨ restrictColoring c j = a}
          let onComp'' := ∃ hi : i ∈ allowed'',
            ((G.comap Fin.castSucc).induce allowed'').Reachable root'' ⟨i, hi⟩
          (onComp'' → c' i = Equiv.swap b a (restrictColoring c i)) ∧
          (¬ onComp'' → c' i = restrictColoring c i) := by
        intro i
        rw [Equiv.swap_comm]
        have hiff :
            (∃ hi : i ∈ {j : Fin n | restrictColoring c j = b ∨ restrictColoring c j = a},
              ((G.comap Fin.castSucc).induce
                {j : Fin n | restrictColoring c j = b ∨ restrictColoring c j = a}).Reachable
                root'' ⟨i, hi⟩) ↔
            (∃ hi : i ∈ {j : Fin n | restrictColoring c j = a ∨ restrictColoring c j = b},
              ((G.comap Fin.castSucc).induce
                {j : Fin n | restrictColoring c j = a ∨ restrictColoring c j = b}).Reachable
                root' ⟨i, hi⟩) := by
          let G' := G.comap Fin.castSucc
          have hsub : ∀ {s₁ s₂ : Set (Fin n)} (hs : s₁ = s₂)
              {r₁ u₁ : s₁} {r₂ u₂ : s₂}, (r₁ : Fin n) = r₂ → (u₁ : Fin n) = u₂ →
              ((G'.induce s₁).Reachable r₁ u₁ ↔ (G'.induce s₂).Reachable r₂ u₂) := by
            intro s₁ s₂ hs r₁ u₁ r₂ u₂ hr hu
            subst hs
            have hr' : r₁ = r₂ := Subtype.ext hr
            have hu' : u₁ = u₂ := Subtype.ext hu
            subst hr'
            subst hu'
            exact Iff.rfl
          constructor
          · rintro ⟨hi, hr⟩
            exact ⟨hset ▸ hi, (hsub hset rfl rfl).mp hr⟩
          · rintro ⟨hi, hr⟩
            exact ⟨hset.symm ▸ hi, (hsub hset rfl rfl).mpr hr⟩
        exact ⟨fun h => (hspec' i).1 (hiff.mp h), fun h => (hspec' i).2 (fun h1 => h (hiff.mpr h1))⟩
      exact lift_step_of_eq_left hk c c' b a hab.symm root'' hspec'' hb
    · obtain ⟨c₁, hc₁, hres₁⟩ := lift_step_of_ne_both c c' a b hab root' hspec' ha hb
      exact ⟨c₁, Relation.ReflTransGen.single hc₁, hres₁⟩

private lemma lift_kempe_chain {n k : ℕ} {G : SimpleGraph (Fin (n + 1))}
    [DecidableRel G.Adj] (hk : G.maxDegree + 1 ≤ k)
    (source : G.Coloring (Fin k)) (target' : (G.comap Fin.castSucc).Coloring (Fin k))
    (hchain : Relation.ReflTransGen (IsKempeChange (G.comap Fin.castSucc))
      (restrictColoring source) target') :
    ∃ c_end : G.Coloring (Fin k),
      Relation.ReflTransGen (IsKempeChange G) source c_end ∧ restrictColoring c_end = target' := by
  induction hchain with
  | refl => exact ⟨source, .refl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨c₁, h1, hres₁⟩ := ih
    rw [← hres₁] at hstep
    obtain ⟨c₂, h2, hres₂⟩ := lift_kempe_step hk c₁ _ hstep
    exact ⟨c₂, h1.trans h2, hres₂⟩

/-- Main induction proving Las Vergnas–Meyniel Kempe recolorability for all `k ≥ Δ(G) + 1`. -/
private lemma isRecolorable_of_maxDegree_add_one_le :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ),
      G.maxDegree + 1 ≤ k → IsRecolorable G k
  | 0, G, _, _, _ => isRecolorable_of_le_one_vertices G (Nat.zero_le 1)
  | n + 1, G, _, k, hk => by
    intro source target
    let _ : DecidableRel (G.comap Fin.castSucc).Adj :=
      fun i j => Classical.propDecidable ((G.comap Fin.castSucc).Adj i j)
    have hdeg' : (G.comap Fin.castSucc).maxDegree + 1 ≤ k :=
      (Nat.add_le_add_right (maxDegree_comap_castSucc_le G) 1).trans hk
    have hchain' : Relation.ReflTransGen (IsKempeChange (G.comap Fin.castSucc))
        (restrictColoring source) (restrictColoring target) :=
      isRecolorable_of_maxDegree_add_one_le n (G.comap Fin.castSucc) k hdeg'
        (restrictColoring source) (restrictColoring target)
    obtain ⟨c_end, hG_chain, hagree⟩ := lift_kempe_chain hk source (restrictColoring target) hchain'
    by_cases hlast : c_end (Fin.last n) = target (Fin.last n)
    · have heq : c_end = target := by
        refine DFunLike.ext _ _ fun u => Fin.lastCases hlast (fun i => ?_) u
        have hi := DFunLike.congr_fun hagree i
        exact hi
      rw [heq] at hG_chain
      exact hG_chain
    · have hfree : ∀ u : Fin (n + 1), G.Adj (Fin.last n) u → c_end u ≠ target (Fin.last n) := by
        intro u huv
        have hne : u ≠ Fin.last n := (G.ne_of_adj huv).symm
        obtain ⟨i, rfl⟩ := exists_castSucc_of_ne_last hne
        have hi : c_end i.castSucc = target i.castSucc := DFunLike.congr_fun hagree i
        rw [hi]
        exact target.valid huv.symm
      obtain ⟨c_final, hfinal_step, hfinal_last, hfinal_other⟩ :=
        exists_singleton_kempeSwap G c_end (Fin.last n) (target (Fin.last n)) hlast hfree
      have heq : c_final = target := by
        refine DFunLike.ext _ _ fun u => Fin.lastCases hfinal_last (fun i => ?_) u
        rw [hfinal_other i.castSucc (Fin.castSucc_ne_last i)]
        exact DFunLike.congr_fun hagree i
      rw [← heq]
      exact hG_chain.tail hfinal_step

end OMA.Proof_arxiv_2502_10147_R1_H1

theorem OMA.solution : OMA.R_arxiv_2502_10147_R1.H1 := by
  intro n G k
  let _ : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  intro hk
  exact OMA.Proof_arxiv_2502_10147_R1_H1.isRecolorable_of_maxDegree_add_one_le n G k hk
