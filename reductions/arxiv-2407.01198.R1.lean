import OMAStatements.S_arxiv_2407_01198
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction of `arxiv-2407.01198`

We establish the complete algebraic reduction for the order-2 case (`|A| = 2`, minimum degree
at least 3) of the zero-weight cycle conjecture (`arxiv-2407.01198`):
- every finite abelian group `A` of order 2 has exponent 2 and a unique nonzero element;
- walk weights are additive under concatenation and satisfy an exact reversal identity;
- any topological `K₄` (four distinct branch vertices joined pairwise by six internally
  vertex-disjoint simple paths) produces seven simple cycles (four triangles and three
  four-cycles) whose weights sum to `0` in any exponent-2 abelian group; since `7` is odd,
  at least one of those seven cycles has weight `0`.

This reduces `OMA.S_arxiv_2407_01198.main` to two non-vacuous hypotheses:
- `H1`: Dirac's 1952 topological `K₄` theorem (every finite simple graph of minimum degree
  at least 3 contains a `K₄`-subdivision);
- `H2`: the remaining cases `|A| ≥ 3` of the conjecture.
-/

namespace OMA.R_arxiv_2407_01198_R1

/-- Dirac's 1952 topological `K₄` theorem: every finite simple graph of minimum degree at
least 3 contains four distinct branch vertices joined pairwise by six internally
vertex-disjoint simple paths. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    ∃ (u : Fin 4 → V) (p : ∀ (i j : Fin 4), i < j → G.Walk (u i) (u j)),
      Function.Injective u ∧
      (∀ (i j : Fin 4) (h : i < j), (p i j h).IsPath) ∧
      (∀ (i j k : Fin 4) (h : i < j), u k ∈ (p i j h).support → k = i ∨ k = j) ∧
      (∀ (i₁ j₁ : Fin 4) (h₁ : i₁ < j₁) (i₂ j₂ : Fin 4) (h₂ : i₂ < j₂),
        (i₁, j₁) ≠ (i₂, j₂) →
        ∀ w, w ∈ (p i₁ j₁ h₁).support → w ∈ (p i₂ j₂ h₂).support →
          w = u i₁ ∨ w = u j₁)

/-- Remaining cases `|A| ≥ 3` of the minimum-degree `|A| + 1` zero-weight cycle conjecture. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wv : V → A) (we : Sym2 V → A),
    3 ≤ Fintype.card A →
    Fintype.card A + 1 ≤ G.minDegree →
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ OMA.S_arxiv_2407_01198.cycleWeight G wv we c = 0

lemma exists_unique_nonzero_of_card_two {A : Type} [AddCommGroup A] [Fintype A]
    (hA : Fintype.card A = 2) :
    ∃ g : A, g ≠ 0 ∧ (∀ x : A, x = 0 ∨ x = g) ∧ (∀ x : A, x + x = 0) := by
  classical
  have hgt : 1 < Fintype.card A := by omega
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hgt
  obtain ⟨g, hg⟩ : ∃ g : A, g ≠ 0 := by
    by_cases hx : x = 0
    · exact ⟨y, fun hy => hxy (hx.trans hy.symm)⟩
    · exact ⟨x, hx⟩
  have hsub : ({0, g} : Finset A) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hg.symm, hA]
  have hall : ∀ a : A, a = 0 ∨ a = g := by
    intro a
    have ha : a ∈ ({0, g} : Finset A) := by
      rw [hsub]
      exact Finset.mem_univ a
    simpa [Finset.mem_insert, Finset.mem_singleton] using ha
  have hgg : g + g = 0 := by
    rcases hall (g + g) with h0 | hg'
    · exact h0
    · exfalso
      have : g = 0 := add_left_cancel (hg'.trans (add_zero g).symm)
      exact hg this
  refine ⟨g, hg, hall, fun a => ?_⟩
  rcases hall a with rfl | rfl
  · simp
  · exact hgg

lemma exists_zero_of_k4_parity {A : Type} [AddCommGroup A] [Fintype A]
    (hA : Fintype.card A = 2)
    (a0 a1 a2 a3 e01 e02 e03 e12 e13 e23 : A) :
    a0 + a1 + a2 + e01 + e12 + e02 = 0 ∨
    a0 + a1 + a3 + e01 + e13 + e03 = 0 ∨
    a0 + a2 + a3 + e02 + e23 + e03 = 0 ∨
    a1 + a2 + a3 + e12 + e23 + e13 = 0 ∨
    a0 + a1 + a2 + a3 + e01 + e12 + e23 + e03 = 0 ∨
    a0 + a1 + a2 + a3 + e01 + e13 + e23 + e02 = 0 ∨
    a0 + a1 + a2 + a3 + e02 + e12 + e13 + e03 = 0 := by
  obtain ⟨g, hg, hall, h2⟩ := exists_unique_nonzero_of_card_two hA
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2', h3, h4, h5, h6, h7⟩
  have e1 : a0 + a1 + a2 + e01 + e12 + e02 = g := (hall _).resolve_left h1
  have e2 : a0 + a1 + a3 + e01 + e13 + e03 = g := (hall _).resolve_left h2'
  have e3 : a0 + a2 + a3 + e02 + e23 + e03 = g := (hall _).resolve_left h3
  have e4 : a1 + a2 + a3 + e12 + e23 + e13 = g := (hall _).resolve_left h4
  have e5 : a0 + a1 + a2 + a3 + e01 + e12 + e23 + e03 = g := (hall _).resolve_left h5
  have e6 : a0 + a1 + a2 + a3 + e01 + e13 + e23 + e02 = g := (hall _).resolve_left h6
  have e7 : a0 + a1 + a2 + a3 + e02 + e12 + e13 + e03 = g := (hall _).resolve_left h7
  have hsum :
      (a0 + a1 + a2 + e01 + e12 + e02) +
      (a0 + a1 + a3 + e01 + e13 + e03) +
      (a0 + a2 + a3 + e02 + e23 + e03) +
      (a1 + a2 + a3 + e12 + e23 + e13) +
      (a0 + a1 + a2 + a3 + e01 + e12 + e23 + e03) +
      (a0 + a1 + a2 + a3 + e01 + e13 + e23 + e02) +
      (a0 + a1 + a2 + a3 + e02 + e12 + e13 + e03) = 0 := by
    have h6x : ∀ x : A, 6 • x = 0 := fun x => by
      rw [show (6 : ℕ) = 3 * 2 by rfl, mul_nsmul, two_nsmul]
      exact h2 (3 • x)
    have h4x : ∀ x : A, 4 • x = 0 := fun x => by
      rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul, two_nsmul]
      exact h2 (2 • x)
    have hcollect :
        (a0 + a1 + a2 + e01 + e12 + e02) +
        (a0 + a1 + a3 + e01 + e13 + e03) +
        (a0 + a2 + a3 + e02 + e23 + e03) +
        (a1 + a2 + a3 + e12 + e23 + e13) +
        (a0 + a1 + a2 + a3 + e01 + e12 + e23 + e03) +
        (a0 + a1 + a2 + a3 + e01 + e13 + e23 + e02) +
        (a0 + a1 + a2 + a3 + e02 + e12 + e13 + e03) =
        6 • a0 + 6 • a1 + 6 • a2 + 6 • a3 +
        4 • e01 + 4 • e02 + 4 • e03 + 4 • e12 + 4 • e13 + 4 • e23 := by abel
    rw [hcollect, h6x, h6x, h6x, h6x, h4x, h4x, h4x, h4x, h4x, h4x]
    simp
  rw [e1, e2, e3, e4, e5, e6, e7] at hsum
  have h7g : g + g + g + g + g + g + g = g := by
    have hgg : g + g = 0 := h2 g
    calc g + g + g + g + g + g + g
        = (g + g) + (g + g) + (g + g) + g := by abel
      _ = 0 + 0 + 0 + g := by rw [hgg]
      _ = g := by simp
  rw [h7g] at hsum
  exact hg hsum

lemma walkWeight_append {V A : Type} [AddCommGroup A] {G : SimpleGraph V}
    (wv : V → A) (we : Sym2 V → A) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    ((p.append q).support.tail.map wv).sum + ((p.append q).edges.map we).sum =
      ((p.support.tail.map wv).sum + (p.edges.map we).sum) +
      ((q.support.tail.map wv).sum + (q.edges.map we).sum) := by
  simp only [SimpleGraph.Walk.tail_support_append, SimpleGraph.Walk.edges_append,
    List.map_append, List.sum_append]
  abel

lemma walkWeight_reverse_add {V A : Type} [AddCommGroup A] {G : SimpleGraph V}
    (wv : V → A) (we : Sym2 V → A) {u v : V} (p : G.Walk u v) :
    (((p.reverse.support.tail.map wv).sum + (p.reverse.edges.map we).sum) + wv v) =
      (((p.support.tail.map wv).sum + (p.edges.map we).sum) + wv u) := by
  have hsup : (p.reverse.support.map wv).sum = (p.support.map wv).sum := by
    rw [SimpleGraph.Walk.support_reverse, List.map_reverse]
    exact (List.reverse_perm _).sum_eq
  have hedg : (p.reverse.edges.map we).sum = (p.edges.map we).sum := by
    rw [SimpleGraph.Walk.edges_reverse, List.map_reverse]
    exact (List.reverse_perm _).sum_eq
  have hcons1 : p.support = u :: p.support.tail := (SimpleGraph.Walk.cons_tail_support p).symm
  have hcons2 : p.reverse.support = v :: p.reverse.support.tail :=
    (SimpleGraph.Walk.cons_tail_support p.reverse).symm
  have h1 : (p.support.map wv).sum = wv u + (p.support.tail.map wv).sum := by
    conv_lhs => rw [hcons1]
    simp only [List.map_cons, List.sum_cons]
  have h2 : (p.reverse.support.map wv).sum = wv v + (p.reverse.support.tail.map wv).sum := by
    conv_lhs => rw [hcons2]
    simp only [List.map_cons, List.sum_cons]
  rw [h1, h2] at hsup
  rw [hedg]
  calc (p.reverse.support.tail.map wv).sum + (p.edges.map we).sum + wv v
      = (wv v + (p.reverse.support.tail.map wv).sum) + (p.edges.map we).sum := by abel
    _ = (wv u + (p.support.tail.map wv).sum) + (p.edges.map we).sum := by rw [hsup]
    _ = (p.support.tail.map wv).sum + (p.edges.map we).sum + wv u := by abel

lemma isPath_append_of_inter_eq {V : Type} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x, x ∈ p.support → x ∈ q.support → x = v) :
    (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hxp hxq
  have hxq_mem : x ∈ q.support := List.mem_of_mem_tail hxq
  have hxv : x = v := hinter x hxp hxq_mem
  subst hxv
  have hnodup : (x :: q.support.tail).Nodup := by
    rw [SimpleGraph.Walk.cons_tail_support]
    exact hq.support_nodup
  exact (List.nodup_cons.mp hnodup).1 hxq

lemma mem_support_tail_ne_start {V : Type} {G : SimpleGraph V} {u v x : V}
    {p : G.Walk u v} (hp : p.IsPath) (hx : x ∈ p.support.tail) : x ≠ u := by
  intro hxu
  subst hxu
  have hnodup : (x :: p.support.tail).Nodup := by
    rw [SimpleGraph.Walk.cons_tail_support]
    exact hp.support_nodup
  exact (List.nodup_cons.mp hnodup).1 hx

lemma length_pos_of_ne {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (huv : u ≠ v) : 1 ≤ p.length := by
  cases p with
  | nil => exact absurd rfl huv
  | cons _ _ => simp

lemma isCycle_three_paths {V : Type} {G : SimpleGraph V} {u v w : V}
    (huv : u ≠ v) (hvw : v ≠ w) (_huw : u ≠ w)
    {p : G.Walk u v} {q : G.Walk v w} {r : G.Walk w u}
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (hpq : ∀ x, x ∈ p.support → x ∈ q.support → x = v)
    (hpr : ∀ x, x ∈ p.support → x ∈ r.support → x = u)
    (hqr : ∀ x, x ∈ q.support → x ∈ r.support → x = w) :
    ((p.append q).append r).IsCycle := by
  have hpq_path : (p.append q).IsPath := isPath_append_of_inter_eq hp hq hpq
  refine SimpleGraph.Walk.IsPath.isCycle_append hpq_path hr ?_ (Or.inl ?_)
  · intro x hxpq hxr
    have hxr_mem : x ∈ r.support := List.mem_of_mem_tail hxr
    have hxw : x ≠ w := mem_support_tail_ne_start hr hxr
    rw [SimpleGraph.Walk.tail_support_append, List.mem_append] at hxpq
    rcases hxpq with hxp | hxq
    · have hxu : x ≠ u := mem_support_tail_ne_start hp hxp
      exact hxu (hpr x (List.mem_of_mem_tail hxp) hxr_mem)
    · exact hxw (hqr x (List.mem_of_mem_tail hxq) hxr_mem)
  · rw [SimpleGraph.Walk.length_append]
    have h1 := length_pos_of_ne p huv
    have h2 := length_pos_of_ne q hvw
    omega

lemma isCycle_four_paths {V : Type} {G : SimpleGraph V} {u v w z : V}
    (huv : u ≠ v) (hvw : v ≠ w) (_hwz : w ≠ z) (_hzu : z ≠ u)
    {p : G.Walk u v} {q : G.Walk v w} {r : G.Walk w z} {s : G.Walk z u}
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath) (hs : s.IsPath)
    (hpq : ∀ x, x ∈ p.support → x ∈ q.support → x = v)
    (hqr : ∀ x, x ∈ q.support → x ∈ r.support → x = w)
    (hrs : ∀ x, x ∈ r.support → x ∈ s.support → x = z)
    (hsp : ∀ x, x ∈ s.support → x ∈ p.support → x = u)
    (hpr : ∀ x, x ∈ p.support → x ∈ r.support → False)
    (hqs : ∀ x, x ∈ q.support → x ∈ s.support → False) :
    ((p.append q).append (r.append s)).IsCycle := by
  have hpq_path : (p.append q).IsPath := isPath_append_of_inter_eq hp hq hpq
  have hrs_path : (r.append s).IsPath := isPath_append_of_inter_eq hr hs hrs
  refine SimpleGraph.Walk.IsPath.isCycle_append hpq_path hrs_path ?_ (Or.inl ?_)
  · intro x hxpq hxrs
    rw [SimpleGraph.Walk.tail_support_append, List.mem_append] at hxpq hxrs
    rcases hxpq with hxp | hxq
    · have hxp_mem : x ∈ p.support := List.mem_of_mem_tail hxp
      have hxu : x ≠ u := mem_support_tail_ne_start hp hxp
      rcases hxrs with hxr | hxs
      · exact hpr x hxp_mem (List.mem_of_mem_tail hxr)
      · exact hxu (hsp x (List.mem_of_mem_tail hxs) hxp_mem)
    · have hxq_mem : x ∈ q.support := List.mem_of_mem_tail hxq
      rcases hxrs with hxr | hxs
      · have hxw : x ≠ w := mem_support_tail_ne_start hr hxr
        exact hxw (hqr x hxq_mem (List.mem_of_mem_tail hxr))
      · exact hqs x hxq_mem (List.mem_of_mem_tail hxs)
  · rw [SimpleGraph.Walk.length_append]
    have h1 := length_pos_of_ne p huv
    have h2 := length_pos_of_ne q hvw
    omega

lemma exists_zero_cycle_of_k4_subdivision {A V : Type} [AddCommGroup A] [Fintype A]
    {G : SimpleGraph V} (wv : V → A) (we : Sym2 V → A)
    (hA : Fintype.card A = 2)
    (u : Fin 4 → V) (p : ∀ (i j : Fin 4), i < j → G.Walk (u i) (u j))
    (hu : Function.Injective u)
    (hpath : ∀ (i j : Fin 4) (h : i < j), (p i j h).IsPath)
    (hdisj : ∀ (i₁ j₁ : Fin 4) (h₁ : i₁ < j₁) (i₂ j₂ : Fin 4) (h₂ : i₂ < j₂),
      (i₁, j₁) ≠ (i₂, j₂) →
      ∀ w, w ∈ (p i₁ j₁ h₁).support → w ∈ (p i₂ j₂ h₂).support →
        w = u i₁ ∨ w = u j₁) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ OMA.S_arxiv_2407_01198.cycleWeight G wv we c = 0 := by
  let p01 := p 0 1 (by decide)
  let p02 := p 0 2 (by decide)
  let p03 := p 0 3 (by decide)
  let p12 := p 1 2 (by decide)
  let p13 := p 1 3 (by decide)
  let p23 := p 2 3 (by decide)
  have hne : ∀ (i j : Fin 4), i ≠ j → u i ≠ u j := fun i j hij h => hij (hu h)
  have hshare : ∀ (i₁ j₁ : Fin 4) (h₁ : i₁ < j₁) (i₂ j₂ : Fin 4) (h₂ : i₂ < j₂),
      (i₁, j₁) ≠ (i₂, j₂) → ∀ w, w ∈ (p i₁ j₁ h₁).support → w ∈ (p i₂ j₂ h₂).support →
        (w = u i₁ ∨ w = u j₁) ∧ (w = u i₂ ∨ w = u j₂) := by
    intro i₁ j₁ h₁ i₂ j₂ h₂ hneq w hw1 hw2
    exact ⟨hdisj i₁ j₁ h₁ i₂ j₂ h₂ hneq w hw1 hw2,
      hdisj i₂ j₂ h₂ i₁ j₁ h₁ hneq.symm w hw2 hw1⟩
  have h_eq : ∀ (i₁ j₁ i₂ j₂ k : Fin 4) (h₁ : i₁ < j₁) (h₂ : i₂ < j₂),
      (i₁, j₁) ≠ (i₂, j₂) →
      (∀ t, (t = i₁ ∨ t = j₁) → (t = i₂ ∨ t = j₂) → t = k) →
      ∀ w, w ∈ (p i₁ j₁ h₁).support → w ∈ (p i₂ j₂ h₂).support → w = u k := by
    intro i₁ j₁ i₂ j₂ k h₁ h₂ hneq hk w hw1 hw2
    rcases hshare i₁ j₁ h₁ i₂ j₂ h₂ hneq w hw1 hw2 with ⟨hL, hR⟩
    rcases hL with rfl | rfl <;> rcases hR with hR | hR
    · exact congrArg u (hk i₁ (Or.inl rfl) (Or.inl (hu hR)))
    · exact congrArg u (hk i₁ (Or.inl rfl) (Or.inr (hu hR)))
    · exact congrArg u (hk j₁ (Or.inr rfl) (Or.inl (hu hR)))
    · exact congrArg u (hk j₁ (Or.inr rfl) (Or.inr (hu hR)))
  have h_disj : ∀ (i₁ j₁ i₂ j₂ : Fin 4) (h₁ : i₁ < j₁) (h₂ : i₂ < j₂),
      (i₁, j₁) ≠ (i₂, j₂) →
      (∀ t, (t = i₁ ∨ t = j₁) → (t = i₂ ∨ t = j₂) → False) →
      ∀ w, w ∈ (p i₁ j₁ h₁).support → w ∈ (p i₂ j₂ h₂).support → False := by
    intro i₁ j₁ i₂ j₂ h₁ h₂ hneq hno w hw1 hw2
    rcases hshare i₁ j₁ h₁ i₂ j₂ h₂ hneq w hw1 hw2 with ⟨hL, hR⟩
    rcases hL with rfl | rfl <;> rcases hR with hR | hR
    · exact hno i₁ (Or.inl rfl) (Or.inl (hu hR))
    · exact hno i₁ (Or.inl rfl) (Or.inr (hu hR))
    · exact hno j₁ (Or.inr rfl) (Or.inl (hu hR))
    · exact hno j₁ (Or.inr rfl) (Or.inr (hu hR))
  have hp01 : p01.IsPath := hpath 0 1 (by decide)
  have hp02 : p02.IsPath := hpath 0 2 (by decide)
  have hp03 : p03.IsPath := hpath 0 3 (by decide)
  have hp12 : p12.IsPath := hpath 1 2 (by decide)
  have hp13 : p13.IsPath := hpath 1 3 (by decide)
  have hp23 : p23.IsPath := hpath 2 3 (by decide)
  let c012 : G.Walk (u 0) (u 0) := (p01.append p12).append p02.reverse
  let c013 : G.Walk (u 0) (u 0) := (p01.append p13).append p03.reverse
  let c023 : G.Walk (u 0) (u 0) := (p02.append p23).append p03.reverse
  let c123 : G.Walk (u 1) (u 1) := (p12.append p23).append p13.reverse
  let c0123 : G.Walk (u 0) (u 0) := (p01.append p12).append (p23.append p03.reverse)
  let c0132 : G.Walk (u 0) (u 0) := (p01.append p13).append (p23.reverse.append p02.reverse)
  let c0213 : G.Walk (u 0) (u 0) := (p02.append p12.reverse).append (p13.append p03.reverse)
  have hc012 : c012.IsCycle := isCycle_three_paths
    (hne 0 1 (by decide)) (hne 1 2 (by decide)) (hne 0 2 (by decide))
    hp01 hp12 hp02.reverse
    (h_eq 0 1 1 2 1 (by decide) (by decide) (by decide) (by decide))
    (fun x hx1 hx2 => h_eq 0 1 0 2 0 (by decide) (by decide) (by decide) (by decide) x hx1 (by simpa using hx2))
    (fun x hx1 hx2 => h_eq 1 2 0 2 2 (by decide) (by decide) (by decide) (by decide) x hx1 (by simpa using hx2))
  have hc013 : c013.IsCycle := isCycle_three_paths
    (hne 0 1 (by decide)) (hne 1 3 (by decide)) (hne 0 3 (by decide))
    hp01 hp13 hp03.reverse
    (h_eq 0 1 1 3 1 (by decide) (by decide) (by decide) (by decide))
    (fun x hx1 hx2 => h_eq 0 1 0 3 0 (by decide) (by decide) (by decide) (by decide) x hx1 (by simpa using hx2))
    (fun x hx1 hx2 => h_eq 1 3 0 3 3 (by decide) (by decide) (by decide) (by decide) x hx1 (by simpa using hx2))
  have hc023 : c023.IsCycle := isCycle_three_paths
    (hne 0 2 (by decide)) (hne 2 3 (by decide)) (hne 0 3 (by decide))
    hp02 hp23 hp03.reverse
    (h_eq 0 2 2 3 2 (by decide) (by decide) (by decide) (by decide))
    (fun x hx1 hx2 => h_eq 0 2 0 3 0 (by decide) (by decide) (by decide) (by decide) x hx1 (by simpa using hx2))
    (fun x hx1 hx2 => h_eq 2 3 0 3 3 (by decide) (by decide) (by decide) (by decide) x hx1 (by simpa using hx2))
  have hc123 : c123.IsCycle := isCycle_three_paths
    (hne 1 2 (by decide)) (hne 2 3 (by decide)) (hne 1 3 (by decide))
    hp12 hp23 hp13.reverse
    (h_eq 1 2 2 3 2 (by decide) (by decide) (by decide) (by decide))
    (fun x hx1 hx2 => h_eq 1 2 1 3 1 (by decide) (by decide) (by decide) (by decide) x hx1 (by simpa using hx2))
    (fun x hx1 hx2 => h_eq 2 3 1 3 3 (by decide) (by decide) (by decide) (by decide) x hx1 (by simpa using hx2))
  have hc0123 : c0123.IsCycle := isCycle_four_paths
    (hne 0 1 (by decide)) (hne 1 2 (by decide)) (hne 2 3 (by decide)) (hne 3 0 (by decide))
    hp01 hp12 hp23 hp03.reverse
    (h_eq 0 1 1 2 1 (by decide) (by decide) (by decide) (by decide))
    (h_eq 1 2 2 3 2 (by decide) (by decide) (by decide) (by decide))
    (fun x hx1 hx2 => h_eq 2 3 0 3 3 (by decide) (by decide) (by decide) (by decide) x hx1 (by simpa using hx2))
    (fun x hx1 hx2 => h_eq 0 3 0 1 0 (by decide) (by decide) (by decide) (by decide) x (by simpa using hx1) hx2)
    (h_disj 0 1 2 3 (by decide) (by decide) (by decide) (by decide))
    (fun x hx1 hx2 => h_disj 1 2 0 3 (by decide) (by decide) (by decide) (by decide) x hx1 (by simpa using hx2))
  have hc0132 : c0132.IsCycle := isCycle_four_paths
    (hne 0 1 (by decide)) (hne 1 3 (by decide)) (hne 3 2 (by decide)) (hne 2 0 (by decide))
    hp01 hp13 hp23.reverse hp02.reverse
    (h_eq 0 1 1 3 1 (by decide) (by decide) (by decide) (by decide))
    (fun x hx1 hx2 => h_eq 1 3 2 3 3 (by decide) (by decide) (by decide) (by decide) x hx1 (by simpa using hx2))
    (fun x hx1 hx2 => h_eq 2 3 0 2 2 (by decide) (by decide) (by decide) (by decide) x (by simpa using hx1) (by simpa using hx2))
    (fun x hx1 hx2 => h_eq 0 2 0 1 0 (by decide) (by decide) (by decide) (by decide) x (by simpa using hx1) hx2)
    (fun x hx1 hx2 => h_disj 0 1 2 3 (by decide) (by decide) (by decide) (by decide) x hx1 (by simpa using hx2))
    (fun x hx1 hx2 => h_disj 1 3 0 2 (by decide) (by decide) (by decide) (by decide) x hx1 (by simpa using hx2))
  have hc0213 : c0213.IsCycle := isCycle_four_paths
    (hne 0 2 (by decide)) (hne 2 1 (by decide)) (hne 1 3 (by decide)) (hne 3 0 (by decide))
    hp02 hp12.reverse hp13 hp03.reverse
    (fun x hx1 hx2 => h_eq 0 2 1 2 2 (by decide) (by decide) (by decide) (by decide) x hx1 (by simpa using hx2))
    (fun x hx1 hx2 => h_eq 1 2 1 3 1 (by decide) (by decide) (by decide) (by decide) x (by simpa using hx1) hx2)
    (fun x hx1 hx2 => h_eq 1 3 0 3 3 (by decide) (by decide) (by decide) (by decide) x hx1 (by simpa using hx2))
    (fun x hx1 hx2 => h_eq 0 3 0 2 0 (by decide) (by decide) (by decide) (by decide) x (by simpa using hx1) hx2)
    (h_disj 0 2 1 3 (by decide) (by decide) (by decide) (by decide))
    (fun x hx1 hx2 => h_disj 1 2 0 3 (by decide) (by decide) (by decide) (by decide) x (by simpa using hx1) (by simpa using hx2))
  let W : ∀ {x y : V}, G.Walk x y → A :=
    fun q => (q.support.tail.map wv).sum + (q.edges.map we).sum
  let a0 := wv (u 0)
  let a1 := wv (u 1)
  let a2 := wv (u 2)
  let a3 := wv (u 3)
  let e01 := W p01 - a1
  let e02 := W p02 - a2
  let e03 := W p03 - a3
  let e12 := W p12 - a2
  let e13 := W p13 - a3
  let e23 := W p23 - a3
  have hW_app : ∀ {x y z : V} (q₁ : G.Walk x y) (q₂ : G.Walk y z),
      W (q₁.append q₂) = W q₁ + W q₂ := fun q₁ q₂ => walkWeight_append wv we q₁ q₂
  have hW_fwd : ∀ {x y : V} (q : G.Walk x y), W q = (W q - wv y) + wv y := fun q => (sub_add_cancel _ _).symm
  have hW_rev : ∀ {x y : V} (q : G.Walk x y), W q.reverse = (W q - wv y) + wv x := by
    intro x y q
    have hrev := walkWeight_reverse_add wv we q
    change W q.reverse + wv y = W q + wv x at hrev
    have := eq_sub_of_add_eq hrev
    rw [this]
    abel
  have hW01 : W p01 = e01 + a1 := hW_fwd p01
  have hW02 : W p02 = e02 + a2 := hW_fwd p02
  have hW03 : W p03 = e03 + a3 := hW_fwd p03
  have hW12 : W p12 = e12 + a2 := hW_fwd p12
  have hW13 : W p13 = e13 + a3 := hW_fwd p13
  have hW23 : W p23 = e23 + a3 := hW_fwd p23
  have hW02r : W p02.reverse = e02 + a0 := hW_rev p02
  have hW03r : W p03.reverse = e03 + a0 := hW_rev p03
  have hW12r : W p12.reverse = e12 + a1 := hW_rev p12
  have hW13r : W p13.reverse = e13 + a1 := hW_rev p13
  have hW23r : W p23.reverse = e23 + a2 := hW_rev p23
  have hw012 : OMA.S_arxiv_2407_01198.cycleWeight G wv we c012 =
      a0 + a1 + a2 + e01 + e12 + e02 := by
    change W c012 = _
    dsimp only [c012]
    rw [hW_app, hW_app, hW01, hW12, hW02r]
    abel
  have hw013 : OMA.S_arxiv_2407_01198.cycleWeight G wv we c013 =
      a0 + a1 + a3 + e01 + e13 + e03 := by
    change W c013 = _
    dsimp only [c013]
    rw [hW_app, hW_app, hW01, hW13, hW03r]
    abel
  have hw023 : OMA.S_arxiv_2407_01198.cycleWeight G wv we c023 =
      a0 + a2 + a3 + e02 + e23 + e03 := by
    change W c023 = _
    dsimp only [c023]
    rw [hW_app, hW_app, hW02, hW23, hW03r]
    abel
  have hw123 : OMA.S_arxiv_2407_01198.cycleWeight G wv we c123 =
      a1 + a2 + a3 + e12 + e23 + e13 := by
    change W c123 = _
    dsimp only [c123]
    rw [hW_app, hW_app, hW12, hW23, hW13r]
    abel
  have hw0123 : OMA.S_arxiv_2407_01198.cycleWeight G wv we c0123 =
      a0 + a1 + a2 + a3 + e01 + e12 + e23 + e03 := by
    change W c0123 = _
    dsimp only [c0123]
    rw [hW_app, hW_app, hW_app, hW01, hW12, hW23, hW03r]
    abel
  have hw0132 : OMA.S_arxiv_2407_01198.cycleWeight G wv we c0132 =
      a0 + a1 + a2 + a3 + e01 + e13 + e23 + e02 := by
    change W c0132 = _
    dsimp only [c0132]
    rw [hW_app, hW_app, hW_app, hW01, hW13, hW23r, hW02r]
    abel
  have hw0213 : OMA.S_arxiv_2407_01198.cycleWeight G wv we c0213 =
      a0 + a1 + a2 + a3 + e02 + e12 + e13 + e03 := by
    change W c0213 = _
    dsimp only [c0213]
    rw [hW_app, hW_app, hW_app, hW02, hW12r, hW13, hW03r]
    abel
  rcases exists_zero_of_k4_parity hA a0 a1 a2 a3 e01 e02 e03 e12 e13 e23 with
    h | h | h | h | h | h | h
  · exact ⟨u 0, c012, hc012, hw012.trans h⟩
  · exact ⟨u 0, c013, hc013, hw013.trans h⟩
  · exact ⟨u 0, c023, hc023, hw023.trans h⟩
  · exact ⟨u 1, c123, hc123, hw123.trans h⟩
  · exact ⟨u 0, c0123, hc0123, hw0123.trans h⟩
  · exact ⟨u 0, c0132, hc0132, hw0132.trans h⟩
  · exact ⟨u 0, c0213, hc0213, hw0213.trans h⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2407_01198.main := by
  intro h1 h2 A _ _ V _ _ G _ wv we hcard hdeg
  by_cases h2card : Fintype.card A = 2
  · have h3deg : 3 ≤ G.minDegree := by omega
    obtain ⟨u, p, hu, hpath, _, hdisj⟩ := h1 V G h3deg
    exact exists_zero_cycle_of_k4_subdivision wv we h2card u p hu hpath hdisj
  · exact h2 A V G wv we (by omega) hdeg

end OMA.R_arxiv_2407_01198_R1
