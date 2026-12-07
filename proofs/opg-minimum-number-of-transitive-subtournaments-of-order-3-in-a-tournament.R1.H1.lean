-- Credit: @dynamicwebpaige

import OMAReductions.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R1

namespace OMA.P_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R1_H1

open OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament
open OMA.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R1

/-! ### Part 1: Ceiling Bound and Basic Tournament Helpers -/

private lemma ceil_bound_le {n m : ℕ} (h : n * n ≤ 6 * m + 3 * n) :
    ⌈((n : ℚ) * (n - 1) / 6 - (n : ℚ) / 3)⌉₊ ≤ m := by
  apply Nat.ceil_le.mpr
  have hq : ((n * n : ℕ) : ℚ) ≤ ((6 * m + 3 * n : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at hq
  linarith

private lemma exists_tt3_of_le {V : Type} [DecidableEq V] {G : Digraph V} {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂)
    (h : ∃ t : Fin m₂ → V × V × V,
      (∀ i, IsTT3 G (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j))) :
    ∃ t : Fin m₁ → V × V × V,
      (∀ i, IsTT3 G (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j)) := by
  obtain ⟨t, ht, hdisj⟩ := h
  refine ⟨fun i => t ⟨i.val, by omega⟩, fun i => ht ⟨i.val, by omega⟩, ?_⟩
  intro i j hij
  apply hdisj
  intro heq
  exact hij (Fin.ext (congrArg (fun x : Fin m₂ => x.val) heq))

private lemma exists_tt3_zero {V : Type} [DecidableEq V] (G : Digraph V) :
    ∃ t : Fin 0 → V × V × V,
      (∀ i, IsTT3 G (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j)) :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

private lemma exists_tt3_one {V : Type} [DecidableEq V] {G : Digraph V}
    (t₀ : V × V × V) (ht₀ : IsTT3 G t₀) :
    ∃ t : Fin 1 → V × V × V,
      (∀ i, IsTT3 G (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j)) := by
  refine ⟨fun _ => t₀, fun _ => ht₀, ?_⟩
  intro i j hij
  exact False.elim (hij (Subsingleton.elim i j))

private lemma exists_tt3_two {V : Type} [DecidableEq V] {G : Digraph V}
    (t₁ t₂ : V × V × V) (h₁ : IsTT3 G t₁) (h₂ : IsTT3 G t₂)
    (hdisj : Disjoint (arcs t₁) (arcs t₂)) :
    ∃ t : Fin 2 → V × V × V,
      (∀ i, IsTT3 G (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j)) := by
  refine ⟨fun i => if i.val = 0 then t₁ else t₂, ?_, ?_⟩
  · intro i
    by_cases hi : i.val = 0 <;> simp [hi, h₁, h₂]
  · intro i j hij
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
    · exact False.elim (hij (Fin.ext (by omega)))
    · simp [hi0, hj1, hdisj]
    · simp [hi1, hj0, hdisj.symm]
    · exact False.elim (hij (Fin.ext (by omega)))

private lemma tour_ne_of_adj {V : Type} {G : Digraph V} (hT : IsTournament G)
    {u v : V} (h : G.Adj u v) : u ≠ v :=
  fun heq => hT.1 u (heq ▸ h)

private lemma tour_not_adj_of_adj {V : Type} {G : Digraph V} (hT : IsTournament G)
    {u v : V} (h : G.Adj u v) : ¬ G.Adj v u :=
  (hT.2 u v (tour_ne_of_adj hT h)).mp h

private lemma tour_adj_or_adj {V : Type} {G : Digraph V} (hT : IsTournament G)
    {u v : V} (h : u ≠ v) : G.Adj u v ∨ G.Adj v u := by
  by_cases huv : G.Adj u v
  · exact Or.inl huv
  · exact Or.inr ((hT.2 v u h.symm).mpr huv)

private lemma disjoint_arcs_of_inter_card_le_one {V : Type} [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) {t₁ t₂ : V × V × V} (h₁ : IsTT3 G t₁)
    (hint : (({t₁.1, t₁.2.1, t₁.2.2} : Finset V) ∩ {t₂.1, t₂.2.1, t₂.2.2}).card ≤ 1) :
    Disjoint (arcs t₁) (arcs t₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have hadj : G.Adj e.1 e.2 := by
    simp only [arcs, Finset.mem_insert, Finset.mem_singleton] at he₁
    rcases he₁ with rfl | rfl | rfl
    · exact h₁.1
    · exact h₁.2.1
    · exact h₁.2.2
  have hne : e.1 ≠ e.2 := tour_ne_of_adj hT hadj
  have hmem₁ : e.1 ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset V) ∧
      e.2 ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset V) := by
    simp only [arcs, Finset.mem_insert, Finset.mem_singleton] at he₁
    rcases he₁ with rfl | rfl | rfl <;> simp
  have hmem₂ : e.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset V) ∧
      e.2 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset V) := by
    simp only [arcs, Finset.mem_insert, Finset.mem_singleton] at he₂
    rcases he₂ with rfl | rfl | rfl <;> simp
  have hsub : ({e.1, e.2} : Finset V) ⊆
      ({t₁.1, t₁.2.1, t₁.2.2} : Finset V) ∩ {t₂.1, t₂.2.1, t₂.2.2} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hmem₁.1, hmem₂.1⟩
    · exact Finset.mem_inter.mpr ⟨hmem₁.2, hmem₂.2⟩
  have hcard : ({e.1, e.2} : Finset V).card = 2 := Finset.card_pair hne
  have hle := Finset.card_le_card hsub
  omega

private lemma inter_card_le_one_general {V : Type} [DecidableEq V]
    {p₁ p₂ p₃ q₁ q₂ q₃ s : V}
    (h : ∀ u, (u = p₁ ∨ u = p₂ ∨ u = p₃) → (u = q₁ ∨ u = q₂ ∨ u = q₃) → u = s) :
    (({p₁, p₂, p₃} : Finset V) ∩ {q₁, q₂, q₃}).card ≤ 1 := by
  have hsub : (({p₁, p₂, p₃} : Finset V) ∩ {q₁, q₂, q₃}) ⊆ {s} := by
    intro u hu
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    exact h u hu.1 hu.2
  calc (({p₁, p₂, p₃} : Finset V) ∩ {q₁, q₂, q₃}).card
      ≤ ({s} : Finset V).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton s

/-! ### Part 2: Degree Sum Identity and Small Tournaments (n <= 5) -/

private lemma tour_outdeg_add_indeg {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hT : IsTournament G) (v : V) :
    (Finset.univ.filter (fun w => G.Adj v w)).card +
      (Finset.univ.filter (fun w => G.Adj w v)).card = Fintype.card V - 1 := by
  have hdisj : Disjoint (Finset.univ.filter (fun w => G.Adj v w))
      (Finset.univ.filter (fun w => G.Adj w v)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact tour_not_adj_of_adj hT h1 h2
  have hunion : Finset.univ.filter (fun w => G.Adj v w) ∪
      Finset.univ.filter (fun w => G.Adj w v) = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (h | h)
      · exact (tour_ne_of_adj hT h).symm
      · exact tour_ne_of_adj hT h
    · intro hne
      exact tour_adj_or_adj hT hne.symm
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

private lemma tour_sum_outdeg {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hT : IsTournament G) :
    2 * ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card =
      Fintype.card V * (Fintype.card V - 1) := by
  have hswap : ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card =
      ∑ v : V, (Finset.univ.filter (fun w => G.Adj w v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc 2 * ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card
      = ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card +
          ∑ v : V, (Finset.univ.filter (fun w => G.Adj w v)).card := by omega
    _ = ∑ v : V, ((Finset.univ.filter (fun w => G.Adj v w)).card +
          (Finset.univ.filter (fun w => G.Adj w v)).card) := by rw [← Finset.sum_add_distrib]
    _ = ∑ _v : V, (Fintype.card V - 1) := by
          refine Finset.sum_congr rfl fun v _ => tour_outdeg_add_indeg hT v
    _ = Fintype.card V * (Fintype.card V - 1) := by simp

private lemma exists_tt3_card_four {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (hcard : Fintype.card V = 4) :
    ∃ t : V × V × V, IsTT3 G t := by
  classical
  have hsum : 2 * ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card = 12 := by
    rw [tour_sum_outdeg hT, hcard]
  have hex : ∃ v : V, 2 ≤ (Finset.univ.filter (fun w => G.Adj v w)).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card ≤
        ∑ _v : V, 1 := by
      apply Finset.sum_le_sum
      intro v _
      have := hall v
      omega
    simp [hcard] at hle
    omega
  obtain ⟨v, hv⟩ := hex
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (fun w => G.Adj v w)).card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  rcases tour_adj_or_adj hT hab with h | h
  · exact ⟨(v, a, b), ha, h, hb⟩
  · exact ⟨(v, b, a), hb, h, ha⟩

private lemma case_five_d3_cycle {V : Type} [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) {v a b c u : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hne_va : v ≠ a) (hne_vb : v ≠ b) (hne_vc : v ≠ c) (hne_vu : v ≠ u)
    (hne_ab : a ≠ b) (hne_ac : a ≠ c) (hne_au : a ≠ u)
    (hne_bc : b ≠ c) (hne_bu : b ≠ u) (hne_cu : c ≠ u) :
    ∃ t₁ t₂ : V × V × V, IsTT3 G t₁ ∧ IsTT3 G t₂ ∧ Disjoint (arcs t₁) (arcs t₂) := by
  rcases tour_adj_or_adj hT hne_au.symm with hua | hau <;>
    rcases tour_adj_or_adj hT hne_bu.symm with hub | hbu <;>
    rcases tour_adj_or_adj hT hne_cu.symm with huc | hcu
  · refine ⟨(u, a, b), (v, b, c), ⟨hua, hab, hub⟩, ⟨hvb, hbc, hvc⟩, ?_⟩
    exact disjoint_arcs_of_inter_card_le_one hT ⟨hua, hab, hub⟩
      (inter_card_le_one_general (s := b) (by rintro x (rfl | rfl | rfl) (h | h | h) <;> first | rfl | exact False.elim (by tauto)))
  · refine ⟨(u, a, b), (v, b, c), ⟨hua, hab, hub⟩, ⟨hvb, hbc, hvc⟩, ?_⟩
    exact disjoint_arcs_of_inter_card_le_one hT ⟨hua, hab, hub⟩
      (inter_card_le_one_general (s := b) (by rintro x (rfl | rfl | rfl) (h | h | h) <;> first | rfl | exact False.elim (by tauto)))
  · refine ⟨(u, c, a), (v, a, b), ⟨huc, hca, hua⟩, ⟨hva, hab, hvb⟩, ?_⟩
    exact disjoint_arcs_of_inter_card_le_one hT ⟨huc, hca, hua⟩
      (inter_card_le_one_general (s := a) (by rintro x (rfl | rfl | rfl) (h | h | h) <;> first | rfl | exact False.elim (by tauto)))
  · refine ⟨(b, c, u), (v, a, b), ⟨hbc, hcu, hbu⟩, ⟨hva, hab, hvb⟩, ?_⟩
    exact disjoint_arcs_of_inter_card_le_one hT ⟨hbc, hcu, hbu⟩
      (inter_card_le_one_general (s := b) (by rintro x (rfl | rfl | rfl) (h | h | h) <;> first | rfl | exact False.elim (by tauto)))
  · refine ⟨(u, b, c), (v, c, a), ⟨hub, hbc, huc⟩, ⟨hvc, hca, hva⟩, ?_⟩
    exact disjoint_arcs_of_inter_card_le_one hT ⟨hub, hbc, huc⟩
      (inter_card_le_one_general (s := c) (by rintro x (rfl | rfl | rfl) (h | h | h) <;> first | rfl | exact False.elim (by tauto)))
  · refine ⟨(c, a, u), (v, b, c), ⟨hca, hau, hcu⟩, ⟨hvb, hbc, hvc⟩, ?_⟩
    exact disjoint_arcs_of_inter_card_le_one hT ⟨hca, hau, hcu⟩
      (inter_card_le_one_general (s := c) (by rintro x (rfl | rfl | rfl) (h | h | h) <;> first | rfl | exact False.elim (by tauto)))
  · refine ⟨(a, b, u), (v, c, a), ⟨hab, hbu, hau⟩, ⟨hvc, hca, hva⟩, ?_⟩
    exact disjoint_arcs_of_inter_card_le_one hT ⟨hab, hbu, hau⟩
      (inter_card_le_one_general (s := a) (by rintro x (rfl | rfl | rfl) (h | h | h) <;> first | rfl | exact False.elim (by tauto)))
  · refine ⟨(a, b, u), (v, c, a), ⟨hab, hbu, hau⟩, ⟨hvc, hca, hva⟩, ?_⟩
    exact disjoint_arcs_of_inter_card_le_one hT ⟨hab, hbu, hau⟩
      (inter_card_le_one_general (s := a) (by rintro x (rfl | rfl | rfl) (h | h | h) <;> first | rfl | exact False.elim (by tauto)))

private lemma case_five_d3_trans {V : Type} [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) {v a b c u : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c)
    (huv : G.Adj u v)
    (hne_va : v ≠ a) (hne_vb : v ≠ b) (hne_vc : v ≠ c) (hne_vu : v ≠ u)
    (hne_ab : a ≠ b) (hne_ac : a ≠ c) (hne_au : a ≠ u)
    (hne_bc : b ≠ c) (hne_bu : b ≠ u) (hne_cu : c ≠ u) :
    ∃ t₁ t₂ : V × V × V, IsTT3 G t₁ ∧ IsTT3 G t₂ ∧ Disjoint (arcs t₁) (arcs t₂) := by
  rcases tour_adj_or_adj hT hne_cu.symm with huc | hcu
  · refine ⟨(v, a, b), (u, v, c), ⟨hva, hab, hvb⟩, ⟨huv, hvc, huc⟩, ?_⟩
    exact disjoint_arcs_of_inter_card_le_one hT ⟨hva, hab, hvb⟩
      (inter_card_le_one_general (s := v) (by rintro x (rfl | rfl | rfl) (h | h | h) <;> first | rfl | exact False.elim (by tauto)))
  · rcases tour_adj_or_adj hT hne_au with hau | hua
    · refine ⟨(v, a, b), (a, c, u), ⟨hva, hab, hvb⟩, ⟨hac, hcu, hau⟩, ?_⟩
      exact disjoint_arcs_of_inter_card_le_one hT ⟨hva, hab, hvb⟩
        (inter_card_le_one_general (s := a) (by rintro x (rfl | rfl | rfl) (h | h | h) <;> first | rfl | exact False.elim (by tauto)))
    · refine ⟨(v, b, c), (u, v, a), ⟨hvb, hbc, hvc⟩, ⟨huv, hva, hua⟩, ?_⟩
      exact disjoint_arcs_of_inter_card_le_one hT ⟨hvb, hbc, hvc⟩
        (inter_card_le_one_general (s := v) (by rintro x (rfl | rfl | rfl) (h | h | h) <;> first | rfl | exact False.elim (by tauto)))

private lemma case_five_d2_ordered {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hT : IsTournament G)
    (hreg : ∀ x : V, (Finset.univ.filter (fun w => G.Adj x w)).card = 2)
    {v a b c d : V}
    (hva : G.Adj v a) (hvb : G.Adj v b)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (huniv : ∀ x : V, x = v ∨ x = a ∨ x = b ∨ x = c ∨ x = d)
    (hne_vc : v ≠ c) (hne_vd : v ≠ d)
    (hne_ac : a ≠ c) (hne_ad : a ≠ d)
    (hne_cd : c ≠ d) :
    ∃ t₁ t₂ : V × V × V, IsTT3 G t₁ ∧ IsTT3 G t₂ ∧ Disjoint (arcs t₁) (arcs t₂) := by
  have hsub : Finset.univ.filter (fun w => G.Adj b w) ⊆ {c, d} := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases huniv w with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (tour_not_adj_of_adj hT hvb hw)
    · exact False.elim (tour_not_adj_of_adj hT hab hw)
    · exact False.elim (hT.1 w hw)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have heq : Finset.univ.filter (fun w => G.Adj b w) = {c, d} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hreg b, Finset.card_pair hne_cd])
  have hbc : G.Adj b c := by
    have : c ∈ Finset.univ.filter (fun w => G.Adj b w) := by rw [heq]; simp
    exact (Finset.mem_filter.mp this).2
  have hbd : G.Adj b d := by
    have : d ∈ Finset.univ.filter (fun w => G.Adj b w) := by rw [heq]; simp
    exact (Finset.mem_filter.mp this).2
  have hne_vb : v ≠ b := tour_ne_of_adj hT hvb
  have hne_ab : a ≠ b := tour_ne_of_adj hT hab
  refine ⟨(v, a, b), (b, c, d), ⟨hva, hab, hvb⟩, ⟨hbc, hcd, hbd⟩, ?_⟩
  exact disjoint_arcs_of_inter_card_le_one hT ⟨hva, hab, hvb⟩
    (inter_card_le_one_general (s := b) (by rintro x (rfl | rfl | rfl) (h | h | h) <;> first | rfl | exact False.elim (by tauto)))

private lemma exists_two_tt3_card_five {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (hcard : Fintype.card V = 5) :
    ∃ t₁ t₂ : V × V × V, IsTT3 G t₁ ∧ IsTT3 G t₂ ∧ Disjoint (arcs t₁) (arcs t₂) := by
  classical
  have hsum : ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card = 10 := by
    have h2 := tour_sum_outdeg hT
    rw [hcard] at h2
    omega
  have hle4 : ∀ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card ≤ 4 := by
    intro v
    have h := tour_outdeg_add_indeg hT v
    rw [hcard] at h
    omega
  by_cases h4 : ∃ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card = 4
  · obtain ⟨v, hv⟩ := h4
    have hv_all : ∀ x : V, x ≠ v → G.Adj v x := by
      have hsub : Finset.univ.filter (fun w => G.Adj v w) ⊆ Finset.univ.erase v := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Finset.mem_erase.mpr ⟨(tour_ne_of_adj hT hw).symm, Finset.mem_univ w⟩
      have heq : Finset.univ.filter (fun w => G.Adj v w) = Finset.univ.erase v :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [hv, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard])
      intro x hx
      have : x ∈ Finset.univ.filter (fun w => G.Adj v w) := by
        rw [heq]
        exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
      exact (Finset.mem_filter.mp this).2
    let G' : Digraph {x : V // x ≠ v} := ⟨fun x y => G.Adj x.1 y.1⟩
    have hT' : IsTournament G' := by
      refine ⟨fun x => hT.1 x.1, fun x y hxy => hT.2 x.1 y.1 (fun h => hxy (Subtype.ext h))⟩
    have hcard' : Fintype.card {x : V // x ≠ v} = 4 := by
      have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, hcard, h1]
    obtain ⟨⟨a, b, c⟩, hab, hbc, hac⟩ := exists_tt3_card_four hT' hcard'
    have hcard4 : ({v, a.1, b.1, c.1} : Finset V).card ≤ 4 := by
      calc ({v, a.1, b.1, c.1} : Finset V).card
          ≤ ({a.1, b.1, c.1} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({b.1, c.1} : Finset V).card + 1 + 1 := by linarith [Finset.card_insert_le a.1 {b.1, c.1}]
        _ ≤ ({c.1} : Finset V).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le b.1 {c.1}]
        _ = 4 := by simp
    have hrem : (Finset.univ \ ({v, a.1, b.1, c.1} : Finset V)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : (Finset.univ : Finset V) ⊆ {v, a.1, b.1, c.1} :=
        Finset.sdiff_eq_empty_iff_subset.mp hempty
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, hcard] at this
      omega
    obtain ⟨d, hd⟩ := hrem
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hd
    obtain ⟨hdv, hda, hdb, hdc⟩ := hd
    have hva : G.Adj v a.1 := hv_all a.1 a.2
    have hvd : G.Adj v d := hv_all d hdv
    have hav : a.1 ≠ v := a.2
    have hbv : b.1 ≠ v := b.2
    have hcv : c.1 ≠ v := c.2
    have hne_ab : a.1 ≠ b.1 := tour_ne_of_adj hT hab
    have hne_ac : a.1 ≠ c.1 := tour_ne_of_adj hT hac
    rcases tour_adj_or_adj hT (Ne.symm hda) with had | hda'
    · refine ⟨(a.1, b.1, c.1), (v, a.1, d), ⟨hab, hbc, hac⟩, ⟨hva, had, hvd⟩, ?_⟩
      exact disjoint_arcs_of_inter_card_le_one hT ⟨hab, hbc, hac⟩
        (inter_card_le_one_general (s := a.1) (by
          rintro x (rfl | rfl | rfl) (h | h | h) <;> dsimp only at h ⊢ <;>
            first | rfl | exact False.elim (by tauto)))
    · refine ⟨(a.1, b.1, c.1), (v, d, a.1), ⟨hab, hbc, hac⟩, ⟨hvd, hda', hva⟩, ?_⟩
      exact disjoint_arcs_of_inter_card_le_one hT ⟨hab, hbc, hac⟩
        (inter_card_le_one_general (s := a.1) (by
          rintro x (rfl | rfl | rfl) (h | h | h) <;> dsimp only at h ⊢ <;>
            first | rfl | exact False.elim (by tauto)))
  · by_cases h3 : ∃ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card = 3
    · obtain ⟨v, hv⟩ := h3
      have hin : (Finset.univ.filter (fun w => G.Adj w v)).card = 1 := by
        have h := tour_outdeg_add_indeg hT v
        rw [hcard, hv] at h
        omega
      obtain ⟨a, b, c, hne_ab, hne_ac, hne_bc, hout_eq⟩ := Finset.card_eq_three.mp hv
      obtain ⟨u, hin_eq⟩ := Finset.card_eq_one.mp hin
      have hva : G.Adj v a := (Finset.mem_filter.mp (by rw [hout_eq]; simp)).2
      have hvb : G.Adj v b := (Finset.mem_filter.mp (by rw [hout_eq]; simp)).2
      have hvc : G.Adj v c := (Finset.mem_filter.mp (by rw [hout_eq]; simp)).2
      have huv : G.Adj u v :=
        (Finset.mem_filter.mp (show u ∈ Finset.univ.filter (fun w => G.Adj w v) by
          rw [hin_eq]; simp)).2
      have hne_va : v ≠ a := tour_ne_of_adj hT hva
      have hne_vb : v ≠ b := tour_ne_of_adj hT hvb
      have hne_vc : v ≠ c := tour_ne_of_adj hT hvc
      have hne_vu : v ≠ u := (tour_ne_of_adj hT huv).symm
      have hne_au : a ≠ u := fun h => tour_not_adj_of_adj hT hva (h ▸ huv)
      have hne_bu : b ≠ u := fun h => tour_not_adj_of_adj hT hvb (h ▸ huv)
      have hne_cu : c ≠ u := fun h => tour_not_adj_of_adj hT hvc (h ▸ huv)
      rcases tour_adj_or_adj hT hne_ab with hab | hba <;>
        rcases tour_adj_or_adj hT hne_bc with hbc | hcb <;>
        rcases tour_adj_or_adj hT hne_ac with hac | hca
      · exact case_five_d3_trans hT hva hvb hvc hab hbc hac huv
          hne_va hne_vb hne_vc hne_vu hne_ab hne_ac hne_au hne_bc hne_bu hne_cu
      · exact case_five_d3_cycle hT hva hvb hvc hab hbc hca
          hne_va hne_vb hne_vc hne_vu hne_ab hne_ac hne_au hne_bc hne_bu hne_cu
      · exact case_five_d3_trans hT hva hvc hvb hac hcb hab huv
          hne_va hne_vc hne_vb hne_vu hne_ac hne_ab hne_au hne_bc.symm hne_cu hne_bu
      · exact case_five_d3_trans hT hvc hva hvb hca hab hcb huv
          hne_vc hne_va hne_vb hne_vu hne_ac.symm hne_bc.symm hne_cu hne_ab hne_au hne_bu
      · exact case_five_d3_trans hT hvb hva hvc hba hac hbc huv
          hne_vb hne_va hne_vc hne_vu hne_ab.symm hne_bc hne_bu hne_ac hne_au hne_cu
      · exact case_five_d3_trans hT hvb hvc hva hbc hca hba huv
          hne_vb hne_vc hne_va hne_vu hne_bc hne_ab.symm hne_bu hne_ac.symm hne_cu hne_au
      · exact case_five_d3_cycle hT hva hvc hvb hac hcb hba
          hne_va hne_vc hne_vb hne_vu hne_ac hne_ab hne_au hne_bc.symm hne_cu hne_bu
      · exact case_five_d3_trans hT hvc hvb hva hcb hba hca huv
          hne_vc hne_vb hne_va hne_vu hne_bc.symm hne_ac.symm hne_cu hne_ab.symm hne_bu hne_au
    · push Not at h4 h3
      have hle2 : ∀ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card ≤ 2 := by
        intro v
        have := hle4 v
        have := h4 v
        have := h3 v
        omega
      have hreg : ∀ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card = 2 := by
        have hsum_eq : ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card = ∑ _v : V, 2 := by
          simp [hsum, hcard]
        intro v
        exact (Finset.sum_eq_sum_iff_of_le (fun x _ => hle2 x)).mp hsum_eq v (Finset.mem_univ v)
      have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v⟩ := hne
      have hout : (Finset.univ.filter (fun w => G.Adj v w)).card = 2 := hreg v
      have hin : (Finset.univ.filter (fun w => G.Adj w v)).card = 2 := by
        have h := tour_outdeg_add_indeg hT v
        rw [hcard, hout] at h
        omega
      obtain ⟨a, b, hne_ab, hout_eq⟩ := Finset.card_eq_two.mp hout
      obtain ⟨c, d, hne_cd, hin_eq⟩ := Finset.card_eq_two.mp hin
      have hva : G.Adj v a := (Finset.mem_filter.mp (by rw [hout_eq]; simp)).2
      have hvb : G.Adj v b := (Finset.mem_filter.mp (by rw [hout_eq]; simp)).2
      have hcv : G.Adj c v :=
        (Finset.mem_filter.mp (show c ∈ Finset.univ.filter (fun w => G.Adj w v) by
          rw [hin_eq]; simp)).2
      have hdv : G.Adj d v :=
        (Finset.mem_filter.mp (show d ∈ Finset.univ.filter (fun w => G.Adj w v) by
          rw [hin_eq]; simp)).2
      have hne_vc : v ≠ c := (tour_ne_of_adj hT hcv).symm
      have hne_vd : v ≠ d := (tour_ne_of_adj hT hdv).symm
      have hne_ac : a ≠ c := fun h => tour_not_adj_of_adj hT hva (h ▸ hcv)
      have hne_ad : a ≠ d := fun h => tour_not_adj_of_adj hT hva (h ▸ hdv)
      have hne_bc : b ≠ c := fun h => tour_not_adj_of_adj hT hvb (h ▸ hcv)
      have hne_bd : b ≠ d := fun h => tour_not_adj_of_adj hT hvb (h ▸ hdv)
      have huniv : ∀ x : V, x = v ∨ x = a ∨ x = b ∨ x = c ∨ x = d := by
        intro x
        by_cases hxv : x = v
        · exact Or.inl hxv
        · rcases tour_adj_or_adj hT (Ne.symm hxv) with hvx | hxv'
          · have hxmem : x ∈ ({a, b} : Finset V) := by
              rw [← hout_eq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hvx⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
            tauto
          · have hxmem : x ∈ ({c, d} : Finset V) := by
              rw [← hin_eq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv'⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
            tauto
      rcases tour_adj_or_adj hT hne_ab with hab | hba <;>
        rcases tour_adj_or_adj hT hne_cd with hcd | hdc
      · exact case_five_d2_ordered hT hreg hva hvb hab hcd huniv
          hne_vc hne_vd hne_ac hne_ad hne_cd
      · exact case_five_d2_ordered hT hreg hva hvb hab hdc
          (fun x => by have := huniv x; tauto)
          hne_vd hne_vc hne_ad hne_ac hne_cd.symm
      · exact case_five_d2_ordered hT hreg hvb hva hba hcd
          (fun x => by have := huniv x; tauto)
          hne_vc hne_vd hne_bc hne_bd hne_cd
      · exact case_five_d2_ordered hT hreg hvb hva hba hdc
          (fun x => by have := huniv x; tauto)
          hne_vd hne_vc hne_bd hne_bc hne_cd.symm

private lemma small_tournaments {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hT : IsTournament G) (hcard : Fintype.card V ≤ 5) :
    ∃ t : Fin ⌈((Fintype.card V : ℚ) * (Fintype.card V - 1) / 6 - Fintype.card V / 3)⌉₊ →
        V × V × V,
      (∀ i, IsTT3 G (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j)) := by
  by_cases h3 : Fintype.card V ≤ 3
  · apply exists_tt3_of_le (ceil_bound_le (m := 0) (by nlinarith))
    exact exists_tt3_zero G
  · by_cases h4 : Fintype.card V = 4
    · apply exists_tt3_of_le (ceil_bound_le (m := 1) (by rw [h4]; norm_num))
      obtain ⟨t₀, ht₀⟩ := exists_tt3_card_four hT h4
      exact exists_tt3_one t₀ ht₀
    · have h5 : Fintype.card V = 5 := by omega
      apply exists_tt3_of_le (ceil_bound_le (m := 2) (by rw [h5]; norm_num))
      obtain ⟨t₁, t₂, h₁, h₂, hdisj⟩ := exists_two_tt3_card_five hT h5
      exact exists_tt3_two t₁ t₂ h₁ h₂ hdisj

/-! ### Part 3: Linear Ordering of Transitive Tournaments & Partial STS Bridge -/

private lemma transitive_tournament_order {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (htrans : IsTrans V G.Adj) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), G.Adj (e i) (e j) ↔ i.val < j.val := by
  classical
  let indeg : V → ℕ := fun u => (Finset.univ.filter (fun w => G.Adj w u)).card
  have hmono : ∀ u v : V, G.Adj u v → indeg u < indeg v := by
    intro u v huv
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩, ?_⟩
      simp [hT.1 u]
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact htrans.trans w u v hw huv
  have hlt : ∀ u : V, indeg u < Fintype.card V := by
    intro u
    have hsub : Finset.univ.filter (fun w => G.Adj w u) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨u, Finset.mem_univ u, by simp [hT.1 u]⟩
    simpa [indeg] using Finset.card_lt_card hsub
  let f : V → Fin (Fintype.card V) := fun u => ⟨indeg u, hlt u⟩
  have hinj : Function.Injective f := by
    intro u v huv
    by_contra hne
    have hval : indeg u = indeg v := congrArg Fin.val huv
    rcases tour_adj_or_adj hT hne with h | h
    · have := hmono u v h
      omega
    · have := hmono v u h
      omega
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩
  let e' : V ≃ Fin (Fintype.card V) := Equiv.ofBijective f hbij
  refine ⟨e'.symm, ?_⟩
  intro i j
  have hiff : ∀ u v : V, G.Adj u v ↔ indeg u < indeg v := by
    intro u v
    constructor
    · exact hmono u v
    · intro hlt_uv
      have hne : u ≠ v := fun h => by rw [h] at hlt_uv; omega
      rcases tour_adj_or_adj hT hne with h | h
      · exact h
      · have := hmono v u h
        omega
  rw [hiff]
  have hi : indeg (e'.symm i) = i.val := by
    have : e' (e'.symm i) = i := e'.apply_symm_apply i
    exact congrArg Fin.val this
  have hj : indeg (e'.symm j) = j.val := by
    have : e' (e'.symm j) = j := e'.apply_symm_apply j
    exact congrArg Fin.val this
  rw [hi, hj]

private def IsPartialSTS {α : Type} [DecidableEq α] (S : Finset (Finset α)) : Prop :=
  (∀ T ∈ S, T.card = 3) ∧
  ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ ≠ T₂ → (T₁ ∩ T₂).card ≤ 1

private lemma isPartialSTS_filter {α : Type} [DecidableEq α]
    {S : Finset (Finset α)} (hS : IsPartialSTS S) (p : Finset α → Prop) [DecidablePred p] :
    IsPartialSTS (S.filter p) := by
  refine ⟨fun T hT => hS.1 T (Finset.mem_filter.mp hT).1, ?_⟩
  intro T₁ hT₁ T₂ hT₂ hne
  exact hS.2 T₁ (Finset.mem_filter.mp hT₁).1 T₂ (Finset.mem_filter.mp hT₂).1 hne

private lemma partialSTS_vertex_deg_le {α : Type} [Fintype α] [DecidableEq α]
    {S : Finset (Finset α)} (hS : IsPartialSTS S) (x : α) :
    2 * (S.filter (fun T => x ∈ T)).card ≤ Fintype.card α - 1 := by
  let Fx := S.filter (fun T => x ∈ T)
  have hdisj : (Fx : Set (Finset α)).PairwiseDisjoint (fun T => T.erase x) := by
    intro T₁ hT₁ T₂ hT₂ hne
    change Disjoint (T₁.erase x) (T₂.erase x)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have hyx : y ≠ x := (Finset.mem_erase.mp hy₁).1
    have h₁ := Finset.mem_filter.mp hT₁
    have h₂ := Finset.mem_filter.mp hT₂
    have hsub : ({x, y} : Finset α) ⊆ T₁ ∩ T₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h₁.2, h₂.2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hy₁).2, (Finset.mem_erase.mp hy₂).2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hyx.symm] at hcard
    have hle := hS.2 T₁ h₁.1 T₂ h₂.1 hne
    omega
  have hsub : Fx.biUnion (fun T => T.erase x) ⊆ Finset.univ.erase x := by
    intro y hy
    obtain ⟨T, _, hyT⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyT).1, Finset.mem_univ y⟩
  have hcard_bi : (Fx.biUnion (fun T => T.erase x)).card = 2 * Fx.card := by
    rw [Finset.card_biUnion hdisj]
    have hconst : ∀ T ∈ Fx, (T.erase x).card = 2 := by
      intro T hT
      have hT' := Finset.mem_filter.mp hT
      rw [Finset.card_erase_of_mem hT'.2, hS.1 T hT'.1]
    rw [Finset.sum_congr rfl hconst]
    simp [mul_comm]
  have hle := Finset.card_le_card hsub
  rw [hcard_bi, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hle
  exact hle

private lemma partialSTS_delete_one_card {α : Type} [Fintype α] [DecidableEq α]
    {S : Finset (Finset α)} (hS : IsPartialSTS S) (x : α) :
    S.card - (Fintype.card α - 1) / 2 ≤ (S.filter (fun T => x ∉ T)).card := by
  have hcomp : S.filter (fun T => x ∉ T) = S \ S.filter (fun T => x ∈ T) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hcomp, Finset.card_sdiff_of_subset (Finset.filter_subset _ S)]
  have hdeg := partialSTS_vertex_deg_le hS x
  omega

private lemma partialSTS_delete_two_card {α : Type} [Fintype α] [DecidableEq α]
    {S : Finset (Finset α)} (hS : IsPartialSTS S) {u v : α}
    {T₀ : Finset α} (hT₀ : T₀ ∈ S) (hu : u ∈ T₀) (hv : v ∈ T₀) :
    S.card - (2 * ((Fintype.card α - 1) / 2) - 1) ≤
      (S.filter (fun T => u ∉ T ∧ v ∉ T)).card := by
  let Fu := S.filter (fun T => u ∈ T)
  let Fv := S.filter (fun T => v ∈ T)
  have hdu : Fu.card ≤ (Fintype.card α - 1) / 2 := by
    have := partialSTS_vertex_deg_le hS u
    dsimp only [Fu]
    omega
  have hdv : Fv.card ≤ (Fintype.card α - 1) / 2 := by
    have := partialSTS_vertex_deg_le hS v
    dsimp only [Fv]
    omega
  have hinter : 1 ≤ (Fu ∩ Fv).card := by
    apply Finset.card_pos.mpr
    exact ⟨T₀, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hT₀, hu⟩,
      Finset.mem_filter.mpr ⟨hT₀, hv⟩⟩⟩
  have hunion_le : (Fu ∪ Fv).card ≤ 2 * ((Fintype.card α - 1) / 2) - 1 := by
    have := Finset.card_union_add_card_inter Fu Fv
    omega
  have hcomp : S.filter (fun T => u ∉ T ∧ v ∉ T) = S \ (Fu ∪ Fv) := by
    ext T
    simp only [Fu, Fv, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hsub : Fu ∪ Fv ⊆ S := by
    intro T hT
    rcases Finset.mem_union.mp hT with h | h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp h).1
  rw [hcomp, Finset.card_sdiff_of_subset hsub]
  omega

private lemma exists_tt3_of_partialSTS_subset {V α : Type} [Fintype V] [DecidableEq V]
    [DecidableEq α] {G : Digraph V} (hT : IsTournament G)
    (e : Fin (Fintype.card V) ≃ V)
    (he : ∀ i j : Fin (Fintype.card V), G.Adj (e i) (e j) ↔ i.val < j.val)
    {U : Finset α} (hU : U.card ≤ Fintype.card V)
    {S : Finset (Finset α)} (hS : IsPartialSTS S) (hsubU : ∀ T ∈ S, T ⊆ U)
    {m : ℕ} (hm : m ≤ S.card) :
    ∃ t : Fin m → V × V × V,
      (∀ i, IsTT3 G (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j)) := by
  let eU : {x : α // x ∈ U} ≃ Fin U.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let φ : {x : α // x ∈ U} ↪ Fin (Fintype.card V) :=
    eU.toEmbedding.trans (Fin.castLEEmb hU)
  let embedTriple : {T : Finset α // T ∈ S} → Finset (Fin (Fintype.card V)) :=
    fun T => T.1.attach.image (fun x => φ ⟨x.1, hsubU T.1 T.2 x.2⟩)
  have hcard3 : ∀ T : {T : Finset α // T ∈ S}, (embedTriple T).card = 3 := by
    intro T
    have hinj : Function.Injective (fun x : {y // y ∈ T.1} => φ ⟨x.1, hsubU T.1 T.2 x.2⟩) := by
      intro x y hxy
      have h1 := φ.injective hxy
      exact Subtype.ext (congrArg (fun z : {z : α // z ∈ U} => z.1) h1)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hS.1 T.1 T.2]
  let mkTriple : {T : Finset α // T ∈ S} → V × V × V := fun T =>
    let emb := (embedTriple T).orderEmbOfFin (hcard3 T)
    (e (emb 0), e (emb 1), e (emb 2))
  have hmk_tt3 : ∀ T : {T : Finset α // T ∈ S}, IsTT3 G (mkTriple T) := by
    intro T
    let emb := (embedTriple T).orderEmbOfFin (hcard3 T)
    have h01 : (emb 0).val < (emb 1).val := emb.strictMono (by decide : (0 : Fin 3) < 1)
    have h12 : (emb 1).val < (emb 2).val := emb.strictMono (by decide : (1 : Fin 3) < 2)
    have h02 : (emb 0).val < (emb 2).val := emb.strictMono (by decide : (0 : Fin 3) < 2)
    exact ⟨(he _ _).mpr h01, (he _ _).mpr h12, (he _ _).mpr h02⟩
  have hmk_verts : ∀ T : {T : Finset α // T ∈ S},
      ({(mkTriple T).1, (mkTriple T).2.1, (mkTriple T).2.2} : Finset V) ⊆
        (embedTriple T).image e := by
    intro T v hv
    let emb := (embedTriple T).orderEmbOfFin (hcard3 T)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_image_of_mem e (Finset.orderEmbOfFin_mem _ (hcard3 T) 0)
    · exact Finset.mem_image_of_mem e (Finset.orderEmbOfFin_mem _ (hcard3 T) 1)
    · exact Finset.mem_image_of_mem e (Finset.orderEmbOfFin_mem _ (hcard3 T) 2)
  have hmk_disj : ∀ T₁ T₂ : {T : Finset α // T ∈ S}, T₁ ≠ T₂ →
      Disjoint (arcs (mkTriple T₁)) (arcs (mkTriple T₂)) := by
    intro T₁ T₂ hne
    apply disjoint_arcs_of_inter_card_le_one hT (hmk_tt3 T₁)
    have hsub_inter :
        ({(mkTriple T₁).1, (mkTriple T₁).2.1, (mkTriple T₁).2.2} : Finset V) ∩
          {(mkTriple T₂).1, (mkTriple T₂).2.1, (mkTriple T₂).2.2} ⊆
        ((embedTriple T₁) ∩ (embedTriple T₂)).image e := by
      intro v hv
      have hv₁ := hmk_verts T₁ (Finset.mem_inter.mp hv).1
      have hv₂ := hmk_verts T₂ (Finset.mem_inter.mp hv).2
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hv₁
      obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.mp hv₂
      have hi : i₁ = i₂ := e.injective heq.symm
      rw [← hi] at hi₂
      exact Finset.mem_image_of_mem e (Finset.mem_inter.mpr ⟨hi₁, hi₂⟩)
    have hcard_inter : ((embedTriple T₁) ∩ (embedTriple T₂)).card ≤ (T₁.1 ∩ T₂.1).card := by
      have hsub2 : (embedTriple T₁) ∩ (embedTriple T₂) ⊆
          (T₁.1 ∩ T₂.1).attach.image
            (fun x => φ ⟨x.1, hsubU T₁.1 T₁.2 (Finset.mem_inter.mp x.2).1⟩) := by
        intro i hi
        have hi₁ := (Finset.mem_inter.mp hi).1
        have hi₂ := (Finset.mem_inter.mp hi).2
        obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.mp hi₁
        obtain ⟨x₂, _, hx₂⟩ := Finset.mem_image.mp hi₂
        have hx : x₁.1 = x₂.1 :=
          congrArg (fun z : {z : α // z ∈ U} => z.1) (φ.injective (hx₁.trans hx₂.symm))
        have hmem : x₁.1 ∈ T₁.1 ∩ T₂.1 := Finset.mem_inter.mpr ⟨x₁.2, hx ▸ x₂.2⟩
        exact Finset.mem_image.mpr ⟨⟨x₁.1, hmem⟩, Finset.mem_attach _ _, hx₁⟩
      calc ((embedTriple T₁) ∩ (embedTriple T₂)).card
          ≤ ((T₁.1 ∩ T₂.1).attach.image _).card := Finset.card_le_card hsub2
        _ ≤ (T₁.1 ∩ T₂.1).attach.card := Finset.card_image_le
        _ = (T₁.1 ∩ T₂.1).card := Finset.card_attach
    have hne1 : T₁.1 ≠ T₂.1 := fun h => hne (Subtype.ext h)
    calc (({(mkTriple T₁).1, (mkTriple T₁).2.1, (mkTriple T₁).2.2} : Finset V) ∩
            {(mkTriple T₂).1, (mkTriple T₂).2.1, (mkTriple T₂).2.2}).card
        ≤ (((embedTriple T₁) ∩ (embedTriple T₂)).image e).card := Finset.card_le_card hsub_inter
      _ ≤ ((embedTriple T₁) ∩ (embedTriple T₂)).card := Finset.card_image_le
      _ ≤ (T₁.1 ∩ T₂.1).card := hcard_inter
      _ ≤ 1 := hS.2 T₁.1 T₁.2 T₂.1 T₂.2 hne1
  let eS : Fin S.card ≃ {T : Finset α // T ∈ S} := S.equivFin.symm
  apply exists_tt3_of_le hm
  refine ⟨fun i => mkTriple (eS i), fun i => hmk_tt3 (eS i), ?_⟩
  intro i j hij
  exact hmk_disj (eS i) (eS j) (fun h => hij (eS.injective h))

/-! ### Part 4: Fin 3 Helpers and Bose Construction STS(6k + 3) -/

private lemma fin3_ne_add_one (c : Fin 3) : c ≠ c + 1 := by
  fin_cases c <;> decide

private lemma fin3_add_one_ne (c : Fin 3) : c + 1 ≠ c := by
  fin_cases c <;> decide

private lemma fin3_ne_cases (c₁ c₂ : Fin 3) (h : c₁ ≠ c₂) :
    c₂ = c₁ + 1 ∨ c₁ = c₂ + 1 := by
  revert h
  fin_cases c₁ <;> fin_cases c₂ <;> decide

private lemma fin3_pair_eq (c d : Fin 3)
    (h1 : c = d ∨ c = d + 1) (h2 : c + 1 = d ∨ c + 1 = d + 1) : d = c := by
  revert h1 h2
  fin_cases c <;> fin_cases d <;> decide

private abbrev BoseV (k : ℕ) : Type := ZMod (2 * k + 1) × Fin 3

private def boseOp (k : ℕ) (x y : ZMod (2 * k + 1)) : ZMod (2 * k + 1) :=
  (x + y) * ((k + 1 : ℕ) : ZMod (2 * k + 1))

private lemma bose_two_mul_inv (k : ℕ) :
    (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) = 1 := by
  rw [show (2 : ZMod (2 * k + 1)) = ((2 : ℕ) : ZMod (2 * k + 1)) by norm_num, ← Nat.cast_mul,
    show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add,
    Nat.cast_one]

private lemma boseOp_two_mul (k : ℕ) (x y : ZMod (2 * k + 1)) :
    2 * boseOp k x y = x + y := by
  unfold boseOp
  calc 2 * ((x + y) * ((k + 1 : ℕ) : ZMod (2 * k + 1)))
      = (x + y) * (2 * ((k + 1 : ℕ) : ZMod (2 * k + 1))) := by ring
    _ = (x + y) * 1 := by rw [bose_two_mul_inv]
    _ = x + y := mul_one _

private lemma boseOp_comm (k : ℕ) (x y : ZMod (2 * k + 1)) :
    boseOp k x y = boseOp k y x := by
  unfold boseOp
  rw [add_comm x y]

private lemma boseOp_left_cancel (k : ℕ) {x y₁ y₂ : ZMod (2 * k + 1)}
    (h : boseOp k x y₁ = boseOp k x y₂) : y₁ = y₂ := by
  have h2 : 2 * boseOp k x y₁ = 2 * boseOp k x y₂ := congrArg (2 * ·) h
  rw [boseOp_two_mul, boseOp_two_mul] at h2
  exact add_left_cancel h2

private lemma boseOp_self (k : ℕ) (x : ZMod (2 * k + 1)) : boseOp k x x = x := by
  unfold boseOp
  calc (x + x) * ((k + 1 : ℕ) : ZMod (2 * k + 1))
      = x * (2 * ((k + 1 : ℕ) : ZMod (2 * k + 1))) := by ring
    _ = x * 1 := by rw [bose_two_mul_inv]
    _ = x := mul_one _

private lemma zmod_eq_of_val_eq {m : ℕ} [NeZero m] {x y : ZMod m} (h : x.val = y.val) : x = y := by
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, h]

private def boseT1 (k : ℕ) (x : ZMod (2 * k + 1)) : Finset (BoseV k) :=
  {(x, 0), (x, 1), (x, 2)}

private def boseT2 (k : ℕ) (p : ZMod (2 * k + 1) × ZMod (2 * k + 1)) (c : Fin 3) :
    Finset (BoseV k) :=
  {(p.1, c), (p.2, c), (boseOp k p.1 p.2, c + 1)}

private def bosePairs (k : ℕ) : Finset (ZMod (2 * k + 1) × ZMod (2 * k + 1)) :=
  Finset.univ.filter (fun p => p.1.val < p.2.val)

private def boseS1 (k : ℕ) : Finset (Finset (BoseV k)) :=
  Finset.univ.image (boseT1 k)

private def boseS2 (k : ℕ) : Finset (Finset (BoseV k)) :=
  (bosePairs k ×ˢ (Finset.univ : Finset (Fin 3))).image (fun q => boseT2 k q.1 q.2)

private def boseS (k : ℕ) : Finset (Finset (BoseV k)) :=
  boseS1 k ∪ boseS2 k

private lemma bosePairs_card (k : ℕ) : (bosePairs k).card = k * (2 * k + 1) := by
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  let P1 := Finset.univ.filter (fun p : ZMod (2 * k + 1) × ZMod (2 * k + 1) => p.1.val < p.2.val)
  let P2 := Finset.univ.filter (fun p : ZMod (2 * k + 1) × ZMod (2 * k + 1) => p.2.val < p.1.val)
  let P0 := Finset.univ.filter (fun p : ZMod (2 * k + 1) × ZMod (2 * k + 1) => p.1 = p.2)
  have hswap : P2.card = P1.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hP0 : P0.card = 2 * k + 1 := by
    have hbij : P0 = Finset.univ.image (fun x : ZMod (2 * k + 1) => (x, x)) := by
      ext ⟨x, y⟩
      simp [P0, eq_comm]
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_univ, ZMod.card]
  have hd12 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hd120 : Disjoint (P1 ∪ P2) P0 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [P1, P2, P0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h2] at h1
    omega
  have huniv : (P1 ∪ P2) ∪ P0 = Finset.univ := by
    ext ⟨x, y⟩
    simp only [P1, P2, P0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy x.val y.val with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (zmod_eq_of_val_eq h)
    · exact Or.inl (Or.inr h)
  have htot : (2 * k + 1) * (2 * k + 1) = P1.card + P2.card + P0.card := by
    have hc := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hd120, Finset.card_union_of_disjoint hd12,
      Finset.card_univ, Fintype.card_prod, ZMod.card] at hc
    exact hc.symm
  rw [hswap, hP0] at htot
  change P1.card = k * (2 * k + 1)
  nlinarith

private lemma boseS_card (k : ℕ) : (boseS k).card = 6 * k * k + 5 * k + 1 := by
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  have hS1 : (boseS1 k).card = 2 * k + 1 := by
    unfold boseS1
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, ZMod.card]
    · intro x y hxy
      have hx : (x, (0 : Fin 3)) ∈ boseT1 k y := by
        rw [← hxy]; simp [boseT1]
      simp only [boseT1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have hS2 : (boseS2 k).card = 3 * k * (2 * k + 1) := by
    unfold boseS2
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_product, bosePairs_card, Finset.card_univ, Fintype.card_fin]
      ring
    · intro ⟨⟨x₁, y₁⟩, c₁⟩ h₁ ⟨⟨x₂, y₂⟩, c₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, bosePairs, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true] at h₁ h₂
      have hne1 : x₁ ≠ y₁ := fun h => by rw [h] at h₁; omega
      dsimp only at heq
      have hx1 : (x₁, c₁) ∈ boseT2 k (x₂, y₂) c₂ := by rw [← heq]; simp [boseT2]
      have hy1 : (y₁, c₁) ∈ boseT2 k (x₂, y₂) c₂ := by rw [← heq]; simp [boseT2]
      simp only [boseT2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx1 hy1
      have hc : c₁ = c₂ := by
        rcases hx1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hx, _⟩
        · rfl
        · rfl
        · rcases hy1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hy, _⟩
          · rfl
          · rfl
          · exact False.elim (hne1 (hx.trans hy.symm))
      subst hc
      have hx' : x₁ = x₂ ∨ x₁ = y₂ := by
        rcases hx1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hc⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (fin3_ne_add_one c₁ hc)
      have hy' : y₁ = x₂ ∨ y₁ = y₂ := by
        rcases hy1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hc⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (fin3_ne_add_one c₁ hc)
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact False.elim (hne1 rfl)
      · rfl
      · exact False.elim (by omega)
      · exact False.elim (hne1 rfl)
  have hdisj : Disjoint (boseS1 k) (boseS2 k) := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨⟨a, b⟩, c⟩, hmem, heq⟩ := Finset.mem_image.mp h2
    simp only [Finset.mem_product, bosePairs, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hmem
    dsimp only at heq
    have ha : (a, c) ∈ boseT1 k x := by rw [← heq]; simp [boseT2]
    have hb : (b, c) ∈ boseT1 k x := by rw [← heq]; simp [boseT2]
    simp only [boseT1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha hb
    have hax : a = x := by rcases ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have hbx : b = x := by rcases hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    rw [hax, hbx] at hmem
    omega
  unfold boseS
  rw [Finset.card_union_of_disjoint hdisj, hS1, hS2]
  ring

private lemma bose_pair_same_layer {k : ℕ} {T : Finset (BoseV k)} (hT : T ∈ boseS k)
    {a b : ZMod (2 * k + 1)} {c : Fin 3} (hab : a ≠ b)
    (ha : (a, c) ∈ T) (hb : (b, c) ∈ T) :
    T = {(a, c), (b, c), (boseOp k a b, c + 1)} := by
  unfold boseS at hT
  rcases Finset.mem_union.mp hT with h1 | h2
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
    simp only [boseT1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha hb
    have hax : a = x := by rcases ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have hbx : b = x := by rcases hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    exact False.elim (hab (hax.trans hbx.symm))
  · obtain ⟨⟨⟨x, y⟩, d⟩, hmem, rfl⟩ := Finset.mem_image.mp h2
    simp only [boseT2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha hb
    have hcd : c = d := by
      rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨ha', hca⟩
      · rfl
      · rfl
      · rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hb', _⟩
        · rfl
        · rfl
        · exact False.elim (hab (ha'.trans hb'.symm))
    subst hcd
    have ha' : a = x ∨ a = y := by
      rcases ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (fin3_ne_add_one c h)
    have hb' : b = x ∨ b = y := by
      rcases hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (fin3_ne_add_one c h)
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact False.elim (hab rfl)
    · rfl
    · unfold boseT2
      rw [boseOp_comm]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_left_comm
    · exact False.elim (hab rfl)

private lemma bose_pair_adj_layer {k : ℕ} {T : Finset (BoseV k)} (hT : T ∈ boseS k)
    {a b : ZMod (2 * k + 1)} {c : Fin 3}
    (ha : (a, c) ∈ T) (hb : (b, c + 1) ∈ T) :
    (a = b ∧ T = boseT1 k a) ∨
      (a ≠ b ∧ ∃ w : ZMod (2 * k + 1), boseOp k a w = b ∧
        T = {(a, c), (w, c), (b, c + 1)}) := by
  unfold boseS at hT
  rcases Finset.mem_union.mp hT with h1 | h2
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
    simp only [boseT1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha hb
    have hax : a = x := by rcases ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have hbx : b = x := by rcases hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    subst hax; subst hbx
    exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨⟨⟨x, y⟩, d⟩, hmem, rfl⟩ := Finset.mem_image.mp h2
    simp only [Finset.mem_product, bosePairs, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hmem
    have hxy : x ≠ y := fun h => by rw [h] at hmem; omega
    simp only [boseT2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha hb
    have hc1 : c = d ∨ c = d + 1 := by
      rcases ha with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
    have hc2 : c + 1 = d ∨ c + 1 = d + 1 := by
      rcases hb with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
    have hdc : d = c := fin3_pair_eq c d hc1 hc2
    subst d
    have hbo : b = boseOp k x y := by
      rcases hb with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact False.elim (fin3_add_one_ne c h)
      · exact False.elim (fin3_add_one_ne c h)
      · exact h
    have hax : a = x ∨ a = y := by
      rcases ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (fin3_ne_add_one c h)
    rcases hax with rfl | rfl
    · have hab : a ≠ b := by
        intro heq
        have : boseOp k a y = boseOp k a a := by rw [← hbo, ← heq, boseOp_self]
        exact hxy (boseOp_left_cancel k this).symm
      refine Or.inr ⟨hab, y, hbo.symm, ?_⟩
      simp [boseT2, hbo]
    · have hab : a ≠ b := by
        intro heq
        have : boseOp k a x = boseOp k a a := by
          rw [boseOp_comm, ← hbo, ← heq, boseOp_self]
        exact hxy (boseOp_left_cancel k this)
      refine Or.inr ⟨hab, x, by rw [boseOp_comm]; exact hbo.symm, ?_⟩
      unfold boseT2
      rw [← hbo]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_left_comm

private lemma boseS_isPartialSTS (k : ℕ) : IsPartialSTS (boseS k) := by
  refine ⟨?_, ?_⟩
  · intro T hT
    unfold boseS at hT
    rcases Finset.mem_union.mp hT with h1 | h2
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
      unfold boseT1
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h
        exact (by decide : (1 : Fin 3) ≠ 2) (Prod.mk.inj h).2
      · simp
    · obtain ⟨⟨⟨x, y⟩, c⟩, hmem, rfl⟩ := Finset.mem_image.mp h2
      simp only [Finset.mem_product, bosePairs, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hmem
      have hxy : x ≠ y := fun h => by rw [h] at hmem; omega
      unfold boseT2
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h
        exact fin3_ne_add_one c (Prod.mk.inj h).2
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun h => hxy h.1, fun h => fin3_ne_add_one c h.2⟩
  · intro T₁ hT₁ T₂ hT₂ hne
    by_contra hgt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (T₁ ∩ T₂).card)
    rcases u with ⟨a, c₁⟩
    rcases v with ⟨b, c₂⟩
    have hu₁ := (Finset.mem_inter.mp hu).1
    have hu₂ := (Finset.mem_inter.mp hu).2
    have hv₁ := (Finset.mem_inter.mp hv).1
    have hv₂ := (Finset.mem_inter.mp hv).2
    by_cases hc : c₁ = c₂
    · subst hc
      have hab : a ≠ b := fun h => huv (by rw [h])
      have h1 := bose_pair_same_layer hT₁ hab hu₁ hv₁
      have h2 := bose_pair_same_layer hT₂ hab hu₂ hv₂
      exact hne (h1.trans h2.symm)
    · rcases fin3_ne_cases c₁ c₂ hc with rfl | rfl
      · rcases bose_pair_adj_layer hT₁ hu₁ hv₁ with ⟨rfl, h1⟩ | ⟨hab, w₁, hw₁, h1⟩ <;>
          rcases bose_pair_adj_layer hT₂ hu₂ hv₂ with ⟨_, h2⟩ | ⟨hab', w₂, hw₂, h2⟩
        · exact hne (h1.trans h2.symm)
        · exact hab' rfl
        · exact hab (by assumption)
        · have hw : w₁ = w₂ := boseOp_left_cancel k (hw₁.trans hw₂.symm)
          rw [hw] at h1
          exact hne (h1.trans h2.symm)
      · rcases bose_pair_adj_layer hT₁ hv₁ hu₁ with ⟨rfl, h1⟩ | ⟨hba, w₁, hw₁, h1⟩ <;>
          rcases bose_pair_adj_layer hT₂ hv₂ hu₂ with ⟨_, h2⟩ | ⟨hba', w₂, hw₂, h2⟩
        · exact hne (h1.trans h2.symm)
        · exact hba' rfl
        · exact hba (by assumption)
        · have hw : w₁ = w₂ := boseOp_left_cancel k (hw₁.trans hw₂.symm)
          rw [hw] at h1
          exact hne (h1.trans h2.symm)

/-! ### Part 5: Skolem Construction STS(6k + 1) for k >= 1 -/

private abbrev SkolemV (k : ℕ) : Type := (Fin (2 * k) × Fin 3) ⊕ Unit

private def skolemInf (k : ℕ) : SkolemV k := Sum.inr ()

private def skolemVtx {k : ℕ} (x : Fin (2 * k)) (c : Fin 3) : SkolemV k := Sum.inl (x, c)

private def skolemOp (k : ℕ) (i j : Fin (2 * k)) : Fin (2 * k) :=
  let t := (i.val + j.val) % (2 * k)
  if t % 2 = 0 then
    ⟨t / 2, by have := i.isLt; have := Nat.mod_lt (i.val + j.val) (by omega : 0 < 2 * k); omega⟩
  else
    ⟨(t - 1) / 2 + k, by have := i.isLt; have := Nat.mod_lt (i.val + j.val) (by omega : 0 < 2 * k); omega⟩

private def skolemDecode (k : ℕ) (r : Fin (2 * k)) : ℕ :=
  if r.val < k then 2 * r.val else 2 * (r.val - k) + 1

private lemma skolemDecode_op (k : ℕ) (i j : Fin (2 * k)) :
    skolemDecode k (skolemOp k i j) = (i.val + j.val) % (2 * k) := by
  have hi := i.isLt
  have ht := Nat.mod_lt (i.val + j.val) (by omega : 0 < 2 * k)
  unfold skolemOp
  dsimp only
  split_ifs
  · unfold skolemDecode; dsimp only; split_ifs <;> omega
  · unfold skolemDecode; dsimp only; split_ifs <;> omega

private lemma skolemOp_comm (k : ℕ) (i j : Fin (2 * k)) :
    skolemOp k i j = skolemOp k j i := by
  unfold skolemOp
  simp only [Nat.add_comm]

private lemma skolemOp_left_cancel (k : ℕ) {i j₁ j₂ : Fin (2 * k)}
    (h : skolemOp k i j₁ = skolemOp k i j₂) : j₁ = j₂ := by
  have hd : skolemDecode k (skolemOp k i j₁) = skolemDecode k (skolemOp k i j₂) :=
    congrArg (skolemDecode k) h
  rw [skolemDecode_op, skolemDecode_op] at hd
  have hi := i.isLt
  have hj₁ := j₁.isLt
  have hj₂ := j₂.isLt
  have h1 : (i.val + j₁.val) % (2 * k) =
      if i.val + j₁.val < 2 * k then i.val + j₁.val else i.val + j₁.val - 2 * k := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · calc (i.val + j₁.val) % (2 * k)
          = ((i.val + j₁.val - 2 * k) + 2 * k) % (2 * k) := by congr 1; omega
        _ = (i.val + j₁.val - 2 * k) % (2 * k) := Nat.add_mod_right _ _
        _ = i.val + j₁.val - 2 * k := Nat.mod_eq_of_lt (by omega)
  have h2 : (i.val + j₂.val) % (2 * k) =
      if i.val + j₂.val < 2 * k then i.val + j₂.val else i.val + j₂.val - 2 * k := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · calc (i.val + j₂.val) % (2 * k)
          = ((i.val + j₂.val - 2 * k) + 2 * k) % (2 * k) := by congr 1; omega
        _ = (i.val + j₂.val - 2 * k) % (2 * k) := Nat.add_mod_right _ _
        _ = i.val + j₂.val - 2 * k := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2] at hd
  apply Fin.ext
  split_ifs at hd <;> omega

private lemma skolemOp_self_lt (k : ℕ) {i : Fin (2 * k)} (hi : i.val < k) :
    skolemOp k i i = i := by
  apply Fin.ext
  unfold skolemOp
  dsimp only
  have hmod : (i.val + i.val) % (2 * k) = 2 * i.val := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  split_ifs <;> simp only [] <;> omega

private lemma skolemOp_self_ge (k : ℕ) {i : Fin (2 * k)} (hi : k ≤ i.val) :
    (skolemOp k i i).val = i.val - k := by
  unfold skolemOp
  dsimp only
  have hlt := i.isLt
  have hmod : (i.val + i.val) % (2 * k) = 2 * (i.val - k) := by
    have : i.val + i.val = 2 * (i.val - k) + 2 * k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  split_ifs <;> simp only [] <;> omega

private def skolemT1 (k : ℕ) (i : Fin k) : Finset (SkolemV k) :=
  {skolemVtx ⟨i.val, by omega⟩ 0, skolemVtx ⟨i.val, by omega⟩ 1, skolemVtx ⟨i.val, by omega⟩ 2}

private def skolemT2 (k : ℕ) (i : Fin k) (c : Fin 3) : Finset (SkolemV k) :=
  {skolemInf k, skolemVtx ⟨i.val + k, by omega⟩ c, skolemVtx ⟨i.val, by omega⟩ (c + 1)}

private def skolemT3 (k : ℕ) (p : Fin (2 * k) × Fin (2 * k)) (c : Fin 3) : Finset (SkolemV k) :=
  {skolemVtx p.1 c, skolemVtx p.2 c, skolemVtx (skolemOp k p.1 p.2) (c + 1)}

private def skolemPairs (k : ℕ) : Finset (Fin (2 * k) × Fin (2 * k)) :=
  Finset.univ.filter (fun p => p.1.val < p.2.val)

private def skolemS1 (k : ℕ) : Finset (Finset (SkolemV k)) :=
  Finset.univ.image (skolemT1 k)

private def skolemS2 (k : ℕ) : Finset (Finset (SkolemV k)) :=
  ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin 3))).image
    (fun q => skolemT2 k q.1 q.2)

private def skolemS3 (k : ℕ) : Finset (Finset (SkolemV k)) :=
  (skolemPairs k ×ˢ (Finset.univ : Finset (Fin 3))).image (fun q => skolemT3 k q.1 q.2)

private def skolemS (k : ℕ) : Finset (Finset (SkolemV k)) :=
  (skolemS1 k ∪ skolemS2 k) ∪ skolemS3 k

private lemma skolemPairs_card (k : ℕ) (hk : 1 ≤ k) :
    (skolemPairs k).card = k * (2 * k - 1) := by
  let P1 := Finset.univ.filter (fun p : Fin (2 * k) × Fin (2 * k) => p.1.val < p.2.val)
  let P2 := Finset.univ.filter (fun p : Fin (2 * k) × Fin (2 * k) => p.2.val < p.1.val)
  let P0 := Finset.univ.filter (fun p : Fin (2 * k) × Fin (2 * k) => p.1 = p.2)
  have hswap : P2.card = P1.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hP0 : P0.card = 2 * k := by
    have hbij : P0 = Finset.univ.image (fun x : Fin (2 * k) => (x, x)) := by
      ext ⟨x, y⟩
      simp [P0, eq_comm]
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have hd12 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hd120 : Disjoint (P1 ∪ P2) P0 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [P1, P2, P0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h2] at h1
    omega
  have huniv : (P1 ∪ P2) ∪ P0 = Finset.univ := by
    ext ⟨x, y⟩
    simp only [P1, P2, P0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy x.val y.val with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Fin.ext h)
    · exact Or.inl (Or.inr h)
  have htot : (2 * k) * (2 * k) = P1.card + P2.card + P0.card := by
    have hc := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hd120, Finset.card_union_of_disjoint hd12,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    exact hc.symm
  rw [hswap, hP0] at htot
  change P1.card = k * (2 * k - 1)
  have hsub : 2 * (k * (2 * k - 1)) + 2 * k = (2 * k) * (2 * k) := by
    cases k with
    | zero => omega
    | succ m =>
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      ring
  omega

private lemma skolemS_card (k : ℕ) (hk : 1 ≤ k) : (skolemS k).card = 6 * k * k + k := by
  have hS1 : (skolemS1 k).card = k := by
    unfold skolemS1
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_fin]
    · intro i j hij
      have hi : skolemVtx ⟨i.val, by omega⟩ 0 ∈ skolemT1 k j := by
        rw [← hij]; simp [skolemT1]
      simp only [skolemT1, skolemVtx, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        Prod.mk.injEq, Fin.mk.injEq] at hi
      rcases hi with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact Fin.ext h
  have hS2 : (skolemS2 k).card = 3 * k := by
    unfold skolemS2
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
      ring
    · intro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ heq
      dsimp only at heq
      have hm : skolemVtx ⟨i₁.val + k, by omega⟩ c₁ ∈ skolemT2 k i₂ c₂ := by
        rw [← heq]; simp [skolemT2]
      simp only [skolemT2, skolemInf, skolemVtx, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq, reduceCtorEq, false_or] at hm
      rcases hm with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Fin.ext (by dsimp only at h1 ⊢; omega)) h2
      · exact False.elim (by have := i₂.isLt; omega)
  have hS3 : (skolemS3 k).card = 3 * k * (2 * k - 1) := by
    unfold skolemS3
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_product, skolemPairs_card k hk, Finset.card_univ, Fintype.card_fin]
      ring
    · intro ⟨⟨x₁, y₁⟩, c₁⟩ h₁ ⟨⟨x₂, y₂⟩, c₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, skolemPairs, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true] at h₁ h₂
      have hne1 : x₁ ≠ y₁ := fun h => by rw [h] at h₁; omega
      dsimp only at heq
      have hx1 : skolemVtx x₁ c₁ ∈ skolemT3 k (x₂, y₂) c₂ := by rw [← heq]; simp [skolemT3]
      have hy1 : skolemVtx y₁ c₁ ∈ skolemT3 k (x₂, y₂) c₂ := by rw [← heq]; simp [skolemT3]
      simp only [skolemT3, skolemVtx, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        Prod.mk.injEq] at hx1 hy1
      have hc : c₁ = c₂ := by
        rcases hx1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hx, _⟩
        · rfl
        · rfl
        · rcases hy1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hy, _⟩
          · rfl
          · rfl
          · exact False.elim (hne1 (hx.trans hy.symm))
      subst hc
      have hx' : x₁ = x₂ ∨ x₁ = y₂ := by
        rcases hx1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hc⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (fin3_ne_add_one c₁ hc)
      have hy' : y₁ = x₂ ∨ y₁ = y₂ := by
        rcases hy1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hc⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (fin3_ne_add_one c₁ hc)
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact False.elim (hne1 rfl)
      · rfl
      · exact False.elim (by omega)
      · exact False.elim (hne1 rfl)
  have hd12 : Disjoint (skolemS1 k) (skolemS2 k) := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨j, c⟩, _, heq⟩ := Finset.mem_image.mp h2
    dsimp only at heq
    have hinf : skolemInf k ∈ skolemT1 k i := by rw [← heq]; simp [skolemT2]
    simp [skolemT1, skolemInf, skolemVtx] at hinf
  have hd123 : Disjoint (skolemS1 k ∪ skolemS2 k) (skolemS3 k) := by
    rw [Finset.disjoint_left]
    intro T h12 h3
    obtain ⟨⟨⟨a, b⟩, c⟩, hmem, heq⟩ := Finset.mem_image.mp h3
    simp only [Finset.mem_product, skolemPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hmem
    rcases Finset.mem_union.mp h12 with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      dsimp only at heq
      have ha : skolemVtx a c ∈ skolemT1 k i := by rw [← heq]; simp [skolemT3]
      have hb : skolemVtx b c ∈ skolemT1 k i := by rw [← heq]; simp [skolemT3]
      simp only [skolemT1, skolemVtx, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        Prod.mk.injEq] at ha hb
      have h1' : a = ⟨i.val, by omega⟩ := by rcases ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have h2' : b = ⟨i.val, by omega⟩ := by rcases hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      rw [h1', h2'] at hmem
      omega
    · obtain ⟨⟨j, d⟩, _, rfl⟩ := Finset.mem_image.mp h2
      dsimp only at heq
      have hinf : skolemInf k ∈ skolemT3 k (a, b) c := by rw [heq]; simp [skolemT2]
      simp [skolemT3, skolemInf, skolemVtx] at hinf
  unfold skolemS
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, hS1, hS2, hS3]
  cases k with
  | zero => omega
  | succ m =>
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    ring

private lemma skolem_pair_inf {k : ℕ} {T : Finset (SkolemV k)} (hT : T ∈ skolemS k)
    {x : Fin (2 * k)} {c : Fin 3}
    (hinf : skolemInf k ∈ T) (hx : skolemVtx x c ∈ T) :
    (k ≤ x.val ∧ ∃ hi : x.val - k < k, T = skolemT2 k ⟨x.val - k, hi⟩ c) ∨
      (∃ hlt : x.val < k, T = skolemT2 k ⟨x.val, hlt⟩ (c + 2)) := by
  unfold skolemS at hT
  rcases Finset.mem_union.mp hT with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      simp [skolemT1, skolemInf, skolemVtx] at hinf
    · obtain ⟨⟨j, d⟩, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [skolemT2, skolemInf, skolemVtx, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, false_or] at hx
      rcases hx with ⟨hxj, hcd⟩ | ⟨hxj, hcd⟩
      · have hval : x.val = j.val + k := congrArg Fin.val hxj
        have hge : k ≤ x.val := by omega
        have hi : x.val - k < k := by have := j.isLt; omega
        have hj : (⟨x.val - k, hi⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
        subst d
        exact Or.inl ⟨hge, hi, by rw [hj]⟩
      · have hval : x.val = j.val := congrArg Fin.val hxj
        have hlt : x.val < k := by have := j.isLt; omega
        have hj : (⟨x.val, hlt⟩ : Fin k) = j := Fin.ext hval
        have hd : c + 2 = d := by
          revert hcd
          fin_cases c <;> fin_cases d <;> decide
        exact Or.inr ⟨hlt, by rw [hj, hd]⟩
  · obtain ⟨⟨⟨a, b⟩, d⟩, _, rfl⟩ := Finset.mem_image.mp h3
    simp [skolemT3, skolemInf, skolemVtx] at hinf

private lemma skolem_pair_same_layer {k : ℕ} {T : Finset (SkolemV k)} (hT : T ∈ skolemS k)
    {a b : Fin (2 * k)} {c : Fin 3} (hab : a ≠ b)
    (ha : skolemVtx a c ∈ T) (hb : skolemVtx b c ∈ T) :
    T = {skolemVtx a c, skolemVtx b c, skolemVtx (skolemOp k a b) (c + 1)} := by
  unfold skolemS at hT
  rcases Finset.mem_union.mp hT with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      simp only [skolemT1, skolemVtx, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        Prod.mk.injEq] at ha hb
      have ha' : a = ⟨i.val, by omega⟩ := by rcases ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have hb' : b = ⟨i.val, by omega⟩ := by rcases hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      exact False.elim (hab (ha'.trans hb'.symm))
    · obtain ⟨⟨j, d⟩, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [skolemT2, skolemInf, skolemVtx, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, false_or] at ha hb
      rcases ha with ⟨ha', rfl⟩ | ⟨ha', hca⟩
      · rcases hb with ⟨hb', _⟩ | ⟨_, hcb⟩
        · exact False.elim (hab (ha'.trans hb'.symm))
        · exact False.elim (fin3_ne_add_one c hcb)
      · rcases hb with ⟨_, hcb⟩ | ⟨hb', _⟩
        · exact False.elim (fin3_ne_add_one d (hcb.symm.trans hca))
        · exact False.elim (hab (ha'.trans hb'.symm))
  · obtain ⟨⟨⟨x, y⟩, d⟩, _, rfl⟩ := Finset.mem_image.mp h3
    simp only [skolemT3, skolemVtx, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      Prod.mk.injEq] at ha hb
    have hcd : c = d := by
      rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨ha', _⟩
      · rfl
      · rfl
      · rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hb', _⟩
        · rfl
        · rfl
        · exact False.elim (hab (ha'.trans hb'.symm))
    subst hcd
    have ha' : a = x ∨ a = y := by
      rcases ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (fin3_ne_add_one c h)
    have hb' : b = x ∨ b = y := by
      rcases hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (fin3_ne_add_one c h)
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact False.elim (hab rfl)
    · rfl
    · unfold skolemT3
      rw [skolemOp_comm]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_left_comm
    · exact False.elim (hab rfl)

private lemma skolem_pair_adj_layer {k : ℕ} {T : Finset (SkolemV k)} (hT : T ∈ skolemS k)
    {a b : Fin (2 * k)} {c : Fin 3}
    (ha : skolemVtx a c ∈ T) (hb : skolemVtx b (c + 1) ∈ T) :
    (b = skolemOp k a a ∧ ∃ hlt : a.val < k, T = skolemT1 k ⟨a.val, hlt⟩) ∨
      (b = skolemOp k a a ∧ k ≤ a.val ∧
        ∃ hi : a.val - k < k, T = skolemT2 k ⟨a.val - k, hi⟩ c) ∨
      (b ≠ skolemOp k a a ∧ ∃ w : Fin (2 * k), skolemOp k a w = b ∧
        T = {skolemVtx a c, skolemVtx w c, skolemVtx b (c + 1)}) := by
  unfold skolemS at hT
  rcases Finset.mem_union.mp hT with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      simp only [skolemT1, skolemVtx, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        Prod.mk.injEq] at ha hb
      have ha' : a = ⟨i.val, by omega⟩ := by rcases ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have hb' : b = ⟨i.val, by omega⟩ := by rcases hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have ha_val : a.val = i.val := congrArg Fin.val ha'
      have hlt : a.val < k := by rw [ha_val]; exact i.isLt
      have hba : b = skolemOp k a a := by
        rw [skolemOp_self_lt k hlt, ha', hb']
      have hi : (⟨a.val, hlt⟩ : Fin k) = i := Fin.ext ha_val
      exact Or.inl ⟨hba, hlt, by rw [hi]⟩
    · obtain ⟨⟨j, d⟩, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [skolemT2, skolemInf, skolemVtx, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, false_or] at ha hb
      have hc1 : c = d ∨ c = d + 1 := by rcases ha with ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
      have hc2 : c + 1 = d ∨ c + 1 = d + 1 := by rcases hb with ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
      have hdc : d = c := fin3_pair_eq c d hc1 hc2
      subst d
      have ha' : a = ⟨j.val + k, by omega⟩ := by
        rcases ha with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · exact False.elim (fin3_ne_add_one c h)
      have hb' : b = ⟨j.val, by omega⟩ := by
        rcases hb with ⟨_, h⟩ | ⟨h, _⟩
        · exact False.elim (fin3_add_one_ne c h)
        · exact h
      have ha_val : a.val = j.val + k := congrArg Fin.val ha'
      have hb_val : b.val = j.val := congrArg Fin.val hb'
      have hge : k ≤ a.val := by omega
      have hba : b = skolemOp k a a := by
        apply Fin.ext
        rw [skolemOp_self_ge k hge]
        omega
      have hi : a.val - k < k := by have := j.isLt; omega
      have hj : (⟨a.val - k, hi⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
      exact Or.inr (Or.inl ⟨hba, hge, hi, by rw [hj]⟩)
  · obtain ⟨⟨⟨x, y⟩, d⟩, hmem, rfl⟩ := Finset.mem_image.mp h3
    simp only [Finset.mem_product, skolemPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hmem
    have hxy : x ≠ y := fun h => by rw [h] at hmem; omega
    simp only [skolemT3, skolemVtx, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      Prod.mk.injEq] at ha hb
    have hc1 : c = d ∨ c = d + 1 := by
      rcases ha with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
    have hc2 : c + 1 = d ∨ c + 1 = d + 1 := by
      rcases hb with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
    have hdc : d = c := fin3_pair_eq c d hc1 hc2
    subst d
    have hbo : b = skolemOp k x y := by
      rcases hb with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact False.elim (fin3_add_one_ne c h)
      · exact False.elim (fin3_add_one_ne c h)
      · exact h
    have hax : a = x ∨ a = y := by
      rcases ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (fin3_ne_add_one c h)
    rcases hax with rfl | rfl
    · have hne : b ≠ skolemOp k a a := by
        intro heq
        exact hxy (skolemOp_left_cancel k (hbo.symm.trans heq)).symm
      refine Or.inr (Or.inr ⟨hne, y, hbo.symm, ?_⟩)
      simp [skolemT3, hbo]
    · have hne : b ≠ skolemOp k a a := by
        intro heq
        have : skolemOp k a x = skolemOp k a a := by rw [skolemOp_comm, ← hbo, heq]
        exact hxy (skolemOp_left_cancel k this)
      refine Or.inr (Or.inr ⟨hne, x, by rw [skolemOp_comm]; exact hbo.symm, ?_⟩)
      unfold skolemT3
      rw [← hbo]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_left_comm

private lemma skolemS_isPartialSTS (k : ℕ) : IsPartialSTS (skolemS k) := by
  refine ⟨?_, ?_⟩
  · intro T hT
    unfold skolemS at hT
    rcases Finset.mem_union.mp hT with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        unfold skolemT1
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h
          simp [skolemVtx] at h
        · simp [skolemVtx]
      · obtain ⟨⟨i, c⟩, _, rfl⟩ := Finset.mem_image.mp h2
        unfold skolemT2
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h
          simp only [skolemVtx, Sum.inl.injEq, Prod.mk.injEq] at h
          exact fin3_ne_add_one c h.2
        · simp [skolemInf, skolemVtx]
    · obtain ⟨⟨⟨x, y⟩, c⟩, hmem, rfl⟩ := Finset.mem_image.mp h3
      simp only [Finset.mem_product, skolemPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hmem
      have hxy : x ≠ y := fun h => by rw [h] at hmem; omega
      unfold skolemT3
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h
        simp only [skolemVtx, Sum.inl.injEq, Prod.mk.injEq] at h
        exact fin3_ne_add_one c h.2
      · simp only [skolemVtx, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          Prod.mk.injEq, not_or]
        exact ⟨fun h => hxy h.1, fun h => fin3_ne_add_one c h.2⟩
  · intro T₁ hT₁ T₂ hT₂ hne
    by_contra hgt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (T₁ ∩ T₂).card)
    have hu₁ := (Finset.mem_inter.mp hu).1
    have hu₂ := (Finset.mem_inter.mp hu).2
    have hv₁ := (Finset.mem_inter.mp hv).1
    have hv₂ := (Finset.mem_inter.mp hv).2
    rcases u with ⟨a, c₁⟩ | ⟨⟩ <;> rcases v with ⟨b, c₂⟩ | ⟨⟩
    · by_cases hc : c₁ = c₂
      · subst hc
        have hab : a ≠ b := fun h => huv (by rw [h])
        have h1 := skolem_pair_same_layer hT₁ hab hu₁ hv₁
        have h2 := skolem_pair_same_layer hT₂ hab hu₂ hv₂
        exact hne (h1.trans h2.symm)
      · rcases fin3_ne_cases c₁ c₂ hc with rfl | rfl
        · rcases skolem_pair_adj_layer hT₁ hu₁ hv₁ with
              ⟨hb1, hlt1, h1⟩ | ⟨hb1, hge1, hi1, h1⟩ | ⟨hb1, w₁, hw₁, h1⟩ <;>
            rcases skolem_pair_adj_layer hT₂ hu₂ hv₂ with
              ⟨hb2, hlt2, h2⟩ | ⟨hb2, hge2, hi2, h2⟩ | ⟨hb2, w₂, hw₂, h2⟩
          · exact hne (h1.trans h2.symm)
          · omega
          · exact hb2 hb1
          · omega
          · exact hne (h1.trans h2.symm)
          · exact hb2 hb1
          · exact hb1 hb2
          · exact hb1 hb2
          · have hw : w₁ = w₂ := skolemOp_left_cancel k (hw₁.trans hw₂.symm)
            rw [hw] at h1
            exact hne (h1.trans h2.symm)
        · rcases skolem_pair_adj_layer hT₁ hv₁ hu₁ with
              ⟨ha1, hlt1, h1⟩ | ⟨ha1, hge1, hi1, h1⟩ | ⟨ha1, w₁, hw₁, h1⟩ <;>
            rcases skolem_pair_adj_layer hT₂ hv₂ hu₂ with
              ⟨ha2, hlt2, h2⟩ | ⟨ha2, hge2, hi2, h2⟩ | ⟨ha2, w₂, hw₂, h2⟩
          · exact hne (h1.trans h2.symm)
          · omega
          · exact ha2 ha1
          · omega
          · exact hne (h1.trans h2.symm)
          · exact ha2 ha1
          · exact ha1 ha2
          · exact ha1 ha2
          · have hw : w₁ = w₂ := skolemOp_left_cancel k (hw₁.trans hw₂.symm)
            rw [hw] at h1
            exact hne (h1.trans h2.symm)
    · rcases skolem_pair_inf hT₁ hv₁ hu₁ with ⟨hge1, hi1, h1⟩ | ⟨hlt1, h1⟩ <;>
        rcases skolem_pair_inf hT₂ hv₂ hu₂ with ⟨hge2, hi2, h2⟩ | ⟨hlt2, h2⟩
      · exact hne (h1.trans h2.symm)
      · omega
      · omega
      · exact hne (h1.trans h2.symm)
    · rcases skolem_pair_inf hT₁ hu₁ hv₁ with ⟨hge1, hi1, h1⟩ | ⟨hlt1, h1⟩ <;>
        rcases skolem_pair_inf hT₂ hu₂ hv₂ with ⟨hge2, hi2, h2⟩ | ⟨hlt2, h2⟩
      · exact hne (h1.trans h2.symm)
      · omega
      · omega
      · exact hne (h1.trans h2.symm)
    · exact False.elim (huv rfl)

/-! ### Part 6: All 6 Residue Classes for Transitive Tournaments -/

private lemma transitive_tournaments {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hT : IsTournament G) (htrans : IsTrans V G.Adj) :
    ∃ t : Fin ⌈((Fintype.card V : ℚ) * (Fintype.card V - 1) / 6 - Fintype.card V / 3)⌉₊ →
        V × V × V,
      (∀ i, IsTT3 G (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j)) := by
  by_cases hsmall : Fintype.card V ≤ 5
  · exact small_tournaments G hT hsmall
  · obtain ⟨e, he⟩ := transitive_tournament_order hT htrans
    let n := Fintype.card V
    have hn_def : n = Fintype.card V := rfl
    let k := n / 6
    have hk : 1 ≤ k := by omega
    have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
      omega
    rcases hmod with hr | hr | hr | hr | hr | hr
    · -- n = 6k: delete 1 vertex from Skolem STS(6k + 1)
      have hn : n = 6 * k := by omega
      let x₀ : SkolemV k := skolemInf k
      let U : Finset (SkolemV k) := Finset.univ.erase x₀
      let S' := (skolemS k).filter (fun T => x₀ ∉ T)
      have hcardV : Fintype.card (SkolemV k) = 6 * k + 1 := by
        simp [SkolemV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        omega
      have hU : U.card ≤ Fintype.card V := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, hcardV, ← hn_def, hn]
        omega
      have hsub : ∀ T ∈ S', T ⊆ U := by
        intro T hT' y hy
        have hnx : x₀ ∉ T := (Finset.mem_filter.mp hT').2
        exact Finset.mem_erase.mpr ⟨fun h => hnx (h ▸ hy), Finset.mem_univ y⟩
      have hcardS' : 6 * k * k ≤ S'.card + 2 * k := by
        have hdel := partialSTS_delete_one_card (skolemS_isPartialSTS k) x₀
        rw [skolemS_card k hk, hcardV] at hdel
        have hdiv : (6 * k + 1 - 1) / 2 = 3 * k := by omega
        rw [hdiv] at hdel
        dsimp only [S']
        omega
      have hceil : ⌈((Fintype.card V : ℚ) * (Fintype.card V - 1) / 6 - Fintype.card V / 3)⌉₊ ≤
          S'.card := by
        apply ceil_bound_le
        rw [← hn_def, hn]
        nlinarith
      exact exists_tt3_of_partialSTS_subset hT e he hU
        (isPartialSTS_filter (skolemS_isPartialSTS k) _) hsub hceil
    · -- n = 6k + 1: Skolem STS(6k + 1) directly
      have hn : n = 6 * k + 1 := by omega
      have hcardV : Fintype.card (SkolemV k) = 6 * k + 1 := by
        simp [SkolemV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        omega
      have hU : (Finset.univ : Finset (SkolemV k)).card ≤ Fintype.card V := by
        rw [Finset.card_univ, hcardV, ← hn_def, hn]
      have hceil : ⌈((Fintype.card V : ℚ) * (Fintype.card V - 1) / 6 - Fintype.card V / 3)⌉₊ ≤
          (skolemS k).card := by
        apply ceil_bound_le
        rw [skolemS_card k hk, ← hn_def, hn]
        nlinarith
      exact exists_tt3_of_partialSTS_subset hT e he hU (skolemS_isPartialSTS k)
        (fun _ _ => Finset.subset_univ _) hceil
    · -- n = 6k + 2: delete 1 vertex from Bose STS(6k + 3)
      have hn : n = 6 * k + 2 := by omega
      have : NeZero (2 * k + 1) := ⟨by omega⟩
      let x₀ : BoseV k := (0, 0)
      let U : Finset (BoseV k) := Finset.univ.erase x₀
      let S' := (boseS k).filter (fun T => x₀ ∉ T)
      have hcardV : Fintype.card (BoseV k) = 6 * k + 3 := by
        simp [BoseV, Fintype.card_prod, ZMod.card, Fintype.card_fin]
        omega
      have hU : U.card ≤ Fintype.card V := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, hcardV, ← hn_def, hn]
        omega
      have hsub : ∀ T ∈ S', T ⊆ U := by
        intro T hT' y hy
        have hnx : x₀ ∉ T := (Finset.mem_filter.mp hT').2
        exact Finset.mem_erase.mpr ⟨fun h => hnx (h ▸ hy), Finset.mem_univ y⟩
      have hcardS' : 6 * k * k + 2 * k ≤ S'.card := by
        have hdel := partialSTS_delete_one_card (boseS_isPartialSTS k) x₀
        rw [boseS_card k, hcardV] at hdel
        have hdiv : (6 * k + 3 - 1) / 2 = 3 * k + 1 := by omega
        rw [hdiv] at hdel
        dsimp only [S']
        omega
      have hceil : ⌈((Fintype.card V : ℚ) * (Fintype.card V - 1) / 6 - Fintype.card V / 3)⌉₊ ≤
          S'.card := by
        apply ceil_bound_le
        rw [← hn_def, hn]
        nlinarith
      exact exists_tt3_of_partialSTS_subset hT e he hU
        (isPartialSTS_filter (boseS_isPartialSTS k) _) hsub hceil
    · -- n = 6k + 3: Bose STS(6k + 3) directly
      have hn : n = 6 * k + 3 := by omega
      have : NeZero (2 * k + 1) := ⟨by omega⟩
      have hcardV : Fintype.card (BoseV k) = 6 * k + 3 := by
        simp [BoseV, Fintype.card_prod, ZMod.card, Fintype.card_fin]
        omega
      have hU : (Finset.univ : Finset (BoseV k)).card ≤ Fintype.card V := by
        rw [Finset.card_univ, hcardV, ← hn_def, hn]
      have hceil : ⌈((Fintype.card V : ℚ) * (Fintype.card V - 1) / 6 - Fintype.card V / 3)⌉₊ ≤
          (boseS k).card := by
        apply ceil_bound_le
        rw [boseS_card k, ← hn_def, hn]
        nlinarith
      exact exists_tt3_of_partialSTS_subset hT e he hU (boseS_isPartialSTS k)
        (fun _ _ => Finset.subset_univ _) hceil
    · -- n = 6k + 4: embed Bose STS(6k + 3) into n vertices
      have hn : n = 6 * k + 4 := by omega
      have : NeZero (2 * k + 1) := ⟨by omega⟩
      have hcardV : Fintype.card (BoseV k) = 6 * k + 3 := by
        simp [BoseV, Fintype.card_prod, ZMod.card, Fintype.card_fin]
        omega
      have hU : (Finset.univ : Finset (BoseV k)).card ≤ Fintype.card V := by
        rw [Finset.card_univ, hcardV, ← hn_def, hn]
        omega
      have hceil : ⌈((Fintype.card V : ℚ) * (Fintype.card V - 1) / 6 - Fintype.card V / 3)⌉₊ ≤
          (boseS k).card := by
        apply ceil_bound_le
        rw [boseS_card k, ← hn_def, hn]
        nlinarith
      exact exists_tt3_of_partialSTS_subset hT e he hU (boseS_isPartialSTS k)
        (fun _ _ => Finset.subset_univ _) hceil
    · -- n = 6k + 5: delete 2 vertices of a common triple from Skolem STS(6(k + 1) + 1)
      have hn : n = 6 * k + 5 := by omega
      let k' := k + 1
      have hk' : 1 ≤ k' := by omega
      let i0 : Fin k' := ⟨0, by omega⟩
      let u : SkolemV k' := skolemVtx ⟨0, by omega⟩ 0
      let v : SkolemV k' := skolemVtx ⟨0, by omega⟩ 1
      have huv : u ≠ v := by
        intro h
        simp [u, v, skolemVtx] at h
      let T₀ : Finset (SkolemV k') := skolemT1 k' i0
      have hT₀ : T₀ ∈ skolemS k' :=
        Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem (skolemT1 k') (Finset.mem_univ i0)))
      have huT₀ : u ∈ T₀ := by simp [T₀, skolemT1, u, i0]
      have hvT₀ : v ∈ T₀ := by simp [T₀, skolemT1, v, i0]
      let U : Finset (SkolemV k') := Finset.univ \ {u, v}
      let S' := (skolemS k').filter (fun T => u ∉ T ∧ v ∉ T)
      have hcardV : Fintype.card (SkolemV k') = 6 * k' + 1 := by
        simp [SkolemV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        omega
      have hU : U.card ≤ Fintype.card V := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardV,
          Finset.card_pair huv, ← hn_def, hn]
        omega
      have hsub : ∀ T ∈ S', T ⊆ U := by
        intro T hT' y hy
        have hnuv := (Finset.mem_filter.mp hT').2
        simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨fun h => hnuv.1 (h ▸ hy), fun h => hnuv.2 (h ▸ hy)⟩
      have hcardS' : 6 * k * k + 7 * k + 2 ≤ S'.card := by
        have hdel := partialSTS_delete_two_card (skolemS_isPartialSTS k') hT₀ huT₀ hvT₀
        rw [skolemS_card k' hk', hcardV] at hdel
        have hdiv : (6 * k' + 1 - 1) / 2 = 3 * k' := by omega
        rw [hdiv] at hdel
        have halg : 6 * k' * k' + k' - (2 * (3 * k') - 1) = 6 * k * k + 7 * k + 2 := by
          dsimp only [k']
          have : 6 * (k + 1) * (k + 1) + (k + 1) = (6 * k * k + 7 * k + 2) + (6 * k + 5) := by
            ring
          omega
        dsimp only [S']
        omega
      have hceil : ⌈((Fintype.card V : ℚ) * (Fintype.card V - 1) / 6 - Fintype.card V / 3)⌉₊ ≤
          S'.card := by
        apply ceil_bound_le
        rw [← hn_def, hn]
        nlinarith
      exact exists_tt3_of_partialSTS_subset hT e he hU
        (isPartialSTS_filter (skolemS_isPartialSTS k') _) hsub hceil

/-! ### Part 7: Assembly of H1 -/

private lemma h1_proof :
    OMA.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R1.H1 := by
  intro V _ _ G hT hcase
  rcases hcase with hsmall | htrans
  · exact small_tournaments G hT hsmall
  · exact transitive_tournaments G hT htrans

end OMA.P_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R1_H1

theorem OMA.solution :
    OMA.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R1.H1 :=
  OMA.P_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R1_H1.h1_proof
