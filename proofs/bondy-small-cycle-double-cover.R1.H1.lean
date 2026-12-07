-- Credit: @dynamicwebpaige

import OMAReductions.R_bondy_small_cycle_double_cover_R1

namespace OMA.P_bondy_small_cycle_double_cover_R1_H1

open OMA.S_bondy_small_cycle_double_cover
open OMA.R_bondy_small_cycle_double_cover_R1

/-! ### General cycle builder from an injective cyclic map -/

private lemma adj_step {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (a b : Fin n) (hab : b.val = (a.val + 1) % n) :
    G.Adj (f a) (f b) := by
  have heq : b = ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hab
  rw [heq]
  exact hadj a

private def walkFrom {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    (t : ℕ) → (ht : t < n) → G.Walk (f ⟨n - 1 - t, by omega⟩) (f ⟨0, by omega⟩)
  | 0, _ =>
      SimpleGraph.Walk.cons
        (adj_step hn f hadj ⟨n - 1, by omega⟩ ⟨0, by omega⟩ (by
          have h : n - 1 + 1 = n := by omega
          rw [h, Nat.mod_self]))
        SimpleGraph.Walk.nil
  | t + 1, ht =>
      SimpleGraph.Walk.cons
        (adj_step hn f hadj ⟨n - 1 - (t + 1), by omega⟩ ⟨n - 1 - t, by omega⟩ (by
          have h : n - 1 - (t + 1) + 1 = n - 1 - t := by omega
          rw [h, Nat.mod_eq_of_lt (by omega)]))
        (walkFrom hn f hadj t (by omega))

private lemma mem_support_walkFrom {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (t : ℕ) (ht : t < n) (x : V) :
    x ∈ (walkFrom hn f hadj t ht).support ↔
      x = f ⟨0, by omega⟩ ∨ ∃ j : Fin n, n - 1 - t ≤ j.val ∧ x = f j := by
  induction t with
  | zero =>
    simp only [walkFrom, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false, Nat.sub_zero]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr ⟨⟨n - 1, by omega⟩, le_refl _, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inr rfl
      · left
        congr 1
        exact Fin.ext (by dsimp; omega)
  | succ t ih =>
    simp only [walkFrom, SimpleGraph.Walk.support_cons, List.mem_cons]
    rw [ih (by omega)]
    constructor
    · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨⟨n - 1 - (t + 1), by omega⟩, le_refl _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, by omega, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · by_cases hjeq : j.val = n - 1 - (t + 1)
        · left
          congr 1
          exact Fin.ext hjeq
        · exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)

private lemma walkFrom_isPath {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hf : Function.Injective f)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (t : ℕ) (ht : t ≤ n - 2) :
    (walkFrom hn f hadj t (by omega)).IsPath := by
  induction t with
  | zero =>
    simp only [walkFrom, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil,
      SimpleGraph.Walk.support_nil, List.mem_singleton, true_and]
    intro heq
    have hval := congrArg Fin.val (hf heq)
    dsimp at hval
    omega
  | succ t ih =>
    simp only [walkFrom, SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨ih (by omega), ?_⟩
    rw [mem_support_walkFrom]
    rintro (heq | ⟨j, hj, heq⟩)
    · have hval := congrArg Fin.val (hf heq)
      dsimp at hval
      omega
    · have hval := congrArg Fin.val (hf heq)
      dsimp at hval
      omega

private lemma mem_edges_walkFrom {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (t : ℕ) (ht : t < n) (e : Sym2 V) :
    e ∈ (walkFrom hn f hadj t ht).edges ↔
      ∃ j : Fin n, n - 1 - t ≤ j.val ∧
        e = s(f j, f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  induction t with
  | zero =>
    simp only [walkFrom, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_singleton, Nat.sub_zero]
    constructor
    · rintro rfl
      refine ⟨⟨n - 1, by omega⟩, le_refl _, ?_⟩
      congr 2
      exact Fin.ext (by
        dsimp
        have h : n - 1 + 1 = n := by omega
        rw [h, Nat.mod_self])
    · rintro ⟨j, hj, rfl⟩
      have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hnext : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
        Fin.ext (by
          dsimp
          have h1 : j.val + 1 = n := by omega
          rw [h1, Nat.mod_self])
      rw [hnext, hjeq]
  | succ t ih =>
    simp only [walkFrom, SimpleGraph.Walk.edges_cons, List.mem_cons]
    rw [ih (by omega)]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · refine ⟨⟨n - 1 - (t + 1), by omega⟩, le_refl _, ?_⟩
        congr 2
        exact Fin.ext (by
          dsimp
          have h : n - 1 - (t + 1) + 1 = n - 1 - t := by omega
          rw [h, Nat.mod_eq_of_lt (by omega)])
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hjeq : j.val = n - 1 - (t + 1)
      · left
        have hj' : j = ⟨n - 1 - (t + 1), by omega⟩ := Fin.ext hjeq
        have hnext : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            ⟨n - 1 - t, by omega⟩ := Fin.ext (by
          dsimp
          have h : j.val + 1 = n - 1 - t := by omega
          rw [h, Nat.mod_eq_of_lt (by omega)])
        rw [hnext]
        exact congrArg (fun a => s(f a, f ⟨n - 1 - t, by omega⟩)) hj'
      · exact Or.inr ⟨j, by omega, rfl⟩

private lemma count_edges_walkFrom {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    (hn : 3 ≤ n) (f : Fin n → V)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (t : ℕ) (ht : t < n) (e : Sym2 V) :
    (walkFrom hn f hadj t ht).edges.count e =
      ∑ j : Fin n,
        if n - 1 - t ≤ j.val ∧ s(f j, f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) = e
        then 1 else 0 := by
  induction t with
  | zero =>
    simp only [walkFrom, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.count_cons, List.count_nil, Nat.sub_zero]
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · have hnext : (⟨(n - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
        Fin.ext (by
          dsimp
          have h : n - 1 + 1 = n := by omega
          rw [h, Nat.mod_self])
      simp only [le_refl, true_and, hnext]
      by_cases he : s(f ⟨n - 1, by omega⟩, f ⟨0, by omega⟩) = e
      · simp [he]
      · simp [he]
    · intro j _ hne
      have hjlt : ¬ n - 1 ≤ j.val := by
        intro hge
        exact hne (Fin.ext (by dsimp; omega))
      simp [hjlt]
    · intro h
      exact absurd (Finset.mem_univ _) h
  | succ t ih =>
    simp only [walkFrom, SimpleGraph.Walk.edges_cons, List.count_cons]
    rw [ih (by omega)]
    have hsplit : ∀ j : Fin n,
        (if n - 1 - (t + 1) ≤ j.val ∧
            s(f j, f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) = e then 1 else 0) =
        (if n - 1 - t ≤ j.val ∧
            s(f j, f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) = e then 1 else 0) +
        (if j = ⟨n - 1 - (t + 1), by omega⟩ ∧
            s(f j, f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) = e then 1 else 0) := by
      intro j
      by_cases hjeq : j = ⟨n - 1 - (t + 1), by omega⟩
      · subst hjeq
        have h2 : ¬ n - 1 - t ≤ n - 1 - (t + 1) := by omega
        simp [h2]
      · have hne : j.val ≠ n - 1 - (t + 1) := fun h => hjeq (Fin.ext h)
        have hiff : n - 1 - (t + 1) ≤ j.val ↔ n - 1 - t ≤ j.val := by omega
        simp [hjeq, hiff]
    rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨n - 1 - (t + 1), by omega⟩]
    · have hnext : (⟨(n - 1 - (t + 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨n - 1 - t, by omega⟩ :=
        Fin.ext (by
          dsimp
          have h : n - 1 - (t + 1) + 1 = n - 1 - t := by omega
          rw [h, Nat.mod_eq_of_lt (by omega)])
      simp only [true_and, hnext]
      by_cases he : s(f ⟨n - 1 - (t + 1), by omega⟩, f ⟨n - 1 - t, by omega⟩) = e
      · simp [he]
      · simp [he]
    · intro j _ hne
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h

private def cycleOfInj {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    G.Walk (f ⟨0, by omega⟩) (f ⟨0, by omega⟩) :=
  SimpleGraph.Walk.cons
    (adj_step hn f hadj ⟨0, by omega⟩ ⟨1, by omega⟩ (by
      dsimp
      rw [Nat.mod_eq_of_lt (by omega)]))
    ((walkFrom hn f hadj (n - 2) (by omega)).copy
      (by congr 1; exact Fin.ext (by dsimp; omega)) rfl)

private lemma cycleOfInj_isCycle {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hf : Function.Injective f)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    (cycleOfInj hn f hadj).IsCycle := by
  rw [cycleOfInj, SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_copy]
    exact walkFrom_isPath hn f hf hadj (n - 2) (le_refl _)
  · rw [SimpleGraph.Walk.edges_copy, mem_edges_walkFrom]
    rintro ⟨j, hj, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hv := congrArg Fin.val (hf h1)
      dsimp at hv
      omega
    · have hv1 := congrArg Fin.val (hf h1)
      have hv2 := congrArg Fin.val (hf h2)
      dsimp at hv1 hv2
      have hmod : (j.val + 1) % n = 2 := by
        rw [← hv2, Nat.mod_eq_of_lt (by omega)]
      omega

private lemma count_edges_cycleOfInj {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    (hn : 3 ≤ n) (f : Fin n → V)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (e : Sym2 V) :
    (cycleOfInj hn f hadj).edges.count e =
      ∑ j : Fin n,
        if s(f j, f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) = e then 1 else 0 := by
  simp only [cycleOfInj, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy,
    List.count_cons]
  rw [count_edges_walkFrom]
  have hsub : n - 1 - (n - 2) = 1 := by omega
  simp only [hsub]
  have hsplit : ∀ j : Fin n,
      (if s(f j, f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) = e then 1 else 0) =
      (if 1 ≤ j.val ∧ s(f j, f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) = e then 1 else 0) +
      (if j = ⟨0, by omega⟩ ∧ s(f j, f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) = e
        then 1 else 0) := by
    intro j
    by_cases hj0 : j = ⟨0, by omega⟩
    · subst hj0
      simp
    · have hge : 1 ≤ j.val := by
        have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      simp [hj0, hge]
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · have hnext : (⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1, by omega⟩ :=
      Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])
    simp only [true_and, hnext]
    by_cases he : s(f ⟨0, by omega⟩, f ⟨1, by omega⟩) = e
    · simp [he]
    · simp [he]
  · intro j _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Regime 1: All complete graphs G = ⊤ (even and odd n ≥ 3) -/

private def zigzagRim (m : ℕ) (j : Fin m) : ZMod m :=
  if j.val % 2 = 0 then -((j.val / 2 : ℕ) : ZMod m)
  else (((j.val + 1) / 2 : ℕ) : ZMod m)

private lemma zmod_neg_natCast_val {m t : ℕ} [NeZero m] (ht1 : 1 ≤ t) (htm : t < m) :
    (-(t : ZMod m)).val = m - t := by
  have hcast : ((m - t : ℕ) : ZMod m) + (t : ZMod m) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
  have hneg : -(t : ZMod m) = ((m - t : ℕ) : ZMod m) :=
    (eq_neg_of_add_eq_zero_left hcast).symm
  rw [hneg, ZMod.val_natCast_of_lt (by omega)]

private lemma zigzagRim_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (zigzagRim m) := by
  have : NeZero m := ⟨by omega⟩
  have hval : ∀ j : Fin m,
      (j.val = 0 ∧ (zigzagRim m j).val = 0) ∨
      (j.val % 2 = 1 ∧ (zigzagRim m j).val = (j.val + 1) / 2 ∧
        1 ≤ (zigzagRim m j).val ∧ (zigzagRim m j).val ≤ m / 2) ∨
      (j.val % 2 = 0 ∧ j.val ≠ 0 ∧ (zigzagRim m j).val = m - j.val / 2 ∧
        m / 2 < (zigzagRim m j).val) := by
    intro j
    by_cases hj0 : j.val = 0
    · left
      refine ⟨hj0, ?_⟩
      simp [zigzagRim, hj0]
    · by_cases hpar : j.val % 2 = 0
      · right; right
        refine ⟨hpar, hj0, ?_, ?_⟩
        · simp only [zigzagRim, if_pos hpar]
          exact zmod_neg_natCast_val (by omega) (by omega)
        · simp only [zigzagRim, if_pos hpar]
          rw [zmod_neg_natCast_val (by omega) (by omega)]
          omega
      · right; left
        have hodd : j.val % 2 = 1 := by omega
        have hv : (zigzagRim m j).val = (j.val + 1) / 2 := by
          simp only [zigzagRim, if_neg hpar]
          exact ZMod.val_natCast_of_lt (by omega)
        refine ⟨hodd, hv, ?_, ?_⟩ <;> omega
  intro j₁ j₂ heq
  have hveq : (zigzagRim m j₁).val = (zigzagRim m j₂).val := congrArg ZMod.val heq
  rcases hval j₁ with ⟨h10, hv1⟩ | ⟨h1p, hv1, h1lo, h1hi⟩ | ⟨h1p, h1ne, hv1, h1gt⟩ <;>
    rcases hval j₂ with ⟨h20, hv2⟩ | ⟨h2p, hv2, h2lo, h2hi⟩ | ⟨h2p, h2ne, hv2, h2gt⟩
  · exact Fin.ext (by omega)
  · omega
  · omega
  · omega
  · exact Fin.ext (by omega)
  · omega
  · omega
  · omega
  · exact Fin.ext (by omega)

private lemma zigzagRim_diff {m : ℕ} (j : ℕ) (hj : j + 1 < m) :
    zigzagRim m ⟨j + 1, hj⟩ - zigzagRim m ⟨j, by omega⟩ = ((j + 1 : ℕ) : ZMod m) ∨
    zigzagRim m ⟨j + 1, hj⟩ - zigzagRim m ⟨j, by omega⟩ = -((j + 1 : ℕ) : ZMod m) := by
  by_cases hpar : j % 2 = 0
  · left
    have hpar1 : (j + 1) % 2 ≠ 0 := by omega
    simp only [zigzagRim, if_pos hpar, if_neg hpar1]
    rw [sub_neg_eq_add, ← Nat.cast_add]
    congr 1
    omega
  · right
    have hpar1 : (j + 1) % 2 = 0 := by omega
    simp only [zigzagRim, if_pos hpar1, if_neg hpar]
    have hcast : (((j + 1) / 2 : ℕ) : ZMod m) + (((j + 1) / 2 : ℕ) : ZMod m) =
        ((j + 1 : ℕ) : ZMod m) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    rw [← hcast]
    ring

private lemma sum_fin_zmod_eq_one {m : ℕ} [NeZero m] (target : ZMod m) :
    (∑ i : Fin m, if (i.val : ZMod m) = target then 1 else 0) = 1 := by
  rw [Finset.sum_eq_single ⟨target.val, target.val_lt⟩]
  · simp
  · intro i _ hne
    have hnot : (i.val : ZMod m) ≠ target := by
      intro heq
      apply hne
      apply Fin.ext
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt i.isLt] at hval
      exact hval
    simp [hnot]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma sum_fin_zmod_pair_eq {m : ℕ} [NeZero m] (a b x y : ZMod m) (hxy : x ≠ y) :
    (∑ i : Fin m, if s(a + (i.val : ZMod m), b + (i.val : ZMod m)) = s(x, y) then 1 else 0) =
      (if b - a = y - x then 1 else 0) + (if b - a = -(y - x) then 1 else 0) := by
  have hpoint : ∀ i : Fin m,
      (if s(a + (i.val : ZMod m), b + (i.val : ZMod m)) = s(x, y) then 1 else 0) =
      (if (i.val : ZMod m) = x - a ∧ b - a = y - x then 1 else 0) +
      (if (i.val : ZMod m) = y - a ∧ b - a = -(y - x) then 1 else 0) := by
    intro i
    have hiff1 : (a + (i.val : ZMod m) = x ∧ b + (i.val : ZMod m) = y) ↔
        ((i.val : ZMod m) = x - a ∧ b - a = y - x) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨eq_sub_of_add_eq' h1, ?_⟩
        rw [← h1, ← h2]
        ring
      · rintro ⟨h1, h2⟩
        constructor
        · rw [h1]; ring
        · rw [h1]; linear_combination h2
    have hiff2 : (a + (i.val : ZMod m) = y ∧ b + (i.val : ZMod m) = x) ↔
        ((i.val : ZMod m) = y - a ∧ b - a = -(y - x)) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨eq_sub_of_add_eq' h1, ?_⟩
        rw [← h1, ← h2]
        ring
      · rintro ⟨h1, h2⟩
        constructor
        · rw [h1]; ring
        · rw [h1]; linear_combination h2
    have hdisj : ¬ (((i.val : ZMod m) = x - a ∧ b - a = y - x) ∧
        ((i.val : ZMod m) = y - a ∧ b - a = -(y - x))) := by
      rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
      exact hxy (sub_left_inj.mp (h1.symm.trans h2))
    simp only [Sym2.eq_iff, hiff1, hiff2]
    by_cases hp1 : (i.val : ZMod m) = x - a ∧ b - a = y - x
    · have hp2 : ¬ ((i.val : ZMod m) = y - a ∧ b - a = -(y - x)) := fun h => hdisj ⟨hp1, h⟩
      rw [if_pos (Or.inl hp1), if_pos hp1, if_neg hp2]
    · by_cases hp2 : (i.val : ZMod m) = y - a ∧ b - a = -(y - x)
      · rw [if_pos (Or.inr hp2), if_neg hp1, if_pos hp2]
      · rw [if_neg (not_or.mpr ⟨hp1, hp2⟩), if_neg hp1, if_neg hp2]
  rw [Finset.sum_congr rfl (fun i _ => hpoint i), Finset.sum_add_distrib]
  congr 1
  · by_cases h : b - a = y - x
    · simp only [h, and_true, ↓reduceIte]
      exact sum_fin_zmod_eq_one (x - a)
    · simp only [h, and_false, ↓reduceIte, Finset.sum_const_zero]
  · by_cases h : b - a = -(y - x)
    · simp only [h, and_true, ↓reduceIte]
      exact sum_fin_zmod_eq_one (y - a)
    · simp only [h, and_false, ↓reduceIte, Finset.sum_const_zero]

private lemma sum_nonzero_zmod_eq_one {m : ℕ} [NeZero m] (z : ZMod m) (hz : z ≠ 0) :
    (∑ t : Fin (m + 1),
      if 1 ≤ t.val ∧ t.val ≤ m - 1 ∧ (t.val : ZMod m) = z then 1 else 0) = 1 := by
  have hzpos : 1 ≤ z.val := by
    by_contra h
    have hz0 : z.val = 0 := by omega
    apply hz
    rw [← ZMod.natCast_zmod_val z, hz0, Nat.cast_zero]
  have hzlt : z.val < m := z.val_lt
  rw [Finset.sum_eq_single ⟨z.val, by omega⟩]
  · simp [hzpos, show z.val ≤ m - 1 by omega]
  · intro t _ hne
    have hnot : ¬ (1 ≤ t.val ∧ t.val ≤ m - 1 ∧ (t.val : ZMod m) = z) := by
      rintro ⟨_, htle, heq⟩
      apply hne
      apply Fin.ext
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (by omega)] at hval
      exact hval
    simp [hnot]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma regime1_complete
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : 3 ≤ Fintype.card V) (htop : G = ⊤) :
    ∃ m : ℕ, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m := by
  subst htop
  let m : ℕ := Fintype.card V - 1
  have hm2 : 2 ≤ m := by omega
  have hm1 : m + 1 = Fintype.card V := by omega
  have : NeZero m := ⟨by omega⟩
  have hcard_eq : Fintype.card (ZMod m ⊕ Unit) = Fintype.card V := by
    simp [Fintype.card_sum, ZMod.card, hm1]
  let e : ZMod m ⊕ Unit ≃ V := Fintype.equivOfCardEq hcard_eq
  let v : Fin m → Fin (m + 1) → ZMod m ⊕ Unit := fun i t =>
    if ht : t.val = 0 then Sum.inr ()
    else Sum.inl (zigzagRim m ⟨t.val - 1, by omega⟩ + (i.val : ZMod m))
  let f : Fin m → Fin (m + 1) → V := fun i t => e (v i t)
  have hv_inj : ∀ i : Fin m, Function.Injective (v i) := by
    intro i t₁ t₂ heq
    dsimp only [v] at heq
    by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0
    · exact Fin.ext (by omega)
    · simp only [h1, h2, dite_true, dite_false] at heq
      exact absurd heq (by simp)
    · simp only [h1, h2, dite_true, dite_false] at heq
      exact absurd heq (by simp)
    · simp only [h1, h2, dite_false] at heq
      have hsum : zigzagRim m ⟨t₁.val - 1, by omega⟩ + (i.val : ZMod m) =
          zigzagRim m ⟨t₂.val - 1, by omega⟩ + (i.val : ZMod m) := Sum.inl.inj heq
      have hrim := zigzagRim_injective hm2 (add_right_cancel hsum)
      have hv := congrArg Fin.val hrim
      dsimp at hv
      exact Fin.ext (by omega)
  have hf_inj : ∀ i : Fin m, Function.Injective (f i) :=
    fun i => e.injective.comp (hv_inj i)
  have hf_adj : ∀ (i : Fin m) (t : Fin (m + 1)),
      (⊤ : SimpleGraph V).Adj (f i t)
        (f i ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro i t
    rw [SimpleGraph.top_adj]
    intro heq
    have htv := congrArg Fin.val (hf_inj i heq)
    dsimp at htv
    by_cases hlt : t.val + 1 < m + 1
    · rw [Nat.mod_eq_of_lt hlt] at htv; omega
    · have hEq : t.val + 1 = m + 1 := by omega
      rw [hEq, Nat.mod_self] at htv; omega
  let c : ∀ i : Fin m, (⊤ : SimpleGraph V).Walk (f i ⟨0, by omega⟩) (f i ⟨0, by omega⟩) :=
    fun i => cycleOfInj (by omega : 3 ≤ m + 1) (f i) (hf_adj i)
  refine ⟨m, le_refl _, fun i => f i ⟨0, by omega⟩, c, ?_, ?_⟩
  · intro i
    exact cycleOfInj_isCycle (by omega : 3 ≤ m + 1) (f i) (hf_inj i) (hf_adj i)
  · intro edge hedge
    induction edge using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hedge
      have ha : a = e (e.symm a) := (e.apply_symm_apply a).symm
      have hb : b = e (e.symm b) := (e.apply_symm_apply b).symm
      have hne_symm : e.symm a ≠ e.symm b := fun h => hedge (e.symm.injective h)
      have hsum_comm : ∀ u w : ZMod m ⊕ Unit,
          (∑ i : Fin m, (c i).edges.count s(e u, e w)) =
          ∑ t : Fin (m + 1), ∑ i : Fin m,
            if s(v i t, v i ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) = s(u, w)
            then 1 else 0 := by
        intro u w
        have h1 : ∀ i : Fin m, (c i).edges.count s(e u, e w) =
            ∑ t : Fin (m + 1),
              if s(v i t, v i ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) = s(u, w)
              then 1 else 0 := by
          intro i
          rw [count_edges_cycleOfInj]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          have hiff : s(f i t, f i ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) =
              s(e u, e w) ↔
              s(v i t, v i ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) = s(u, w) := by
            simp only [f, Sym2.eq_iff, e.injective.eq_iff]
          simp [hiff]
        rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
      have hspoke : ∀ x : ZMod m,
          (∑ i : Fin m, (c i).edges.count s(e (Sum.inr ()), e (Sum.inl x))) = 2 := by
        intro x
        rw [hsum_comm]
        have hinner : ∀ t : Fin (m + 1),
            (∑ i : Fin m,
              if s(v i t, v i ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) =
                  s(Sum.inr (), Sum.inl x)
              then 1 else 0) =
            (if t = ⟨0, by omega⟩ then 1 else 0) + (if t = ⟨m, by omega⟩ then 1 else 0) := by
          intro t
          by_cases ht0 : t.val = 0
          · have hteq0 : t = ⟨0, by omega⟩ := Fin.ext ht0
            have h0nem : (⟨0, by omega⟩ : Fin (m + 1)) ≠ ⟨m, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [hteq0]
            simp only [h0nem, ↓reduceIte, add_zero]
            have hnext : ((0 : ℕ) + 1) % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
            have hstep : ∀ i : Fin m,
                s(v i ⟨0, by omega⟩, v i ⟨(0 + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) =
                  s(Sum.inr (), Sum.inl x) ↔
                (i.val : ZMod m) = x - zigzagRim m ⟨0, by omega⟩ := by
              intro i
              have hv0 : v i ⟨0, by omega⟩ = Sum.inr () := by simp [v]
              have hv1 : v i ⟨(0 + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ =
                  Sum.inl (zigzagRim m ⟨0, by omega⟩ + (i.val : ZMod m)) := by
                simp only [v, hnext, show (1 : ℕ) ≠ 0 by omega, dite_false]
              rw [hv0, hv1, Sym2.eq_iff]
              constructor
              · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
                · exact eq_sub_of_add_eq' (Sum.inl.inj h2)
                · exact absurd h1 (by simp)
              · intro hi
                left
                refine ⟨rfl, congrArg Sum.inl ?_⟩
                rw [hi]; ring
            simp only [hstep]
            exact sum_fin_zmod_eq_one (x - zigzagRim m ⟨0, by omega⟩)
          · by_cases htm : t.val = m
            · have hteqm : t = ⟨m, by omega⟩ := Fin.ext htm
              have hmne0 : (⟨m, by omega⟩ : Fin (m + 1)) ≠ ⟨0, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [hteqm]
              simp only [hmne0, ↓reduceIte, zero_add]
              have hnext : (m + 1) % (m + 1) = 0 := Nat.mod_self _
              have hstep : ∀ i : Fin m,
                  s(v i ⟨m, by omega⟩, v i ⟨(m + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) =
                    s(Sum.inr (), Sum.inl x) ↔
                  (i.val : ZMod m) = x - zigzagRim m ⟨m - 1, by omega⟩ := by
                intro i
                have hv0 : v i ⟨m, by omega⟩ =
                    Sum.inl (zigzagRim m ⟨m - 1, by omega⟩ + (i.val : ZMod m)) := by
                  simp only [v, show m ≠ 0 by omega, dite_false]
                have hv1 : v i ⟨(m + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ = Sum.inr () := by
                  simp [v, hnext]
                rw [hv0, hv1, Sym2.eq_iff]
                constructor
                · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                  · exact absurd h1 (by simp)
                  · exact eq_sub_of_add_eq' (Sum.inl.inj h1)
                · intro hi
                  right
                  refine ⟨congrArg Sum.inl ?_, rfl⟩
                  rw [hi]; ring
              simp only [hstep]
              exact sum_fin_zmod_eq_one (x - zigzagRim m ⟨m - 1, by omega⟩)
            · have htne0 : t ≠ ⟨0, by omega⟩ := fun h => ht0 (congrArg Fin.val h)
              have htnem : t ≠ ⟨m, by omega⟩ := fun h => htm (congrArg Fin.val h)
              simp only [htne0, htnem, ↓reduceIte, add_zero]
              have hnext : (t.val + 1) % (m + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
              have hnext0 : (t.val + 1) % (m + 1) ≠ 0 := by omega
              refine Finset.sum_eq_zero (fun i _ => ?_)
              have hv0 : ∃ y₁, v i t = Sum.inl y₁ := ⟨_, by simp only [v, ht0, dite_false]; rfl⟩
              have hv1 : ∃ y₂, v i ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ = Sum.inl y₂ :=
                ⟨_, by simp only [v, hnext0, dite_false]; rfl⟩
              obtain ⟨y₁, hy₁⟩ := hv0
              obtain ⟨y₂, hy₂⟩ := hv1
              have hne_s : s(v i t, v i ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) ≠
                  s(Sum.inr (), Sum.inl x) := by
                intro h
                rw [hy₁, hy₂, Sym2.eq_iff] at h
                rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact absurd h1 (by simp)
                · exact absurd h2 (by simp)
              simp [hne_s]
        rw [Finset.sum_congr rfl (fun t _ => hinner t), Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
      rw [ha, hb]
      cases hu : e.symm a with
      | inr ua =>
        cases hw : e.symm b with
        | inr ub =>
          exact absurd (hu.trans hw.symm) hne_symm
        | inl y =>
          exact hspoke y
      | inl x =>
        cases hw : e.symm b with
        | inr ub =>
          rw [Sym2.eq_swap]
          exact hspoke x
        | inl y =>
          have hxy : x ≠ y := fun h => hne_symm (by rw [hu, hw, h])
          have hd0 : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
          have hnd0 : -(y - x) ≠ 0 := neg_ne_zero.mpr hd0
          rw [hsum_comm]
          have hinner : ∀ t : Fin (m + 1),
              (∑ i : Fin m,
                if s(v i t, v i ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) =
                    s(Sum.inl x, Sum.inl y)
                then 1 else 0) =
              (if 1 ≤ t.val ∧ t.val ≤ m - 1 ∧ (t.val : ZMod m) = y - x then 1 else 0) +
              (if 1 ≤ t.val ∧ t.val ≤ m - 1 ∧ (t.val : ZMod m) = -(y - x) then 1 else 0) := by
            intro t
            by_cases ht0 : t.val = 0
            · have hnot : ¬ (1 ≤ t.val) := by omega
              simp only [hnot, false_and, ↓reduceIte, add_zero]
              refine Finset.sum_eq_zero (fun i _ => ?_)
              have hv0 : v i t = Sum.inr () := by simp only [v, ht0, dite_true]
              have hne_s : s(v i t, v i ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) ≠
                  s(Sum.inl x, Sum.inl y) := by
                intro h
                rw [hv0, Sym2.eq_iff] at h
                rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
              simp [hne_s]
            · by_cases htm : t.val = m
              · have hnot : ¬ (t.val ≤ m - 1) := by omega
                simp only [hnot, false_and, and_false, ↓reduceIte, add_zero]
                refine Finset.sum_eq_zero (fun i _ => ?_)
                have hnext : (t.val + 1) % (m + 1) = 0 := by rw [htm, Nat.mod_self]
                have hv1 : v i ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ = Sum.inr () := by
                  simp only [v, hnext, dite_true]
                have hne_s : s(v i t, v i ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) ≠
                    s(Sum.inl x, Sum.inl y) := by
                  intro h
                  rw [hv1, Sym2.eq_iff] at h
                  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2
                simp [hne_s]
              · have ht1 : 1 ≤ t.val := by omega
                have ht2 : t.val ≤ m - 1 := by omega
                have hnext : (t.val + 1) % (m + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
                have hnext0 : (t.val + 1) % (m + 1) ≠ 0 := by omega
                let j : ℕ := t.val - 1
                have hjlt : j + 1 < m := by dsimp [j]; omega
                have hj1 : j + 1 = t.val := by dsimp [j]; omega
                have hstep : ∀ i : Fin m,
                    s(v i t, v i ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) =
                      s(Sum.inl x, Sum.inl y) ↔
                    s(zigzagRim m ⟨j, by omega⟩ + (i.val : ZMod m),
                      zigzagRim m ⟨j + 1, hjlt⟩ + (i.val : ZMod m)) = s(x, y) := by
                  intro i
                  have hv0 : v i t =
                      Sum.inl (zigzagRim m ⟨j, by omega⟩ + (i.val : ZMod m)) := by
                    simp only [v, ht0, dite_false]
                    rfl
                  have hv1 : v i ⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ =
                      Sum.inl (zigzagRim m ⟨j + 1, hjlt⟩ + (i.val : ZMod m)) := by
                    simp only [v, hnext0, dite_false]
                    have hidx : (⟨(t.val + 1) % (m + 1) - 1, by omega⟩ : Fin m) =
                        ⟨j + 1, hjlt⟩ := Fin.ext (by dsimp [j]; omega)
                    rw [hidx]
                  rw [hv0, hv1, Sym2.eq_iff, Sym2.eq_iff]
                  simp
                simp only [hstep]
                rw [sum_fin_zmod_pair_eq _ _ x y hxy]
                simp only [ht1, ht2, true_and]
                rcases zigzagRim_diff (m := m) j hjlt with hpos | hneg
                · rw [hpos, hj1]
                · rw [hneg, hj1]
                  have h1 : (-(t.val : ZMod m) = y - x) ↔ ((t.val : ZMod m) = -(y - x)) :=
                    neg_eq_iff_eq_neg
                  have h2 : (-(t.val : ZMod m) = -(y - x)) ↔ ((t.val : ZMod m) = y - x) :=
                    neg_inj
                  simp only [h1, h2]
                  exact add_comm _ _
          rw [Finset.sum_congr rfl (fun t _ => hinner t), Finset.sum_add_distrib]
          rw [sum_nonzero_zmod_eq_one (y - x) hd0, sum_nonzero_zmod_eq_one (-(y - x)) hnd0]

/-! ### Reusable 2-factor cycle decomposition lemma -/

private lemma mem_support_of_mem_edges {V : Type*} {H : SimpleGraph V} {u v x y : V}
    (w : H.Walk u v) (h : s(x, y) ∈ w.edges) : x ∈ w.support := by
  induction w with
  | nil => simp at h
  | cons hadj w' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at h
    rcases h with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · exact List.mem_cons_of_mem _ w'.start_mem_support
    · exact List.mem_cons_of_mem _ (ih hmem)

private lemma exists_other_neighbor {V : Type} [Fintype V] {H : SimpleGraph V} {a a₁ : V}
    (hdeg2 : (H.neighborSet a).ncard = 2) :
    ∃ x : V, H.Adj a x ∧ x ≠ a₁ := by
  by_contra hno
  push Not at hno
  have hsub : H.neighborSet a ⊆ {a₁} := fun x hx => hno x hx
  have hle : (H.neighborSet a).ncard ≤ ({a₁} : Set V).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_singleton] at hle
  omega

private lemma extend_or_cycle {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V)
    (hdeg : ∀ v : V, (H.neighborSet v).ncard = 0 ∨ (H.neighborSet v).ncard = 2) :
    ∀ (k : ℕ) {a b : V} (p : H.Walk a b),
      p.IsPath → 1 ≤ p.length → Fintype.card V - p.length ≤ k →
        ∃ (v : V) (C : H.Walk v v), C.IsCycle := by
  intro k
  induction k with
  | zero =>
    intro a b p hp hlen hle
    have hlt : p.length < Fintype.card V := hp.length_lt
    omega
  | succ k ih =>
    intro a b p hp hlen hle
    cases p with
    | nil => simp at hlen
    | @cons _ a₁ _ h1 p' =>
      have hp' : p'.IsPath := (SimpleGraph.Walk.cons_isPath_iff h1 p').mp hp |>.1
      have ha_not : a ∉ p'.support := (SimpleGraph.Walk.cons_isPath_iff h1 p').mp hp |>.2
      have hdeg_pos : (H.neighborSet a).ncard ≠ 0 := by
        intro h0
        have hemp : H.neighborSet a = ∅ :=
          (Set.ncard_eq_zero (Set.toFinite _)).mp h0
        have ha1_mem : a₁ ∈ H.neighborSet a := h1
        rw [hemp] at ha1_mem
        exact ha1_mem
      have hdeg2 : (H.neighborSet a).ncard = 2 := by
        rcases hdeg a with h0 | h2
        · exact absurd h0 hdeg_pos
        · exact h2
      obtain ⟨x, hax, hxne⟩ := exists_other_neighbor (a₁ := a₁) hdeg2
      by_cases hxmem : x ∈ (SimpleGraph.Walk.cons h1 p').support
      · let q := (SimpleGraph.Walk.cons h1 p').takeUntil x hxmem
        have hq_path : q.IsPath := hp.takeUntil hxmem
        have hnot_edge : s(x, a) ∉ q.edges := by
          intro hmem_q
          have hspec := (SimpleGraph.Walk.cons h1 p').take_spec hxmem
          have hmem_p : s(x, a) ∈ (SimpleGraph.Walk.cons h1 p').edges := by
            rw [← hspec, SimpleGraph.Walk.edges_append]
            exact List.mem_append_left _ hmem_q
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem_p
          rcases hmem_p with heq | hmem_p'
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hxa, _⟩ | ⟨hxa1, _⟩
            · exact H.ne_of_adj hax hxa.symm
            · exact hxne hxa1
          · rw [Sym2.eq_swap] at hmem_p'
            exact ha_not (mem_support_of_mem_edges p' hmem_p')
        refine ⟨x, SimpleGraph.Walk.cons hax.symm q, ?_⟩
        rw [SimpleGraph.Walk.cons_isCycle_iff]
        exact ⟨hq_path, hnot_edge⟩
      · let p_ext := SimpleGraph.Walk.cons hax.symm (SimpleGraph.Walk.cons h1 p')
        have hp_ext : p_ext.IsPath :=
          (SimpleGraph.Walk.cons_isPath_iff hax.symm _).mpr ⟨hp, hxmem⟩
        have hlt : p_ext.length < Fintype.card V := hp_ext.length_lt
        have hlen_ext : p_ext.length = (SimpleGraph.Walk.cons h1 p').length + 1 := rfl
        exact ih p_ext hp_ext (by omega) (by omega)

private lemma cycle_two_incident_edges {V : Type*} [DecidableEq V] {H : SimpleGraph V} {v₀ : V}
    (C : H.Walk v₀ v₀) (hC : C.IsCycle) {x : V} (hx : x ∈ C.support) :
    ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ H.Adj x y₁ ∧ H.Adj x y₂ ∧
      s(x, y₁) ∈ C.edges ∧ s(x, y₂) ∈ C.edges := by
  let C' := C.rotate x hx
  have hC' : C'.IsCycle := hC.rotate hx
  have hperm : C'.edges.Perm C.edges := (C.rotate_edges x hx).perm
  have hlen3 : 3 ≤ C'.length := hC'.1.three_le_length
  have hnodup : C'.edges.Nodup := hC'.1.1.edges_nodup
  cases hC'_eq : C' with
  | nil =>
    rw [hC'_eq] at hlen3
    simp at hlen3
  | @cons _ y₁ _ h1 p =>
    rw [hC'_eq] at hlen3 hnodup
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    have hplen : 2 ≤ p.length := by
      simp only [SimpleGraph.Walk.length_cons] at hlen3
      omega
    cases hrev_eq : p.reverse with
    | nil =>
      have : p.reverse.length = 0 := by rw [hrev_eq]; rfl
      rw [SimpleGraph.Walk.length_reverse] at this
      omega
    | @cons _ y₂ _ h2 q =>
      have hy2_mem_rev : s(x, y₂) ∈ p.reverse.edges := by
        rw [hrev_eq]
        simp
      have hy2_mem_p : s(x, y₂) ∈ p.edges := by
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hy2_mem_rev
        exact hy2_mem_rev
      have hne : y₁ ≠ y₂ := by
        intro heq
        subst heq
        exact hnodup.1 hy2_mem_p
      have hmem1' : s(x, y₁) ∈ C'.edges := by rw [hC'_eq]; simp
      have hmem2' : s(x, y₂) ∈ C'.edges := by
        rw [hC'_eq]
        exact List.mem_cons_of_mem _ hy2_mem_p
      exact ⟨y₁, y₂, hne, h1, h2, hperm.mem_iff.mp hmem1', hperm.mem_iff.mp hmem2'⟩

private lemma two_factor_cycle_decomp_aux {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (N : ℕ) (H : SimpleGraph V),
      H.edgeSet.ncard ≤ N →
      (∀ v : V, (H.neighborSet v).ncard = 0 ∨ (H.neighborSet v).ncard = 2) →
      ∃ (r : ℕ) (v : Fin r → V) (c : (i : Fin r) → H.Walk (v i) (v i)),
        (∀ i, (c i).IsCycle) ∧
        (∀ i j, i ≠ j → ∀ x, x ∈ (c i).support → x ∉ (c j).support) ∧
        (∀ e : Sym2 V, e ∈ H.edgeSet → (∑ i : Fin r, (c i).edges.count e) = 1) := by
  intro N
  induction N with
  | zero =>
    intro H hN _
    have hemp : H.edgeSet = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero hN)
    refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun e he => ?_⟩
    rw [hemp] at he
    exact False.elim he
  | succ N ih =>
    intro H hN hdeg
    by_cases hemp : H.edgeSet = ∅
    · refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun e he => ?_⟩
      rw [hemp] at he
      exact False.elim he
    · obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨u₀, w₀, hadj₀⟩ : ∃ u w : V, H.Adj u w := by
        induction e₀ using Sym2.ind with
        | _ u w => exact ⟨u, w, he₀⟩
      let p₀ : H.Walk u₀ w₀ := SimpleGraph.Walk.cons hadj₀ SimpleGraph.Walk.nil
      have hp₀ : p₀.IsPath := by
        simp [p₀, H.ne_of_adj hadj₀]
      obtain ⟨v₀, C, hC⟩ :=
        extend_or_cycle H hdeg (Fintype.card V) p₀ hp₀ (by simp [p₀]) (Nat.sub_le _ _)
      let H' : SimpleGraph V :=
        { Adj := fun x y => H.Adj x y ∧ s(x, y) ∉ C.edges
          symm := ⟨fun _ _ ⟨hadj, hnot⟩ => ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩⟩
          loopless := ⟨fun x ⟨hadj, _⟩ => H.loopless.irrefl x hadj⟩ }
      have hle : H' ≤ H := fun _ _ h => h.1
      have hH'_empty_on_C : ∀ x : V, x ∈ C.support → H'.neighborSet x = ∅ := by
        intro x hx
        obtain ⟨y₁, y₂, hne, h1, h2, he1, he2⟩ := cycle_two_incident_edges C hC hx
        have hsub2 : ({y₁, y₂} : Set V) ⊆ H.neighborSet x := by
          intro y hy
          rcases hy with rfl | rfl
          · exact h1
          · exact h2
        have hcard_ge : 2 ≤ (H.neighborSet x).ncard := by
          have hpair : ({y₁, y₂} : Set V).ncard = 2 := Set.ncard_pair hne
          rw [← hpair]
          exact Set.ncard_le_ncard hsub2 (Set.toFinite _)
        have hdeg2 : (H.neighborSet x).ncard = 2 := by
          rcases hdeg x with h0 | h2'
          · omega
          · exact h2'
        have heq_set : ({y₁, y₂} : Set V) = H.neighborSet x :=
          Set.eq_of_subset_of_ncard_le hsub2 (by rw [Set.ncard_pair hne, hdeg2]) (Set.toFinite _)
        ext y
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hyH'
        have hyH : y ∈ H.neighborSet x := hyH'.1
        rw [← heq_set] at hyH
        rcases hyH with rfl | rfl
        · exact hyH'.2 he1
        · exact hyH'.2 he2
      have hdeg' : ∀ v : V, (H'.neighborSet v).ncard = 0 ∨ (H'.neighborSet v).ncard = 2 := by
        intro v
        by_cases hv : v ∈ C.support
        · left
          rw [hH'_empty_on_C v hv, Set.ncard_empty]
        · have heq_nb : H'.neighborSet v = H.neighborSet v := by
            ext y
            constructor
            · exact fun h => h.1
            · intro h
              refine ⟨h, fun hmem => hv (mem_support_of_mem_edges C hmem)⟩
          rw [heq_nb]
          exact hdeg v
      have hsub_edges : H'.edgeSet ⊆ H.edgeSet := fun e he => by
        induction e using Sym2.ind with
        | _ x y => exact he.1
      have hstrict : H'.edgeSet ⊂ H.edgeSet := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨hsub_edges, fun heq => ?_⟩
        obtain ⟨y₁, _, _, h1, _, he1, _⟩ :=
          cycle_two_incident_edges C hC C.start_mem_support
        have hmemH : s(v₀, y₁) ∈ H.edgeSet := h1
        rw [← heq] at hmemH
        exact hmemH.2 he1
      have hN' : H'.edgeSet.ncard ≤ N := by
        have hlt : H'.edgeSet.ncard < H.edgeSet.ncard :=
          Set.ncard_lt_ncard hstrict (Set.toFinite _)
        omega
      obtain ⟨r', v', c', hc'_cyc, hc'_disj, hc'_cov⟩ := ih H' hN' hdeg'
      let v_all : Fin (r' + 1) → V := fun i =>
        if h : i.val = 0 then v₀ else v' ⟨i.val - 1, by omega⟩
      let c_all : (i : Fin (r' + 1)) → H.Walk (v_all i) (v_all i) := fun i =>
        if h : i.val = 0 then
          C.copy (by simp only [v_all, h, dite_true]) (by simp only [v_all, h, dite_true])
        else
          ((c' ⟨i.val - 1, by omega⟩).mapLe hle).copy
            (by simp only [v_all, h, dite_false]) (by simp only [v_all, h, dite_false])
      have hc_all_0 : (c_all 0).edges = C.edges ∧ (c_all 0).support = C.support := by
        simp [c_all]
      have hc_all_succ : ∀ j : Fin r',
          (c_all j.succ).edges = (c' j).edges ∧ (c_all j.succ).support = (c' j).support := by
        intro j
        have hne : j.succ.val ≠ 0 := by simp
        simp only [c_all, hne, dite_false, SimpleGraph.Walk.edges_copy,
          SimpleGraph.Walk.support_copy, SimpleGraph.Walk.edges_mapLe_eq_edges,
          SimpleGraph.Walk.support_mapLe_eq_support]
        have hidx : (⟨j.succ.val - 1, by omega⟩ : Fin r') = j := Fin.ext (by simp)
        rw [hidx]
        exact ⟨rfl, rfl⟩
      refine ⟨r' + 1, v_all, c_all, ?_, ?_, ?_⟩
      · intro i
        by_cases h : i.val = 0
        · simp only [c_all, h, dite_true, SimpleGraph.Walk.isCycle_copy]
          exact hC
        · simp only [c_all, h, dite_false, SimpleGraph.Walk.isCycle_copy]
          exact (hc'_cyc ⟨i.val - 1, by omega⟩).mapLe hle
      · intro i j hij x hxi hxj
        revert hij hxi hxj
        refine Fin.cases ?_ ?_ i
        · refine Fin.cases (fun h => absurd rfl h) (fun j' _ hxi hxj => ?_) j
          rw [hc_all_0.2] at hxi
          rw [(hc_all_succ j').2] at hxj
          obtain ⟨y₁, _, _, h1', _, _, _⟩ :=
            cycle_two_incident_edges (c' j') (hc'_cyc j') hxj
          have hy1 : y₁ ∈ H'.neighborSet x := h1'
          rw [hH'_empty_on_C x hxi] at hy1
          exact hy1
        · intro i'
          refine Fin.cases ?_ ?_ j
          · intro _ hxi hxj
            rw [(hc_all_succ i').2] at hxi
            rw [hc_all_0.2] at hxj
            obtain ⟨y₁, _, _, h1', _, _, _⟩ :=
              cycle_two_incident_edges (c' i') (hc'_cyc i') hxi
            have hy1 : y₁ ∈ H'.neighborSet x := h1'
            rw [hH'_empty_on_C x hxj] at hy1
            exact hy1
          · intro j' hij' hxi hxj
            rw [(hc_all_succ i').2] at hxi
            rw [(hc_all_succ j').2] at hxj
            exact hc'_disj i' j' (fun h => hij' (congrArg Fin.succ h)) x hxi hxj
      · intro e he
        rw [Fin.sum_univ_succ, hc_all_0.1]
        have hmap_edges : ∀ j : Fin r', (c_all j.succ).edges.count e = (c' j).edges.count e :=
          fun j => by rw [(hc_all_succ j).1]
        rw [Finset.sum_congr rfl (fun j _ => hmap_edges j)]
        by_cases heC : e ∈ C.edges
        · have hcntC : C.edges.count e = 1 := hC.1.1.count_edges_eq_one heC
          have hzero : ∀ j : Fin r', (c' j).edges.count e = 0 := by
            intro j
            apply List.count_eq_zero.mpr
            intro hmem
            have heH' : e ∈ H'.edgeSet := (c' j).edges_subset_edgeSet hmem
            induction e using Sym2.ind with
            | _ x y => exact heH'.2 heC
          rw [hcntC, Finset.sum_eq_zero (fun j _ => hzero j), add_zero]
        · have hcntC : C.edges.count e = 0 := List.count_eq_zero.mpr heC
          have heH' : e ∈ H'.edgeSet := by
            induction e using Sym2.ind with
            | _ x y => exact ⟨he, heC⟩
          rw [hcntC, zero_add, hc'_cov e heH']

private lemma two_factor_cycle_decomp {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V)
    (hdeg : ∀ v : V, (H.neighborSet v).ncard = 0 ∨ (H.neighborSet v).ncard = 2) :
    ∃ (r : ℕ) (v : Fin r → V) (c : (i : Fin r) → H.Walk (v i) (v i)),
      (∀ i, (c i).IsCycle) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ (c i).support → x ∉ (c j).support) ∧
      (∀ e : Sym2 V, e ∈ H.edgeSet → (∑ i : Fin r, (c i).edges.count e) = 1) :=
  two_factor_cycle_decomp_aux H.edgeSet.ncard H (le_refl _) hdeg

private lemma sum_length_le_card_of_disjoint_cycles {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {r : ℕ} (v : Fin r → V) (c : (i : Fin r) → H.Walk (v i) (v i))
    (hcyc : ∀ i, (c i).IsCycle)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (c i).support → x ∉ (c j).support) :
    (∑ i : Fin r, (c i).length) ≤ Fintype.card V := by
  let S : Fin r → Finset V := fun i => (c i).support.tail.toFinset
  have hcardS : ∀ i : Fin r, (S i).card = (c i).length := by
    intro i
    dsimp [S]
    rw [List.toFinset_card_of_nodup (hcyc i).support_nodup, List.length_tail,
      SimpleGraph.Walk.length_support]
    omega
  have hpw : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) S := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    dsimp [S] at hxi hxj
    rw [List.mem_toFinset] at hxi hxj
    exact hdisj i j hij x (List.mem_of_mem_tail hxi) (List.mem_of_mem_tail hxj)
  calc (∑ i : Fin r, (c i).length)
      = ∑ i : Fin r, (S i).card := Finset.sum_congr rfl (fun i _ => (hcardS i).symm)
    _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion hpw).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

private lemma concat_cycles_edges_count {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {r₁ r₂ : ℕ}
    (v₁ : Fin r₁ → V) (c₁ : (i : Fin r₁) → G.Walk (v₁ i) (v₁ i))
    (v₂ : Fin r₂ → V) (c₂ : (i : Fin r₂) → G.Walk (v₂ i) (v₂ i))
    (hcyc₁ : ∀ i, (c₁ i).IsCycle) (hcyc₂ : ∀ i, (c₂ i).IsCycle) :
    ∃ (v : Fin (r₁ + r₂) → V) (c : (i : Fin (r₁ + r₂)) → G.Walk (v i) (v i)),
      (∀ i, (c i).IsCycle) ∧
      ∀ e : Sym2 V,
        (∑ i : Fin (r₁ + r₂), (c i).edges.count e) =
          (∑ i : Fin r₁, (c₁ i).edges.count e) + (∑ i : Fin r₂, (c₂ i).edges.count e) := by
  let v : Fin (r₁ + r₂) → V := fun i =>
    if h : i.val < r₁ then v₁ ⟨i.val, h⟩ else v₂ ⟨i.val - r₁, by omega⟩
  let c : (i : Fin (r₁ + r₂)) → G.Walk (v i) (v i) := fun i =>
    if h : i.val < r₁ then
      (c₁ ⟨i.val, h⟩).copy (by simp [v, h]) (by simp [v, h])
    else
      (c₂ ⟨i.val - r₁, by omega⟩).copy (by simp [v, h]) (by simp [v, h])
  refine ⟨v, c, ?_, ?_⟩
  · intro i
    dsimp only [c]
    split_ifs with h
    · exact (SimpleGraph.Walk.isCycle_copy _ _).mpr (hcyc₁ ⟨i.val, h⟩)
    · exact (SimpleGraph.Walk.isCycle_copy _ _).mpr (hcyc₂ ⟨i.val - r₁, by omega⟩)
  · intro e
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have hlt : (Fin.castAdd r₂ j).val < r₁ := j.isLt
      simp only [c, hlt, dite_true, SimpleGraph.Walk.edges_copy]
      rfl
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have hnot : ¬ (Fin.natAdd r₁ j).val < r₁ := by simp
      simp only [c, hnot, dite_false, SimpleGraph.Walk.edges_copy]
      have hidx : (⟨(Fin.natAdd r₁ j).val - r₁, by omega⟩ : Fin r₂) = j :=
        Fin.ext (by simp)
      rw [hidx]

/-! ### Regime 2: 2-regular plus isolated vertices -/

private lemma regime2_two_factor
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : 3 ≤ Fintype.card V)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard = 0 ∨ (G.neighborSet v).ncard = 2) :
    ∃ m : ℕ, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m := by
  obtain ⟨r, v, c, hcyc, hdisj, hcov⟩ := two_factor_cycle_decomp G hdeg
  have hsum_le : (∑ i : Fin r, (c i).length) ≤ Fintype.card V :=
    sum_length_le_card_of_disjoint_cycles v c hcyc hdisj
  have h3r : 3 * r ≤ Fintype.card V := by
    have h1 : 3 * r = ∑ _i : Fin r, 3 := by simp [mul_comm]
    have h2 : (∑ _i : Fin r, 3) ≤ ∑ i : Fin r, (c i).length :=
      Finset.sum_le_sum (fun i _ => (hcyc i).1.three_le_length)
    omega
  obtain ⟨v2, c2, hcyc2, hcnt2⟩ := concat_cycles_edges_count v c v c hcyc hcyc
  refine ⟨r + r, by omega, v2, c2, hcyc2, ?_⟩
  intro e he
  rw [hcnt2 e, hcov e he]

/-! ### Regime 3: 3-edge-colorable cubic graphs plus isolated vertices -/

private lemma no_triangle_in_two_color_subgraph
    {V : Type} {G : SimpleGraph V} {col : Sym2 V → Fin 3}
    (hproper : ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → col s(u, v) ≠ col s(u, w))
    (a : Fin 3) {H : SimpleGraph V} (hH : ∀ x y, H.Adj x y ↔ G.Adj x y ∧ col s(x, y) ≠ a)
    {u : V} (C : H.Walk u u) (hC : C.IsCycle) :
    4 ≤ C.length := by
  have hlen3 : 3 ≤ C.length := hC.1.three_le_length
  by_contra hlt
  have hlen : C.length = 3 := by omega
  cases C with
  | nil => simp at hlen
  | @cons _ x₁ _ h1 w1 =>
    cases w1 with
    | nil => simp at hlen
    | @cons _ x₂ _ h2 w2 =>
      cases w2 with
      | nil => simp at hlen
      | @cons _ x₃ _ h3 w3 =>
        cases w3 with
        | nil =>
          have ⟨h1G, h1c⟩ := (hH _ _).mp h1
          have ⟨h2G, h2c⟩ := (hH _ _).mp h2
          have ⟨h3G, h3c⟩ := (hH _ _).mp h3
          have hne_ux2 : u ≠ x₂ := G.ne_of_adj h3G.symm
          have hne_x1u : x₁ ≠ u := G.ne_of_adj h1G.symm
          have hne_x2x1 : x₂ ≠ x₁ := G.ne_of_adj h2G.symm
          have hc12 : col s(u, x₁) ≠ col s(x₁, x₂) := by
            have := hproper x₁ u x₂ h1G.symm h2G hne_ux2
            rwa [Sym2.eq_swap] at this
          have hc23 : col s(x₁, x₂) ≠ col s(x₂, u) := by
            have := hproper x₂ x₁ u h2G.symm h3G hne_x1u
            rwa [Sym2.eq_swap] at this
          have hc31 : col s(x₂, u) ≠ col s(u, x₁) := by
            have := hproper u x₂ x₁ h3G.symm h1G hne_x2x1
            rwa [Sym2.eq_swap] at this
          have hv1 : (col s(u, x₁)).val ≠ a.val := fun h => h1c (Fin.ext h)
          have hv2 : (col s(x₁, x₂)).val ≠ a.val := fun h => h2c (Fin.ext h)
          have hv3 : (col s(x₂, u)).val ≠ a.val := fun h => h3c (Fin.ext h)
          have h12v : (col s(u, x₁)).val ≠ (col s(x₁, x₂)).val := fun h => hc12 (Fin.ext h)
          have h23v : (col s(x₁, x₂)).val ≠ (col s(x₂, u)).val := fun h => hc23 (Fin.ext h)
          have h31v : (col s(x₂, u)).val ≠ (col s(u, x₁)).val := fun h => hc31 (Fin.ext h)
          omega
        | cons _ _ => simp at hlen

private lemma regime3_cubic_three_colorable
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (col : Sym2 V → Fin 3)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard = 0 ∨ (G.neighborSet v).ncard = 3)
    (hproper : ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → col s(u, v) ≠ col s(u, w)) :
    ∃ m : ℕ, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m := by
  classical
  by_cases hemp : ∀ v : V, (G.neighborSet v).ncard = 0
  · refine ⟨0, Nat.zero_le _, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun e he => ?_⟩
    induction e using Sym2.ind with
    | _ u w =>
      have hu : (G.neighborSet u).ncard = 0 := hemp u
      have hu_emp : G.neighborSet u = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hu
      have hw : w ∈ G.neighborSet u := he
      rw [hu_emp] at hw
      exact False.elim hw
  · push Not at hemp
    obtain ⟨v₀, hv₀_ne⟩ := hemp
    have hv₀_deg3 : (G.neighborSet v₀).ncard = 3 := by
      rcases hdeg v₀ with h0 | h3
      · exact absurd h0 hv₀_ne
      · exact h3
    have hcard4 : 4 ≤ Fintype.card V := by
      let S₀ : Finset V := (G.neighborSet v₀).toFinset
      have hS₀_card : S₀.card = 3 := by
        dsimp [S₀]
        rw [← Set.ncard_eq_toFinset_card' (G.neighborSet v₀)]
        exact hv₀_deg3
      have hv₀_not : v₀ ∉ S₀ := by
        simp only [S₀, Set.mem_toFinset, SimpleGraph.mem_neighborSet]
        exact G.loopless.irrefl v₀
      have hins : (insert v₀ S₀).card = 4 := by
        rw [Finset.card_insert_of_notMem hv₀_not, hS₀_card]
      have hle := Finset.card_le_univ (insert v₀ S₀)
      rw [hins] at hle
      exact hle
    let H : Fin 3 → SimpleGraph V := fun a =>
      { Adj := fun x y => G.Adj x y ∧ col s(x, y) ≠ a
        symm := ⟨fun _ _ ⟨hadj, hcol⟩ => ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun x ⟨hadj, _⟩ => G.loopless.irrefl x hadj⟩ }
    have hH_le : ∀ a : Fin 3, H a ≤ G := fun _ _ _ h => h.1
    have hH_deg : ∀ (a : Fin 3) (v : V),
        ((H a).neighborSet v).ncard = 0 ∨ ((H a).neighborSet v).ncard = 2 := by
      intro a v
      rcases hdeg v with h0 | h3
      · left
        have hsub : (H a).neighborSet v ⊆ G.neighborSet v := fun _ h => h.1
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        omega
      · right
        let S : Finset V := (G.neighborSet v).toFinset
        have hS_card : S.card = 3 := by
          dsimp [S]
          rw [← Set.ncard_eq_toFinset_card' (G.neighborSet v)]
          exact h3
        let g : V → Fin 3 := fun w => col s(v, w)
        have hg_inj : Set.InjOn g (S : Set V) := by
          intro w₁ hw₁ w₂ hw₂ heq
          by_contra hne
          have h1 : G.Adj v w₁ := by simpa [S] using hw₁
          have h2 : G.Adj v w₂ := by simpa [S] using hw₂
          exact hproper v w₁ w₂ h1 h2 hne heq
        have himg_card : (S.image g).card = 3 := by
          rw [Finset.card_image_of_injOn hg_inj, hS_card]
        have himg_univ : S.image g = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [himg_card]; simp)
        have ha_mem : a ∈ S.image g := by rw [himg_univ]; exact Finset.mem_univ a
        obtain ⟨w₀, hw₀S, hw₀col⟩ := Finset.mem_image.mp ha_mem
        have hnb_eq : ((H a).neighborSet v).toFinset = S.erase w₀ := by
          ext w
          simp only [S, H, Set.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_erase]
          constructor
          · rintro ⟨hadj, hne_a⟩
            refine ⟨?_, hadj⟩
            intro heq
            subst heq
            exact hne_a hw₀col
          · rintro ⟨hne_w, hadj⟩
            refine ⟨hadj, fun hcol_a => hne_w ?_⟩
            exact hg_inj (by simpa [S] using hadj) hw₀S (hcol_a.trans hw₀col.symm)
        rw [Set.ncard_eq_toFinset_card', hnb_eq, Finset.card_erase_of_mem hw₀S, hS_card]
    have hdecomp : ∀ a : Fin 3,
        ∃ (r : ℕ) (v : Fin r → V) (c : (i : Fin r) → (H a).Walk (v i) (v i)),
          (∀ i, (c i).IsCycle) ∧
          4 * r ≤ Fintype.card V ∧
          (∀ e : Sym2 V, e ∈ (H a).edgeSet → (∑ i : Fin r, (c i).edges.count e) = 1) := by
      intro a
      obtain ⟨r, v, c, hcyc, hdisj, hcov⟩ := two_factor_cycle_decomp (H a) (hH_deg a)
      have hsum_le := sum_length_le_card_of_disjoint_cycles v c hcyc hdisj
      have h4r : 4 * r ≤ Fintype.card V := by
        have h1 : 4 * r = ∑ _i : Fin r, 4 := by simp [mul_comm]
        have h2 : (∑ _i : Fin r, 4) ≤ ∑ i : Fin r, (c i).length :=
          Finset.sum_le_sum (fun i _ =>
            no_triangle_in_two_color_subgraph hproper a (fun _ _ => Iff.rfl) (c i) (hcyc i))
        omega
      exact ⟨r, v, c, hcyc, h4r, hcov⟩
    obtain ⟨r₀, v₀, c₀, hcyc₀, h4r₀, hcov₀⟩ := hdecomp 0
    obtain ⟨r₁, v₁, c₁, hcyc₁, h4r₁, hcov₁⟩ := hdecomp 1
    obtain ⟨r₂, v₂, c₂, hcyc₂, h4r₂, hcov₂⟩ := hdecomp 2
    obtain ⟨v₀₁, c₀₁, hcyc₀₁, hcnt₀₁⟩ := concat_cycles_edges_count
      v₀ (fun j => (c₀ j).mapLe (hH_le 0))
      v₁ (fun j => (c₁ j).mapLe (hH_le 1))
      (fun j => (hcyc₀ j).mapLe (hH_le 0))
      (fun j => (hcyc₁ j).mapLe (hH_le 1))
    obtain ⟨v_all, c_all, hcyc_all, hcnt_all⟩ := concat_cycles_edges_count
      v₀₁ c₀₁
      v₂ (fun j => (c₂ j).mapLe (hH_le 2))
      hcyc₀₁
      (fun j => (hcyc₂ j).mapLe (hH_le 2))
    have hsum_not_mem : ∀ (a : Fin 3) {r : ℕ} (v : Fin r → V)
        (c : (i : Fin r) → (H a).Walk (v i) (v i)) (e : Sym2 V),
        e ∉ (H a).edgeSet → (∑ i : Fin r, (c i).edges.count e) = 0 := by
      intro a r v c e hnot
      refine Finset.sum_eq_zero (fun i _ => List.count_eq_zero.mpr (fun hmem => ?_))
      exact hnot ((c i).edges_subset_edgeSet hmem)
    refine ⟨(r₀ + r₁) + r₂, by omega, v_all, c_all, hcyc_all, ?_⟩
    intro e he
    rw [hcnt_all e, hcnt₀₁ e]
    simp only [SimpleGraph.Walk.edges_mapLe_eq_edges]
    have hmemH : ∀ a : Fin 3, e ∈ (H a).edgeSet ↔ col e ≠ a := by
      intro a
      induction e using Sym2.ind with
      | _ x y =>
        simp only [H, SimpleGraph.mem_edgeSet]
        exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩
    have hcol_cases : col e = 0 ∨ col e = 1 ∨ col e = 2 := by
      generalize col e = ce
      fin_cases ce <;> simp
    rcases hcol_cases with hcol | hcol | hcol
    · have hn0 : e ∉ (H 0).edgeSet := by rw [hmemH 0]; simp [hcol]
      have hm1 : e ∈ (H 1).edgeSet := by rw [hmemH 1]; simp [hcol]
      have hm2 : e ∈ (H 2).edgeSet := by rw [hmemH 2]; simp [hcol]
      rw [hsum_not_mem 0 v₀ c₀ e hn0, hcov₁ e hm1, hcov₂ e hm2]
    · have hm0 : e ∈ (H 0).edgeSet := by rw [hmemH 0]; simp [hcol]
      have hn1 : e ∉ (H 1).edgeSet := by rw [hmemH 1]; simp [hcol]
      have hm2 : e ∈ (H 2).edgeSet := by rw [hmemH 2]; simp [hcol]
      rw [hcov₀ e hm0, hsum_not_mem 1 v₁ c₁ e hn1, hcov₂ e hm2]
    · have hm0 : e ∈ (H 0).edgeSet := by rw [hmemH 0]; simp [hcol]
      have hm1 : e ∈ (H 1).edgeSet := by rw [hmemH 1]; simp [hcol]
      have hn2 : e ∉ (H 2).edgeSet := by rw [hmemH 2]; simp [hcol]
      rw [hcov₀ e hm0, hcov₁ e hm1, hsum_not_mem 2 v₂ c₂ e hn2]

/-! ### Assembly of H1 -/

private lemma h1_proof : OMA.R_bondy_small_cycle_double_cover_R1.H1 := by
  intro V _ _ G hcard _ hcase
  rcases hcase with htop | h2reg | ⟨col, hdeg3, hproper⟩
  · exact regime1_complete V G hcard htop
  · exact regime2_two_factor V G hcard h2reg
  · exact regime3_cubic_three_colorable V G col hdeg3 hproper

end OMA.P_bondy_small_cycle_double_cover_R1_H1

theorem OMA.solution : OMA.R_bondy_small_cycle_double_cover_R1.H1 :=
  OMA.P_bondy_small_cycle_double_cover_R1_H1.h1_proof
