-- Credit: @dynamicwebpaige

import OMAReductions.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R1

namespace OMA.P_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R1_H1

open OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R1

/-! ### General cycle builders and finite set helpers -/

private lemma four_cycle {V : Type} (G : SimpleGraph V) (a b c d : V)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ ∃ k : ℕ, w.length = 2 ^ k := by
  let p : G.Walk b a :=
    SimpleGraph.Walk.cons hbc (SimpleGraph.Walk.cons hcd (SimpleGraph.Walk.cons hda SimpleGraph.Walk.nil))
  let w : G.Walk a a := SimpleGraph.Walk.cons hab p
  have hp : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [p, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]
  have hcyc : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · simpa [w] using hp
    · simp [w, p]
  exact ⟨a, w, hcyc, 2, by simp [w, p]⟩

private lemma exists_three_mem {α : Type*} [DecidableEq α] {s : Finset α} (hs : 3 ≤ s.card) :
    ∃ a b c : α, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : 2 ≤ (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hb').1
  have hb : b ∈ s := (Finset.mem_erase.mp hb').2
  have h2 : 1 ≤ ((s.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb']; omega
  obtain ⟨c, hc'⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase a).erase b).card)
  have hcb : c ≠ b := (Finset.mem_erase.mp hc').1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
  have hc : c ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2
  exact ⟨a, b, c, ha, hb, hc, hba.symm, hca.symm, hcb.symm⟩

private lemma exists_four_mem {α : Type*} [DecidableEq α] {s : Finset α} (hs : 4 ≤ s.card) :
    ∃ a b c d : α, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ d ∈ s ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : 3 ≤ (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, c, d, hb', hc', hd', hbc, hbd, hcd⟩ := exists_three_mem h1
  have hba : b ≠ a := (Finset.mem_erase.mp hb').1
  have hb : b ∈ s := (Finset.mem_erase.mp hb').2
  have hca : c ≠ a := (Finset.mem_erase.mp hc').1
  have hc : c ∈ s := (Finset.mem_erase.mp hc').2
  have hda : d ≠ a := (Finset.mem_erase.mp hd').1
  have hd : d ∈ s := (Finset.mem_erase.mp hd').2
  exact ⟨a, b, c, d, ha, hb, hc, hd, hba.symm, hca.symm, hda.symm, hbc, hbd, hcd⟩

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

private lemma length_walkFrom {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (t : ℕ) (ht : t < n) :
    (walkFrom hn f hadj t ht).length = t + 1 := by
  induction t with
  | zero => simp [walkFrom]
  | succ t ih => simp [walkFrom, ih (by omega)]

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
          exact Fin.ext (by dsimp; omega)
        · exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)

private lemma walkFrom_isPath {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hinj : Function.Injective f)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (t : ℕ) (ht : t + 1 < n) :
    (walkFrom hn f hadj t (by omega)).IsPath := by
  induction t with
  | zero =>
    rw [SimpleGraph.Walk.isPath_def]
    simp only [walkFrom, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
      and_self, and_true]
    intro heq
    have hfin := hinj heq
    have hv := congrArg Fin.val hfin
    dsimp at hv
    omega
  | succ t ih =>
    simp only [walkFrom]
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨ih (by omega), ?_⟩
    rw [mem_support_walkFrom]
    rintro (heq | ⟨j, hj, heq⟩)
    · have hv := congrArg Fin.val (hinj heq)
      dsimp at hv
      omega
    · have hv := congrArg Fin.val (hinj heq)
      dsimp at hv
      omega

private lemma cycle_of_injective_cyclic_map {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hinj : Function.Injective f)
    (hadj : ∀ j : Fin n, G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = n := by
  have h01 : G.Adj (f ⟨0, by omega⟩) (f ⟨n - 1 - (n - 2), by omega⟩) :=
    adj_step hn f hadj ⟨0, by omega⟩ ⟨n - 1 - (n - 2), by omega⟩ (by
      have h1 : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
      dsimp
      rw [h1]
      omega)
  let p := walkFrom hn f hadj (n - 2) (by omega)
  let c : G.Walk (f ⟨0, by omega⟩) (f ⟨0, by omega⟩) := SimpleGraph.Walk.cons h01 p
  have hp : p.IsPath := walkFrom_isPath hn f hinj hadj (n - 2) (by omega)
  have hlen : c.length = n := by
    simp only [c, p, SimpleGraph.Walk.length_cons, length_walkFrom]
    omega
  have hcyc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by omega⟩
    simpa [c] using hp
  exact ⟨f ⟨0, by omega⟩, c, hcyc, hlen⟩

/-! ### Families 1 and 2: Kővári–Sós–Turán and Bipartite Kővári–Sós–Turán -/

private lemma card_offDiag_eq {α : Type*} [DecidableEq α] (s : Finset α) :
    s.offDiag.card = s.card * (s.card - 1) := by
  rw [Finset.offDiag_card]
  cases s.card with
  | zero => simp
  | succ k =>
    have h : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    rw [h, Nat.add_sub_cancel]
    rfl

private lemma kst_pigeonhole {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B A : Finset V)
    (hmap : ∀ b ∈ B, ∀ a ∈ G.neighborFinset b, a ∈ A)
    (hcard : A.card * (A.card - 1) < ∑ b ∈ B, G.degree b * (G.degree b - 1)) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2 ^ k := by
  let cherries : Finset (Σ _ : V, V × V) := B.sigma (fun b => (G.neighborFinset b).offDiag)
  have hcherries : cherries.card = ∑ b ∈ B, G.degree b * (G.degree b - 1) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [card_offDiag_eq, SimpleGraph.card_neighborFinset_eq_degree]
  have hlt : A.offDiag.card < cherries.card := by
    rw [card_offDiag_eq, hcherries]
    exact hcard
  have hmaps : ∀ x ∈ cherries, x.2 ∈ A.offDiag := by
    intro x hx
    rcases x with ⟨b, ⟨a₁, a₂⟩⟩
    simp only [cherries, Finset.mem_sigma, Finset.mem_offDiag] at hx ⊢
    exact ⟨hmap b hx.1 a₁ hx.2.1, hmap b hx.1 a₂ hx.2.2.1, hx.2.2.2⟩
  obtain ⟨x, hx, y, hy, hxy, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  rcases x with ⟨b₁, ⟨a₁, a₂⟩⟩
  rcases y with ⟨b₂, ⟨a₁', a₂'⟩⟩
  dsimp at heq
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  have hbne : b₁ ≠ b₂ := fun h => hxy (by subst h; rfl)
  simp only [cherries, Finset.mem_sigma, Finset.mem_offDiag,
    SimpleGraph.mem_neighborFinset] at hx hy
  exact four_cycle G a₁ b₁ a₂ b₂ hx.2.1.symm hx.2.2.1 hy.2.2.1.symm hy.2.1
    hx.2.2.2 hbne

private lemma regime_kst {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Fintype.card V * (Fintype.card V - 1) < ∑ v : V, G.degree v * (G.degree v - 1)) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2 ^ k := by
  refine kst_pigeonhole G Finset.univ Finset.univ (fun _ _ _ _ => Finset.mem_univ _) ?_
  simpa [Finset.card_univ] using h

private lemma regime_bipartite_kst {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (hbip : ∀ u v : V, G.Adj u v → (u ∈ A ↔ v ∉ A))
    (h : A.card * (A.card - 1) < ∑ b ∈ Aᶜ, G.degree b * (G.degree b - 1)) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2 ^ k := by
  refine kst_pigeonhole G Aᶜ A ?_ h
  intro b hb a ha
  rw [Finset.mem_compl] at hb
  rw [SimpleGraph.mem_neighborFinset] at ha
  have hiff := hbip b a ha
  by_contra hna
  exact hb (hiff.mpr hna)

/-! ### Family 4: Finite Abelian Cayley Graphs -/

private lemma regime_cayley {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (inst : AddCommGroup V)
    (S : Finset V)
    (hneg : let _ := inst; ∀ x ∈ S, -x ∈ S)
    (_h0 : let _ := inst; 0 ∉ S)
    (hadj : let _ := inst; ∀ u v : V, G.Adj u v ↔ v - u ∈ S) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2 ^ k := by
  let _ := inst
  have hdeg0 : 3 ≤ G.degree 0 := le_trans hmin (G.minDegree_le_degree 0)
  have hS : G.neighborFinset 0 = S := by
    ext v
    simp [SimpleGraph.mem_neighborFinset, hadj]
  have hScard : 3 ≤ S.card := by
    rwa [← SimpleGraph.card_neighborFinset_eq_degree, hS] at hdeg0
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hpair : ({a, -a} : Finset V).card ≤ 2 := Finset.card_le_two
  have hsdiff : 1 ≤ (S \ {a, -a}).card := by
    have := Finset.le_card_sdiff ({a, -a} : Finset V) S
    omega
  obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < (S \ {a, -a}).card)
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hb'
  obtain ⟨hb, hba, hba_neg⟩ := hb'
  have h0a : G.Adj 0 a := (hadj 0 a).mpr (by simpa using ha)
  have ha_ab : G.Adj a (a + b) := (hadj a (a + b)).mpr (by simpa using hb)
  have hab_b : G.Adj (a + b) b := (hadj (a + b) b).mpr (by
    have heq : b - (a + b) = -a := by abel
    rw [heq]
    exact hneg a ha)
  have hb0 : G.Adj b 0 := (hadj b 0).mpr (by simpa using hneg b hb)
  have h0ne : (0 : V) ≠ a + b := by
    intro heq
    exact hba_neg (eq_neg_of_add_eq_zero_right heq.symm)
  exact four_cycle G 0 a (a + b) b h0a ha_ab hab_b hb0 h0ne (fun h => hba h.symm)

/-! ### Family 3: Chordal Graphs via Dirac 1961 Simplicial Vertex Theorem -/

private def IsChordal {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → 4 ≤ c.length →
    ∃ u w : V, u ∈ c.support ∧ w ∈ c.support ∧ G.Adj u w ∧ s(u, w) ∉ c.edges

private def IsSimplicial {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ u w : V, G.Adj v u → G.Adj v w → u ≠ w → G.Adj u w

private lemma isChordal_induce {V : Type} {G : SimpleGraph V} (hG : IsChordal G) (S : Set V) :
    IsChordal (G.induce S) := by
  intro v c hc hlen
  let f : G.induce S →g G := (SimpleGraph.Embedding.induce S).toHom
  have hc' : (c.map f).IsCycle := hc.map Subtype.val_injective
  have hlen' : 4 ≤ (c.map f).length := by
    rw [SimpleGraph.Walk.length_map]
    exact hlen
  obtain ⟨u, w, hu, hw, hadj, hnot⟩ := hG (f v) (c.map f) hc' hlen'
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hu hw
  obtain ⟨u', hu'mem, rfl⟩ := hu
  obtain ⟨w', hw'mem, rfl⟩ := hw
  refine ⟨u', w', hu'mem, hw'mem, hadj, ?_⟩
  intro hmem
  apply hnot
  rw [SimpleGraph.Walk.edges_map, List.mem_map]
  exact ⟨s(u', w'), hmem, rfl⟩

private lemma mem_edges_getVert_succ {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (i : ℕ) (hi : i < p.length) :
    s(p.getVert i, p.getVert (i + 1)) ∈ p.edges := by
  induction p generalizing i with
  | nil => simp at hi
  | cons hadj p ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [SimpleGraph.Walk.length_cons] at hi
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.edges_cons, List.mem_cons]
      exact Or.inr (ih i (by omega))

private lemma getElem_edges_eq_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (i : ℕ) (hi : i < p.length) :
    p.edges[i]'(by simpa using hi) = s(p.getVert i, p.getVert (i + 1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons hadj p ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [SimpleGraph.Walk.length_cons] at hi
      simpa using ih i (by omega)

private lemma exists_chordless_path_in {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (C : Set V) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    (hex : ∃ p : G.Walk x y, ∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ C) :
    ∃ p : G.Walk x y, p.IsPath ∧ 2 ≤ p.length ∧
      (∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ C) ∧
      (∀ u w : V, u ∈ p.support → w ∈ p.support → G.Adj u w → s(u, w) ∈ p.edges) := by
  classical
  have hexn : ∃ n : ℕ, ∃ p : G.Walk x y,
      (∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ C) ∧ p.length = n := by
    obtain ⟨p, hp⟩ := hex
    exact ⟨p.length, p, hp, rfl⟩
  let m := Nat.find hexn
  obtain ⟨p, hpC, hplen⟩ := Nat.find_spec hexn
  have hmin : ∀ q : G.Walk x y, (∀ z ∈ q.support, z = x ∨ z = y ∨ z ∈ C) → m ≤ q.length := by
    intro q hq
    exact Nat.find_min' hexn ⟨q, hq, rfl⟩
  have hpath : p.IsPath := by
    have hsub : ∀ z ∈ p.bypass.support, z = x ∨ z = y ∨ z ∈ C := fun z hz =>
      hpC z (p.support_bypass_subset_support hz)
    have hle : p.length ≤ p.bypass.length := by
      rw [hplen]
      exact hmin p.bypass hsub
    have heq := p.bypass_eq_self_of_length_le_length_bypass hle
    rw [← heq]
    exact p.bypass_isPath
  have hlen2 : 2 ≤ p.length := by
    cases p with
    | nil => exact (hxy rfl).elim
    | cons hadj q =>
      cases q with
      | nil => exact (hnadj hadj).elim
      | cons _ _ => simp
  refine ⟨p, hpath, hlen2, hpC, ?_⟩
  intro u w hu hw huw
  by_contra hnot
  have hidx_ne : p.support.idxOf u ≠ p.support.idxOf w := by
    intro heq
    have h1 : p.getVert (p.support.idxOf u) = u := p.getVert_support_idxOf hu
    have h2 : p.getVert (p.support.idxOf w) = w := p.getVert_support_idxOf hw
    rw [heq] at h1
    exact huw.ne (h1.symm.trans h2)
  have hshorten : ∀ a b : V, ∀ ha : a ∈ p.support, ∀ hb : b ∈ p.support,
      G.Adj a b → s(a, b) ∉ p.edges → p.support.idxOf a < p.support.idxOf b → False := by
    intro a b ha hb hab hnotab hlt
    let i := p.support.idxOf a
    let j := p.support.idxOf b
    have hj_le : j ≤ p.length := by
      have := List.idxOf_lt_length_of_mem hb
      rw [SimpleGraph.Walk.length_support] at this
      omega
    have hne_succ : j ≠ i + 1 := by
      intro hjeq
      have hget_a : p.getVert i = a := p.getVert_support_idxOf ha
      have hget_b : p.getVert (i + 1) = b := by
        rw [← hjeq]
        exact p.getVert_support_idxOf hb
      have hmem := mem_edges_getVert_succ p i (by omega)
      rw [hget_a, hget_b] at hmem
      exact hnotab hmem
    let q : G.Walk x y := (p.takeUntil a ha).append (SimpleGraph.Walk.cons hab (p.dropUntil b hb))
    have hqC : ∀ z ∈ q.support, z = x ∨ z = y ∨ z ∈ C := by
      intro z hz
      rw [SimpleGraph.Walk.mem_support_append_iff] at hz
      rcases hz with hz1 | hz2
      · exact hpC z (p.support_takeUntil_subset_support ha hz1)
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz2
        rcases hz2 with rfl | hz2
        · exact hpC z ha
        · exact hpC z (p.support_dropUntil_subset_support hb hz2)
    have hqlen : q.length = i + 1 + (p.length - j) := by
      simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_takeUntil, SimpleGraph.Walk.length_dropUntil, i, j]
      omega
    have hmle := hmin q hqC
    omega
  rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
  · exact hshorten u w hu hw huw hnot hlt
  · exact hshorten w u hw hu huw.symm (by rwa [Sym2.eq_swap]) hgt

private lemma neighbor_in_comp_of_avoiding {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b x : V} {S : Finset V} (haS : a ∉ S) (hxS : x ∈ S)
    (p : G.Walk a b) (hp_avoid : ∀ z ∈ p.support, z ∉ S.erase x)
    (hx_mem : x ∈ p.support) :
    ∃ y : V, G.Adj x y ∧ ∃ q : G.Walk a y, ∀ z ∈ q.support, z ∉ S := by
  let r : G.Walk a x := p.takeUntil x hx_mem
  have hr_ne : ¬ r.Nil := SimpleGraph.Walk.not_nil_of_ne (fun h => haS (h ▸ hxS))
  have hr_pos : 0 < r.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hr_ne
  let q : G.Walk a r.penultimate := r.dropLast
  have hadj : G.Adj r.penultimate x := by
    have hlen : r.length - 1 < r.length := by omega
    have hstep := r.adj_getVert_succ hlen
    have h1 : r.getVert (r.length - 1) = r.penultimate := rfl
    have h2 : r.getVert (r.length - 1 + 1) = x := by
      rw [Nat.sub_add_cancel hr_pos, SimpleGraph.Walk.getVert_length]
    rw [h1, h2] at hstep
    exact hstep
  refine ⟨r.penultimate, hadj.symm, q, ?_⟩
  intro z hz hzS
  have hz_mem_r : z ∈ r.support := by
    have : z ∈ r.support.dropLast := by
      rwa [← SimpleGraph.Walk.support_dropLast hr_ne]
    exact List.mem_of_mem_dropLast this
  have hz_mem_p : z ∈ p.support := p.support_takeUntil_subset_support hx_mem hz_mem_r
  have hzx : z = x := by
    by_contra hne
    exact hp_avoid z hz_mem_p (Finset.mem_erase.mpr ⟨hne, hzS⟩)
  subst hzx
  have hcnt : r.support.count z = 1 := p.count_support_takeUntil_eq_one hx_mem
  have hdl : z ∈ r.support.dropLast := by
    rwa [← SimpleGraph.Walk.support_dropLast hr_ne]
  have hsplit : r.support = r.support.dropLast ++ [z] := by
    have hne : r.support ≠ [] := SimpleGraph.Walk.support_ne_nil r
    have hlast : r.support.getLast hne = z := SimpleGraph.Walk.getLast_support r
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [hlast]
  rw [hsplit, List.count_append, List.count_singleton_self] at hcnt
  have hpos : 0 < r.support.dropLast.count z := List.count_pos_iff.mpr hdl
  omega

private lemma exists_min_separator_clique {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsChordal G) {a b : V} (hab_ne : a ≠ b) (hab_nadj : ¬ G.Adj a b) :
    ∃ (S : Finset V) (Ca Cb : Set V),
      a ∈ Ca ∧ b ∈ Cb ∧
      (∀ z ∈ Ca, z ∉ S) ∧ (∀ z ∈ Cb, z ∉ S) ∧
      (∀ z, ¬ (z ∈ Ca ∧ z ∈ Cb)) ∧
      (∀ u ∈ Ca, ∀ w : V, G.Adj u w → w ∈ Ca ∨ w ∈ S) ∧
      (∀ u ∈ Cb, ∀ w : V, G.Adj u w → w ∈ Cb ∨ w ∈ S) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) := by
  classical
  let Sep (S : Finset V) : Prop :=
    a ∉ S ∧ b ∉ S ∧ ∀ p : G.Walk a b, ∃ z ∈ p.support, z ∈ S
  have hSep_univ : Sep (Finset.univ \ {a, b}) := by
    refine ⟨by simp, by simp, ?_⟩
    intro p
    cases p with
    | nil => exact (hab_ne rfl).elim
    | @cons _ u _ hadj q =>
      cases q with
      | nil => exact (hab_nadj hadj).elim
      | cons _ _ =>
        refine ⟨u, by simp, ?_⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or]
        exact ⟨hadj.ne.symm, fun h => hab_nadj (h ▸ hadj)⟩
  have hex_sep : ∃ n : ℕ, ∃ S : Finset V, Sep S ∧ S.card = n :=
    ⟨(Finset.univ \ {a, b}).card, Finset.univ \ {a, b}, hSep_univ, rfl⟩
  let m := Nat.find hex_sep
  obtain ⟨S, ⟨haS, hbS, hSsep⟩, hScard⟩ := Nat.find_spec hex_sep
  have hSmin : ∀ T : Finset V, Sep T → m ≤ T.card := fun T hT =>
    Nat.find_min' hex_sep ⟨T, hT, rfl⟩
  let Ca : Set V := {z | ∃ p : G.Walk a z, ∀ w ∈ p.support, w ∉ S}
  let Cb : Set V := {z | ∃ p : G.Walk b z, ∀ w ∈ p.support, w ∉ S}
  have haCa : a ∈ Ca := ⟨SimpleGraph.Walk.nil, by intro w hw; simp at hw; exact hw ▸ haS⟩
  have hbCb : b ∈ Cb := ⟨SimpleGraph.Walk.nil, by intro w hw; simp at hw; exact hw ▸ hbS⟩
  have hCa_disj_S : ∀ z ∈ Ca, z ∉ S := by
    rintro z ⟨p, hp⟩
    exact hp z p.end_mem_support
  have hCb_disj_S : ∀ z ∈ Cb, z ∉ S := by
    rintro z ⟨p, hp⟩
    exact hp z p.end_mem_support
  have hCaCb_disj : ∀ z, ¬ (z ∈ Ca ∧ z ∈ Cb) := by
    rintro z ⟨⟨pa, hpa⟩, ⟨pb, hpb⟩⟩
    obtain ⟨w, hw, hwS⟩ := hSsep (pa.append pb.reverse)
    rw [SimpleGraph.Walk.mem_support_append_iff] at hw
    rcases hw with hw1 | hw2
    · exact hpa w hw1 hwS
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw2
      exact hpb w hw2 hwS
  have hCa_closed : ∀ u ∈ Ca, ∀ w : V, G.Adj u w → w ∈ Ca ∨ w ∈ S := by
    rintro u ⟨p, hp⟩ w huw
    by_cases hwS : w ∈ S
    · exact Or.inr hwS
    · left
      refine ⟨p.concat huw, ?_⟩
      intro z hz
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz1 | rfl
      · exact hp z hz1
      · exact hwS
  have hCb_closed : ∀ u ∈ Cb, ∀ w : V, G.Adj u w → w ∈ Cb ∨ w ∈ S := by
    rintro u ⟨p, hp⟩ w huw
    by_cases hwS : w ∈ S
    · exact Or.inr hwS
    · left
      refine ⟨p.concat huw, ?_⟩
      intro z hz
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz1 | rfl
      · exact hp z hz1
      · exact hwS
  have hno_cross : ∀ u ∈ Ca, ∀ w ∈ Cb, ¬ G.Adj u w := by
    intro u hu w hw huw
    rcases hCa_closed u hu w huw with hwCa | hwS
    · exact hCaCb_disj w ⟨hwCa, hw⟩
    · exact hCb_disj_S w hw hwS
  have hS_nbr : ∀ x ∈ S, (∃ u ∈ Ca, G.Adj x u) ∧ (∃ w ∈ Cb, G.Adj x w) := by
    intro x hxS
    have hlt : (S.erase x).card < m := by
      rw [Finset.card_erase_of_mem hxS, hScard]
      have : 0 < S.card := Finset.card_pos.mpr ⟨x, hxS⟩
      omega
    have hnot_sep : ¬ Sep (S.erase x) := fun h => absurd (hSmin _ h) (not_le_of_gt hlt)
    have hex_p : ∃ p : G.Walk a b, ∀ z ∈ p.support, z ∉ S.erase x := by
      by_contra hno
      push Not at hno
      exact hnot_sep ⟨fun h => haS (Finset.mem_of_mem_erase h),
        fun h => hbS (Finset.mem_of_mem_erase h), hno⟩
    obtain ⟨p, hp⟩ := hex_p
    obtain ⟨z, hz_mem, hzS⟩ := hSsep p
    have hzx : z = x := by
      by_contra hne
      exact hp z hz_mem (Finset.mem_erase.mpr ⟨hne, hzS⟩)
    subst z
    obtain ⟨u, hxu, qu, hqu⟩ := neighbor_in_comp_of_avoiding haS hxS p hp hz_mem
    have hp_rev : ∀ w ∈ p.reverse.support, w ∉ S.erase x := by
      intro w hw
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
      exact hp w hw
    have hx_rev : x ∈ p.reverse.support := by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact hz_mem
    obtain ⟨w, hxw, qw, hqw⟩ := neighbor_in_comp_of_avoiding hbS hxS p.reverse hp_rev hx_rev
    exact ⟨⟨u, ⟨qu, hqu⟩, hxu⟩, ⟨w, ⟨qw, hqw⟩, hxw⟩⟩
  refine ⟨S, Ca, Cb, haCa, hbCb, hCa_disj_S, hCb_disj_S, hCaCb_disj, hCa_closed, hCb_closed, ?_⟩
  intro x hxS y hyS hxy
  by_contra hnadj
  obtain ⟨⟨xa, ⟨pxa, hpxa⟩, hxxa⟩, ⟨xb, ⟨pxb, hpxb⟩, hxxb⟩⟩ := hS_nbr x hxS
  obtain ⟨⟨ya, ⟨pya, hpya⟩, hyya⟩, ⟨yb, ⟨pyb, hpyb⟩, hyyb⟩⟩ := hS_nbr y hyS
  have hex_a : ∃ p : G.Walk x y, ∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ Ca := by
    let w : G.Walk x y :=
      SimpleGraph.Walk.cons hxxa ((pxa.reverse.append pya).concat hyya.symm)
    refine ⟨w, ?_⟩
    intro z hz
    simp only [w, SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_concat,
      List.mem_append, List.not_mem_nil, or_false, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with rfl | (hz1 | hz2) | rfl
    · exact Or.inl rfl
    · refine Or.inr (Or.inr ⟨pxa.takeUntil z hz1, fun t ht =>
        hpxa t (pxa.support_takeUntil_subset_support hz1 ht)⟩)
    · refine Or.inr (Or.inr ⟨pya.takeUntil z hz2, fun t ht =>
        hpya t (pya.support_takeUntil_subset_support hz2 ht)⟩)
    · exact Or.inr (Or.inl rfl)
  have hex_b : ∃ p : G.Walk y x, ∀ z ∈ p.support, z = y ∨ z = x ∨ z ∈ Cb := by
    let w : G.Walk y x :=
      SimpleGraph.Walk.cons hyyb ((pyb.reverse.append pxb).concat hxxb.symm)
    refine ⟨w, ?_⟩
    intro z hz
    simp only [w, SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_concat,
      List.mem_append, List.not_mem_nil, or_false, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with rfl | (hz1 | hz2) | rfl
    · exact Or.inl rfl
    · refine Or.inr (Or.inr ⟨pyb.takeUntil z hz1, fun t ht =>
        hpyb t (pyb.support_takeUntil_subset_support hz1 ht)⟩)
    · refine Or.inr (Or.inr ⟨pxb.takeUntil z hz2, fun t ht =>
        hpxb t (pxb.support_takeUntil_subset_support hz2 ht)⟩)
    · exact Or.inr (Or.inl rfl)
  obtain ⟨Pa, hPa_path, hPa_len, hPaC, hPa_chord⟩ :=
    exists_chordless_path_in Ca hxy hnadj hex_a
  obtain ⟨Pb, hPb_path, hPb_len, hPbC, hPb_chord⟩ :=
    exists_chordless_path_in Cb hxy.symm (fun h => hnadj h.symm) hex_b
  have hdisj_tail : Pa.support.tail.Disjoint Pb.support.tail := by
    intro z hza hzb
    have hzx : z ≠ x := by
      have hnod := hPa_path.support_nodup
      rw [← SimpleGraph.Walk.cons_tail_support Pa, List.nodup_cons] at hnod
      exact fun h => hnod.1 (h ▸ hza)
    have hzy : z ≠ y := by
      have hnod := hPb_path.support_nodup
      rw [← SimpleGraph.Walk.cons_tail_support Pb, List.nodup_cons] at hnod
      exact fun h => hnod.1 (h ▸ hzb)
    have hzCa : z ∈ Ca := by
      have := hPaC z (List.mem_of_mem_tail hza)
      rcases this with rfl | rfl | h
      · exact (hzx rfl).elim
      · exact (hzy rfl).elim
      · exact h
    have hzCb : z ∈ Cb := by
      have := hPbC z (List.mem_of_mem_tail hzb)
      rcases this with rfl | rfl | h
      · exact (hzy rfl).elim
      · exact (hzx rfl).elim
      · exact h
    exact hCaCb_disj z ⟨hzCa, hzCb⟩
  let cyc : G.Walk x x := Pa.append Pb
  have hcyc : cyc.IsCycle :=
    hPa_path.isCycle_append hPb_path hdisj_tail (Or.inl (by omega))
  have hcyc_len : 4 ≤ cyc.length := by
    simp only [cyc, SimpleGraph.Walk.length_append]
    omega
  obtain ⟨u, w, hu, hw, huw, hnot_edge⟩ := hG x cyc hcyc hcyc_len
  simp only [cyc, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.edges_append,
    List.mem_append, not_or] at hu hw hnot_edge
  rcases hu with hua | hub <;> rcases hw with hwa | hwb
  · exact hnot_edge.1 (hPa_chord u w hua hwa huw)
  · have huCa : u ∈ Ca := by
      rcases hPaC u hua with rfl | rfl | h
      · exact (hnot_edge.2 (hPb_chord u w Pb.end_mem_support hwb huw)).elim
      · exact (hnot_edge.2 (hPb_chord u w Pb.start_mem_support hwb huw)).elim
      · exact h
    have hwCb : w ∈ Cb := by
      rcases hPbC w hwb with rfl | rfl | h
      · exact (hnot_edge.1 (hPa_chord u w hua Pa.end_mem_support huw)).elim
      · exact (hnot_edge.1 (hPa_chord u w hua Pa.start_mem_support huw)).elim
      · exact h
    exact hno_cross u huCa w hwCb huw
  · have huCb : u ∈ Cb := by
      rcases hPbC u hub with rfl | rfl | h
      · exact (hnot_edge.1 (hPa_chord u w Pa.end_mem_support hwa huw)).elim
      · exact (hnot_edge.1 (hPa_chord u w Pa.start_mem_support hwa huw)).elim
      · exact h
    have hwCa : w ∈ Ca := by
      rcases hPaC w hwa with rfl | rfl | h
      · exact (hnot_edge.2 (hPb_chord u w hub Pb.end_mem_support huw)).elim
      · exact (hnot_edge.2 (hPb_chord u w hub Pb.start_mem_support huw)).elim
      · exact h
    exact hno_cross w hwCa u huCb huw.symm
  · exact hnot_edge.2 (hPb_chord u w hub hwb huw)

private lemma dirac_simplicial :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → IsChordal G →
      (∀ u v : V, u ≠ v → G.Adj u v) ∨
      (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ IsSimplicial G u ∧ IsSimplicial G v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G hcard hG
    by_cases hcomp : ∀ u v : V, u ≠ v → G.Adj u v
    · exact Or.inl hcomp
    · right
      push Not at hcomp
      obtain ⟨a, b, hab_ne, hab_nadj⟩ := hcomp
      obtain ⟨S, Ca, Cb, haCa, hbCb, hCa_disj_S, hCb_disj_S, hCaCb_disj,
        hCa_closed, hCb_closed, hS_clique⟩ := exists_min_separator_clique hG hab_ne hab_nadj
      have side_simplicial :
          ∀ (C : Set V) (c₀ missing : V),
            c₀ ∈ C → missing ∉ C → missing ∉ S →
            (∀ u ∈ C, ∀ w : V, G.Adj u w → w ∈ C ∨ w ∈ S) →
            ∃ u ∈ C, IsSimplicial G u := by
        intro C c₀ missing hc₀ hmissC hmissS hCclosed
        classical
        let T : Set V := {z | z ∈ C ∨ z ∈ S}
        have hlt : Fintype.card T < n := by
          rw [← hcard]
          have hsub : T.toFinset ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ _, ?_⟩
            intro heq
            have hmem : missing ∈ T.toFinset := by rw [heq]; exact Finset.mem_univ _
            rw [Set.mem_toFinset] at hmem
            rcases hmem with h1 | h2
            · exact hmissC h1
            · exact hmissS h2
          have hcardT : Fintype.card T = T.toFinset.card := (Set.toFinset_card T).symm
          rw [hcardT, ← Finset.card_univ]
          exact Finset.card_lt_card hsub
        have hrec := ih (Fintype.card T) hlt T (G.induce T) rfl (isChordal_induce hG T)
        have hex_in_C : ∃ u : T, u.1 ∈ C ∧ IsSimplicial (G.induce T) u := by
          rcases hrec with hTcomp | ⟨u₁, u₂, hu12_ne, hu12_nadj, hu1_simp, hu2_simp⟩
          · refine ⟨⟨c₀, Or.inl hc₀⟩, hc₀, ?_⟩
            intro x y _ _ hxy
            exact hTcomp x y hxy
          · by_cases hu1C : u₁.1 ∈ C
            · exact ⟨u₁, hu1C, hu1_simp⟩
            · have hu1S : u₁.1 ∈ S := u₁.2.resolve_left hu1C
              by_cases hu2C : u₂.1 ∈ C
              · exact ⟨u₂, hu2C, hu2_simp⟩
              · have hu2S : u₂.1 ∈ S := u₂.2.resolve_left hu2C
                have hne_val : u₁.1 ≠ u₂.1 := fun h => hu12_ne (Subtype.ext h)
                exact (hu12_nadj (hS_clique u₁.1 hu1S u₂.1 hu2S hne_val)).elim
        obtain ⟨u, huC, hu_simp⟩ := hex_in_C
        refine ⟨u.1, huC, ?_⟩
        intro w₁ w₂ hw₁ hw₂ hwne
        have hw₁T : w₁ ∈ T := hCclosed u.1 huC w₁ hw₁
        have hw₂T : w₂ ∈ T := hCclosed u.1 huC w₂ hw₂
        exact hu_simp ⟨w₁, hw₁T⟩ ⟨w₂, hw₂T⟩ hw₁ hw₂ (fun h => hwne (congrArg Subtype.val h))
      obtain ⟨u, huCa, hu_simp⟩ :=
        side_simplicial Ca a b haCa (fun h => hCaCb_disj b ⟨h, hbCb⟩) (hCb_disj_S b hbCb)
          hCa_closed
      obtain ⟨v, hvCb, hv_simp⟩ :=
        side_simplicial Cb b a hbCb (fun h => hCaCb_disj a ⟨haCa, h⟩) (hCa_disj_S a haCa)
          hCb_closed
      have huv_ne : u ≠ v := fun h => hCaCb_disj u ⟨huCa, h ▸ hvCb⟩
      have huv_nadj : ¬ G.Adj u v := by
        intro hadj
        rcases hCa_closed u huCa v hadj with hvCa | hvS
        · exact hCaCb_disj v ⟨hvCa, hvCb⟩
        · exact hCb_disj_S v hvCb hvS
      exact ⟨u, v, huv_ne, huv_nadj, hu_simp, hv_simp⟩

private lemma nonempty_of_minDegree_pos {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : 0 < G.minDegree) : Nonempty V := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have hzero : G.minDegree = 0 := by simp [SimpleGraph.minDegree]
  omega

private lemma regime_chordal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree) (hchord : IsChordal G) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2 ^ k := by
  have : Nonempty V := nonempty_of_minDegree_pos G (by omega)
  have hex_simp : ∃ v : V, IsSimplicial G v := by
    rcases dirac_simplicial (Fintype.card V) V G rfl hchord with hcomp | ⟨u, _, _, _, hu, _⟩
    · obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨v, fun x y _ _ hxy => hcomp x y hxy⟩
    · exact ⟨u, hu⟩
  obtain ⟨v, hv_simp⟩ := hex_simp
  have hdeg : 3 ≤ (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact le_trans hmin (G.minDegree_le_degree v)
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := exists_three_mem hdeg
  rw [SimpleGraph.mem_neighborFinset] at ha hb hc
  have h_ab : G.Adj a b := hv_simp a b ha hb hab
  have h_bc : G.Adj b c := hv_simp b c hb hc hbc
  exact four_cycle G v a b c ha h_ab h_bc hc.symm hb.ne hac

/-! ### Family 5: Line Graphs of Graphs with Minimum Degree ≥ 3 or Maximum Degree ≥ 4 -/

private lemma exists_cycle_of_min_degree_two {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Nonempty W]
    (hdeg : ∀ w : W, 2 ≤ H.degree w) :
    ∃ (v : W) (c : H.Walk v v), c.IsCycle := by
  obtain ⟨u, v, p, hp, hmax⟩ :=
    SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length H
  have hmem_of_adj : ∀ x : W, H.Adj u x → x ∈ p.support := by
    intro x hux
    by_contra hx
    have hcons : (SimpleGraph.Walk.cons hux.symm p).IsPath := hp.cons hx
    have hle := hmax x v (SimpleGraph.Walk.cons hux.symm p) hcons
    simp at hle
  cases p with
  | nil =>
    have hpos : 0 < (H.neighborFinset u).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      have := hdeg u
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    rw [SimpleGraph.mem_neighborFinset] at hx
    have hxmem := hmem_of_adj x hx
    simp at hxmem
    exact (hx.ne hxmem.symm).elim
  | cons hadj1 p' =>
    rename_i u1
    have hcard : 1 ≤ ((H.neighborFinset u).erase u1).card := by
      have hmem1 : u1 ∈ H.neighborFinset u := by simpa using hadj1
      rw [Finset.card_erase_of_mem hmem1, SimpleGraph.card_neighborFinset_eq_degree]
      have := hdeg u
      omega
    obtain ⟨x, hx'⟩ := Finset.card_pos.mp (by omega : 0 < ((H.neighborFinset u).erase u1).card)
    have hxu1 : x ≠ u1 := (Finset.mem_erase.mp hx').1
    have hux : H.Adj u x := by
      have := (Finset.mem_erase.mp hx').2
      simpa using this
    have hxmem : x ∈ (SimpleGraph.Walk.cons hadj1 p').support := hmem_of_adj x hux
    let q : H.Walk u x := (SimpleGraph.Walk.cons hadj1 p').takeUntil x hxmem
    have hq_path : q.IsPath := hp.takeUntil hxmem
    have hq_snd : q.snd = u1 := by
      simpa [q] using SimpleGraph.Walk.snd_takeUntil hux.ne.symm (SimpleGraph.Walk.cons hadj1 p') hxmem
    have hnot_edge : s(x, u) ∉ q.edges := by
      intro hmem
      rw [Sym2.eq_swap] at hmem
      exact hxu1 ((hq_path.eq_snd_of_mem_edges hmem).trans hq_snd)
    refine ⟨x, SimpleGraph.Walk.cons hux.symm q, ?_⟩
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨hq_path, hnot_edge⟩

private lemma exists_shortest_chordless_cycle {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Nonempty W]
    (hdeg : ∀ w : W, 2 ≤ H.degree w) :
    ∃ (v : W) (c : H.Walk v v), c.IsCycle ∧
      ∀ u w : W, u ∈ c.support → w ∈ c.support → H.Adj u w → s(u, w) ∈ c.edges := by
  classical
  have hexn : ∃ n : ℕ, ∃ (v : W) (c : H.Walk v v), c.IsCycle ∧ c.length = n := by
    obtain ⟨v, c, hc⟩ := exists_cycle_of_min_degree_two H hdeg
    exact ⟨c.length, v, c, hc, rfl⟩
  let L := Nat.find hexn
  obtain ⟨v0, c, hc, hclen⟩ := Nat.find_spec hexn
  have hmin : ∀ (v : W) (c' : H.Walk v v), c'.IsCycle → L ≤ c'.length := fun v c' hc' =>
    Nat.find_min' hexn ⟨v, c', hc', rfl⟩
  refine ⟨v0, c, hc, ?_⟩
  intro u w hu hw huw
  by_contra hnot
  let c' : H.Walk u u := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  have hc'len : c'.length = L := by rw [SimpleGraph.Walk.length_rotate, hclen]
  have hw' : w ∈ c'.support := (c.mem_support_rotate_iff u hu).mpr hw
  have hnot' : s(u, w) ∉ c'.edges := by
    intro hmem
    exact hnot ((c.rotate_edges u hu).perm.mem_iff.mp hmem)
  let p1 : H.Walk u w := c'.takeUntil w hw'
  let p2 : H.Walk w u := c'.dropUntil w hw'
  have hsum : p1.length + p2.length = L := by
    have hspec := c'.take_spec hw'
    have hlen := congrArg SimpleGraph.Walk.length hspec
    rw [SimpleGraph.Walk.length_append, hc'len] at hlen
    exact hlen
  have hp2_ge : 2 ≤ p2.length := by
    cases h2 : p2 with
    | nil => exact (huw.ne.symm rfl).elim
    | cons hadj r =>
      cases r with
      | nil =>
        have hmem : s(w, u) ∈ p2.edges := by simp [h2]
        have hmem' : s(w, u) ∈ c'.edges := c'.edges_dropUntil_subset_edges hw' hmem
        rw [Sym2.eq_swap] at hmem'
        exact (hnot' hmem').elim
      | cons _ _ => simp
  have hp1_path : p1.IsPath := hc'.isPath_takeUntil hw'
  have hnot_p1 : s(w, u) ∉ p1.edges := by
    intro hmem
    have hmem' : s(w, u) ∈ c'.edges := c'.edges_takeUntil_subset_edges hw' hmem
    rw [Sym2.eq_swap] at hmem'
    exact hnot' hmem'
  let c1 : H.Walk w w := SimpleGraph.Walk.cons huw.symm p1
  have hc1 : c1.IsCycle := (SimpleGraph.Walk.cons_isCycle_iff p1 huw.symm).mpr ⟨hp1_path, hnot_p1⟩
  have hle := hmin w c1 hc1
  simp only [c1, SimpleGraph.Walk.length_cons] at hle
  omega

private lemma regime_line_graph {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (W : Type) (iF : Fintype W) (iD : DecidableEq W) (H : SimpleGraph W)
    (iR : DecidableRel H.Adj)
    (hdegH : let _ := iF; let _ := iD; let _ := iR;
      (∀ w : W, 3 ≤ H.degree w) ∨ (∃ w : W, 4 ≤ H.degree w))
    (e : V ≃ H.edgeSet)
    (he : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ ∃ w : W, w ∈ (e u : Sym2 W) ∧ w ∈ (e v : Sym2 W)) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2 ^ k := by
  let _ := iF
  let _ := iD
  let _ := iR
  by_cases h4 : ∃ w : W, 4 ≤ H.degree w
  · obtain ⟨w, hw⟩ := h4
    rw [← H.card_neighborFinset_eq_degree] at hw
    obtain ⟨x1, x2, x3, x4, hx1, hx2, hx3, hx4, h12, h13, h14, h23, h24, h34⟩ :=
      exists_four_mem hw
    rw [SimpleGraph.mem_neighborFinset] at hx1 hx2 hx3 hx4
    let p1 : H.edgeSet := ⟨s(w, x1), H.mem_edgeSet.mpr hx1⟩
    let p2 : H.edgeSet := ⟨s(w, x2), H.mem_edgeSet.mpr hx2⟩
    let p3 : H.edgeSet := ⟨s(w, x3), H.mem_edgeSet.mpr hx3⟩
    let p4 : H.edgeSet := ⟨s(w, x4), H.mem_edgeSet.mpr hx4⟩
    let u1 := e.symm p1
    let u2 := e.symm p2
    let u3 := e.symm p3
    let u4 := e.symm p4
    have mk_ne : ∀ {x y : W} (hx : H.Adj w x) (hy : H.Adj w y), x ≠ y →
        e.symm ⟨s(w, x), H.mem_edgeSet.mpr hx⟩ ≠ e.symm ⟨s(w, y), H.mem_edgeSet.mpr hy⟩ := by
      intro x y hx hy hxy hEq
      have hp := e.symm.injective hEq
      have hs : s(w, x) = s(w, y) := congrArg Subtype.val hp
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, h⟩ | ⟨h, _⟩
      · exact hxy h
      · exact hy.ne h
    have mk_adj : ∀ {x y : W} (hx : H.Adj w x) (hy : H.Adj w y), x ≠ y →
        G.Adj (e.symm ⟨s(w, x), H.mem_edgeSet.mpr hx⟩) (e.symm ⟨s(w, y), H.mem_edgeSet.mpr hy⟩) := by
      intro x y hx hy hxy
      rw [he]
      refine ⟨mk_ne hx hy hxy, w, ?_, ?_⟩
      · simp
      · simp
    exact four_cycle G u1 u2 u3 u4
      (mk_adj hx1 hx2 h12) (mk_adj hx2 hx3 h23) (mk_adj hx3 hx4 h34) (mk_adj hx4 hx1 h14.symm)
      (mk_ne hx1 hx3 h13) (mk_ne hx2 hx4 h24)
  · have hdeg3 : ∀ w : W, H.degree w = 3 := by
      have hge3 : ∀ w : W, 3 ≤ H.degree w := hdegH.resolve_right h4
      intro w
      have hle3 : ¬ 4 ≤ H.degree w := fun h => h4 ⟨w, h⟩
      have := hge3 w
      omega
    have : Nonempty V := nonempty_of_minDegree_pos G (by omega)
    obtain ⟨v_init⟩ := ‹Nonempty V›
    have : Nonempty W := by
      have hp : (e v_init : Sym2 W) ∈ H.edgeSet := (e v_init).2
      generalize (e v_init : Sym2 W) = edge at hp
      induction edge using Sym2.ind with
      | _ a _ => exact ⟨a⟩
    obtain ⟨v0, c, hc, hchordless⟩ :=
      exists_shortest_chordless_cycle H (fun w => by have := hdeg3 w; omega)
    let L := c.length
    have hL3 : 3 ≤ L := hc.three_le_length
    let vert : Fin L → W := fun i => c.getVert i.val
    have vert_inj : Function.Injective vert := by
      intro i j hij
      have h1 : i.val ≤ c.length - 1 := by omega
      have h2 : j.val ≤ c.length - 1 := by omega
      exact Fin.ext (hc.getVert_injOn' h1 h2 hij)
    have vert_mem : ∀ i : Fin L, vert i ∈ c.support := fun i => c.getVert_mem_support i.val
    let nxt : Fin L → Fin L := fun i => ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    let prv : Fin L → Fin L := fun i => ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
    have hadj_nxt : ∀ i : Fin L, H.Adj (vert i) (vert (nxt i)) := by
      intro i
      have hstep := c.adj_getVert_succ i.isLt
      by_cases hlast : i.val + 1 = L
      · have hmod : (i.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
        have hget : c.getVert (i.val + 1) = c.getVert 0 := by
          rw [hlast, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
        simpa [vert, nxt, hmod, hget] using hstep
      · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        simpa [vert, nxt, hmod] using hstep
    let edgeC : Fin L → H.edgeSet := fun i => ⟨s(vert i, vert (nxt i)), H.mem_edgeSet.mpr (hadj_nxt i)⟩
    have mem_edges_eq : ∀ p ∈ c.edges, ∃ j : Fin L, p = (edgeC j).val := by
      intro p hp
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
      have hidxL : idx < L := by simpa [L] using hidx
      refine ⟨⟨idx, hidxL⟩, ?_⟩
      rw [getElem_edges_eq_getVert c idx hidxL]
      dsimp [edgeC, vert, nxt]
      by_cases hlast : idx + 1 = L
      · have hmod : (idx + 1) % L = 0 := by rw [hlast, Nat.mod_self]
        have hget : c.getVert (idx + 1) = c.getVert 0 := by
          rw [hlast, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
        rw [hmod, hget]
      · have hmod : (idx + 1) % L = idx + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
    have hex_out : ∀ i : Fin L,
        ∃ z : W, H.Adj (vert i) z ∧ z ≠ vert (prv i) ∧ z ≠ vert (nxt i) := by
      intro i
      have hcard : 1 ≤ (H.neighborFinset (vert i) \ {vert (prv i), vert (nxt i)}).card := by
        have h1 : ({vert (prv i), vert (nxt i)} : Finset W).card ≤ 2 := Finset.card_le_two
        have h2 := Finset.le_card_sdiff ({vert (prv i), vert (nxt i)} : Finset W)
          (H.neighborFinset (vert i))
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg3] at h2
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
        0 < (H.neighborFinset (vert i) \ {vert (prv i), vert (nxt i)}).card)
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hz
      exact ⟨z, hz.1, hz.2.1, hz.2.2⟩
    let outVert : Fin L → W := fun i => Classical.choose (hex_out i)
    have hout_spec : ∀ i : Fin L,
        H.Adj (vert i) (outVert i) ∧ outVert i ≠ vert (prv i) ∧ outVert i ≠ vert (nxt i) :=
      fun i => Classical.choose_spec (hex_out i)
    have hout_not_mem : ∀ i : Fin L, outVert i ∉ c.support := by
      intro i hmem
      have hedge := hchordless (vert i) (outVert i) (vert_mem i) hmem (hout_spec i).1
      obtain ⟨j, hj⟩ := mem_edges_eq _ hedge
      dsimp [edgeC] at hj
      rw [Sym2.eq_iff] at hj
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hij : i = j := vert_inj h1
        subst hij
        exact (hout_spec i).2.2 h2
      · have hnj : nxt j = i := (vert_inj h1).symm
        have hjprv : j = prv i := by
          apply Fin.ext
          have hv := congrArg Fin.val hnj
          dsimp [nxt, prv] at hv ⊢
          by_cases hjL : j.val + 1 = L
          · rw [hjL, Nat.mod_self] at hv
            rw [← hv]
            have hsub : 0 + L - 1 = L - 1 := by omega
            rw [hsub, Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv
            have hsub : i.val + L - 1 = j.val + L := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        subst hjprv
        exact (hout_spec i).2.1 h2
    let spoke : Fin L → H.edgeSet :=
      fun i => ⟨s(vert i, outVert i), H.mem_edgeSet.mpr (hout_spec i).1⟩
    have edgeC_inj : Function.Injective edgeC := by
      intro i j hij
      have hs : s(vert i, vert (nxt i)) = s(vert j, vert (nxt j)) := congrArg Subtype.val hij
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact vert_inj h1
      · have hi : i = nxt j := vert_inj h1
        have hj : nxt i = j := vert_inj h2
        have hvi := congrArg Fin.val hi
        have hvj := congrArg Fin.val hj
        dsimp [nxt] at hvi hvj
        by_cases hjL : j.val + 1 = L
        · rw [hjL, Nat.mod_self] at hvi
          rw [hvi, Nat.mod_eq_of_lt (by omega)] at hvj
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hvi
          by_cases hiL : i.val + 1 = L
          · rw [hiL, Nat.mod_self] at hvj
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hvj
            omega
    have spoke_inj : Function.Injective spoke := by
      intro i j hij
      have hs : s(vert i, outVert i) = s(vert j, outVert j) := congrArg Subtype.val hij
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact vert_inj h1
      · exact (hout_not_mem j (h1 ▸ vert_mem i)).elim
    have edgeC_ne_spoke : ∀ i j : Fin L, edgeC i ≠ spoke j := by
      intro i j hEq
      have hs : s(vert i, vert (nxt i)) = s(vert j, outVert j) := congrArg Subtype.val hEq
      have hmem : outVert j ∈ s(vert i, vert (nxt i)) := by
        rw [hs]
        exact Sym2.mem_mk_right _ _
      rw [Sym2.mem_iff] at hmem
      rcases hmem with h1 | h2
      · exact hout_not_mem j (h1 ▸ vert_mem i)
      · exact hout_not_mem j (h2 ▸ vert_mem (nxt i))
    have hex_pow : ∃ k : ℕ, L ≤ 2 ^ k := ⟨L, Nat.le_of_lt Nat.lt_two_pow_self⟩
    classical
    let k := Nat.find hex_pow
    have hL_le : L ≤ 2 ^ k := Nat.find_spec hex_pow
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk1 : k ≤ 1 := by omega
      interval_cases k
      · norm_num at hL_le; omega
      · norm_num at hL_le; omega
    have hpow_lt : 2 ^ k < 2 * L := by
      have hprev : ¬ L ≤ 2 ^ (k - 1) := Nat.find_min hex_pow (by omega)
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      omega
    let s := 2 ^ k - L
    have hs_lt : s < L := by omega
    have hLs : L + s = 2 ^ k := by omega
    have h4_le : 4 ≤ 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
      omega
    let seq : Fin (2 ^ k) → H.edgeSet := fun t =>
      if h1 : t.val < 2 * s then
        if t.val % 2 = 0 then edgeC ⟨t.val / 2, by omega⟩
        else spoke ⟨t.val / 2 + 1, by omega⟩
      else
        edgeC ⟨t.val - s, by omega⟩
    have seq_inj : Function.Injective seq := by
      intro t1 t2 ht
      dsimp only [seq] at ht
      by_cases h1 : t1.val < 2 * s <;> by_cases h2 : t2.val < 2 * s
      · simp only [h1, h2, dite_true] at ht
        by_cases e1 : t1.val % 2 = 0 <;> by_cases e2 : t2.val % 2 = 0
        · simp only [e1, e2, ite_true] at ht
          have hv := congrArg Fin.val (edgeC_inj ht)
          dsimp at hv
          exact Fin.ext (by omega)
        · simp only [e1, e2, ite_true, ite_false] at ht
          exact (edgeC_ne_spoke _ _ ht).elim
        · simp only [e1, e2, ite_true, ite_false] at ht
          exact (edgeC_ne_spoke _ _ ht.symm).elim
        · simp only [e1, e2, ite_false] at ht
          have hv := congrArg Fin.val (spoke_inj ht)
          dsimp at hv
          exact Fin.ext (by omega)
      · simp only [h1, h2, dite_true, dite_false] at ht
        by_cases e1 : t1.val % 2 = 0
        · simp only [e1, ite_true] at ht
          have hv := congrArg Fin.val (edgeC_inj ht)
          dsimp at hv
          omega
        · simp only [e1, ite_false] at ht
          exact (edgeC_ne_spoke _ _ ht.symm).elim
      · simp only [h1, h2, dite_true, dite_false] at ht
        by_cases e2 : t2.val % 2 = 0
        · simp only [e2, ite_true] at ht
          have hv := congrArg Fin.val (edgeC_inj ht)
          dsimp at hv
          omega
        · simp only [e2, ite_false] at ht
          exact (edgeC_ne_spoke _ _ ht).elim
      · simp only [h1, h2, dite_false] at ht
        have hv := congrArg Fin.val (edgeC_inj ht)
        dsimp at hv
        exact Fin.ext (by omega)
    have seq_share : ∀ t : Fin (2 ^ k),
        ∃ w : W, w ∈ (seq t : Sym2 W) ∧
          w ∈ (seq ⟨(t.val + 1) % 2 ^ k, Nat.mod_lt _ (by omega)⟩ : Sym2 W) := by
      intro t
      by_cases ht1 : t.val < 2 * s
      · have hnext_mod : (t.val + 1) % 2 ^ k = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases heven : t.val % 2 = 0
        · have ht1' : t.val + 1 < 2 * s := by omega
          have hodd : (t.val + 1) % 2 ≠ 0 := by omega
          have hdiv : (t.val + 1) / 2 = t.val / 2 := by omega
          have hseq1 : seq t = edgeC ⟨t.val / 2, by omega⟩ := by
            simp only [seq, ht1, dite_true, heven, ite_true]
          have hseq2 : seq ⟨(t.val + 1) % 2 ^ k, Nat.mod_lt _ (by omega)⟩ =
              spoke ⟨t.val / 2 + 1, by omega⟩ := by
            simp only [seq, hnext_mod, ht1', dite_true, hodd, ite_false, hdiv]
          rw [hseq1, hseq2]
          refine ⟨vert ⟨t.val / 2 + 1, by omega⟩, ?_, Sym2.mem_mk_left _ _⟩
          have hnxt_eq : nxt ⟨t.val / 2, by omega⟩ = ⟨t.val / 2 + 1, by omega⟩ := by
            apply Fin.ext
            dsimp [nxt]
            exact Nat.mod_eq_of_lt (by omega)
          dsimp [edgeC]
          rw [hnxt_eq]
          exact Sym2.mem_mk_right _ _
        · have hseq1 : seq t = spoke ⟨t.val / 2 + 1, by omega⟩ := by
            simp only [seq, ht1, dite_true, heven, ite_false]
          by_cases ht2 : t.val + 1 < 2 * s
          · have heven2 : (t.val + 1) % 2 = 0 := by omega
            have hdiv2 : (t.val + 1) / 2 = t.val / 2 + 1 := by omega
            have hseq2 : seq ⟨(t.val + 1) % 2 ^ k, Nat.mod_lt _ (by omega)⟩ =
                edgeC ⟨t.val / 2 + 1, by omega⟩ := by
              simp only [seq, hnext_mod, ht2, dite_true, heven2, ite_true, hdiv2]
            rw [hseq1, hseq2]
            exact ⟨vert ⟨t.val / 2 + 1, by omega⟩, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
          · have hseq2 : seq ⟨(t.val + 1) % 2 ^ k, Nat.mod_lt _ (by omega)⟩ =
                edgeC ⟨t.val / 2 + 1, by omega⟩ := by
              simp only [seq, hnext_mod, ht2, dite_false]
              congr 1
              exact Fin.ext (by dsimp; omega)
            rw [hseq1, hseq2]
            exact ⟨vert ⟨t.val / 2 + 1, by omega⟩, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      · have hseq1 : seq t = edgeC ⟨t.val - s, by omega⟩ := by
          simp only [seq, ht1, dite_false]
        by_cases hlast : t.val + 1 = 2 ^ k
        · have hmod0 : (t.val + 1) % 2 ^ k = 0 := by rw [hlast, Nat.mod_self]
          have hseq2 : seq ⟨(t.val + 1) % 2 ^ k, Nat.mod_lt _ (by omega)⟩ =
              edgeC ⟨0, by omega⟩ := by
            simp only [seq, hmod0]
            split_ifs
            · rfl
            · congr 1
              exact Fin.ext (by dsimp; omega)
          rw [hseq1, hseq2]
          refine ⟨vert ⟨0, by omega⟩, ?_, Sym2.mem_mk_left _ _⟩
          have hnxt_eq : nxt ⟨t.val - s, by omega⟩ = ⟨0, by omega⟩ := by
            apply Fin.ext
            dsimp [nxt]
            have hsumL : t.val - s + 1 = L := by omega
            rw [hsumL, Nat.mod_self]
          dsimp [edgeC]
          rw [hnxt_eq]
          exact Sym2.mem_mk_right _ _
        · have hnext_mod : (t.val + 1) % 2 ^ k = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          have ht2 : ¬ t.val + 1 < 2 * s := by omega
          have hseq2 : seq ⟨(t.val + 1) % 2 ^ k, Nat.mod_lt _ (by omega)⟩ =
              edgeC ⟨t.val - s + 1, by omega⟩ := by
            simp only [seq, hnext_mod, ht2, dite_false]
            congr 1
            exact Fin.ext (by dsimp; omega)
          rw [hseq1, hseq2]
          refine ⟨vert ⟨t.val - s + 1, by omega⟩, ?_, Sym2.mem_mk_left _ _⟩
          have hnxt_eq : nxt ⟨t.val - s, by omega⟩ = ⟨t.val - s + 1, by omega⟩ := by
            apply Fin.ext
            dsimp [nxt]
            exact Nat.mod_eq_of_lt (by omega)
          dsimp [edgeC]
          rw [hnxt_eq]
          exact Sym2.mem_mk_right _ _
    let f : Fin (2 ^ k) → V := fun t => e.symm (seq t)
    have hf_inj : Function.Injective f := e.symm.injective.comp seq_inj
    have hf_adj : ∀ t : Fin (2 ^ k),
        G.Adj (f t) (f ⟨(t.val + 1) % 2 ^ k, Nat.mod_lt _ (by omega)⟩) := by
      intro t
      rw [he]
      refine ⟨?_, ?_⟩
      · intro hEq
        have hfin := hf_inj hEq
        have hv := congrArg Fin.val hfin
        dsimp at hv
        by_cases hlast : t.val + 1 = 2 ^ k
        · rw [hlast, Nat.mod_self] at hv
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv
          omega
      · obtain ⟨w, hw1, hw2⟩ := seq_share t
        refine ⟨w, ?_, ?_⟩
        · simpa [f] using hw1
        · simpa [f] using hw2
    obtain ⟨v, cyc, hcyc, hlen⟩ := cycle_of_injective_cyclic_map (by omega : 3 ≤ 2 ^ k) f hf_inj hf_adj
    exact ⟨v, cyc, hcyc, k, hlen⟩

/-! ### Assembly of H1 -/

private lemma h1_proof :
    OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R1.H1 := by
  intro V _ _ G _ hmin hcase
  rcases hcase with hkst | ⟨A, hbip, hbkst⟩ | hchord | ⟨inst, S, hneg, h0, hadj⟩ |
      ⟨W, iF, iD, H, iR, hdegH, e, he⟩
  · exact regime_kst G hkst
  · exact regime_bipartite_kst G A hbip hbkst
  · exact regime_chordal G hmin hchord
  · exact regime_cayley G hmin inst S hneg h0 hadj
  · exact regime_line_graph G hmin W iF iD H iR hdegH e he

end OMA.P_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R1_H1

theorem OMA.solution :
    OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R1.H1 :=
  OMA.P_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R1_H1.h1_proof
