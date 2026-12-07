-- Credit: @dynamicwebpaige

import OMAStatements.S_hartsfield_ringel_antimagic_conjecture

namespace OMA.R_hartsfield_ringel_antimagic_conjecture_R1

open OMA.S_hartsfield_ringel_antimagic_conjecture

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected := by
  have : Nonempty W := hG.nonempty.map e
  refine ⟨fun x y => ?_⟩
  obtain ⟨w⟩ := hG.preconnected (e.symm x) (e.symm y)
  have hw : H.Walk (e (e.symm x)) (e (e.symm y)) := w.map e.toHom
  rw [e.apply_symm_apply, e.apply_symm_apply] at hw
  exact ⟨hw⟩

private lemma sym2_map_symm_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x : Sym2 V) :
    Sym2.map e.symm (Sym2.map e x) = x := by
  induction x using Sym2.ind with
  | _ a b => simp

private lemma sym2_map_map_symm {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (y : Sym2 W) :
    Sym2.map e (Sym2.map e.symm y) = y := by
  induction y using Sym2.ind with
  | _ a b => simp

private lemma sym2_map_mem_edgeSet_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x : Sym2 V) :
    Sym2.map e x ∈ H.edgeSet ↔ x ∈ G.edgeSet := by
  induction x using Sym2.ind with
  | _ a b =>
    simp [SimpleGraph.mem_edgeSet, e.map_rel_iff]

private lemma sym2_map_mem_incidenceSet_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) (x : Sym2 V) :
    Sym2.map e x ∈ H.incidenceSet (e u) ↔ x ∈ G.incidenceSet u := by
  induction x using Sym2.ind with
  | _ a b =>
    simp [SimpleGraph.incidenceSet, SimpleGraph.mem_edgeSet, e.map_rel_iff,
      e.injective.eq_iff]

private lemma antimagic_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hH : Antimagic H) :
    Antimagic G := by
  classical
  obtain ⟨l, hbij, hsum⟩ := hH
  refine ⟨fun x => l (Sym2.map e x), ?_, ?_⟩
  · have hmap_bij : Set.BijOn (Sym2.map e) G.edgeSet H.edgeSet := by
      refine ⟨fun x hx => (sym2_map_mem_edgeSet_iff e x).2 hx, ?_, ?_⟩
      · intro x₁ _ x₂ _ h
        have := congrArg (Sym2.map e.symm) h
        simpa [sym2_map_symm_map e] using this
      · intro y hy
        refine ⟨Sym2.map e.symm y, ?_, sym2_map_map_symm e y⟩
        rw [← sym2_map_mem_edgeSet_iff e, sym2_map_map_symm e]
        exact hy
    have hcard : G.edgeFinset.card = H.edgeFinset.card := by
      refine Finset.card_bij (fun x _ => Sym2.map e x) ?_ ?_ ?_
      · intro x hx
        rw [SimpleGraph.mem_edgeFinset] at hx ⊢
        exact (sym2_map_mem_edgeSet_iff e x).2 hx
      · intro x₁ _ x₂ _ h
        have := congrArg (Sym2.map e.symm) h
        simpa [sym2_map_symm_map e] using this
      · intro y hy
        rw [SimpleGraph.mem_edgeFinset] at hy
        refine ⟨Sym2.map e.symm y, ?_, sym2_map_map_symm e y⟩
        rw [SimpleGraph.mem_edgeFinset, ← sym2_map_mem_edgeSet_iff e,
          sym2_map_map_symm e]
        exact hy
    rw [hcard]
    exact hbij.comp hmap_bij
  · intro u v huv
    have hsum_eq : ∀ w : V,
        (∑ x ∈ G.incidenceFinset w, l (Sym2.map e x)) =
          ∑ y ∈ H.incidenceFinset (e w), l y := by
      intro w
      refine Finset.sum_bij (fun x _ => Sym2.map e x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [SimpleGraph.mem_incidenceFinset] at hx ⊢
        exact (sym2_map_mem_incidenceSet_iff e w x).2 hx
      · intro x₁ _ x₂ _ h
        have := congrArg (Sym2.map e.symm) h
        simpa [sym2_map_symm_map e] using this
      · intro y hy
        rw [SimpleGraph.mem_incidenceFinset] at hy
        refine ⟨Sym2.map e.symm y, ?_, sym2_map_map_symm e y⟩
        rw [SimpleGraph.mem_incidenceFinset, ← sym2_map_mem_incidenceSet_iff e,
          sym2_map_map_symm e]
        exact hy
      · intro _ _
        rfl
    rw [hsum_eq u, hsum_eq v]
    exact hsum (e u) (e v) (fun h => huv (e.injective h))

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected →
    ¬ Nonempty (SimpleGraph.Iso G (⊤ : SimpleGraph (Fin 2))) →
    (n = 1 ∨
      G = ⊤ ∨
      (∃ e : Equiv.Perm (Fin n),
        ∀ i j : Fin n, G.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨
      (∀ v : Fin n, (G.neighborSet v).ncard = 2) ∨
      (∃ (a b : ℕ) (e : Fin n ≃ Fin a ⊕ Fin b),
        1 ≤ a ∧ 1 ≤ b ∧ ∀ x y : Fin n, G.Adj x y ↔ (e x).isLeft ≠ (e y).isLeft)) →
    Antimagic G

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected →
    ¬ Nonempty (SimpleGraph.Iso G (⊤ : SimpleGraph (Fin 2))) →
    ¬ (n = 1 ∨
      G = ⊤ ∨
      (∃ e : Equiv.Perm (Fin n),
        ∀ i j : Fin n, G.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨
      (∀ v : Fin n, (G.neighborSet v).ncard = 2) ∨
      (∃ (a b : ℕ) (e : Fin n ≃ Fin a ⊕ Fin b),
        1 ≤ a ∧ 1 ≤ b ∧ ∀ x y : Fin n, G.Adj x y ↔ (e x).isLeft ≠ (e y).isLeft)) →
    Antimagic G

theorem main : H1 → H2 → type_of% @OMA.S_hartsfield_ringel_antimagic_conjecture.main := by
  intro h1 h2 V _ G hconn hnotK2
  let n : ℕ := Fintype.card V
  let f : V ≃ Fin n := Fintype.equivFin V
  let H : SimpleGraph (Fin n) := G.comap f.symm
  let e : G ≃g H :=
    { toEquiv := f
      map_rel_iff' := by
        intro a b
        change G.Adj (f.symm (f a)) (f.symm (f b)) ↔ G.Adj a b
        simp }
  have hHconn : H.Connected := connected_of_iso e hconn
  have hHnotK2 : ¬ Nonempty (SimpleGraph.Iso H (⊤ : SimpleGraph (Fin 2))) := by
    rintro ⟨ψ⟩
    exact hnotK2 ⟨e.trans ψ⟩
  apply antimagic_of_iso e
  by_cases hcond :
      n = 1 ∨
        H = ⊤ ∨
        (∃ p : Equiv.Perm (Fin n),
          ∀ i j : Fin n, H.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨
        (∀ v : Fin n, (H.neighborSet v).ncard = 2) ∨
        (∃ (a b : ℕ) (p : Fin n ≃ Fin a ⊕ Fin b),
          1 ≤ a ∧ 1 ≤ b ∧ ∀ x y : Fin n, H.Adj x y ↔ (p x).isLeft ≠ (p y).isLeft)
  · exact h1 n H hHconn hHnotK2 hcond
  · exact h2 n H hHconn hHnotK2 hcond

end OMA.R_hartsfield_ringel_antimagic_conjecture_R1
