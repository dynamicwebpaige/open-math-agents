import OMAReductions.R_arxiv_2502_18065_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for Dreier–Toruńczyk Conjecture 1.17 (`arxiv-2502.18065.R1.H1`)

Every graph `G` on `Fin (n + 1)` that admits a `k`-flip `H` of maximum degree
at most `D` has `HasMergeWidth G r (max k ((D + 1) ^ r))` for every radius `r`.
We construct the explicit two-step merge sequence
- `P 0 = id`, `P 1 = Q` (the `k`-block flip partition), `P 2 = const 0`,
- `R 0 = H`, `R 1 = H`, `R 2 = ⊤`,
and bound radius-`r` balls in `H` by `(D + 1) ^ r` via induction on `r`.
-/

namespace OMA.Proof_arxiv_2502_18065_R1_H1

open OMA.S_arxiv_2502_18065

private lemma reverse_walk_step {V : Type} {H : SimpleGraph V} {r : ℕ} {w v : V}
    (q : H.Walk w v) (hq : q.length ≤ r + 1) :
    ∃ u : V, Within H r v u ∧ (w = u ∨ H.Adj u w) := by
  cases q with
  | nil => exact ⟨w, ⟨.nil, Nat.zero_le r⟩, Or.inl rfl⟩
  | @cons _ u _ hwu qtail =>
    simp only [SimpleGraph.Walk.length_cons] at hq
    exact ⟨u, ⟨qtail.reverse, by rw [SimpleGraph.Walk.length_reverse]; omega⟩,
      Or.inr ((H.adj_comm w u).mp hwu)⟩

private lemma within_ball_ncard_le {V : Type} [Fintype V] (H : SimpleGraph V) (D : ℕ)
    (hdeg : ∀ v, {w | H.Adj v w}.ncard ≤ D) (r : ℕ) (v : V) :
    {w | Within H r v w}.ncard ≤ (D + 1) ^ r := by
  classical
  induction r with
  | zero =>
    have hsub : {w | Within H 0 v w} ⊆ {v} := by
      rintro w ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
    calc {w | Within H 0 v w}.ncard
        ≤ ({v} : Set V).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton v)
      _ = 1 := Set.ncard_singleton v
      _ = (D + 1) ^ 0 := by simp
  | succ r ih =>
    let B : Finset V := Finset.univ.filter (fun w => Within H r v w)
    let B' : Finset V := Finset.univ.filter (fun w => Within H (r + 1) v w)
    let N : V → Finset V := fun u => insert u (Finset.univ.filter (fun w => H.Adj u w))
    have hB_card : B.card = {w | Within H r v w}.ncard := by
      have hcoe : (B : Set V) = {w | Within H r v w} := by
        ext w
        simp [B]
      rw [← hcoe, Set.ncard_coe_finset]
    have hB'_card : B'.card = {w | Within H (r + 1) v w}.ncard := by
      have hcoe : (B' : Set V) = {w | Within H (r + 1) v w} := by
        ext w
        simp [B']
      rw [← hcoe, Set.ncard_coe_finset]
    have hsub : B' ⊆ B.biUnion N := by
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨p, hp⟩ := hw.2
      obtain ⟨u, huB, hwu⟩ :=
        reverse_walk_step p.reverse (by rw [SimpleGraph.Walk.length_reverse]; exact hp)
      rw [Finset.mem_biUnion]
      refine ⟨u, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ u, huB⟩
      · rcases hwu with rfl | hadj
        · exact Finset.mem_insert_self w _
        · apply Finset.mem_insert_of_mem
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ w, hadj⟩
    have hN_card : ∀ u : V, (N u).card ≤ D + 1 := by
      intro u
      have hdeg_u : (Finset.univ.filter (fun w => H.Adj u w)).card ≤ D := by
        have hcoe : ((Finset.univ.filter (fun w => H.Adj u w) : Finset V) : Set V) =
            {w | H.Adj u w} := by
          ext w
          simp
        rw [← Set.ncard_coe_finset, hcoe]
        exact hdeg u
      calc (N u).card
          ≤ (Finset.univ.filter (fun w => H.Adj u w)).card + 1 := Finset.card_insert_le _ _
        _ ≤ D + 1 := Nat.add_le_add_right hdeg_u 1
    rw [← hB'_card]
    calc B'.card
        ≤ (B.biUnion N).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ B, (N u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ B, (D + 1) := Finset.sum_le_sum (fun u _ => hN_card u)
      _ = B.card * (D + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (D + 1) ^ r * (D + 1) := Nat.mul_le_mul_right (D + 1) (by rw [hB_card]; exact ih)
      _ = (D + 1) ^ (r + 1) := by rw [pow_succ]

private lemma uniformUnresolved_of_flip {V : Type} {G H : SimpleGraph V}
    {Q : V → V} {flip : V → V → Bool}
    (hQadj : ∀ v w, v ≠ w → (H.Adj v w ↔ if flip (Q v) (Q w) then ¬ G.Adj v w else G.Adj v w))
    (v w : V) (hne : v ≠ w) (hnH : ¬ H.Adj v w) :
    G.Adj v w ↔ flip (Q v) (Q w) = true := by
  have h := hQadj v w hne
  cases hf : flip (Q v) (Q w) with
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨fun hG => False.elim (hnH (h.mpr hG)), fun hc => False.elim (Bool.false_ne_true hc)⟩
  | true =>
    simp only [hf, ↓reduceIte] at h
    exact ⟨fun _ => rfl, fun _ => by by_contra hnG; exact hnH (h.mpr hnG)⟩

private lemma hasMergeWidth_of_flip_bounded_degree {n k D r : ℕ}
    {G H : SimpleGraph (Fin (n + 1))} (hflip : IsFlip G H k)
    (hdeg : ∀ v, {w | H.Adj v w}.ncard ≤ D) :
    HasMergeWidth G r (max k ((D + 1) ^ r)) := by
  obtain ⟨Q, flip, hQcard, hQadj⟩ := hflip
  let P : Fin 3 → Fin (n + 1) → Fin (n + 1) := fun i x =>
    if i.val = 0 then x else if i.val = 1 then Q x else ⟨0, Nat.zero_lt_succ n⟩
  let R : Fin 3 → SimpleGraph (Fin (n + 1)) := fun i =>
    if i.val ≤ 1 then H else ⊤
  refine ⟨2, P, R, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    simpa [P] using hxy
  · intro v w
    simp [P, Fin.last]
  · intro i
    match i with
    | ⟨0, _⟩ =>
      refine ⟨fun v w => flip (Q v) (Q w), fun v w hne hnR => ?_⟩
      change ¬ H.Adj v w at hnR
      change G.Adj v w ↔ flip (Q v) (Q w) = true
      exact uniformUnresolved_of_flip hQadj v w hne hnR
    | ⟨1, _⟩ =>
      refine ⟨flip, fun v w hne hnR => ?_⟩
      change ¬ H.Adj v w at hnR
      change G.Adj v w ↔ flip (Q v) (Q w) = true
      exact uniformUnresolved_of_flip hQadj v w hne hnR
    | ⟨2, _⟩ =>
      refine ⟨fun _ _ => false, fun v w hne hnR => ?_⟩
      change ¬ (⊤ : SimpleGraph (Fin (n + 1))).Adj v w at hnR
      exact False.elim (hnR hne)
  · intro i
    match i with
    | ⟨0, _⟩ =>
      refine ⟨le_rfl, ?_, ?_⟩
      · intro v w h
        change v = w at h
        change Q v = Q w
        exact congrArg Q h
      · intro v
        change (id '' {w | Within H r v w}).ncard ≤ max k ((D + 1) ^ r)
        rw [Set.image_id]
        exact (within_ball_ncard_le H D hdeg r v).trans (le_max_right k ((D + 1) ^ r))
    | ⟨1, _⟩ =>
      refine ⟨le_top, fun _ _ _ => rfl, ?_⟩
      intro v
      change (Q '' {w | Within (⊤ : SimpleGraph (Fin (n + 1))) r v w}).ncard ≤
        max k ((D + 1) ^ r)
      have hsub : Q '' {w | Within (⊤ : SimpleGraph (Fin (n + 1))) r v w} ⊆ Set.range Q := by
        rintro _ ⟨w, _, rfl⟩
        exact ⟨w, rfl⟩
      calc (Q '' {w | Within (⊤ : SimpleGraph (Fin (n + 1))) r v w}).ncard
          ≤ (Set.range Q).ncard := Set.ncard_le_ncard hsub (Set.finite_range Q)
        _ ≤ k := hQcard
        _ ≤ max k ((D + 1) ^ r) := le_max_left k ((D + 1) ^ r)

end OMA.Proof_arxiv_2502_18065_R1_H1

theorem OMA.solution : OMA.R_arxiv_2502_18065_R1.H1 := by
  intro C ⟨k, D, hC⟩ r
  refine ⟨max k ((D + 1) ^ r), fun n G hG => ?_⟩
  obtain ⟨H, hflip, hdeg⟩ := hC n G hG
  exact OMA.Proof_arxiv_2502_18065_R1_H1.hasMergeWidth_of_flip_bounded_degree hflip hdeg
