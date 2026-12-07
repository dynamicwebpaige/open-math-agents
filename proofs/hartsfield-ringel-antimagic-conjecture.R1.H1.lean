-- Credit: @dynamicwebpaige

import OMAReductions.R_hartsfield_ringel_antimagic_conjecture_R1

namespace OMA.P_hartsfield_ringel_antimagic_conjecture_R1_H1

open OMA.S_hartsfield_ringel_antimagic_conjecture
open OMA.R_hartsfield_ringel_antimagic_conjecture_R1
open Classical

noncomputable section

/-! ### Section 1: General utilities for antimagic labellings and arithmetic -/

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
  | _ a b => simp [SimpleGraph.mem_edgeSet, e.map_rel_iff]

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

private lemma bijOn_edgeSet_of_bijOn_Icc {V : Type*} [Fintype V] (G : SimpleGraph V)
    (l : Sym2 V → ℕ) (M : ℕ) (h : Set.BijOn l G.edgeSet (Set.Icc 1 M)) :
    Set.BijOn l G.edgeSet (Set.Icc 1 G.edgeFinset.card) := by
  have hcard : G.edgeFinset.card = M := by
    have h1 : G.edgeFinset.card = (Finset.Icc 1 M).card := by
      refine Finset.card_bij (fun e _ => l e) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_Icc]
        exact h.mapsTo (SimpleGraph.mem_edgeFinset.mp he)
      · intro e₁ he₁ e₂ he₂ heq
        exact h.injOn (SimpleGraph.mem_edgeFinset.mp he₁)
          (SimpleGraph.mem_edgeFinset.mp he₂) heq
      · intro y hy
        obtain ⟨e, he, rfl⟩ := h.surjOn (Finset.mem_Icc.mp hy)
        exact ⟨e, SimpleGraph.mem_edgeFinset.mpr he, rfl⟩
    rw [h1, Nat.card_Icc]
    omega
  rwa [hcard]

private lemma sum_incidenceFinset_eq_sum_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (l : Sym2 V → ℕ) (v : V) :
    (∑ e ∈ G.incidenceFinset v, l e) = ∑ w ∈ G.neighborFinset v, l s(v, w) := by
  symm
  refine Finset.sum_bij (fun w _ => s(v, w)) ?_ ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
    exact ⟨hw, Sym2.mem_mk_left v w⟩
  · intro w₁ _ w₂ _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  · intro e he
    rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet] at he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hab, hmem⟩ := he
      rw [SimpleGraph.mem_edgeSet] at hab
      rw [Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨b, (SimpleGraph.mem_neighborFinset G v b).mpr hab, rfl⟩
      · exact ⟨a, (SimpleGraph.mem_neighborFinset G v a).mpr ((G.adj_comm _ _).mp hab), Sym2.eq_swap⟩
  · intro _ _
    rfl

private lemma equiv_bijOn_univ {α β : Type*} (e : α ≃ β) :
    Set.BijOn e Set.univ Set.univ :=
  ⟨fun _ _ => Set.mem_univ _, fun _ _ _ _ h => e.injective h,
    fun y _ => ⟨e.symm y, Set.mem_univ _, e.apply_symm_apply y⟩⟩

private lemma mod_succ_eq {n a : ℕ} (ha : a < n) :
    (a + 1) % n = if a + 1 = n then 0 else a + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma mod_pred_eq {n a : ℕ} (ha : a < n) :
    (a + n - 1) % n = if a = 0 then n - 1 else a - 1 := by
  split_ifs with h
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
  · have : a + n - 1 = (a - 1) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma three_le_of_connected_not_iso_K2 {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected)
    (hnotK2 : ¬ Nonempty (SimpleGraph.Iso G (⊤ : SimpleGraph (Fin 2))))
    (hne1 : n ≠ 1) : 3 ≤ n := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hne0 : n ≠ 0 := by
    have := v₀.isLt
    omega
  have hne2 : n ≠ 2 := by
    intro hn2
    subst hn2
    obtain ⟨w⟩ := hconn.preconnected 0 1
    have hadj01 : G.Adj 0 1 := by
      cases w with
      | @cons _ u _ hadj _ =>
        have hu : u = 1 := by
          have hne : (0 : Fin 2) ≠ u := G.ne_of_adj hadj
          omega
        rwa [hu] at hadj
    have hadj10 : G.Adj 1 0 := (G.adj_comm _ _).mp hadj01
    have hGtop : G = ⊤ := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hadj01, hadj10]
    exact hnotK2 ⟨by rw [hGtop]⟩
  omega

private lemma tri_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => rfl
  | succ m =>
    have h : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [show m + 1 - 1 = m by omega, h, Nat.add_mul_div_left _ _ (by omega)]

private lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

private lemma tri_strictMono {a b : ℕ} (ha : 1 ≤ a) (h : a < b) :
    a * (a - 1) / 2 < b * (b - 1) / 2 := by
  calc a * (a - 1) / 2 < a * (a - 1) / 2 + a := by omega
    _ = (a + 1) * a / 2 := (tri_succ a).symm
    _ ≤ b * (b - 1) / 2 := by
      have h1 : (a + 1) * a = (a + 1) * ((a + 1) - 1) := by simp
      rw [h1]
      exact tri_mono h

private lemma two_mul_tri (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h1 : (m + 1) * (m + 1 - 1) = (m + 1) * m := by simp
    rw [h1, tri_succ, Nat.mul_add, ih]
    cases m with
    | zero => rfl
    | succ r =>
      have : (r + 1) * (r + 1 - 1) = (r + 1) * r := by simp
      rw [this]
      ring

private lemma sum_fin_val (k : ℕ) : ∑ i : Fin k, i.val = k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, ← tri_succ]
    simp

private lemma sum_fin_val_succ (k : ℕ) : ∑ i : Fin k, (i.val + 1) = k * (k + 1) / 2 := by
  rw [Finset.sum_add_distrib, sum_fin_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, ← tri_succ, Nat.mul_comm]

private lemma sum_fin_pairs (m : ℕ) (g : ℕ → ℕ) :
    ∑ i : Fin (2 * m), g i.val = ∑ r : Fin m, (g (2 * r.val) + g (2 * r.val + 1)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ i : Fin (2 * (k + 1)), g i.val =
        ∑ i : Fin ((2 * k + 1) + 1), g i.val := by
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hcast, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-! ### Section 2: Family 1 — Single-vertex graphs (`n = 1`) -/

private lemma antimagic_of_card_one (G : SimpleGraph (Fin 1)) : Antimagic G := by
  classical
  refine ⟨fun _ => 0, ?_, ?_⟩
  · have hempty : G.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet]
        intro h
        exact G.ne_of_adj h (Subsingleton.elim a b)
    have hcard : G.edgeFinset.card = 0 := by
      have : G.edgeFinset = ∅ := by
        ext e
        simp [SimpleGraph.mem_edgeFinset, hempty]
      simp [this]
    rw [hempty, hcard]
    have hIcc : Set.Icc (1 : ℕ) 0 = ∅ := by
      ext x
      simp
    rw [hIcc]
    exact Set.bijOn_empty _
  · intro u v huv
    exact absurd (Subsingleton.elim u v) huv

/-! ### Section 3: Family 2 — Complete graphs `K_n` (`n ≥ 3`) -/

private def completeLabel {n : ℕ} : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun i j =>
    let lo := min i.val j.val
    let hi := max i.val j.val
    hi * (hi - 1) / 2 + lo + 1,
    by
      intro i j
      simp [min_comm, max_comm]⟩

private lemma completeLabel_mk {n : ℕ} (i j : Fin n) :
    completeLabel s(i, j) =
      max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val + 1 := rfl

private lemma completeLabel_bijOn {n : ℕ} :
    Set.BijOn (@completeLabel n) (⊤ : SimpleGraph (Fin n)).edgeSet
      (Set.Icc 1 (n * (n - 1) / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeSet] at he
      have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
      rw [completeLabel_mk, Set.mem_Icc]
      set lo := min i.val j.val
      set hi := max i.val j.val
      have hlohi : lo < hi := by omega
      have hhin : hi < n := by omega
      refine ⟨by omega, ?_⟩
      calc hi * (hi - 1) / 2 + lo + 1
          ≤ hi * (hi - 1) / 2 + hi := by omega
        _ = (hi + 1) * hi / 2 := (tri_succ hi).symm
        _ ≤ n * (n - 1) / 2 := by
          have h1 : (hi + 1) * hi = (hi + 1) * ((hi + 1) - 1) := by simp
          rw [h1]
          exact tri_mono (by omega)
  · intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | _ i₁ j₁ =>
      induction e₂ using Sym2.ind with
      | _ i₂ j₂ =>
        rw [SimpleGraph.mem_edgeSet] at he₁ he₂
        have hne₁ : i₁.val ≠ j₁.val := fun h => he₁ (Fin.ext h)
        have hne₂ : i₂.val ≠ j₂.val := fun h => he₂ (Fin.ext h)
        rw [completeLabel_mk, completeLabel_mk] at heq
        set lo₁ := min i₁.val j₁.val
        set hi₁ := max i₁.val j₁.val
        set lo₂ := min i₂.val j₂.val
        set hi₂ := max i₂.val j₂.val
        have hlt₁ : lo₁ < hi₁ := by omega
        have hlt₂ : lo₂ < hi₂ := by omega
        have hhi : hi₁ = hi₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hbound : hi₁ * (hi₁ - 1) / 2 + lo₁ + 1 ≤ hi₂ * (hi₂ - 1) / 2 := by
              calc hi₁ * (hi₁ - 1) / 2 + lo₁ + 1
                  ≤ hi₁ * (hi₁ - 1) / 2 + hi₁ := by omega
                _ = (hi₁ + 1) * hi₁ / 2 := (tri_succ hi₁).symm
                _ ≤ hi₂ * (hi₂ - 1) / 2 := by
                  have h1 : (hi₁ + 1) * hi₁ = (hi₁ + 1) * ((hi₁ + 1) - 1) := by simp
                  rw [h1]
                  exact tri_mono (by omega)
            omega
          · have hbound : hi₂ * (hi₂ - 1) / 2 + lo₂ + 1 ≤ hi₁ * (hi₁ - 1) / 2 := by
              calc hi₂ * (hi₂ - 1) / 2 + lo₂ + 1
                  ≤ hi₂ * (hi₂ - 1) / 2 + hi₂ := by omega
                _ = (hi₂ + 1) * hi₂ / 2 := (tri_succ hi₂).symm
                _ ≤ hi₁ * (hi₁ - 1) / 2 := by
                  have h1 : (hi₂ + 1) * hi₂ = (hi₂ + 1) * ((hi₂ + 1) - 1) := by simp
                  rw [h1]
                  exact tri_mono (by omega)
            omega
        have hlo : lo₁ = lo₂ := by rw [hhi] at heq; omega
        rw [Sym2.eq_iff]
        by_cases h1 : i₁.val ≤ j₁.val <;> by_cases h2 : i₂.val ≤ j₂.val
        · left
          exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · right
          exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · right
          exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · left
          exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · intro x hx
    rw [Set.mem_Icc] at hx
    obtain ⟨hx1, hxn⟩ := hx
    have hex : ∃ k : ℕ, x ≤ (k + 1) * k / 2 := by
      refine ⟨n - 1, ?_⟩
      cases n with
      | zero => simp at hxn; omega
      | succ m =>
        simpa using hxn
    classical
    let hi : ℕ := Nat.find hex
    have hhi_spec : x ≤ (hi + 1) * hi / 2 := Nat.find_spec hex
    have hhi_min : ∀ k < hi, ¬ (x ≤ (k + 1) * k / 2) := fun k hk => Nat.find_min hex hk
    have hhi_pos : 1 ≤ hi := by
      by_contra h0
      have hhi0 : hi = 0 := by omega
      rw [hhi0] at hhi_spec
      simp at hhi_spec
      omega
    have hhi_lt_n : hi < n := by
      have hn1 : n - 1 ≥ hi := by
        apply Nat.find_min'
        cases n with
        | zero => simp at hxn; omega
        | succ m => simpa using hxn
      omega
    have hprev : hi * (hi - 1) / 2 < x := by
      have hlt := hhi_min (hi - 1) (by omega)
      have hsub : hi - 1 + 1 = hi := by omega
      rw [hsub] at hlt
      omega
    have hsucc : (hi + 1) * hi / 2 = hi * (hi - 1) / 2 + hi := tri_succ hi
    let lo : ℕ := x - 1 - hi * (hi - 1) / 2
    have hlo_lt : lo < hi := by omega
    refine ⟨s(⟨lo, by omega⟩, ⟨hi, hhi_lt_n⟩), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeSet]
      change (⟨lo, by omega⟩ : Fin n) ≠ ⟨hi, hhi_lt_n⟩
      intro h
      have := congrArg Fin.val h
      dsimp at this
      omega
    · rw [completeLabel_mk]
      dsimp
      have hmax : max lo hi = hi := max_eq_right (by omega)
      have hmin : min lo hi = lo := min_eq_left (by omega)
      rw [hmax, hmin]
      omega

private lemma completeLabel_lt_of_lt {n : ℕ} {v₁ v₂ u : Fin n}
    (h12 : v₁.val < v₂.val) (hu1 : u ≠ v₁) (hu2 : u ≠ v₂) :
    completeLabel s(v₁, u) < completeLabel s(v₂, u) := by
  have hu1' : u.val ≠ v₁.val := fun h => hu1 (Fin.ext h)
  have hu2' : u.val ≠ v₂.val := fun h => hu2 (Fin.ext h)
  rw [completeLabel_mk, completeLabel_mk]
  by_cases h1 : u.val < v₁.val
  · have hmax1 : max v₁.val u.val = v₁.val := max_eq_left (by omega)
    have hmin1 : min v₁.val u.val = u.val := min_eq_right (by omega)
    have hmax2 : max v₂.val u.val = v₂.val := max_eq_left (by omega)
    have hmin2 : min v₂.val u.val = u.val := min_eq_right (by omega)
    rw [hmax1, hmin1, hmax2, hmin2]
    have htri := tri_strictMono (a := v₁.val) (b := v₂.val) (by omega) h12
    omega
  · by_cases h2 : u.val < v₂.val
    · have hmax1 : max v₁.val u.val = u.val := max_eq_right (by omega)
      have hmin1 : min v₁.val u.val = v₁.val := min_eq_left (by omega)
      have hmax2 : max v₂.val u.val = v₂.val := max_eq_left (by omega)
      have hmin2 : min v₂.val u.val = u.val := min_eq_right (by omega)
      rw [hmax1, hmin1, hmax2, hmin2]
      have hle : u.val * (u.val - 1) / 2 + u.val ≤ v₂.val * (v₂.val - 1) / 2 := by
        rw [← tri_succ u.val]
        have h1' : (u.val + 1) * u.val = (u.val + 1) * ((u.val + 1) - 1) := by simp
        rw [h1']
        exact tri_mono (by omega)
      omega
    · have hmax1 : max v₁.val u.val = u.val := max_eq_right (by omega)
      have hmin1 : min v₁.val u.val = v₁.val := min_eq_left (by omega)
      have hmax2 : max v₂.val u.val = u.val := max_eq_right (by omega)
      have hmin2 : min v₂.val u.val = v₂.val := min_eq_left (by omega)
      rw [hmax1, hmin1, hmax2, hmin2]
      omega

private lemma antimagic_top {n : ℕ} (hn : 3 ≤ n) :
    Antimagic (⊤ : SimpleGraph (Fin n)) := by
  refine ⟨@completeLabel n, bijOn_edgeSet_of_bijOn_Icc _ _ _ completeLabel_bijOn, ?_⟩
  have hstrict : ∀ v₁ v₂ : Fin n, v₁.val < v₂.val →
      (∑ u ∈ Finset.univ.erase v₁, completeLabel s(v₁, u)) <
        ∑ u ∈ Finset.univ.erase v₂, completeLabel s(v₂, u) := by
    intro v₁ v₂ h12
    have hv2_mem : v₂ ∈ Finset.univ.erase v₁ :=
      Finset.mem_erase.mpr ⟨fun h => by omega, Finset.mem_univ _⟩
    have hv1_mem : v₁ ∈ Finset.univ.erase v₂ :=
      Finset.mem_erase.mpr ⟨fun h => by omega, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hv2_mem, ← Finset.add_sum_erase _ _ hv1_mem]
    have hset : (Finset.univ.erase v₁).erase v₂ = (Finset.univ.erase v₂).erase v₁ :=
      Finset.erase_right_comm
    rw [hset, show completeLabel s(v₂, v₁) = completeLabel s(v₁, v₂) from by rw [Sym2.eq_swap]]
    have hne : ((Finset.univ.erase v₂).erase v₁).Nonempty := by
      have hcard : ((Finset.univ.erase v₂).erase v₁).card = n - 2 := by
        rw [Finset.card_erase_of_mem hv1_mem, Finset.card_erase_of_mem (Finset.mem_univ v₂),
          Finset.card_univ, Fintype.card_fin]
        omega
      exact Finset.card_pos.mp (by omega)
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun u hu => by
      have hu1 : u ≠ v₁ := (Finset.mem_erase.mp hu).1
      have hu2 : u ≠ v₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      exact completeLabel_lt_of_lt h12 hu1 hu2)
    omega
  intro u v huv
  rw [sum_incidenceFinset_eq_sum_neighborFinset, sum_incidenceFinset_eq_sum_neighborFinset]
  have hnb : ∀ (w : Fin n) (inst : Fintype ↑((⊤ : SimpleGraph (Fin n)).neighborSet w)),
      @SimpleGraph.neighborFinset _ (⊤ : SimpleGraph (Fin n)) w inst = Finset.univ.erase w := by
    intro w _
    ext x
    simp [ne_comm]
  rw [hnb u _, hnb v _]
  rcases lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with hlt | hgt
  · exact ne_of_lt (hstrict u v hlt)
  · exact ne_of_gt (hstrict v u hgt)

/-! ### Section 4: Family 3 — Paths `P_n` (`n ≥ 3`) -/

private def stdPath (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private def pathEdgeVal (m t : ℕ) : ℕ :=
  let h := (m + 1) / 2
  if t < h then 2 * t + 1 else 2 * (m - t)

private lemma pathEdgeVal_bijOn {m : ℕ} (hm : 1 ≤ m) :
    Set.BijOn (pathEdgeVal m) (Set.Iio m) (Set.Icc 1 m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [Set.mem_Iio] at ht
    rw [Set.mem_Icc, pathEdgeVal]
    split_ifs <;> omega
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Set.mem_Iio] at ht₁ ht₂
    rw [pathEdgeVal, pathEdgeVal] at heq
    split_ifs at heq <;> omega
  · intro x hx
    rw [Set.mem_Icc] at hx
    by_cases hodd : x % 2 = 1
    · refine ⟨(x - 1) / 2, ?_, ?_⟩
      · rw [Set.mem_Iio]; omega
      · rw [pathEdgeVal]; split_ifs <;> omega
    · refine ⟨m - x / 2, ?_, ?_⟩
      · rw [Set.mem_Iio]; omega
      · rw [pathEdgeVal]; split_ifs <;> omega

private def pathLabel (n : ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun i j => pathEdgeVal (n - 1) (min i.val j.val),
    by intro i j; simp [min_comm]⟩

private lemma pathLabel_mk (n : ℕ) (i j : Fin n) :
    pathLabel n s(i, j) = pathEdgeVal (n - 1) (min i.val j.val) := rfl

private lemma antimagic_stdPath {n : ℕ} (hn : 3 ≤ n) : Antimagic (stdPath n) := by
  set m : ℕ := n - 1
  have hm : 2 ≤ m := by omega
  have hbij_edge : Set.BijOn (pathLabel n) (stdPath n).edgeSet (Set.Icc 1 m) := by
    have hpe := pathEdgeVal_bijOn (m := m) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | _ i j =>
        rw [SimpleGraph.mem_edgeSet] at he
        change i.val + 1 = j.val ∨ j.val + 1 = i.val at he
        rw [pathLabel_mk]
        exact hpe.mapsTo (by rw [Set.mem_Iio]; omega)
    · intro e₁ he₁ e₂ he₂ heq
      induction e₁ using Sym2.ind with
      | _ i₁ j₁ =>
        induction e₂ using Sym2.ind with
        | _ i₂ j₂ =>
          rw [SimpleGraph.mem_edgeSet] at he₁ he₂
          change i₁.val + 1 = j₁.val ∨ j₁.val + 1 = i₁.val at he₁
          change i₂.val + 1 = j₂.val ∨ j₂.val + 1 = i₂.val at he₂
          rw [pathLabel_mk, pathLabel_mk] at heq
          have hmin : min i₁.val j₁.val = min i₂.val j₂.val :=
            hpe.injOn (by rw [Set.mem_Iio]; omega) (by rw [Set.mem_Iio]; omega) heq
          rw [Sym2.eq_iff]
          rcases he₁ with h1 | h1 <;> rcases he₂ with h2 | h2
          · left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          · left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := hpe.surjOn hx
      rw [Set.mem_Iio] at ht
      refine ⟨s(⟨t, by omega⟩, ⟨t + 1, by omega⟩), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeSet]
        exact Or.inl rfl
      · rw [pathLabel_mk]
        simp [m]
  refine ⟨pathLabel n, bijOn_edgeSet_of_bijOn_Icc _ _ _ hbij_edge, ?_⟩
  set h : ℕ := (m + 1) / 2
  have hsum_val : ∀ v : Fin n,
      (∑ w ∈ (stdPath n).neighborFinset v, pathLabel n s(v, w)) =
        if v.val = 0 then 1
        else if v.val = m then 2
        else if v.val < h then 4 * v.val
        else if v.val = h then 2 * m - 1
        else 4 * (m - v.val) + 2 := by
    intro v
    by_cases hv0 : v.val = 0
    · have hnb : (stdPath n).neighborFinset v = {⟨1, by omega⟩} := by
        ext u
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff]
        change (v.val + 1 = u.val ∨ u.val + 1 = v.val) ↔ u.val = 1
        omega
      rw [hnb, Finset.sum_singleton, pathLabel_mk, pathEdgeVal]
      simp only [hv0, ite_true]
      split_ifs <;> omega
    · by_cases hvm : v.val = m
      · have hnb : (stdPath n).neighborFinset v = {⟨m - 1, by omega⟩} := by
          ext u
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff]
          change (v.val + 1 = u.val ∨ u.val + 1 = v.val) ↔ u.val = m - 1
          omega
        rw [hnb, Finset.sum_singleton, pathLabel_mk, pathEdgeVal]
        rw [if_neg hv0, if_pos hvm]
        have hmin_eq : min v.val (⟨m - 1, by omega⟩ : Fin n).val = m - 1 := by
          dsimp only; omega
        rw [hmin_eq]
        dsimp only [m]
        split_ifs <;> omega
      · have hne : (⟨v.val - 1, by omega⟩ : Fin n) ≠ ⟨v.val + 1, by omega⟩ := by
          intro h'; have := congrArg Fin.val h'; dsimp at this; omega
        have hnb : (stdPath n).neighborFinset v =
            {⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩} := by
          ext u
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
            Fin.ext_iff]
          change (v.val + 1 = u.val ∨ u.val + 1 = v.val) ↔ u.val = v.val - 1 ∨ u.val = v.val + 1
          omega
        rw [hnb, Finset.sum_pair hne, pathLabel_mk, pathLabel_mk, pathEdgeVal, pathEdgeVal]
        rw [if_neg hv0, if_neg hvm]
        have hmin1 : min v.val (v.val - 1) = v.val - 1 := min_eq_right (by omega)
        have hmin2 : min v.val (v.val + 1) = v.val := min_eq_left (by omega)
        rw [hmin1, hmin2]
        split_ifs <;> omega
  intro u v huv
  rw [sum_incidenceFinset_eq_sum_neighborFinset, sum_incidenceFinset_eq_sum_neighborFinset]
  rw [hsum_val u, hsum_val v]
  have hne : u.val ≠ v.val := fun h' => huv (Fin.ext h')
  split_ifs <;> omega

private lemma antimagic_of_path {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 3 ≤ n)
    (e : Equiv.Perm (Fin n))
    (he : ∀ i j : Fin n, G.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    Antimagic G := by
  let iso : G ≃g stdPath n :=
    { toEquiv := e.symm
      map_rel_iff' := by
        intro a b
        have h := he (e.symm a) (e.symm b)
        simp only [Equiv.apply_symm_apply] at h
        exact h.symm }
  exact antimagic_of_iso iso (antimagic_stdPath hn)

/-! ### Section 5: Family 4 — Connected 2-regular graphs (Cycles `C_n`, `n ≥ 3`) -/

private def stdCycle (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private def cycleEdgeIdx (n : ℕ) (i j : Fin n) : ℕ :=
  if (i.val + 1) % n = j.val then i.val
  else if (j.val + 1) % n = i.val then j.val
  else 0

private lemma cycleEdgeIdx_symm {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    cycleEdgeIdx n i j = cycleEdgeIdx n j i := by
  unfold cycleEdgeIdx
  have h1s := mod_succ_eq i.isLt
  have h2s := mod_succ_eq j.isLt
  by_cases h1 : (i.val + 1) % n = j.val
  · have h2 : ¬ ((j.val + 1) % n = i.val) := by
      rw [h1s] at h1; rw [h2s]; split_ifs at h1 ⊢ <;> omega
    simp [h1, h2]
  · by_cases h2 : (j.val + 1) % n = i.val
    · simp [h1, h2]
    · simp [h1, h2]

private def cycleLabel (n : ℕ) (hn : 3 ≤ n) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun i j => pathEdgeVal n (cycleEdgeIdx n i j),
    by intro i j; dsimp only; rw [cycleEdgeIdx_symm hn]⟩

private lemma cycleLabel_mk (n : ℕ) (hn : 3 ≤ n) (i j : Fin n) :
    cycleLabel n hn s(i, j) = pathEdgeVal n (cycleEdgeIdx n i j) := rfl

private lemma antimagic_stdCycle {n : ℕ} (hn : 3 ≤ n) : Antimagic (stdCycle n) := by
  have hbij_edge : Set.BijOn (cycleLabel n hn) (stdCycle n).edgeSet (Set.Icc 1 n) := by
    have hpe := pathEdgeVal_bijOn (m := n) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | _ i j =>
        rw [SimpleGraph.mem_edgeSet] at he
        rw [cycleLabel_mk]
        apply hpe.mapsTo
        rw [Set.mem_Iio]
        unfold cycleEdgeIdx
        split_ifs <;> omega
    · intro e₁ he₁ e₂ he₂ heq
      induction e₁ using Sym2.ind with
      | _ i₁ j₁ =>
        induction e₂ using Sym2.ind with
        | _ i₂ j₂ =>
          rw [SimpleGraph.mem_edgeSet] at he₁ he₂
          obtain ⟨_, hadj₁⟩ := he₁
          obtain ⟨_, hadj₂⟩ := he₂
          rw [cycleLabel_mk, cycleLabel_mk] at heq
          have hlt₁ : cycleEdgeIdx n i₁ j₁ < n := by
            unfold cycleEdgeIdx; split_ifs <;> omega
          have hlt₂ : cycleEdgeIdx n i₂ j₂ < n := by
            unfold cycleEdgeIdx; split_ifs <;> omega
          have hidx : cycleEdgeIdx n i₁ j₁ = cycleEdgeIdx n i₂ j₂ :=
            hpe.injOn (Set.mem_Iio.mpr hlt₁) (Set.mem_Iio.mpr hlt₂) heq
          have hi₁s := mod_succ_eq i₁.isLt
          have hj₁s := mod_succ_eq j₁.isLt
          have hi₂s := mod_succ_eq i₂.isLt
          have hj₂s := mod_succ_eq j₂.isLt
          unfold cycleEdgeIdx at hidx
          rw [Sym2.eq_iff]
          rcases hadj₁ with h1 | h1 <;> rcases hadj₂ with h2 | h2
          · rw [if_pos h1, if_pos h2] at hidx
            rw [hi₁s] at h1; rw [hi₂s] at h2
            left
            exact ⟨Fin.ext hidx, Fin.ext (by split_ifs at h1 h2 <;> omega)⟩
          · have h2' : ¬ ((i₂.val + 1) % n = j₂.val) := by
              rw [hi₂s]; rw [hj₂s] at h2; split_ifs at h2 ⊢ <;> omega
            rw [if_pos h1, if_neg h2', if_pos h2] at hidx
            rw [hi₁s] at h1; rw [hj₂s] at h2
            right
            exact ⟨Fin.ext hidx, Fin.ext (by split_ifs at h1 h2 <;> omega)⟩
          · have h1' : ¬ ((i₁.val + 1) % n = j₁.val) := by
              rw [hi₁s]; rw [hj₁s] at h1; split_ifs at h1 ⊢ <;> omega
            rw [if_neg h1', if_pos h1, if_pos h2] at hidx
            rw [hj₁s] at h1; rw [hi₂s] at h2
            right
            exact ⟨Fin.ext (by split_ifs at h1 h2 <;> omega), Fin.ext hidx⟩
          · have h1' : ¬ ((i₁.val + 1) % n = j₁.val) := by
              rw [hi₁s]; rw [hj₁s] at h1; split_ifs at h1 ⊢ <;> omega
            have h2' : ¬ ((i₂.val + 1) % n = j₂.val) := by
              rw [hi₂s]; rw [hj₂s] at h2; split_ifs at h2 ⊢ <;> omega
            rw [if_neg h1', if_pos h1, if_neg h2', if_pos h2] at hidx
            rw [hj₁s] at h1; rw [hj₂s] at h2
            left
            exact ⟨Fin.ext (by split_ifs at h1 h2 <;> omega), Fin.ext hidx⟩
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := hpe.surjOn hx
      rw [Set.mem_Iio] at ht
      let a : Fin n := ⟨t, ht⟩
      let b : Fin n := ⟨(t + 1) % n, Nat.mod_lt _ (by omega)⟩
      refine ⟨s(a, b), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeSet]
        refine ⟨?_, Or.inl rfl⟩
        intro hab
        have hval := congrArg Fin.val hab
        dsimp only [a, b] at hval
        rw [mod_succ_eq ht] at hval
        split_ifs at hval <;> omega
      · rw [cycleLabel_mk, cycleEdgeIdx]
        simp [a, b]
  refine ⟨cycleLabel n hn, bijOn_edgeSet_of_bijOn_Icc _ _ _ hbij_edge, ?_⟩
  set h : ℕ := (n + 1) / 2
  have hsum_val : ∀ v : Fin n,
      (∑ w ∈ (stdCycle n).neighborFinset v, cycleLabel n hn s(v, w)) =
        if v.val = 0 then 3
        else if v.val < h then 4 * v.val
        else if v.val = h then 2 * n - 1
        else 4 * (n - v.val) + 2 := by
    intro v
    let prev : Fin n := ⟨(v.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    let next : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hprev_eq : prev.val = if v.val = 0 then n - 1 else v.val - 1 := mod_pred_eq v.isLt
    have hnext_eq : next.val = if v.val + 1 = n then 0 else v.val + 1 := mod_succ_eq v.isLt
    have hne : prev ≠ next := by
      intro h'
      have hval := congrArg Fin.val h'
      rw [hprev_eq, hnext_eq] at hval
      split_ifs at hval <;> omega
    have hnb : (stdCycle n).neighborFinset v = {prev, next} := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff]
      change (v ≠ u ∧ ((v.val + 1) % n = u.val ∨ (u.val + 1) % n = v.val)) ↔
        u.val = prev.val ∨ u.val = next.val
      have hus := mod_succ_eq u.isLt
      have hvs := mod_succ_eq v.isLt
      rw [hprev_eq, hnext_eq, hvs, hus]
      constructor
      · rintro ⟨_, h1 | h2⟩
        · right; split_ifs at h1 ⊢ <;> omega
        · left; split_ifs at h2 ⊢ <;> omega
      · rintro (hu | hu)
        · refine ⟨fun h' => by have := congrArg Fin.val h'; split_ifs at hu <;> omega,
            Or.inr (by split_ifs at hu ⊢ <;> omega)⟩
        · refine ⟨fun h' => by have := congrArg Fin.val h'; split_ifs at hu <;> omega,
            Or.inl (by split_ifs at hu ⊢ <;> omega)⟩
    rw [hnb, Finset.sum_pair hne, cycleLabel_mk, cycleLabel_mk]
    have hidx_next : cycleEdgeIdx n v next = v.val := by
      unfold cycleEdgeIdx
      simp [next]
    have hidx_prev : cycleEdgeIdx n v prev = prev.val := by
      unfold cycleEdgeIdx
      have h1 : ¬ ((v.val + 1) % n = prev.val) := by
        rw [mod_succ_eq v.isLt, hprev_eq]
        split_ifs <;> omega
      have h2 : (prev.val + 1) % n = v.val := by
        rw [mod_succ_eq prev.isLt, hprev_eq]
        split_ifs <;> omega
      rw [if_neg h1, if_pos h2]
    rw [hidx_prev, hidx_next, pathEdgeVal, pathEdgeVal]
    by_cases hv0 : v.val = 0
    · have hp : prev.val = n - 1 := by rw [hprev_eq, if_pos hv0]
      simp only [hp, hv0, ite_true]
      split_ifs <;> omega
    · have hp : prev.val = v.val - 1 := by rw [hprev_eq, if_neg hv0]
      simp only [hp, hv0, ite_false]
      split_ifs <;> omega
  intro u v huv
  rw [sum_incidenceFinset_eq_sum_neighborFinset, sum_incidenceFinset_eq_sum_neighborFinset]
  rw [hsum_val u, hsum_val v]
  have hne : u.val ≠ v.val := fun h' => huv (Fin.ext h')
  split_ifs <;> omega

private lemma two_regular_neighborSet_eq_pair {n : ℕ} {G : SimpleGraph (Fin n)}
    (hreg : ∀ v : Fin n, (G.neighborSet v).ncard = 2)
    {v u₁ u₂ : Fin n} (h1 : G.Adj v u₁) (h2 : G.Adj v u₂) (hne : u₁ ≠ u₂) :
    G.neighborSet v = {u₁, u₂} := by
  have hsub : ({u₁, u₂} : Set (Fin n)) ⊆ G.neighborSet v := by
    intro w hw
    rcases hw with rfl | rfl
    · exact h1
    · exact h2
  exact (Set.eq_of_subset_of_ncard_le hsub
    (by rw [Set.ncard_pair hne, hreg v]) (Set.toFinite _)).symm

private lemma two_regular_exists_other_neighbor {n : ℕ} {G : SimpleGraph (Fin n)}
    (hreg : ∀ v : Fin n, (G.neighborSet v).ncard = 2)
    (v u : Fin n) : ∃ w : Fin n, G.Adj v w ∧ w ≠ u := by
  by_contra h
  push Not at h
  have hsub : G.neighborSet v ⊆ {u} := by
    intro w hw
    exact h w hw
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hreg v, Set.ncard_singleton] at hle
  omega

private lemma connected_two_regular_iso_stdCycle {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (hreg : ∀ v : Fin n, (G.neighborSet v).ncard = 2) :
    3 ≤ n ∧ Nonempty (G ≃g stdCycle n) := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨v₁, hv01, _⟩ := two_regular_exists_other_neighbor hreg v₀ v₀
  let next : Fin n → Fin n → Fin n := fun v u =>
    (two_regular_exists_other_neighbor hreg v u).choose
  have hnext_adj : ∀ v u : Fin n, G.Adj v (next v u) :=
    fun v u => (two_regular_exists_other_neighbor hreg v u).choose_spec.1
  have hnext_ne : ∀ v u : Fin n, next v u ≠ u :=
    fun v u => (two_regular_exists_other_neighbor hreg v u).choose_spec.2
  let pair : ℕ → Fin n × Fin n := fun k =>
    Nat.rec (v₀, v₁) (fun _ p => (p.2, next p.2 p.1)) k
  let f : ℕ → Fin n := fun k => (pair k).1
  have hpair_snd : ∀ k : ℕ, (pair k).2 = f (k + 1) := fun _ => rfl
  have hf_adj : ∀ k : ℕ, G.Adj (f k) (f (k + 1)) := by
    intro k
    induction k with
    | zero => exact hv01
    | succ m _ => exact hnext_adj (pair m).2 (pair m).1
  have hf_ne_two : ∀ k : ℕ, f (k + 2) ≠ f k := by
    intro k
    exact hnext_ne (pair k).2 (pair k).1
  have hex_rep : ∃ k : ℕ, 0 < k ∧ ∃ i : ℕ, i < k ∧ f i = f k := by
    have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
    obtain ⟨x, y, hxy, hfeq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun a : Fin (n + 1) => f a.val) hcard
    rcases lt_or_gt_of_ne (fun h => hxy (Fin.ext h)) with hlt | hgt
    · exact ⟨y.val, by omega, x.val, hlt, hfeq⟩
    · exact ⟨x.val, by omega, y.val, hgt, hfeq.symm⟩
  let p : ℕ := Nat.find hex_rep
  have hp_spec : 0 < p ∧ ∃ i : ℕ, i < p ∧ f i = f p := Nat.find_spec hex_rep
  have hp_pos : 0 < p := hp_spec.1
  have hp_inj : ∀ a b : ℕ, a < b → b < p → f a ≠ f b := by
    intro a b hab hbp heq
    have hmin := Nat.find_min hex_rep hbp
    exact hmin ⟨by omega, a, hab, heq⟩
  have hfp0 : f p = f 0 := by
    obtain ⟨i, hip, hfip⟩ := hp_spec.2
    by_cases hi0 : i = 0
    · rw [← hi0]; exact hfip.symm
    · exfalso
      have h1 : G.Adj (f i) (f (i - 1)) := by
        have := (G.adj_comm _ _).mp (hf_adj (i - 1))
        rwa [show i - 1 + 1 = i by omega] at this
      have h2 : G.Adj (f i) (f (i + 1)) := hf_adj i
      have h3 : G.Adj (f i) (f (p - 1)) := by
        rw [hfip]
        have := (G.adj_comm _ _).mp (hf_adj (p - 1))
        rwa [show p - 1 + 1 = p by omega] at this
      have hne12 : f (i - 1) ≠ f (i + 1) := by
        have := hf_ne_two (i - 1)
        rw [show i - 1 + 2 = i + 1 by omega] at this
        exact this.symm
      have hpair_eq := two_regular_neighborSet_eq_pair hreg h1 h2 hne12
      have hmem : f (p - 1) ∈ ({f (i - 1), f (i + 1)} : Set (Fin n)) := by
        rw [← hpair_eq]
        exact h3
      rcases hmem with heq1 | heq2
      · exact hp_inj (i - 1) (p - 1) (by omega) (by omega) heq1.symm
      · by_cases hpi : i + 1 = p - 1
        · have : f (i + 2) = f i := by
            rw [show i + 2 = p by omega]
            exact hfip.symm
          exact hf_ne_two i this
        · by_cases hpi' : i + 1 = p
          · exact G.ne_of_adj h2 (by rw [hpi', hfip])
          · exact hp_inj (i + 1) (p - 1) (by omega) (by omega) heq2.symm
  have hp3 : 3 ≤ p := by
    have hp1 : p ≠ 1 := by
      intro h1
      rw [h1] at hfp0
      exact G.ne_of_adj (hf_adj 0) hfp0.symm
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hfp0
      exact hf_ne_two 0 hfp0
    omega
  have hf_adj_mod : ∀ k : ℕ, k < p → G.Adj (f k) (f ((k + 1) % p)) := by
    intro k hk
    by_cases hk1 : k + 1 < p
    · rw [Nat.mod_eq_of_lt hk1]
      exact hf_adj k
    · have heq : k + 1 = p := by omega
      rw [heq, Nat.mod_self, ← hfp0, ← heq]
      exact hf_adj k
  have hf_nb : ∀ k : ℕ, k < p →
      G.neighborSet (f k) = {f ((k + 1) % p), f ((k + p - 1) % p)} := by
    intro k hk
    have h1 : G.Adj (f k) (f ((k + 1) % p)) := hf_adj_mod k hk
    have h2 : G.Adj (f k) (f ((k + p - 1) % p)) := by
      have hprev := hf_adj_mod ((k + p - 1) % p) (Nat.mod_lt _ (by omega))
      have hmod : ((k + p - 1) % p + 1) % p = k := by
        rw [mod_succ_eq (Nat.mod_lt _ (by omega)), mod_pred_eq hk]
        split_ifs <;> omega
      rw [hmod] at hprev
      exact (G.adj_comm _ _).mp hprev
    have hne : f ((k + 1) % p) ≠ f ((k + p - 1) % p) := by
      have hm1 : (k + 1) % p < p := Nat.mod_lt _ (by omega)
      have hm2 : (k + p - 1) % p < p := Nat.mod_lt _ (by omega)
      have hne_val : (k + 1) % p ≠ (k + p - 1) % p := by
        rw [mod_succ_eq hk, mod_pred_eq hk]
        split_ifs <;> omega
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hp_inj _ _ hlt hm2
      · exact (hp_inj _ _ hgt hm1).symm
    exact two_regular_neighborSet_eq_pair hreg h1 h2 hne
  have hsurj : ∀ v : Fin n, ∃ k : ℕ, k < p ∧ f k = v := by
    intro v
    obtain ⟨w⟩ := hconn.preconnected (f 0) v
    have hwalk : ∀ {a b : Fin n}, G.Walk a b →
        (∃ k < p, f k = a) → ∃ k < p, f k = b := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        rintro ⟨k, hkp, rfl⟩
        apply ih
        have hy : y ∈ G.neighborSet (f k) := hxy
        rw [hf_nb k hkp] at hy
        rcases hy with rfl | rfl
        · exact ⟨(k + 1) % p, Nat.mod_lt _ (by omega), rfl⟩
        · exact ⟨(k + p - 1) % p, Nat.mod_lt _ (by omega), rfl⟩
    exact hwalk w ⟨0, by omega, rfl⟩
  have hbij : Function.Bijective (fun k : Fin p => f k.val) := by
    constructor
    · intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact hp_inj a.val b.val hlt b.isLt hab
      · exact hp_inj b.val a.val hgt a.isLt hab.symm
    · intro v
      obtain ⟨k, hkp, rfl⟩ := hsurj v
      exact ⟨⟨k, hkp⟩, rfl⟩
  have hpn : p = n := by
    have hc := Fintype.card_of_bijective hbij
    simpa using hc
  have hn3 : 3 ≤ n := by omega
  have hbij_n : Function.Bijective (fun k : Fin n => f k.val) := by
    constructor
    · intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact hp_inj a.val b.val hlt (by omega) hab
      · exact hp_inj b.val a.val hgt (by omega) hab.symm
    · intro v
      obtain ⟨k, hkp, rfl⟩ := hsurj v
      exact ⟨⟨k, by omega⟩, rfl⟩
  let e : Fin n ≃ Fin n := Equiv.ofBijective (fun k : Fin n => f k.val) hbij_n
  refine ⟨hn3, ⟨{
    toEquiv := e.symm
    map_rel_iff' := by
      intro a b
      suffices h : ∀ i j : Fin n, (stdCycle n).Adj i j ↔ G.Adj (e i) (e j) by
        have := h (e.symm a) (e.symm b)
        simpa using this
      intro i j
      change (i ≠ j ∧ ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val)) ↔
        G.Adj (f i.val) (f j.val)
      have hmem : G.Adj (f i.val) (f j.val) ↔
          f j.val = f ((i.val + 1) % n) ∨ f j.val = f ((i.val + n - 1) % n) := by
        change f j.val ∈ G.neighborSet (f i.val) ↔ _
        have hnbi := hf_nb i.val (by omega)
        rw [hpn] at hnbi
        rw [hnbi]
        rfl
      rw [hmem]
      have his := mod_succ_eq i.isLt
      have hjs := mod_succ_eq j.isLt
      have hip := mod_pred_eq i.isLt
      constructor
      · rintro ⟨_, h1 | h2⟩
        · left; rw [h1]
        · right; congr 1; rw [hjs] at h2; rw [hip]; split_ifs at h2 ⊢ <;> omega
      · rintro (h1 | h2)
        · have hj : j.val = (i.val + 1) % n := by
            have := e.injective (a₁ := j) (a₂ := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) h1
            exact congrArg Fin.val this
          refine ⟨fun hij => by have := congrArg Fin.val hij; rw [his] at hj; split_ifs at hj <;> omega,
            Or.inl hj.symm⟩
        · have hj : j.val = (i.val + n - 1) % n := by
            have := e.injective (a₁ := j) (a₂ := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩) h2
            exact congrArg Fin.val this
          rw [hip] at hj
          refine ⟨fun hij => by have := congrArg Fin.val hij; split_ifs at hj <;> omega,
            Or.inr (by rw [hjs]; split_ifs at hj ⊢ <;> omega)⟩ }⟩⟩

private lemma antimagic_of_two_regular {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (hreg : ∀ v : Fin n, (G.neighborSet v).ncard = 2) :
    Antimagic G := by
  obtain ⟨hn3, ⟨iso⟩⟩ := connected_two_regular_iso_stdCycle G hconn hreg
  exact antimagic_of_iso iso (antimagic_stdCycle hn3)

/-! ### Section 6: Family 5 — Complete bipartite graphs `K_{a, b}` (`1 ≤ a, 1 ≤ b, a + b ≥ 3`) -/

private def stdBip (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj x y := x.isLeft ≠ y.isLeft
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private def bipLabel {a b : ℕ} (M : Fin a → Fin b → ℕ) : Sym2 (Fin a ⊕ Fin b) → ℕ :=
  Sym2.lift ⟨fun x y =>
    match x, y with
    | Sum.inl i, Sum.inr j => M i j
    | Sum.inr j, Sum.inl i => M i j
    | _, _ => 0,
    by rintro (i | j) (i' | j') <;> rfl⟩

private lemma bipLabel_inl_inr {a b : ℕ} (M : Fin a → Fin b → ℕ) (i : Fin a) (j : Fin b) :
    bipLabel M s(Sum.inl i, Sum.inr j) = M i j := rfl

private lemma bipLabel_inr_inl {a b : ℕ} (M : Fin a → Fin b → ℕ) (i : Fin a) (j : Fin b) :
    bipLabel M s(Sum.inr j, Sum.inl i) = M i j := rfl

private lemma antimagic_stdBip_of_matrix {a b : ℕ} (M : Fin a → Fin b → ℕ)
    (hbij : Set.BijOn (fun p : Fin a × Fin b => M p.1 p.2) Set.univ (Set.Icc 1 (a * b)))
    (hR : ∀ i₁ i₂ : Fin a, i₁ ≠ i₂ → (∑ j : Fin b, M i₁ j) ≠ (∑ j : Fin b, M i₂ j))
    (hC : ∀ j₁ j₂ : Fin b, j₁ ≠ j₂ → (∑ i : Fin a, M i j₁) ≠ (∑ i : Fin a, M i j₂))
    (hRC : ∀ (i : Fin a) (j : Fin b), (∑ j' : Fin b, M i j') ≠ (∑ i' : Fin a, M i' j)) :
    Antimagic (stdBip a b) := by
  classical
  have hbij_edge : Set.BijOn (bipLabel M) (stdBip a b).edgeSet (Set.Icc 1 (a * b)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases x with i | j <;> rcases y with i' | j'
        · exact absurd rfl he
        · exact hbij.mapsTo (Set.mem_univ (i, j'))
        · exact hbij.mapsTo (Set.mem_univ (i', j))
        · exact absurd rfl he
    · intro e₁ he₁ e₂ he₂ heq
      induction e₁ using Sym2.ind with
      | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with
        | _ x₂ y₂ =>
          rw [SimpleGraph.mem_edgeSet] at he₁ he₂
          rcases x₁ with i₁ | j₁ <;> rcases y₁ with i₁' | j₁'
          · exact absurd rfl he₁
          · rcases x₂ with i₂ | j₂ <;> rcases y₂ with i₂' | j₂'
            · exact absurd rfl he₂
            · have hp := hbij.injOn (Set.mem_univ (i₁, j₁')) (Set.mem_univ (i₂, j₂')) heq
              cases hp; rfl
            · have hp := hbij.injOn (Set.mem_univ (i₁, j₁')) (Set.mem_univ (i₂', j₂)) heq
              cases hp; exact Sym2.eq_swap
            · exact absurd rfl he₂
          · rcases x₂ with i₂ | j₂ <;> rcases y₂ with i₂' | j₂'
            · exact absurd rfl he₂
            · have hp := hbij.injOn (Set.mem_univ (i₁', j₁)) (Set.mem_univ (i₂, j₂')) heq
              cases hp; exact Sym2.eq_swap
            · have hp := hbij.injOn (Set.mem_univ (i₁', j₁)) (Set.mem_univ (i₂', j₂)) heq
              cases hp; rfl
            · exact absurd rfl he₂
          · exact absurd rfl he₁
    · intro y hy
      obtain ⟨⟨i, j⟩, _, rfl⟩ := hbij.surjOn hy
      exact ⟨s(Sum.inl i, Sum.inr j), by simp [SimpleGraph.mem_edgeSet, stdBip], rfl⟩
  refine ⟨bipLabel M, bijOn_edgeSet_of_bijOn_Icc _ _ _ hbij_edge, ?_⟩
  have hsum_inl : ∀ i : Fin a,
      (∑ x ∈ (stdBip a b).neighborFinset (Sum.inl i), bipLabel M s(Sum.inl i, x)) =
        ∑ j : Fin b, M i j := by
    intro i
    refine Finset.sum_bij (fun x hx => by
      rw [SimpleGraph.mem_neighborFinset] at hx
      exact match x, hx with
        | Sum.inr j, _ => j
        | Sum.inl _, h => absurd rfl h) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · rintro (i₁ | j₁) hx₁ (i₂ | j₂) hx₂ h
      · exact absurd rfl ((SimpleGraph.mem_neighborFinset ..).mp hx₁)
      · exact absurd rfl ((SimpleGraph.mem_neighborFinset ..).mp hx₁)
      · exact absurd rfl ((SimpleGraph.mem_neighborFinset ..).mp hx₂)
      · exact congrArg Sum.inr h
    · intro j _
      refine ⟨Sum.inr j, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      simp [stdBip]
    · rintro (i' | j') hx
      · exact absurd rfl ((SimpleGraph.mem_neighborFinset ..).mp hx)
      · rfl
  have hsum_inr : ∀ j : Fin b,
      (∑ x ∈ (stdBip a b).neighborFinset (Sum.inr j), bipLabel M s(Sum.inr j, x)) =
        ∑ i : Fin a, M i j := by
    intro j
    refine Finset.sum_bij (fun x hx => by
      rw [SimpleGraph.mem_neighborFinset] at hx
      exact match x, hx with
        | Sum.inl i, _ => i
        | Sum.inr _, h => absurd rfl h) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · rintro (i₁ | j₁) hx₁ (i₂ | j₂) hx₂ h
      · exact congrArg Sum.inl h
      · exact absurd rfl ((SimpleGraph.mem_neighborFinset ..).mp hx₂)
      · exact absurd rfl ((SimpleGraph.mem_neighborFinset ..).mp hx₁)
      · exact absurd rfl ((SimpleGraph.mem_neighborFinset ..).mp hx₁)
    · intro i _
      refine ⟨Sum.inl i, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      simp [stdBip]
    · rintro (i' | j') hx
      · rfl
      · exact absurd rfl ((SimpleGraph.mem_neighborFinset ..).mp hx)
  rintro (i₁ | j₁) (i₂ | j₂) huv
  · rw [sum_incidenceFinset_eq_sum_neighborFinset, sum_incidenceFinset_eq_sum_neighborFinset,
      hsum_inl, hsum_inl]
    exact hR i₁ i₂ (fun h => huv (congrArg Sum.inl h))
  · rw [sum_incidenceFinset_eq_sum_neighborFinset, sum_incidenceFinset_eq_sum_neighborFinset,
      hsum_inl, hsum_inr]
    exact hRC i₁ j₂
  · rw [sum_incidenceFinset_eq_sum_neighborFinset, sum_incidenceFinset_eq_sum_neighborFinset,
      hsum_inr, hsum_inl]
    exact (hRC i₂ j₁).symm
  · rw [sum_incidenceFinset_eq_sum_neighborFinset, sum_incidenceFinset_eq_sum_neighborFinset,
      hsum_inr, hsum_inr]
    exact hC j₁ j₂ (fun h => huv (congrArg Sum.inr h))

private lemma rowMajor_bijOn (a b : ℕ) :
    Set.BijOn (fun p : Fin a × Fin b => p.1.val * b + p.2.val + 1) Set.univ (Set.Icc 1 (a * b)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ _
    rw [Set.mem_Icc]
    dsimp only
    refine ⟨by omega, ?_⟩
    have hi : i.val + 1 ≤ a := i.isLt
    have hj : j.val + 1 ≤ b := j.isLt
    calc i.val * b + j.val + 1 ≤ i.val * b + b := by omega
      _ = (i.val + 1) * b := by ring
      _ ≤ a * b := Nat.mul_le_mul_right b hi
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    dsimp only at heq
    have h1 : i₁.val * b + j₁.val = i₂.val * b + j₂.val := by omega
    have hb : 0 < b := Nat.pos_of_ne_zero (by intro hb0; subst hb0; exact Fin.elim0 j₁)
    have hi : i₁.val = i₂.val := by
      have h1' : b * i₁.val + j₁.val = b * i₂.val + j₂.val := by linarith
      have hd := congrArg (· / b) h1'
      rw [Nat.mul_add_div hb, Nat.mul_add_div hb, Nat.div_eq_of_lt j₁.isLt,
        Nat.div_eq_of_lt j₂.isLt] at hd
      omega
    have hj : j₁.val = j₂.val := by rw [hi] at h1; omega
    exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  · intro x hx
    rw [Set.mem_Icc] at hx
    have hab : 0 < a * b := by omega
    have hb : 0 < b := Nat.pos_of_mul_pos_left hab
    have hq : (x - 1) / b < a := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hr : (x - 1) % b < b := Nat.mod_lt _ hb
    refine ⟨(⟨(x - 1) / b, hq⟩, ⟨(x - 1) % b, hr⟩), Set.mem_univ _, ?_⟩
    dsimp only
    have hdiv := Nat.div_add_mod (x - 1) b
    rw [Nat.mul_comm] at hdiv
    omega

private lemma colMajor_bijOn (a b : ℕ) :
    Set.BijOn (fun p : Fin a × Fin b => p.2.val * a + p.1.val + 1) Set.univ (Set.Icc 1 (a * b)) := by
  have hrm := rowMajor_bijOn b a
  rw [Nat.mul_comm] at hrm
  exact hrm.comp (equiv_bijOn_univ (Equiv.prodComm (Fin a) (Fin b)))

private lemma pairingColMajor_bijOn (a b : ℕ) (flip : Fin a → Prop) [DecidablePred flip] :
    Set.BijOn
      (fun p : Fin a × Fin b =>
        (if flip p.1 then b - 1 - p.2.val else p.2.val) * a + p.1.val + 1)
      Set.univ (Set.Icc 1 (a * b)) := by
  let σ : Equiv.Perm (Fin a × Fin b) :=
    { toFun := fun p =>
        (p.1, if flip p.1 then ⟨b - 1 - p.2.val, by omega⟩ else p.2)
      invFun := fun p =>
        (p.1, if flip p.1 then ⟨b - 1 - p.2.val, by omega⟩ else p.2)
      left_inv := by
        rintro ⟨i, j⟩
        dsimp only
        by_cases h : flip i
        · rw [if_pos h, if_pos h]
          exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
        · rw [if_neg h, if_neg h]
      right_inv := by
        rintro ⟨i, j⟩
        dsimp only
        by_cases h : flip i
        · rw [if_pos h, if_pos h]
          exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
        · rw [if_neg h, if_neg h] }
  have hcomp := (colMajor_bijOn a b).comp (equiv_bijOn_univ σ)
  refine hcomp.congr ?_
  rintro ⟨i, j⟩ _
  dsimp only [Function.comp, σ]
  by_cases h : flip i <;> simp [h]

private lemma pairingColMajor_rowSum (a b : ℕ) (flip : Fin a → Prop) [DecidablePred flip] (i : Fin a) :
    ∑ j : Fin b, ((if flip i then b - 1 - j.val else j.val) * a + i.val + 1) =
      a * (b * (b - 1) / 2) + b * (i.val + 1) := by
  have hsum_c : ∑ j : Fin b, (if flip i then b - 1 - j.val else j.val) = b * (b - 1) / 2 := by
    by_cases h : flip i
    · simp only [if_pos h]
      have hrev : ∑ j : Fin b, (b - 1 - j.val) = ∑ j : Fin b, j.val := by
        refine Finset.sum_bij (fun j _ => ⟨b - 1 - j.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ heq
          have := congrArg Fin.val heq
          dsimp at this
          exact Fin.ext (by omega)
        · intro j _
          exact ⟨⟨b - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro _ _; rfl
      rw [hrev, sum_fin_val]
    · simp only [if_neg h]
      exact sum_fin_val b
  calc ∑ j : Fin b, ((if flip i then b - 1 - j.val else j.val) * a + i.val + 1)
      = (∑ j : Fin b, (if flip i then b - 1 - j.val else j.val) * a) +
          ∑ _j : Fin b, (i.val + 1) := by
        simp only [Nat.add_assoc, Finset.sum_add_distrib]
    _ = (∑ j : Fin b, (if flip i then b - 1 - j.val else j.val)) * a + b * (i.val + 1) := by
        rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = a * (b * (b - 1) / 2) + b * (i.val + 1) := by
        rw [hsum_c, Nat.mul_comm]

private lemma rowMajor_rowSum (a b : ℕ) (i : Fin a) :
    ∑ j : Fin b, (i.val * b + j.val + 1) = i.val * b * b + b * (b + 1) / 2 := by
  calc ∑ j : Fin b, (i.val * b + j.val + 1)
      = (∑ _j : Fin b, i.val * b) + ∑ j : Fin b, (j.val + 1) := by
        simp only [Nat.add_assoc, Finset.sum_add_distrib]
    _ = i.val * b * b + b * (b + 1) / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sum_fin_val_succ]
        ring

private lemma rowMajor_colSum (a b : ℕ) (j : Fin b) :
    ∑ i : Fin a, (i.val * b + j.val + 1) = b * (a * (a - 1) / 2) + a * (j.val + 1) := by
  calc ∑ i : Fin a, (i.val * b + j.val + 1)
      = (∑ i : Fin a, i.val * b) + ∑ _i : Fin a, (j.val + 1) := by
        simp only [Nat.add_assoc, Finset.sum_add_distrib]
    _ = b * (a * (a - 1) / 2) + a * (j.val + 1) := by
        rw [← Finset.sum_mul, sum_fin_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Nat.mul_comm (a * (a - 1) / 2) b]

/-! #### Subcase 5.1: Stars `K_{1, b}` (`b ≥ 2`) -/

private lemma antimagic_stdBip_star {b : ℕ} (hb : 2 ≤ b) : Antimagic (stdBip 1 b) := by
  refine antimagic_stdBip_of_matrix (fun i j => i.val * b + j.val + 1)
    (rowMajor_bijOn 1 b) ?_ ?_ ?_
  · intro i₁ i₂ hne
    exact absurd (Subsingleton.elim i₁ i₂) hne
  · intro j₁ j₂ hne
    rw [rowMajor_colSum, rowMajor_colSum]
    intro heq
    exact hne (Fin.ext (by omega))
  · intro i j
    rw [rowMajor_rowSum, rowMajor_colSum]
    have hi0 : i.val = 0 := Subsingleton.elim i 0 ▸ rfl
    rw [hi0]
    have h2 := two_mul_tri (b + 1)
    have h2' : 2 * (b * (b + 1) / 2) = b * (b + 1) := by
      have : (b + 1) * (b + 1 - 1) = b * (b + 1) := by simp [Nat.mul_comm]
      rwa [this] at h2
    have hj : j.val < b := j.isLt
    intro heq
    have : 2 * (b * (b + 1) / 2) = 2 * (j.val + 1) := by omega
    rw [h2'] at this
    nlinarith

/-! #### Subcase 5.2: Square even `K_{2(k+1), 2(k+1)}` -/

private lemma antimagic_stdBip_sq_even (k : ℕ) :
    Antimagic (stdBip (2 * (k + 1)) (2 * (k + 1))) := by
  set m : ℕ := k + 1
  set a : ℕ := 2 * m
  have ha_pos : 0 < a := by omega
  have htri_p : a * (a + 1) / 2 = m * (2 * m + 1) := by
    have h : a * (a + 1) = 2 * (m * (2 * m + 1)) := by change (2 * m) * (2 * m + 1) = _; ring
    rw [h, Nat.mul_div_cancel_left _ (by omega)]
  have htri_m : a * (a - 1) / 2 = m * (2 * m - 1) := by
    have h : a * (a - 1) = 2 * (m * (2 * m - 1)) := by
      have : a = 2 * m := rfl
      rw [this, Nat.mul_assoc]
    rw [h, Nat.mul_div_cancel_left _ (by omega)]
  refine antimagic_stdBip_of_matrix (fun i j => i.val * a + j.val + 1)
    (rowMajor_bijOn a a) ?_ ?_ ?_
  · intro i₁ i₂ hne
    rw [rowMajor_rowSum, rowMajor_rowSum]
    intro heq
    have : i₁.val * a * a = i₂.val * a * a := by omega
    have h1 : i₁.val * (a * a) = i₂.val * (a * a) := by linarith
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha_pos ha_pos) h1))
  · intro j₁ j₂ hne
    rw [rowMajor_colSum, rowMajor_colSum]
    intro heq
    have : a * (j₁.val + 1) = a * (j₂.val + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left ha_pos this
    exact hne (Fin.ext (by omega))
  · intro i j
    rw [rowMajor_rowSum, rowMajor_colSum, htri_p, htri_m]
    have hsub : 2 * m - 1 = 2 * k + 1 := by omega
    rw [hsub]
    have hj : j.val ≤ 2 * k + 1 := by omega
    by_cases hi : i.val ≤ k
    · intro heq
      dsimp only [a, m] at heq
      have hle : i.val * (2 * (k + 1)) * (2 * (k + 1)) ≤
          k * (2 * (k + 1)) * (2 * (k + 1)) := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        exact hi
      nlinarith
    · have hi' : k + 1 ≤ i.val := by omega
      intro heq
      dsimp only [a, m] at heq
      have hge : (k + 1) * (2 * (k + 1)) * (2 * (k + 1)) ≤
          i.val * (2 * (k + 1)) * (2 * (k + 1)) := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        exact hi'
      nlinarith

/-! #### Subcase 5.3: Square odd `K_{2k+3, 2k+3}` -/

private lemma antimagic_stdBip_sq_odd (k : ℕ) :
    Antimagic (stdBip (2 * k + 3) (2 * k + 3)) := by
  set a : ℕ := 2 * k + 3
  let p₁ : Fin a × Fin a := (⟨k + 1, by omega⟩, ⟨2 * k + 2, by omega⟩)
  let p₂ : Fin a × Fin a := (⟨k + 2, by omega⟩, ⟨0, by omega⟩)
  let sw : Equiv.Perm (Fin a × Fin a) := Equiv.swap p₁ p₂
  let M₀ : Fin a → Fin a → ℕ := fun i j => i.val * a + j.val + 1
  let M : Fin a → Fin a → ℕ := fun i j => M₀ (sw (i, j)).1 (sw (i, j)).2
  have hbij : Set.BijOn (fun p : Fin a × Fin a => M p.1 p.2) Set.univ (Set.Icc 1 (a * a)) :=
    (rowMajor_bijOn a a).comp (equiv_bijOn_univ sw)
  have hp1_val : M₀ p₁.1 p₁.2 = (k + 2) * a := by
    dsimp only [M₀, p₁, a]; ring
  have hp2_val : M₀ p₂.1 p₂.2 = (k + 2) * a + 1 := rfl
  have htri_p : a * (a + 1) / 2 = a * (k + 2) := by
    have h : a * (a + 1) = 2 * (a * (k + 2)) := by
      have : a + 1 = 2 * (k + 2) := by omega
      rw [this]; ring
    rw [h, Nat.mul_div_cancel_left _ (by omega)]
  have htri_m : a * (a - 1) / 2 = a * (k + 1) := by
    have h : a * (a - 1) = 2 * (a * (k + 1)) := by
      have : a - 1 = 2 * (k + 1) := by omega
      rw [this]; ring
    rw [h, Nat.mul_div_cancel_left _ (by omega)]
  have hM_eq : ∀ i j : Fin a, M i j =
      if i.val = k + 1 ∧ j.val = 2 * k + 2 then M₀ i j + 1
      else if i.val = k + 2 ∧ j.val = 0 then M₀ i j - 1
      else M₀ i j := by
    intro i j
    dsimp only [M, sw]
    by_cases h1 : (i, j) = p₁
    · have hi : i = p₁.1 := congrArg Prod.fst h1
      have hj : j = p₁.2 := congrArg Prod.snd h1
      subst hi; subst hj
      rw [Equiv.swap_apply_left, hp2_val, hp1_val]
      simp [p₁]
    · by_cases h2 : (i, j) = p₂
      · have hi : i = p₂.1 := congrArg Prod.fst h2
        have hj : j = p₂.2 := congrArg Prod.snd h2
        subst hi; subst hj
        rw [Equiv.swap_apply_right, hp1_val, hp2_val]
        have hne1 : ¬ (p₂.1.val = k + 1 ∧ p₂.2.val = 2 * k + 2) := by dsimp [p₂]; omega
        rw [if_neg hne1, if_pos ⟨rfl, rfl⟩]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hne1 : ¬ (i.val = k + 1 ∧ j.val = 2 * k + 2) := by
          rintro ⟨hi, hj⟩; exact h1 (Prod.ext (Fin.ext hi) (Fin.ext hj))
        have hne2 : ¬ (i.val = k + 2 ∧ j.val = 0) := by
          rintro ⟨hi, hj⟩; exact h2 (Prod.ext (Fin.ext hi) (Fin.ext hj))
        rw [if_neg hne1, if_neg hne2]
  have hR_sum : ∀ i : Fin a,
      (∑ j : Fin a, M i j) =
        if i.val = k + 1 then a * (i.val * a + k + 2) + 1
        else if i.val = k + 2 then a * (i.val * a + k + 2) - 1
        else a * (i.val * a + k + 2) := by
    intro i
    have hR0 : ∑ j : Fin a, M₀ i j = a * (i.val * a + k + 2) := by
      rw [rowMajor_rowSum, htri_p]; ring
    by_cases hi1 : i.val = k + 1
    · let j0 : Fin a := ⟨2 * k + 2, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at hR0 ⊢
      have hrest : ∑ j ∈ Finset.univ.erase j0, M i j = ∑ j ∈ Finset.univ.erase j0, M₀ i j := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hne : j.val ≠ 2 * k + 2 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        rw [hM_eq]; rw [if_neg (by omega), if_neg (by omega)]
      rw [hrest, hM_eq, if_pos ⟨hi1, rfl⟩, if_pos hi1]
      omega
    · by_cases hi2 : i.val = k + 2
      · let j0 : Fin a := ⟨0, by omega⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at hR0 ⊢
        have hrest : ∑ j ∈ Finset.univ.erase j0, M i j = ∑ j ∈ Finset.univ.erase j0, M₀ i j := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hne : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          rw [hM_eq]; rw [if_neg (by omega), if_neg (by omega)]
        have hm0_pos : 1 ≤ M₀ i j0 := by dsimp [M₀]; omega
        rw [hrest, hM_eq, if_neg (by omega), if_pos ⟨hi2, rfl⟩, if_neg hi1, if_pos hi2]
        omega
      · have hall : ∑ j : Fin a, M i j = ∑ j : Fin a, M₀ i j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hM_eq, if_neg (by omega), if_neg (by omega)]
        rw [hall, hR0, if_neg hi1, if_neg hi2]
  have hC_sum : ∀ j : Fin a,
      (∑ i : Fin a, M i j) =
        if j.val = 0 then a * ((k + 1) * a + 1) - 1
        else if j.val = 2 * k + 2 then a * ((k + 1) * a + 2 * k + 3) + 1
        else a * ((k + 1) * a + j.val + 1) := by
    intro j
    have hC0 : ∑ i : Fin a, M₀ i j = a * ((k + 1) * a + j.val + 1) := by
      rw [rowMajor_colSum, htri_m]; ring
    by_cases hj0 : j.val = 0
    · let i0 : Fin a := ⟨k + 2, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hC0 ⊢
      have hrest : ∑ i ∈ Finset.univ.erase i0, M i j = ∑ i ∈ Finset.univ.erase i0, M₀ i j := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hne : i.val ≠ k + 2 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        rw [hM_eq, if_neg (by omega), if_neg (by omega)]
      have hm0_pos : 1 ≤ M₀ i0 j := by dsimp [M₀]; omega
      rw [hrest, hM_eq, if_neg (by dsimp [i0]; omega), if_pos ⟨rfl, hj0⟩, if_pos hj0]
      rw [hj0] at hC0
      simp only [Nat.add_zero] at hC0
      omega
    · by_cases hjlast : j.val = 2 * k + 2
      · let i0 : Fin a := ⟨k + 1, by omega⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hC0 ⊢
        have hrest : ∑ i ∈ Finset.univ.erase i0, M i j = ∑ i ∈ Finset.univ.erase i0, M₀ i j := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hne : i.val ≠ k + 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          rw [hM_eq, if_neg (by omega), if_neg (by omega)]
        rw [hrest, hM_eq, if_pos ⟨rfl, hjlast⟩, if_neg hj0, if_pos hjlast]
        rw [hjlast, show (k + 1) * a + (2 * k + 2) + 1 = (k + 1) * a + 2 * k + 3 by omega] at hC0
        omega
      · have hall : ∑ i : Fin a, M i j = ∑ i : Fin a, M₀ i j := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hM_eq, if_neg (by omega), if_neg (by omega)]
        rw [hall, hC0, if_neg hj0, if_neg hjlast]
  have ha3 : 3 ≤ a := by omega
  have hpos_C0 : 1 ≤ a * ((k + 1) * a + 1) := Nat.mul_pos (by omega) (by omega)
  have hpos_R : ∀ x : ℕ, 1 ≤ a * (x * a + k + 2) := fun _ => Nat.mul_pos (by omega) (by omega)
  refine antimagic_stdBip_of_matrix M hbij ?_ ?_ ?_
  · intro i₁ i₂ hne
    rw [hR_sum i₁, hR_sum i₂]
    have hne' : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
    have hstep : ∀ x y : ℕ, x < y → a * (x * a + k + 2) + 2 < a * (y * a + k + 2) := by
      intro x y hxy
      have h1 : x * a + k + 2 + a ≤ y * a + k + 2 := by nlinarith
      have h2 := Nat.mul_le_mul_left a h1
      nlinarith
    intro heq
    have hs1 := hpos_R i₁.val
    have hs2 := hpos_R i₂.val
    split_ifs at heq
    all_goals try exact hne' (by omega)
    all_goals rcases lt_or_gt_of_ne hne' with hlt | hgt
    all_goals first
      | (have := hstep i₁.val i₂.val hlt; omega)
      | (have := hstep i₂.val i₁.val hgt; omega)
  · intro j₁ j₂ hne
    rw [hC_sum j₁, hC_sum j₂]
    have hne' : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    have hstep : ∀ x y : ℕ, x < y →
        a * ((k + 1) * a + x + 1) + 2 < a * ((k + 1) * a + y + 1) := by
      intro x y hxy
      have h1 : (k + 1) * a + x + 1 + 1 ≤ (k + 1) * a + y + 1 := by omega
      have h2 := Nat.mul_le_mul_left a h1
      nlinarith
    have hlast_eq : (k + 1) * a + 2 * k + 3 = (k + 1) * a + (2 * k + 2) + 1 := by omega
    have hzero_eq : (k + 1) * a + 1 = (k + 1) * a + 0 + 1 := by omega
    intro heq
    rw [hlast_eq] at heq
    split_ifs at heq
    all_goals try exact hne' (by omega)
    all_goals try rw [hzero_eq] at heq
    all_goals rcases lt_or_gt_of_ne hne' with hlt | hgt
    all_goals first
      | (have := hstep j₁.val j₂.val hlt; omega)
      | (have := hstep j₂.val j₁.val hgt; omega)
      | (have := hstep 0 (2 * k + 2) (by omega); omega)
      | (have := hstep 0 j₂.val (by omega); omega)
      | (have := hstep 0 j₁.val (by omega); omega)
      | (have := hstep j₁.val (2 * k + 2) (by omega); omega)
      | (have := hstep j₂.val (2 * k + 2) (by omega); omega)
  · intro i j
    rw [hR_sum i, hC_sum j]
    have hj_lt : j.val < 2 * k + 3 := j.isLt
    have hC0_lt_Rm : a * ((k + 1) * a + 1) - 1 < a * ((k + 1) * a + k + 2) + 1 := by
      have : a * ((k + 1) * a + 1) ≤ a * ((k + 1) * a + k + 2) :=
        Nat.mul_le_mul_left a (by omega)
      omega
    have hRm_lt_Clast : a * ((k + 1) * a + k + 2) + 1 < a * ((k + 1) * a + 2 * k + 3) + 1 := by
      have : (k + 1) * a + k + 2 < (k + 1) * a + 2 * k + 3 := by omega
      have := Nat.mul_lt_mul_of_pos_left this (by omega : 0 < a)
      omega
    have hClast_lt_Rm1 : a * ((k + 1) * a + 2 * k + 3) + 1 < a * ((k + 2) * a + k + 2) - 1 := by
      have h1 : (k + 1) * a + 2 * k + 3 + (k + 2) = (k + 2) * a + k + 2 := by
        dsimp only [a]; ring
      have h2 : a * ((k + 2) * a + k + 2) = a * ((k + 1) * a + 2 * k + 3) + a * (k + 2) := by
        rw [← h1, Nat.mul_add]
      have h3 : 3 ≤ a * (k + 2) := by nlinarith
      omega
    by_cases hi1 : i.val = k + 1
    · rw [if_pos hi1, hi1]
      split_ifs with hj0 hjlast
      · omega
      · omega
      · intro heq
        have hmod := congrArg (· % a) heq
        rw [Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt (by omega : 1 < a)] at hmod
        omega
    · by_cases hi2 : i.val = k + 2
      · rw [if_neg hi1, if_pos hi2, hi2]
        have hCle : ∀ y ≤ 2 * k + 2, a * ((k + 1) * a + y + 1) ≤ a * ((k + 1) * a + 2 * k + 3) := by
          intro y hy; exact Nat.mul_le_mul_left a (by omega)
        split_ifs
        · have := hCle 0 (by omega); omega
        · omega
        · have := hCle j.val (by omega); omega
      · rw [if_neg hi1, if_neg hi2]
        by_cases hilt : i.val ≤ k
        · have hR_lt_C0 : a * (i.val * a + k + 2) < a * ((k + 1) * a + 1) - 1 := by
            have h1 : i.val * a + k + 2 + 2 ≤ (k + 1) * a + 1 := by
              have hia : i.val * a ≤ k * a := Nat.mul_le_mul_right a hilt
              rw [Nat.add_one_mul]
              dsimp only [a] at hia ⊢
              omega
            have h2 := Nat.mul_le_mul_left a h1
            rw [Nat.mul_add] at h2
            omega
          have hC_ge_C0 : ∀ y : ℕ, a * ((k + 1) * a + 1) ≤ a * ((k + 1) * a + y + 1) := by
            intro y; exact Nat.mul_le_mul_left a (by omega)
          split_ifs
          · omega
          · have := hC_ge_C0 (2 * k + 2); omega
          · have := hC_ge_C0 j.val; omega
        · have hige : k + 3 ≤ i.val := by omega
          have hR_ge : a * ((k + 2) * a + k + 2) ≤ a * (i.val * a + k + 2) := by
            apply Nat.mul_le_mul_left
            have : (k + 2) * a ≤ i.val * a := Nat.mul_le_mul_right a (by omega)
            omega
          have hCle : ∀ y ≤ 2 * k + 2, a * ((k + 1) * a + y + 1) ≤ a * ((k + 1) * a + 2 * k + 3) := by
            intro y hy; exact Nat.mul_le_mul_left a (by omega)
          split_ifs
          · have := hCle 0 (by omega); omega
          · omega
          · have := hCle j.val (by omega); omega

/-! #### Subcase 5.4: Odd `a ≥ 3`, `a < b` -/

private lemma antimagic_stdBip_odd_lt (k b : ℕ) (hb : 2 * k + 3 < b) :
    Antimagic (stdBip (2 * k + 3) b) := by
  set a : ℕ := 2 * k + 3
  set m : ℕ := k + 1
  let flip : Fin a → Prop := fun i => i.val < a - 1 ∧ i.val % 2 = 1
  let M : Fin a → Fin b → ℕ :=
    fun i j => (if flip i then b - 1 - j.val else j.val) * a + i.val + 1
  have hC_sum : ∀ j : Fin b, ∑ i : Fin a, M i j = a * (m * b + j.val + 1) := by
    intro j
    have hc : ∑ i : Fin a, (if flip i then b - 1 - j.val else j.val) = m * (b - 1) + j.val := by
      have ha_eq : a = 2 * m + 1 := by omega
      have hcast : ∑ i : Fin a, (if flip i then b - 1 - j.val else j.val) =
          ∑ i : Fin (2 * m + 1),
            (if i.val < 2 * m ∧ i.val % 2 = 1 then b - 1 - j.val else j.val) := by
        refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro x _; exact ⟨⟨x.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _; simp [flip, show a - 1 = 2 * m by omega]
      rw [hcast, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, false_and, ite_false]
      rw [sum_fin_pairs m (fun t => if t < 2 * m ∧ t % 2 = 1 then b - 1 - j.val else j.val)]
      have hpair : ∀ r : Fin m,
          (if 2 * r.val < 2 * m ∧ (2 * r.val) % 2 = 1 then b - 1 - j.val else j.val) +
          (if 2 * r.val + 1 < 2 * m ∧ (2 * r.val + 1) % 2 = 1 then b - 1 - j.val else j.val) =
            b - 1 := by
        intro r
        have hr : r.val < m := r.isLt
        have h1 : ¬ (2 * r.val < 2 * m ∧ (2 * r.val) % 2 = 1) := by omega
        have h2 : 2 * r.val + 1 < 2 * m ∧ (2 * r.val + 1) % 2 = 1 := by omega
        rw [if_neg h1, if_pos h2]
        omega
      simp only [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have htri_a : a * (a + 1) / 2 = a * (m + 1) := by
      have h : a * (a + 1) = 2 * (a * (m + 1)) := by
        have : a + 1 = 2 * (m + 1) := by omega
        rw [this]; ring
      rw [h, Nat.mul_div_cancel_left _ (by omega)]
    calc ∑ i : Fin a, M i j
        = (∑ i : Fin a, (if flip i then b - 1 - j.val else j.val) * a) +
            ∑ i : Fin a, (i.val + 1) := by
          simp only [M, Nat.add_assoc, Finset.sum_add_distrib]
      _ = (∑ i : Fin a, (if flip i then b - 1 - j.val else j.val)) * a +
            a * (a + 1) / 2 := by
          rw [← Finset.sum_mul, sum_fin_val_succ]
      _ = (m * (b - 1) + j.val) * a + a * (m + 1) := by rw [hc, htri_a]
      _ = a * (m * (b - 1) + m + j.val + 1) := by ring
      _ = a * (m * b + j.val + 1) := by
          have hmb : m * (b - 1) + m = m * b := by
            rw [← Nat.mul_add_one, show b - 1 + 1 = b by omega]
          rw [hmb]
  refine antimagic_stdBip_of_matrix M (pairingColMajor_bijOn a b flip) ?_ ?_ ?_
  · intro i₁ i₂ hne
    dsimp only [M]
    rw [pairingColMajor_rowSum, pairingColMajor_rowSum]
    intro heq
    have : b * (i₁.val + 1) = b * (i₂.val + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) this
    exact hne (Fin.ext (by omega))
  · intro j₁ j₂ hne
    rw [hC_sum, hC_sum]
    intro heq
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) heq
    exact hne (Fin.ext (by omega))
  · intro i j
    rw [hC_sum]
    dsimp only [M]
    rw [pairingColMajor_rowSum]
    have hj : j.val + 1 ≤ b := j.isLt
    by_cases hb2 : a + 2 ≤ b
    · intro heq
      have h2 := congrArg (2 * ·) heq
      have htri := two_mul_tri b
      have hlhs : 2 * (a * (b * (b - 1) / 2) + b * (i.val + 1)) =
          a * (b * (b - 1)) + 2 * b * (i.val + 1) := by
        calc 2 * (a * (b * (b - 1) / 2) + b * (i.val + 1))
            = a * (2 * (b * (b - 1) / 2)) + 2 * b * (i.val + 1) := by ring
          _ = a * (b * (b - 1)) + 2 * b * (i.val + 1) := by rw [htri]
      rw [hlhs] at h2
      have ham : 2 * m + 2 = a + 1 := by omega
      have hle : 2 * (a * (m * b + j.val + 1)) ≤ a * (a + 1) * b := by
        have h1 : 2 * (m * b + j.val + 1) ≤ (a + 1) * b := by
          calc 2 * (m * b + j.val + 1) ≤ 2 * (m * b + b) := by omega
            _ = (2 * m + 2) * b := by ring
            _ = (a + 1) * b := by rw [ham]
        calc 2 * (a * (m * b + j.val + 1)) = a * (2 * (m * b + j.val + 1)) := by ring
          _ ≤ a * ((a + 1) * b) := Nat.mul_le_mul_left a h1
          _ = a * (a + 1) * b := by ring
      have hgt : a * (a + 1) * b ≤ a * (b * (b - 1)) := by
        calc a * (a + 1) * b = a * b * (a + 1) := by ring
          _ ≤ a * b * (b - 1) := Nat.mul_le_mul_left _ (by omega)
          _ = a * (b * (b - 1)) := by ring
      have hpos : 0 < 2 * b * (i.val + 1) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.succ_pos _)
      omega
    · have hbeq : b = a + 1 := by omega
      have htri_b : b * (b - 1) / 2 = (m + 1) * a := by
        have h : b * (b - 1) = 2 * ((m + 1) * a) := by
          have hb1 : b - 1 = a := by omega
          have hb2' : b = 2 * (m + 1) := by omega
          rw [hb1, hb2']; ring
        rw [h, Nat.mul_div_cancel_left _ (by omega)]
      rw [htri_b]
      by_cases hilast : i.val + 1 < a
      · intro heq
        have hrew : a * ((m + 1) * a) + b * (i.val + 1) =
            a * ((m + 1) * a + i.val + 1) + (i.val + 1) := by
          rw [hbeq]; ring
        rw [hrew] at heq
        have hmod := congrArg (· % a) heq
        rw [Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hilast] at hmod
        omega
      · have hieq : i.val + 1 = a := by omega
        rw [hieq]
        intro heq
        have hle : a * (m * b + j.val + 1) ≤ a * ((m + 1) * b) := by
          apply Nat.mul_le_mul_left
          have : m * b + j.val + 1 ≤ m * b + b := by omega
          linarith
        have hgt : a * ((m + 1) * b) < a * ((m + 1) * a) + b * a := by
          rw [hbeq]
          dsimp only [a, m]
          nlinarith
        omega

/-! #### Subcase 5.5: Even `a ≥ 2`, `a < b`, and `(a = 2 ∨ a + 3 ≤ b)` -/

private lemma antimagic_stdBip_even_far (k b : ℕ) (hb : 2 * (k + 1) < b)
    (hcond : k = 0 ∨ 2 * (k + 1) + 3 ≤ b) :
    Antimagic (stdBip (2 * (k + 1)) b) := by
  set m : ℕ := k + 1
  set a : ℕ := 2 * m
  let flip : Fin a → Prop := fun i => i.val < 2 * k ∧ i.val % 2 = 1
  let M : Fin a → Fin b → ℕ :=
    fun i j => (if flip i then b - 1 - j.val else j.val) * a + i.val + 1
  have hR_sum : ∀ i : Fin a, ∑ j : Fin b, M i j = m * (b * (b - 1)) + b * (i.val + 1) := by
    intro i
    dsimp only [M]
    rw [pairingColMajor_rowSum]
    have htri := two_mul_tri b
    have : a * (b * (b - 1) / 2) = m * (2 * (b * (b - 1) / 2)) := by ring
    rw [this, htri]
  have hC_sum : ∀ j : Fin b,
      ∑ i : Fin a, M i j = a * (k * (b - 1) + 2 * j.val) + m * (2 * m + 1) := by
    intro j
    have hc : ∑ i : Fin a, (if flip i then b - 1 - j.val else j.val) =
        k * (b - 1) + 2 * j.val := by
      have hcast : ∑ i : Fin a, (if flip i then b - 1 - j.val else j.val) =
          ∑ i : Fin ((2 * k + 1) + 1),
            (if i.val < 2 * k ∧ i.val % 2 = 1 then b - 1 - j.val else j.val) := by
        refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro x _; exact ⟨⟨x.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _; rfl
      rw [hcast, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hlast1 : ¬ (2 * k + 1 < 2 * k ∧ (2 * k + 1) % 2 = 1) := by omega
      have hlast2 : ¬ (2 * k < 2 * k ∧ (2 * k) % 2 = 1) := by omega
      rw [if_neg hlast1, if_neg hlast2]
      rw [sum_fin_pairs k (fun t => if t < 2 * k ∧ t % 2 = 1 then b - 1 - j.val else j.val)]
      have hpair : ∀ r : Fin k,
          (if 2 * r.val < 2 * k ∧ (2 * r.val) % 2 = 1 then b - 1 - j.val else j.val) +
          (if 2 * r.val + 1 < 2 * k ∧ (2 * r.val + 1) % 2 = 1 then b - 1 - j.val else j.val) =
            b - 1 := by
        intro r
        have hr : r.val < k := r.isLt
        have h1 : ¬ (2 * r.val < 2 * k ∧ (2 * r.val) % 2 = 1) := by omega
        have h2 : 2 * r.val + 1 < 2 * k ∧ (2 * r.val + 1) % 2 = 1 := by omega
        rw [if_neg h1, if_pos h2]
        omega
      simp only [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have htri_a : a * (a + 1) / 2 = m * (2 * m + 1) := by
      have h : a * (a + 1) = 2 * (m * (2 * m + 1)) := by change (2 * m) * (2 * m + 1) = _; ring
      rw [h, Nat.mul_div_cancel_left _ (by omega)]
    calc ∑ i : Fin a, M i j
        = (∑ i : Fin a, (if flip i then b - 1 - j.val else j.val) * a) +
            ∑ i : Fin a, (i.val + 1) := by
          simp only [M, Nat.add_assoc, Finset.sum_add_distrib]
      _ = (∑ i : Fin a, (if flip i then b - 1 - j.val else j.val)) * a +
            a * (a + 1) / 2 := by
          rw [← Finset.sum_mul, sum_fin_val_succ]
      _ = a * (k * (b - 1) + 2 * j.val) + m * (2 * m + 1) := by
          rw [hc, htri_a, Nat.mul_comm _ a]
  refine antimagic_stdBip_of_matrix M (pairingColMajor_bijOn a b flip) ?_ ?_ ?_
  · intro i₁ i₂ hne
    rw [hR_sum, hR_sum]
    intro heq
    have : b * (i₁.val + 1) = b * (i₂.val + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) this
    exact hne (Fin.ext (by omega))
  · intro j₁ j₂ hne
    rw [hC_sum, hC_sum]
    intro heq
    have : a * (k * (b - 1) + 2 * j₁.val) = a * (k * (b - 1) + 2 * j₂.val) := by omega
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) this
    exact hne (Fin.ext (by omega))
  · intro i j
    rw [hR_sum, hC_sum]
    set b' : ℕ := b - 1
    have hb1 : b = b' + 1 := by omega
    have hj : j.val ≤ b' := by omega
    have hbb' : b * b' = (b' + 1) * b' := by rw [hb1]
    have hbi : b * (i.val + 1) = (b' + 1) * (i.val + 1) := by rw [hb1]
    rcases hcond with rfl | hfar
    · by_cases hb3 : b = 3
      · subst hb3
        have hi : i.val < 2 := i.isLt
        dsimp only [a, m, b']
        omega
      · have hb4 : 4 ≤ b := by omega
        intro heq
        dsimp only [a, m] at heq
        rw [hbb', hbi] at heq
        nlinarith
    · intro heq
      have hfar' : 2 * (k + 1) + 2 ≤ b' := by omega
      dsimp only [a, m] at heq
      rw [hbb', hbi] at heq
      have hC_le : 2 * (k + 1) * (k * b' + 2 * j.val) + (k + 1) * (2 * (k + 1) + 1) ≤
          2 * (k + 1) * ((k + 2) * b') + (k + 1) * (2 * k + 3) := by
        have : k * b' + 2 * j.val ≤ (k + 2) * b' := by nlinarith
        have := Nat.mul_le_mul_left (2 * (k + 1)) this
        rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
        omega
      have hR_ge : (k + 1) * ((2 * k + 5) * b') + (b' + 1) ≤
          (k + 1) * ((b' + 1) * b') + (b' + 1) * (i.val + 1) := by
        have h1 : (2 * k + 5) * b' ≤ (b' + 1) * b' := Nat.mul_le_mul_right b' (by omega)
        have h2 := Nat.mul_le_mul_left (k + 1) h1
        have h3 : b' + 1 ≤ (b' + 1) * (i.val + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        omega
      have hsep : 2 * (k + 1) * ((k + 2) * b') + (k + 1) * (2 * k + 3) <
          (k + 1) * ((2 * k + 5) * b') + (b' + 1) := by
        have hdiff : (k + 1) * ((2 * k + 5) * b') =
            2 * (k + 1) * ((k + 2) * b') + (k + 1) * b' := by ring
        have hlt : (k + 1) * (2 * k + 3) < (k + 1) * b' :=
          Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos k)
        omega
      omega

/-! #### Subcase 5.6: Even `a ≥ 4`, `b ∈ {a + 1, a + 2}` -/

private lemma antimagic_stdBip_even_near (k b : ℕ)
    (hb : b = 2 * (k + 2) + 1 ∨ b = 2 * (k + 2) + 2) :
    Antimagic (stdBip (2 * (k + 2)) b) := by
  set m : ℕ := k + 2
  set a : ℕ := 2 * m
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have htri_a : a * (a - 1) / 2 = m * (2 * m - 1) := by
    have h : a * (a - 1) = 2 * (m * (2 * m - 1)) := by
      change (2 * m) * (2 * m - 1) = 2 * (m * (2 * m - 1))
      ring
    rw [h, Nat.mul_div_cancel_left _ (by omega)]
  refine antimagic_stdBip_of_matrix (fun i j => i.val * b + j.val + 1)
    (rowMajor_bijOn a b) ?_ ?_ ?_
  · intro i₁ i₂ hne
    rw [rowMajor_rowSum, rowMajor_rowSum]
    intro heq
    have : i₁.val * (b * b) = i₂.val * (b * b) := by linarith
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hb_pos hb_pos) this))
  · intro j₁ j₂ hne
    rw [rowMajor_colSum, rowMajor_colSum]
    intro heq
    have : a * (j₁.val + 1) = a * (j₂.val + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left ha_pos this
    exact hne (Fin.ext (by omega))
  · intro i j
    rw [rowMajor_rowSum, rowMajor_colSum, htri_a]
    have hsub : 2 * m - 1 = 2 * k + 3 := by omega
    rw [hsub]
    have hj : j.val < b := j.isLt
    rcases hb with rfl | rfl
    · have htri_b : (2 * m + 1) * (2 * m + 1 + 1) / 2 = (2 * m + 1) * (m + 1) := by
        have h : (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) := by ring
        rw [h, Nat.mul_div_cancel_left _ (by omega)]
      rw [htri_b]
      by_cases hi1 : i.val ≤ k
      · intro heq
        have hle : i.val * ((2 * m + 1) * (2 * m + 1)) ≤ k * ((2 * m + 1) * (2 * m + 1)) :=
          Nat.mul_le_mul_right _ hi1
        dsimp only [a, m] at heq hle
        nlinarith
      · by_cases hi2 : k + 2 ≤ i.val
        · intro heq
          have hge : (k + 2) * (2 * m + 1) * (2 * m + 1) ≤
              i.val * (2 * m + 1) * (2 * m + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi2)
          dsimp only [a, m] at heq hge hj
          nlinarith
        · have hieq : i.val = k + 1 := by omega
          rw [hieq]
          intro heq
          have hlhs : (k + 1) * (2 * m + 1) * (2 * m + 1) + (2 * m + 1) * (m + 1) =
              a * (2 * m * m + m) := by
            dsimp only [a, m]; ring
          have hrhs : (2 * m + 1) * (m * (2 * k + 3)) + a * (j.val + 1) =
              a * (2 * m * m + j.val) + m := by
            dsimp only [a, m]; ring
          rw [hlhs, hrhs] at heq
          have hmod := congrArg (· % a) heq
          rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m < a)] at hmod
          omega
    · have htri_b : (2 * m + 2) * (2 * m + 2 + 1) / 2 = (m + 1) * (2 * m + 3) := by
        have h : (2 * m + 2) * (2 * m + 2 + 1) = 2 * ((m + 1) * (2 * m + 3)) := by ring
        rw [h, Nat.mul_div_cancel_left _ (by omega)]
      rw [htri_b]
      by_cases hi1 : i.val ≤ k
      · intro heq
        have hle : i.val * ((2 * m + 2) * (2 * m + 2)) ≤ k * ((2 * m + 2) * (2 * m + 2)) :=
          Nat.mul_le_mul_right _ hi1
        dsimp only [a, m] at heq hle
        nlinarith
      · by_cases hi2 : k + 2 ≤ i.val
        · intro heq
          have hge : (k + 2) * (2 * m + 2) * (2 * m + 2) ≤
              i.val * (2 * m + 2) * (2 * m + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi2)
          dsimp only [a, m] at heq hge hj
          nlinarith
        · have hieq : i.val = k + 1 := by omega
          rw [hieq]
          intro heq
          have hlhs : (k + 1) * (2 * m + 2) * (2 * m + 2) + (m + 1) * (2 * m + 3) =
              a * (2 * m * m + 3 * m) + (k + 1) := by
            dsimp only [a, m]; ring
          have hrhs : (2 * m + 2) * (m * (2 * k + 3)) + a * (j.val + 1) =
              a * (2 * m * m + m + j.val) := by
            dsimp only [a, m]; ring
          rw [hlhs, hrhs] at heq
          have hmod := congrArg (· % a) heq
          rw [Nat.mul_add_mod, Nat.mul_mod_right,
            Nat.mod_eq_of_lt (by omega : k + 1 < a)] at hmod
          omega

/-! #### Complete bipartite assembly -/

private lemma antimagic_stdBip_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hsum : 3 ≤ a + b) :
    Antimagic (stdBip a b) := by
  by_cases ha1 : a = 1
  · subst ha1
    exact antimagic_stdBip_star (by omega)
  · by_cases heq : a = b
    · subst heq
      by_cases heven : a % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = 2 * (k + 1) := ⟨a / 2 - 1, by omega⟩
        exact antimagic_stdBip_sq_even k
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = 2 * k + 3 := ⟨(a - 3) / 2, by omega⟩
        exact antimagic_stdBip_sq_odd k
    · have hlt : a < b := by omega
      by_cases heven : a % 2 = 0
      · by_cases ha2 : a = 2
        · subst ha2
          exact antimagic_stdBip_even_far 0 b (by omega) (Or.inl rfl)
        · by_cases hfar : a + 3 ≤ b
          · obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = 2 * (k + 1) := ⟨a / 2 - 1, by omega⟩
            exact antimagic_stdBip_even_far k b hlt (Or.inr hfar)
          · obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = 2 * (k + 2) := ⟨a / 2 - 2, by omega⟩
            exact antimagic_stdBip_even_near k b (by omega)
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = 2 * k + 3 := ⟨(a - 3) / 2, by omega⟩
        exact antimagic_stdBip_odd_lt k b hlt

private lemma antimagic_stdBip {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : 3 ≤ a + b) :
    Antimagic (stdBip a b) := by
  by_cases hab : a ≤ b
  · exact antimagic_stdBip_le ha hab hsum
  · let iso : stdBip a b ≃g stdBip b a :=
      { toEquiv := Equiv.sumComm (Fin a) (Fin b)
        map_rel_iff' := by
          rintro (i | j) (i' | j') <;> simp [stdBip] }
    exact antimagic_of_iso iso (antimagic_stdBip_le hb (by omega) (by omega))

private lemma antimagic_of_complete_bipartite {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 3 ≤ n)
    (a b : ℕ) (e : Fin n ≃ Fin a ⊕ Fin b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hadj : ∀ x y : Fin n, G.Adj x y ↔ (e x).isLeft ≠ (e y).isLeft) :
    Antimagic G := by
  have hsum : a + b = n := by
    have hc := Fintype.card_congr e
    simpa [Fintype.card_sum] using hc.symm
  let iso : G ≃g stdBip a b :=
    { toEquiv := e
      map_rel_iff' := fun {x y} => (hadj x y).symm }
  exact antimagic_of_iso iso (antimagic_stdBip ha hb (by omega))

/-! ### Section 7: Assembly of H1 -/

private theorem h1_proof : OMA.R_hartsfield_ringel_antimagic_conjecture_R1.H1 := by
  intro n G hconn hnotK2 hcond
  rcases hcond with rfl | rfl | ⟨e, he⟩ | hreg | ⟨a, b, e, ha, hb, hadj⟩
  · exact antimagic_of_card_one G
  · by_cases hn1 : n = 1
    · subst hn1
      exact antimagic_of_card_one ⊤
    · exact antimagic_top (three_le_of_connected_not_iso_K2 ⊤ hconn hnotK2 hn1)
  · by_cases hn1 : n = 1
    · subst hn1
      exact antimagic_of_card_one G
    · exact antimagic_of_path G (three_le_of_connected_not_iso_K2 G hconn hnotK2 hn1) e he
  · exact antimagic_of_two_regular G hconn hreg
  · by_cases hn1 : n = 1
    · subst hn1
      exact antimagic_of_card_one G
    · exact antimagic_of_complete_bipartite G
        (three_le_of_connected_not_iso_K2 G hconn hnotK2 hn1) a b e ha hb hadj

end

end OMA.P_hartsfield_ringel_antimagic_conjecture_R1_H1

theorem OMA.solution : OMA.R_hartsfield_ringel_antimagic_conjecture_R1.H1 :=
  OMA.P_hartsfield_ringel_antimagic_conjecture_R1_H1.h1_proof
