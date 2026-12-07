-- Credit: @dynamicwebpaige

import OMAReductions.R_vizing_independence_critical_graphs_R1

namespace OMA.P_vizing_independence_critical_graphs_R1_H1

open OMA.S_vizing_independence_critical_graphs
open OMA.R_vizing_independence_critical_graphs_R1
open Classical

/-! ### Section 1: Partial/total edge colorings via `Option (Fin k)` -/

private def IsProperColoring {n k : ℕ} (H : SimpleGraph (Fin n))
    (c : Sym2 (Fin n) → Option (Fin k)) : Prop :=
  (∀ e : Sym2 (Fin n), e ∈ H.edgeSet ↔ (c e).isSome) ∧
  (∀ u v w : Fin n, H.Adj u v → H.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w))

private lemma sym2_eq_of_mem_left {α : Type*} {u v w : α} (h : s(u, v) = s(u, w)) : v = w := by
  rcases Sym2.eq_iff.mp h with ⟨_, hvw⟩ | ⟨huw, hvu⟩
  · exact hvw
  · exact hvu.trans huw

private lemma isProperColoring_iff_isEdgeColorable {n k : ℕ} {H : SimpleGraph (Fin n)} :
    (∃ c : Sym2 (Fin n) → Option (Fin k), IsProperColoring H c) ↔ IsEdgeColorable H k := by
  constructor
  · rintro ⟨c, hdom, hprop⟩
    refine ⟨fun e => (c e.1).get ((hdom e.1).mp e.2), ?_⟩
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne ⟨v, hv₁, hv₂⟩ hcol
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hv₁
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hv₂
    have hwne : w₁ ≠ w₂ := by
      intro h
      apply hne
      exact Subtype.ext (hw₁.trans (by rw [h]; exact hw₂.symm))
    have hadj₁ : H.Adj v w₁ := by
      rw [← H.mem_edgeSet, ← hw₁]
      exact he₁
    have hadj₂ : H.Adj v w₂ := by
      rw [← H.mem_edgeSet, ← hw₂]
      exact he₂
    have hneq : c s(v, w₁) ≠ c s(v, w₂) := hprop v w₁ w₂ hadj₁ hadj₂ hwne
    apply hneq
    rw [← hw₁, ← hw₂]
    have h1 := Option.some_get ((hdom e₁).mp he₁)
    have h2 := Option.some_get ((hdom e₂).mp he₂)
    rw [← h1, ← h2]
    exact congrArg some hcol
  · rintro ⟨f, hf⟩
    let c : Sym2 (Fin n) → Option (Fin k) :=
      fun e => if h : e ∈ H.edgeSet then some (f ⟨e, h⟩) else none
    refine ⟨c, ?_, ?_⟩
    · intro e
      by_cases h : e ∈ H.edgeSet <;> simp [c, h]
    · intro u v w huv huw hvw
      have he₁ : s(u, v) ∈ H.edgeSet := H.mem_edgeSet.mpr huv
      have he₂ : s(u, w) ∈ H.edgeSet := H.mem_edgeSet.mpr huw
      have hne : (⟨s(u, v), he₁⟩ : H.edgeSet) ≠ ⟨s(u, w), he₂⟩ := by
        intro h
        exact hvw (sym2_eq_of_mem_left (congrArg Subtype.val h))
      have hne_col : f ⟨s(u, v), he₁⟩ ≠ f ⟨s(u, w), he₂⟩ :=
        hf ⟨s(u, v), he₁⟩ ⟨s(u, w), he₂⟩ hne ⟨u, by simp, by simp⟩
      simp [c, he₁, he₂, hne_col]

private lemma adj_of_eq_some {n k : ℕ} {H : SimpleGraph (Fin n)}
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c)
    {x y : Fin n} {α : Fin k} (h : c s(x, y) = some α) : H.Adj x y := by
  rw [← SimpleGraph.mem_edgeSet, hc.1, h]
  simp

private lemma ne_of_eq_some {n k : ℕ} {H : SimpleGraph (Fin n)}
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c)
    {x y : Fin n} {α : Fin k} (h : c s(x, y) = some α) : x ≠ y :=
  (adj_of_eq_some hc h).ne

private lemma eq_of_eq_some_eq {n k : ℕ} {H : SimpleGraph (Fin n)}
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c)
    {x y z : Fin n} {α : Fin k} (hy : c s(x, y) = some α) (hz : c s(x, z) = some α) :
    y = z := by
  by_contra hne
  exact hc.2 x y z (adj_of_eq_some hc hy) (adj_of_eq_some hc hz) hne (hy.trans hz.symm)

private noncomputable def usedColors {n k : ℕ} (c : Sym2 (Fin n) → Option (Fin k)) (x : Fin n) :
    Finset (Fin k) :=
  Finset.univ.filter (fun α => ∃ y : Fin n, c s(x, y) = some α)

private noncomputable def miss {n k : ℕ} (c : Sym2 (Fin n) → Option (Fin k)) (x : Fin n) :
    Finset (Fin k) :=
  Finset.univ \ usedColors c x

private lemma mem_miss_iff {n k : ℕ} {c : Sym2 (Fin n) → Option (Fin k)}
    {x : Fin n} {α : Fin k} :
    α ∈ miss c x ↔ ∀ y : Fin n, c s(x, y) ≠ some α := by
  simp [miss, usedColors]

private lemma card_usedColors {n k : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c) (x : Fin n) :
    (usedColors c x).card = H.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij
    (fun y hy => (c s(x, y)).get ((hc.1 s(x, y)).mp
      (H.mem_edgeSet.mpr ((H.mem_neighborFinset x y).mp hy))))
    ?hi ?inj ?surj
  · intro y hy
    simp only [usedColors, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨y, (Option.some_get _).symm⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    have h1 := Option.some_get ((hc.1 s(x, y₁)).mp
      (H.mem_edgeSet.mpr ((H.mem_neighborFinset x y₁).mp hy₁)))
    have h2 := Option.some_get ((hc.1 s(x, y₂)).mp
      (H.mem_edgeSet.mpr ((H.mem_neighborFinset x y₂).mp hy₂)))
    have hceq : c s(x, y₁) = c s(x, y₂) := by
      rw [← h1, ← h2, heq]
    by_contra hne
    exact hc.2 x y₁ y₂ ((H.mem_neighborFinset x y₁).mp hy₁)
      ((H.mem_neighborFinset x y₂).mp hy₂) hne hceq
  · intro α hα
    simp only [usedColors, Finset.mem_filter, Finset.mem_univ, true_and] at hα
    obtain ⟨y, hy⟩ := hα
    refine ⟨y, (H.mem_neighborFinset x y).mpr (adj_of_eq_some hc hy), ?_⟩
    simp [hy]

private lemma card_miss {n k : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c) (x : Fin n) :
    (miss c x).card = k - H.degree x := by
  rw [miss, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    card_usedColors hc x]

private lemma miss_nonempty_of_degree_lt {n k : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c)
    {x : Fin n} (hlt : H.degree x < k) : (miss c x).Nonempty := by
  rw [← Finset.card_pos, card_miss hc x]
  omega

private lemma isProperColoring_extend {n k : ℕ} {G : SimpleGraph (Fin n)}
    {u v : Fin n} (huv : G.Adj u v)
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring (G.deleteEdges {s(u, v)}) c)
    {α : Fin k} (hαu : α ∈ miss c u) (hαv : α ∈ miss c v) :
    IsProperColoring G (Function.update c s(u, v) (some α)) := by
  refine ⟨?_, ?_⟩
  · intro e
    by_cases he : e = s(u, v)
    · subst he
      simp [G.mem_edgeSet.mpr huv]
    · simp only [Function.update_of_ne he]
      rw [← hc.1, SimpleGraph.edgeSet_deleteEdges]
      simp [he]
  · intro x y z hxy hxz hyz
    by_cases h1 : s(x, y) = s(u, v)
    · have h2 : s(x, z) ≠ s(u, v) := by
        intro h2
        exact hyz (sym2_eq_of_mem_left (h1.trans h2.symm))
      simp only [Function.update_self, Function.update_of_ne h2, h1]
      intro heq
      have hxv : x = u ∨ x = v := by
        rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hxv with rfl | rfl
      · exact (mem_miss_iff.mp hαu z) heq.symm
      · exact (mem_miss_iff.mp hαv z) heq.symm
    · by_cases h2 : s(x, z) = s(u, v)
      · simp only [Function.update_self, Function.update_of_ne h1, h2]
        intro heq
        have hxv : x = u ∨ x = v := by
          rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hxv with rfl | rfl
        · exact (mem_miss_iff.mp hαu y) heq
        · exact (mem_miss_iff.mp hαv y) heq
      · simp only [Function.update_of_ne h1, Function.update_of_ne h2]
        have hxy' : (G.deleteEdges {s(u, v)}).Adj x y := by
          rw [SimpleGraph.deleteEdges_adj]; exact ⟨hxy, by simpa using h1⟩
        have hxz' : (G.deleteEdges {s(u, v)}).Adj x z := by
          rw [SimpleGraph.deleteEdges_adj]; exact ⟨hxz, by simpa using h2⟩
        exact hc.2 x y z hxy' hxz' hyz

private lemma isProperColoring_recolor {n k : ℕ} {H : SimpleGraph (Fin n)}
    {u y : Fin n} (huy : H.Adj u y)
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c)
    {β : Fin k} (hβu : β ∈ miss c u) (hβy : β ∈ miss c y) :
    IsProperColoring H (Function.update c s(u, y) (some β)) := by
  refine ⟨?_, ?_⟩
  · intro e
    by_cases he : e = s(u, y)
    · subst he
      simp [H.mem_edgeSet.mpr huy]
    · simp only [Function.update_of_ne he]
      exact hc.1 e
  · intro x a b hxa hxb hab
    by_cases h1 : s(x, a) = s(u, y)
    · have h2 : s(x, b) ≠ s(u, y) := by
        intro h2
        exact hab (sym2_eq_of_mem_left (h1.trans h2.symm))
      simp only [Function.update_self, Function.update_of_ne h2, h1]
      intro heq
      rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (mem_miss_iff.mp hβu b) heq.symm
      · exact (mem_miss_iff.mp hβy b) heq.symm
    · by_cases h2 : s(x, b) = s(u, y)
      · simp only [Function.update_self, Function.update_of_ne h1, h2]
        intro heq
        rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (mem_miss_iff.mp hβu a) heq
        · exact (mem_miss_iff.mp hβy a) heq
      · simp only [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hc.2 x a b hxa hxb hab

private lemma recolor_miss_u {n k : ℕ} {H : SimpleGraph (Fin n)}
    {u y : Fin n} {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c)
    {β γ : Fin k} (huy : c s(u, y) = some γ) (hβu : β ∈ miss c u) :
    γ ∈ miss (Function.update c s(u, y) (some β)) u := by
  rw [mem_miss_iff]
  intro w hw
  have hβγ : β ≠ γ := by
    intro h
    subst h
    exact (mem_miss_iff.mp hβu y) huy
  by_cases hwy : s(u, w) = s(u, y)
  · rw [hwy, Function.update_self] at hw
    exact hβγ (Option.some.inj hw)
  · rw [Function.update_of_ne hwy] at hw
    have hwy_eq : w = y := eq_of_eq_some_eq hc hw huy
    exact hwy (by rw [hwy_eq])

private lemma recolor_eq_of_ne {n k : ℕ} {u y z w : Fin n}
    {c : Sym2 (Fin n) → Option (Fin k)} {β : Fin k} (hzu : z ≠ u) (hzy : z ≠ y) :
    Function.update c s(u, y) (some β) s(z, w) = c s(z, w) := by
  apply Function.update_of_ne
  intro h
  rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hzu rfl
  · exact hzy rfl

private lemma recolor_miss_of_ne {n k : ℕ} {u y z : Fin n}
    {c : Sym2 (Fin n) → Option (Fin k)} {β : Fin k} (hzu : z ≠ u) (hzy : z ≠ y) :
    miss (Function.update c s(u, y) (some β)) z = miss c z := by
  ext δ
  simp only [mem_miss_iff, recolor_eq_of_ne hzu hzy]

/-! ### Section 2: Kempe subgraphs, Kempe swaps, and path structure -/

private def swapColor {k : ℕ} (α β γ : Fin k) : Fin k :=
  if γ = α then β else if γ = β then α else γ

private lemma swapColor_left {k : ℕ} (α β : Fin k) : swapColor α β α = β := by
  simp [swapColor]

private lemma swapColor_right {k : ℕ} (α β : Fin k) : swapColor α β β = α := by
  by_cases h : β = α
  · subst h; simp [swapColor]
  · simp [swapColor, h]

private lemma swapColor_of_ne {k : ℕ} {α β γ : Fin k} (h1 : γ ≠ α) (h2 : γ ≠ β) :
    swapColor α β γ = γ := by
  simp [swapColor, h1, h2]

private lemma swapColor_involutive {k : ℕ} (α β γ : Fin k) :
    swapColor α β (swapColor α β γ) = γ := by
  by_cases h1 : γ = α
  · subst h1; simp [swapColor_left, swapColor_right]
  · by_cases h2 : γ = β
    · subst h2; simp [swapColor_right, swapColor_left]
    · simp [swapColor_of_ne h1 h2]

private def swapOpt {k : ℕ} (α β : Fin k) : Option (Fin k) → Option (Fin k)
  | none => none
  | some γ => some (swapColor α β γ)

private lemma swapOpt_isSome {k : ℕ} (α β : Fin k) (o : Option (Fin k)) :
    (swapOpt α β o).isSome = o.isSome := by
  cases o <;> rfl

private lemma swapOpt_involutive {k : ℕ} (α β : Fin k) (o : Option (Fin k)) :
    swapOpt α β (swapOpt α β o) = o := by
  cases o with
  | none => rfl
  | some γ => simp [swapOpt, swapColor_involutive]

private lemma swapOpt_injective {k : ℕ} (α β : Fin k) :
    Function.Injective (swapOpt α β) :=
  Function.LeftInverse.injective (swapOpt_involutive α β)

private lemma swapOpt_eq_some_iff {k : ℕ} (α β γ : Fin k) (o : Option (Fin k)) :
    swapOpt α β o = some γ ↔ o = some (swapColor α β γ) := by
  constructor
  · intro h
    have h' := congrArg (swapOpt α β) h
    rw [swapOpt_involutive] at h'
    exact h'
  · intro h
    rw [h, swapOpt, swapColor_involutive]

private def kempeGraph {n k : ℕ} (c : Sym2 (Fin n) → Option (Fin k))
    (α β : Fin k) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (c s(x, y) = some α ∨ c s(x, y) = some β)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma kempeGraph_adj_iff {n k : ℕ} {c : Sym2 (Fin n) → Option (Fin k)}
    {α β : Fin k} {x y : Fin n} :
    (kempeGraph c α β).Adj x y ↔ x ≠ y ∧ (c s(x, y) = some α ∨ c s(x, y) = some β) :=
  Iff.rfl

private noncomputable def kempeSwap {n k : ℕ} (c : Sym2 (Fin n) → Option (Fin k))
    (α β : Fin k) (u₀ : Fin n) (e : Sym2 (Fin n)) : Option (Fin k) :=
  if ∃ x ∈ e, (kempeGraph c α β).Reachable u₀ x then
    swapOpt α β (c e)
  else
    c e

private lemma kempeSwap_eq_of_reachable {n k : ℕ}
    {c : Sym2 (Fin n) → Option (Fin k)} {α β : Fin k} {u₀ x : Fin n}
    (hr : (kempeGraph c α β).Reachable u₀ x) (y : Fin n) :
    kempeSwap c α β u₀ s(x, y) = swapOpt α β (c s(x, y)) := by
  unfold kempeSwap
  rw [if_pos ⟨x, by simp, hr⟩]

private lemma kempeSwap_eq_of_not_reachable {n k : ℕ} {H : SimpleGraph (Fin n)}
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c)
    {α β : Fin k} {u₀ x : Fin n}
    (hnr : ¬ (kempeGraph c α β).Reachable u₀ x) (y : Fin n) :
    kempeSwap c α β u₀ s(x, y) = c s(x, y) := by
  unfold kempeSwap
  split_ifs with h
  · obtain ⟨z, hz, hrz⟩ := h
    have hzxy : z = x ∨ z = y := by simpa [Sym2.mem_iff] using hz
    rcases hzxy with rfl | hzy
    · exact False.elim (hnr hrz)
    · rw [hzy] at hrz
      cases hco : c s(x, y) with
      | none => rfl
      | some γ =>
        by_cases hγα : γ = α
        · rw [hγα] at hco
          have hadj : (kempeGraph c α β).Adj y x :=
            ⟨(ne_of_eq_some hc hco).symm, Or.inl (by simpa [Sym2.eq_swap] using hco)⟩
          exact False.elim (hnr (hrz.trans hadj.reachable))
        · by_cases hγβ : γ = β
          · rw [hγβ] at hco
            have hadj : (kempeGraph c α β).Adj y x :=
              ⟨(ne_of_eq_some hc hco).symm, Or.inr (by simpa [Sym2.eq_swap] using hco)⟩
            exact False.elim (hnr (hrz.trans hadj.reachable))
          · simp [swapOpt, swapColor_of_ne hγα hγβ]
  · rfl

private lemma isProperColoring_kempeSwap {n k : ℕ} {H : SimpleGraph (Fin n)}
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c)
    (α β : Fin k) (u₀ : Fin n) :
    IsProperColoring H (kempeSwap c α β u₀) := by
  refine ⟨?_, ?_⟩
  · intro e
    rw [hc.1 e]
    unfold kempeSwap
    split_ifs
    · rw [swapOpt_isSome]
    · rfl
  · intro x y z hxy hxz hyz
    by_cases hr : (kempeGraph c α β).Reachable u₀ x
    · rw [kempeSwap_eq_of_reachable hr y, kempeSwap_eq_of_reachable hr z]
      exact (swapOpt_injective α β).ne (hc.2 x y z hxy hxz hyz)
    · rw [kempeSwap_eq_of_not_reachable hc hr y, kempeSwap_eq_of_not_reachable hc hr z]
      exact hc.2 x y z hxy hxz hyz

private lemma miss_kempeSwap_of_not_reachable {n k : ℕ} {H : SimpleGraph (Fin n)}
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c)
    {α β : Fin k} {u₀ x : Fin n}
    (hnr : ¬ (kempeGraph c α β).Reachable u₀ x) :
    miss (kempeSwap c α β u₀) x = miss c x := by
  ext γ
  simp only [mem_miss_iff, kempeSwap_eq_of_not_reachable hc hnr]

private lemma mem_miss_kempeSwap_of_reachable {n k : ℕ}
    {c : Sym2 (Fin n) → Option (Fin k)} {α β : Fin k} {u₀ x : Fin n}
    (hr : (kempeGraph c α β).Reachable u₀ x) (γ : Fin k) :
    γ ∈ miss (kempeSwap c α β u₀) x ↔ swapColor α β γ ∈ miss c x := by
  simp only [mem_miss_iff, kempeSwap_eq_of_reachable hr, ne_eq, swapOpt_eq_some_iff]

private lemma miss_kempeSwap_of_not_mem {n k : ℕ} {H : SimpleGraph (Fin n)}
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c)
    {α β : Fin k} {u₀ x : Fin n}
    (hα : α ∉ miss c x) (hβ : β ∉ miss c x) :
    miss (kempeSwap c α β u₀) x = miss c x := by
  by_cases hr : (kempeGraph c α β).Reachable u₀ x
  · ext γ
    rw [mem_miss_kempeSwap_of_reachable hr]
    by_cases hγα : γ = α
    · subst hγα
      rw [swapColor_left]
      exact iff_of_false hβ hα
    · by_cases hγβ : γ = β
      · subst hγβ
        rw [swapColor_right]
        exact iff_of_false hα hβ
      · rw [swapColor_of_ne hγα hγβ]
  · exact miss_kempeSwap_of_not_reachable hc hr

/-! ### Kempe path parity and endpoint uniqueness -/

private lemma kempe_path_last_color {n k : ℕ} {H : SimpleGraph (Fin n)}
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c)
    {α β : Fin k} :
    ∀ {x y : Fin n} (p : (kempeGraph c α β).Walk x y),
      p.IsPath →
      ∀ {z : Fin n} {q : (kempeGraph c α β).Walk z y}
        (hxz : (kempeGraph c α β).Adj x z),
        p = SimpleGraph.Walk.cons hxz q →
        ∀ {γ : Fin k}, (γ = α ∨ γ = β) →
          c s(x, z) = some γ →
          (Odd p.length → γ ∉ miss c y) ∧
          (Even p.length → swapColor α β γ ∉ miss c y) := by
  intro x y p
  induction p with
  | nil =>
    intro _ _ _ _ h
    cases h
  | @cons a b d hab r ih =>
    intro hp z q hxz heq γ hγ hcol
    cases heq
    cases r with
    | nil =>
      constructor
      · intro _ hmiss
        exact (mem_miss_iff.mp hmiss a) (by simpa [Sym2.eq_swap] using hcol)
      · intro heven
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at heven
        exact False.elim (Nat.not_even_one heven)
    | @cons b' e d' hbe r' =>
      have hnodup : (a :: (SimpleGraph.Walk.cons hbe r').support).Nodup := by
        simpa [SimpleGraph.Walk.support_cons] using
          (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbe r')).isPath_def.mp hp
      have he_mem : e ∈ (SimpleGraph.Walk.cons hbe r').support := by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem b r'.start_mem_support
      have ha_ne_e : a ≠ e := fun hae => (List.nodup_cons.mp hnodup).1 (hae ▸ he_mem)
      have hr_path : (SimpleGraph.Walk.cons hbe r').IsPath :=
        (SimpleGraph.Walk.cons hbe r').isPath_def.mpr (List.nodup_cons.mp hnodup).2
      have hcol_ba : c s(b, a) = some γ := by simpa [Sym2.eq_swap] using hcol
      have hne_col : c s(b, e) ≠ some γ := by
        intro hbe_eq
        exact ha_ne_e (eq_of_eq_some_eq hc hcol_ba hbe_eq)
      have hcol_be : c s(b, e) = some (swapColor α β γ) := by
        rcases (kempeGraph_adj_iff.mp hbe).2 with hα | hβ
        · rcases hγ with hγα | hγβ
          · exact False.elim (hne_col (hγα ▸ hα))
          · rw [hγβ, swapColor_right]; exact hα
        · rcases hγ with hγα | hγβ
          · rw [hγα, swapColor_left]; exact hβ
          · exact False.elim (hne_col (hγβ ▸ hβ))
      have hγ' : swapColor α β γ = α ∨ swapColor α β γ = β := by
        rcases hγ with hγα | hγβ
        · rw [hγα, swapColor_left]; exact Or.inr rfl
        · rw [hγβ, swapColor_right]; exact Or.inl rfl
      have hih := ih hr_path hbe rfl hγ' hcol_be
      rw [swapColor_involutive] at hih
      constructor
      · intro hodd
        have heven : Even (SimpleGraph.Walk.cons hbe r').length := by
          simp only [SimpleGraph.Walk.length_cons] at hodd ⊢
          exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
        exact hih.2 heven
      · intro heven
        have hodd : Odd (SimpleGraph.Walk.cons hbe r').length := by
          simp only [SimpleGraph.Walk.length_cons] at heven ⊢
          exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
        exact hih.1 hodd

private lemma kempe_not_miss_both_of_two_adj {n k : ℕ} {H : SimpleGraph (Fin n)}
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c)
    {α β : Fin k} {a u v : Fin n}
    (hau : (kempeGraph c α β).Adj a u) (hav : (kempeGraph c α β).Adj a v) (huv : u ≠ v) :
    α ∉ miss c a ∧ β ∉ miss c a := by
  have hneq : c s(a, u) ≠ c s(a, v) := by
    intro heq
    rcases (kempeGraph_adj_iff.mp hau).2 with h1 | h1
    · exact huv (eq_of_eq_some_eq hc h1 (heq.symm.trans h1))
    · exact huv (eq_of_eq_some_eq hc h1 (heq.symm.trans h1))
  rcases (kempeGraph_adj_iff.mp hau).2 with huα | huβ <;>
    rcases (kempeGraph_adj_iff.mp hav).2 with hvα | hvβ
  · exact False.elim (hneq (huα.trans hvα.symm))
  · exact ⟨fun h => mem_miss_iff.mp h u huα, fun h => mem_miss_iff.mp h v hvβ⟩
  · exact ⟨fun h => mem_miss_iff.mp h v hvα, fun h => mem_miss_iff.mp h u huβ⟩
  · exact False.elim (hneq (huβ.trans hvβ.symm))

private lemma kempe_paths_after_edge {n k : ℕ} {H : SimpleGraph (Fin n)}
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c)
    {α β : Fin k} :
    ∀ {a y : Fin n} (p : (kempeGraph c α β).Walk a y),
      p.IsPath →
      ∀ {prev z : Fin n} (q : (kempeGraph c α β).Walk a z),
        q.IsPath →
        (kempeGraph c α β).Adj prev a →
        prev ∉ p.support →
        prev ∉ q.support →
        (α ∈ miss c y ∨ β ∈ miss c y) →
        (α ∈ miss c z ∨ β ∈ miss c z) →
        y = z := by
  intro a y p
  induction p with
  | nil =>
    intro _ prev z q _ hprev _ hq_prev hy _
    cases q with
    | nil => rfl
    | @cons _ b _ hab q' =>
      have hne : prev ≠ b := by
        intro h
        subst h
        exact hq_prev (by simp)
      have hboth := kempe_not_miss_both_of_two_adj hc hprev.symm hab hne
      rcases hy with hα | hβ
      · exact False.elim (hboth.1 hα)
      · exact False.elim (hboth.2 hβ)
  | @cons a b y hab p' ih =>
    intro hp prev z q hq hprev hp_prev hq_prev hy hz
    cases q with
    | nil =>
      have hne : prev ≠ b := by
        intro h
        subst h
        exact hp_prev (by simp)
      have hboth := kempe_not_miss_both_of_two_adj hc hprev.symm hab hne
      rcases hz with hα | hβ
      · exact False.elim (hboth.1 hα)
      · exact False.elim (hboth.2 hβ)
    | @cons _ b' _ hab' q' =>
      have hb_ne_prev : b ≠ prev := by
        intro h
        subst h
        exact hp_prev (by simp)
      have hb'_ne_prev : b' ≠ prev := by
        intro h
        subst h
        exact hq_prev (by simp)
      have hbb' : b = b' := by
        rcases (kempeGraph_adj_iff.mp hprev.symm).2 with hpα | hpβ
        · have hbβ : c s(a, b) = some β := by
            rcases (kempeGraph_adj_iff.mp hab).2 with hα | hβ
            · exact False.elim (hb_ne_prev (eq_of_eq_some_eq hc hα hpα))
            · exact hβ
          have hb'β : c s(a, b') = some β := by
            rcases (kempeGraph_adj_iff.mp hab').2 with hα | hβ
            · exact False.elim (hb'_ne_prev (eq_of_eq_some_eq hc hα hpα))
            · exact hβ
          exact eq_of_eq_some_eq hc hbβ hb'β
        · have hbα : c s(a, b) = some α := by
            rcases (kempeGraph_adj_iff.mp hab).2 with hα | hβ
            · exact hα
            · exact False.elim (hb_ne_prev (eq_of_eq_some_eq hc hβ hpβ))
          have hb'α : c s(a, b') = some α := by
            rcases (kempeGraph_adj_iff.mp hab').2 with hα | hβ
            · exact hα
            · exact False.elim (hb'_ne_prev (eq_of_eq_some_eq hc hβ hpβ))
          exact eq_of_eq_some_eq hc hbα hb'α
      subst hbb'
      have hp_nodup := List.nodup_cons.mp
        (SimpleGraph.Walk.support_cons hab p' ▸ (SimpleGraph.Walk.cons hab p').isPath_def.mp hp)
      have hq_nodup := List.nodup_cons.mp
        (SimpleGraph.Walk.support_cons hab' q' ▸ (SimpleGraph.Walk.cons hab' q').isPath_def.mp hq)
      exact ih (p'.isPath_def.mpr hp_nodup.2) q'
        (q'.isPath_def.mpr hq_nodup.2) hab hp_nodup.1 hq_nodup.1 hy hz

private lemma kempe_at_most_one_other_endpoint {n k : ℕ} {H : SimpleGraph (Fin n)}
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring H c)
    {α β : Fin k} {x y z : Fin n}
    (hx : α ∈ miss c x ∨ β ∈ miss c x)
    (hy : α ∈ miss c y ∨ β ∈ miss c y)
    (hz : α ∈ miss c z ∨ β ∈ miss c z)
    (hyx : y ≠ x) (hzx : z ≠ x)
    (hxy : (kempeGraph c α β).Reachable x y)
    (hxz : (kempeGraph c α β).Reachable x z) : y = z := by
  let p := hxy.some.toPath
  let q := hxz.some.toPath
  rcases p with ⟨pw, hpw⟩
  rcases q with ⟨qw, hqw⟩
  cases pw with
  | nil => exact False.elim (hyx rfl)
  | @cons _ b₁ _ hab₁ p' =>
    cases qw with
    | nil => exact False.elim (hzx rfl)
    | @cons _ b₂ _ hab₂ q' =>
      have hb : b₁ = b₂ := by
        rcases hx with hα | hβ
        · have h1 : c s(x, b₁) = some β := by
            rcases (kempeGraph_adj_iff.mp hab₁).2 with h | h
            · exact False.elim (mem_miss_iff.mp hα b₁ h)
            · exact h
          have h2 : c s(x, b₂) = some β := by
            rcases (kempeGraph_adj_iff.mp hab₂).2 with h | h
            · exact False.elim (mem_miss_iff.mp hα b₂ h)
            · exact h
          exact eq_of_eq_some_eq hc h1 h2
        · have h1 : c s(x, b₁) = some α := by
            rcases (kempeGraph_adj_iff.mp hab₁).2 with h | h
            · exact h
            · exact False.elim (mem_miss_iff.mp hβ b₁ h)
          have h2 : c s(x, b₂) = some α := by
            rcases (kempeGraph_adj_iff.mp hab₂).2 with h | h
            · exact h
            · exact False.elim (mem_miss_iff.mp hβ b₂ h)
          exact eq_of_eq_some_eq hc h1 h2
      subst hb
      have hp_nodup := List.nodup_cons.mp
        (SimpleGraph.Walk.support_cons hab₁ p' ▸ (SimpleGraph.Walk.cons hab₁ p').isPath_def.mp hpw)
      have hq_nodup := List.nodup_cons.mp
        (SimpleGraph.Walk.support_cons hab₂ q' ▸ (SimpleGraph.Walk.cons hab₂ q').isPath_def.mp hqw)
      exact kempe_paths_after_edge hc p' (p'.isPath_def.mpr hp_nodup.2)
        q' (q'.isPath_def.mpr hq_nodup.2) hab₁ hp_nodup.1 hq_nodup.1 hy hz

/-! ### Section 3: Konig's Line Coloring Theorem (`¬ G.IsBipartite` for critical graphs) -/

private lemma coloring_walk_parity {n : ℕ} {G : SimpleGraph (Fin n)}
    (col : G.Coloring (Fin 2)) :
    ∀ {x y : Fin n} (p : G.Walk x y),
      (Even p.length → col x = col y) ∧ (Odd p.length → col x ≠ col y) := by
  intro x y p
  induction p with
  | nil =>
    exact ⟨fun _ => rfl, fun h => False.elim (Nat.not_odd_zero h)⟩
  | @cons a b d hab r ih =>
    have hne : col a ≠ col b := col.valid hab
    have hfin2 : ∀ r₁ r₂ r₃ : Fin 2, r₁ ≠ r₂ → (r₂ ≠ r₃ → r₁ = r₃) ∧ (r₂ = r₃ → r₁ ≠ r₃) := by
      intro r₁ r₂ r₃ h12
      fin_cases r₁ <;> fin_cases r₂ <;> fin_cases r₃ <;> simp_all
    constructor
    · intro heven
      have hodd : Odd r.length :=
        Nat.not_even_iff_odd.mp (Nat.even_add_one.mp (by simpa using heven))
      exact (hfin2 (col a) (col b) (col d) hne).1 (ih.2 hodd)
    · intro hodd
      have heven : Even r.length :=
        Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp (by simpa using hodd))
      exact (hfin2 (col a) (col b) (col d) hne).2 (ih.1 heven)

private lemma degree_deleteEdge_lt {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).degree u < G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact (SimpleGraph.deleteEdges_adj.mp hw).1
  · intro heq
    have hv : v ∈ (G.deleteEdges {s(u, v)}).neighborFinset u := by
      rw [heq, SimpleGraph.mem_neighborFinset]
      exact huv
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hv
    exact hv.2 (by simp)

private lemma degree_deleteEdge_eq_sub_one {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).degree v = G.degree v - 1 := by
  have hset : (G.deleteEdges {s(u, v)}).neighborFinset v = (G.neighborFinset v).erase u := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff, Finset.mem_erase]
    constructor
    · rintro ⟨hvw, hne⟩
      refine ⟨?_, hvw⟩
      intro hwu
      subst hwu
      exact hne Sym2.eq_swap
    · rintro ⟨hwu, hvw⟩
      refine ⟨hvw, ?_⟩
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨hvu, _⟩ | ⟨_, hwu'⟩
      · exact huv.ne hvu.symm
      · exact hwu hwu'
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
    Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
    SimpleGraph.card_neighborFinset_eq_degree]

private lemma degree_deleteEdge_lt_right {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).degree v < G.degree v := by
  rw [degree_deleteEdge_eq_sub_one huv]
  have hpos : 0 < G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
  omega

private lemma degree_deleteEdge_eq_of_ne {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v w : Fin n} (hwu : w ≠ u) (hwv : w ≠ v) :
    (G.deleteEdges {s(u, v)}).degree w = G.degree w := by
  have hset : (G.deleteEdges {s(u, v)}).neighborFinset w = G.neighborFinset w := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff, and_iff_left_iff_imp]
    intro _ heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hwu rfl
    · exact hwv rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
    SimpleGraph.card_neighborFinset_eq_degree]

private lemma maxDegree_mono {n : ℕ} {H G : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (h : H ≤ G) :
    H.maxDegree ≤ G.maxDegree := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  have hdeg : H.degree v ≤ G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact h hw
  exact hdeg.trans (G.degree_le_maxDegree v)

private lemma konig_aux :
    ∀ (m : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ),
      G.edgeFinset.card = m → G.IsBipartite → G.maxDegree ≤ k → IsEdgeColorable G k := by
  intro m
  induction m with
  | zero =>
    intro n G _ k hcard _ _
    have hempty : G.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      have hmem : e ∈ G.edgeFinset := G.mem_edgeFinset.mpr he
      have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨e, hmem⟩
      omega
    exact ⟨fun ⟨e, he⟩ => False.elim (by rw [hempty] at he; exact he),
      fun ⟨e, he⟩ => False.elim (by rw [hempty] at he; exact he)⟩
  | succ m ih =>
    intro n G _ k hcard hbip hmax
    obtain ⟨col⟩ := hbip
    have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    rcases e with ⟨u, v⟩
    have huv : G.Adj u v := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
    let H := G.deleteEdges {s(u, v)}
    have hH_le : H ≤ G := SimpleGraph.deleteEdges_le _
    have hH_edges : H.edgeFinset = G.edgeFinset.erase s(u, v) := by
      ext e'
      simp only [H, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
        Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
    have hH_card : H.edgeFinset.card = m := by
      rw [hH_edges, Finset.card_erase_of_mem he, hcard]
      omega
    have hH_bip : H.IsBipartite :=
      ⟨SimpleGraph.Coloring.mk col (fun hadj => col.valid (hH_le hadj))⟩
    have hH_max : H.maxDegree ≤ k := (maxDegree_mono hH_le).trans hmax
    have hH_col : IsEdgeColorable H k := ih H k hH_card hH_bip hH_max
    obtain ⟨c, hc⟩ := isProperColoring_iff_isEdgeColorable.mpr hH_col
    have hdu : H.degree u < k :=
      (degree_deleteEdge_lt huv).trans_le ((G.degree_le_maxDegree u).trans hmax)
    have hdv : H.degree v < k :=
      (degree_deleteEdge_lt_right huv).trans_le ((G.degree_le_maxDegree v).trans hmax)
    obtain ⟨α, hαu⟩ := miss_nonempty_of_degree_lt hc hdu
    obtain ⟨β, hβv⟩ := miss_nonempty_of_degree_lt hc hdv
    by_cases hαβ : α = β
    · subst hαβ
      exact isProperColoring_iff_isEdgeColorable.mp
        ⟨Function.update c s(u, v) (some α), isProperColoring_extend huv hc hαu hβv⟩
    · have hnot_reach : ¬ (kempeGraph c α β).Reachable v u := by
        intro hreach
        let p := hreach.some.toPath
        rcases p with ⟨pw, hpw⟩
        cases pw with
        | nil => exact huv.ne rfl
        | @cons _ z _ hvz q =>
          have hfirst : c s(v, z) = some α := by
            rcases (kempeGraph_adj_iff.mp hvz).2 with hα | hβ
            · exact hα
            · exact False.elim (mem_miss_iff.mp hβv z hβ)
          have hkle : kempeGraph c α β ≤ G := fun x y hxy => by
            rcases (kempeGraph_adj_iff.mp hxy).2 with hα | hβ
            · exact hH_le (adj_of_eq_some hc hα)
            · exact hH_le (adj_of_eq_some hc hβ)
          let pG : G.Walk v u :=
            (SimpleGraph.Walk.cons hvz q).map (SimpleGraph.Hom.ofLE hkle)
          have hlen_eq : pG.length = (SimpleGraph.Walk.cons hvz q).length := by
            simp [pG]
          have hodd : Odd (SimpleGraph.Walk.cons hvz q).length := by
            by_contra hnotodd
            have heven : Even pG.length := by
              rw [hlen_eq]
              exact Nat.not_odd_iff_even.mp hnotodd
            exact (col.valid huv).symm ((coloring_walk_parity col pG).1 heven)
          have hlast := (kempe_path_last_color hc (SimpleGraph.Walk.cons hvz q)
            hpw hvz rfl (Or.inl rfl) hfirst).1 hodd
          exact hlast hαu
      let c₁ := kempeSwap c α β v
      have hc₁ : IsProperColoring H c₁ := isProperColoring_kempeSwap hc α β v
      have hαu₁ : α ∈ miss c₁ u := by
        rw [miss_kempeSwap_of_not_reachable hc hnot_reach]
        exact hαu
      have hαv₁ : α ∈ miss c₁ v := by
        rw [mem_miss_kempeSwap_of_reachable (SimpleGraph.Reachable.refl v), swapColor_left]
        exact hβv
      exact isProperColoring_iff_isEdgeColorable.mp
        ⟨Function.update c₁ s(u, v) (some α), isProperColoring_extend huv hc₁ hαu₁ hαv₁⟩

private lemma critical_not_isBipartite {n : ℕ} {G : SimpleGraph (Fin n)}
    (hcrit : IsCritical G) : ¬ G.IsBipartite := by
  intro hbip
  exact hcrit.2.1 (konig_aux G.edgeFinset.card G G.maxDegree rfl hbip le_rfl)

/-! ### Section 4: Minimum degree bound (`2 ≤ G.degree v`) -/

private lemma critical_exists_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    (hcrit : IsCritical G) : ∃ a b : Fin n, G.Adj a b := by
  by_contra h
  have hempty : G.edgeSet = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    rcases e with ⟨a, b⟩
    intro hab
    exact h ⟨a, b, G.mem_edgeSet.mp hab⟩
  apply hcrit.2.1
  exact ⟨fun ⟨e, he⟩ => False.elim (by rw [hempty] at he; exact he),
    fun ⟨e, he⟩ => False.elim (by rw [hempty] at he; exact he)⟩

private lemma critical_two_le_maxDegree {n : ℕ} {G : SimpleGraph (Fin n)}
    (hcrit : IsCritical G) : 2 ≤ G.maxDegree := by
  obtain ⟨a, b, hab⟩ := critical_exists_adj hcrit
  have h1 : 1 ≤ G.maxDegree := by
    have hda : 1 ≤ G.degree a := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab⟩
    exact hda.trans (G.degree_le_maxDegree a)
  by_contra hlt
  have hmax1 : G.maxDegree = 1 := by omega
  apply hcrit.2.1
  rw [hmax1]
  refine ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, ?_⟩
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne ⟨v, hv₁, hv₂⟩ _
  obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hv₁
  obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hv₂
  have hwne : w₁ ≠ w₂ := by
    intro heq
    apply hne
    exact Subtype.ext (hw₁.trans (by rw [heq]; exact hw₂.symm))
  have hm1 : w₁ ∈ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset, ← G.mem_edgeSet, ← hw₁]; exact he₁
  have hm2 : w₂ ∈ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset, ← G.mem_edgeSet, ← hw₂]; exact he₂
  have h2le : 2 ≤ G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ({w₁, w₂} : Finset (Fin n)) ⊆ G.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair : ({w₁, w₂} : Finset (Fin n)).card = 2 := Finset.card_pair hwne
    linarith [Finset.card_le_card hsub]
  have hle1 : G.degree v ≤ 1 := by
    rw [← hmax1]; exact G.degree_le_maxDegree v
  omega

private lemma critical_one_le_degree {n : ℕ} {G : SimpleGraph (Fin n)}
    (hcrit : IsCritical G) (v : Fin n) : 1 ≤ G.degree v := by
  obtain ⟨a, b, hab⟩ := critical_exists_adj hcrit
  by_cases hva : v = a
  · subst hva
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset v b).mpr hab⟩
  · have hreach : G.Reachable v a := hcrit.1 v a
    rcases hreach.some with _ | @⟨_, w, _, hvw, _⟩
    · exact False.elim (hva rfl)
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩

private lemma critical_two_le_degree {n : ℕ} {G : SimpleGraph (Fin n)}
    (hcrit : IsCritical G) (v : Fin n) : 2 ≤ G.degree v := by
  have h1 : 1 ≤ G.degree v := critical_one_le_degree hcrit v
  by_contra hlt
  have hdeg1 : G.degree v = 1 := by omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg1
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdeg1
  have huv : G.Adj u v := by
    have hmem : u ∈ G.neighborFinset v := by rw [hu]; simp
    exact ((G.mem_neighborFinset v u).mp hmem).symm
  let H := G.deleteEdges {s(u, v)}
  have hH_col : IsEdgeColorable H G.maxDegree :=
    hcrit.2.2 s(u, v) (G.mem_edgeSet.mpr huv)
  obtain ⟨c, hc⟩ := isProperColoring_iff_isEdgeColorable.mpr hH_col
  have hdu : H.degree u < G.maxDegree :=
    (degree_deleteEdge_lt huv).trans_le (G.degree_le_maxDegree u)
  obtain ⟨α, hαu⟩ := miss_nonempty_of_degree_lt hc hdu
  have hdv0 : H.degree v = 0 := by
    dsimp only [H]
    rw [degree_deleteEdge_eq_sub_one huv, ← SimpleGraph.card_neighborFinset_eq_degree, hu]
    simp
  have hαv : α ∈ miss c v := by
    rw [mem_miss_iff]
    intro w hw
    have hadj : H.Adj v w := adj_of_eq_some hc hw
    have hpos : 0 < H.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (H.mem_neighborFinset v w).mpr hadj⟩
    omega
  exact hcrit.2.1 (isProperColoring_iff_isEdgeColorable.mp
    ⟨Function.update c s(u, v) (some α), isProperColoring_extend huv hc hαu hαv⟩)

/-! ### Section 5: Vizing's Adjacency Lemma (VAL, 1965) via multifans -/

private def ChainStep {n k : ℕ} (c : Sym2 (Fin n) → Option (Fin k)) (u : Fin n) :
    List (Fin n) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => (∃ γ ∈ miss c x, c s(u, y) = some γ) ∧ ChainStep c u (y :: rest)

private lemma chainStep_append_singleton {n k : ℕ} {c : Sym2 (Fin n) → Option (Fin k)}
    {u w : Fin n} :
    ∀ {L : List (Fin n)},
      ChainStep c u (L ++ [w]) ↔
        ChainStep c u L ∧ (∀ h : L ≠ [], ∃ γ ∈ miss c (L.getLast h), c s(u, w) = some γ) := by
  intro L
  induction L with
  | nil => simp [ChainStep]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [ChainStep]
    | cons b rest' =>
      have hih : ChainStep c u (b :: (rest' ++ [w])) ↔
          ChainStep c u (b :: rest') ∧
            (∀ h : b :: rest' ≠ [], ∃ γ ∈ miss c ((b :: rest').getLast h), c s(u, w) = some γ) := by
        simpa only [List.cons_append] using ih
      rw [List.cons_append, List.cons_append, ChainStep, ChainStep, hih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2⟩, fun _ => ?_⟩
        rw [List.getLast_cons (List.cons_ne_nil b rest')]
        exact h3 (List.cons_ne_nil b rest')
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, h2, fun _ => ?_⟩
        have hlast := h3 (List.cons_ne_nil a (b :: rest'))
        rwa [List.getLast_cons (List.cons_ne_nil b rest')] at hlast

private lemma chainStep_congr {n k : ℕ} {c c' : Sym2 (Fin n) → Option (Fin k)} {u : Fin n} :
    ∀ {L : List (Fin n)},
      (∀ x ∈ L, miss c' x = miss c x) →
      (∀ x ∈ L, c' s(u, x) = c s(u, x)) →
      ChainStep c u L → ChainStep c' u L := by
  intro L
  induction L with
  | nil => intro _ _ _; trivial
  | cons a rest ih =>
    cases rest with
    | nil => intro _ _ _; trivial
    | cons b rest' =>
      intro hmiss hcol ⟨⟨γ, hγ, hcγ⟩, hrest⟩
      refine ⟨⟨γ, ?_, ?_⟩, ih (fun x hx => hmiss x (by simp [hx]))
        (fun x hx => hcol x (by simp [hx])) hrest⟩
      · rw [hmiss a (by simp)]; exact hγ
      · rw [hcol b (by simp)]; exact hcγ

private noncomputable def takeUntilPred {α : Type*} (P : α → Prop) : List α → List α
  | [] => []
  | x :: xs => if P x then [x] else x :: takeUntilPred P xs

private lemma takeUntilPred_cons_head {α : Type*} (P : α → Prop) (x : α) (xs : List α) :
    ∃ t, takeUntilPred P (x :: xs) = x :: t := by
  unfold takeUntilPred
  split_ifs
  · exact ⟨[], rfl⟩
  · exact ⟨takeUntilPred P xs, rfl⟩

private lemma takeUntilPred_ne_nil {α : Type*} (P : α → Prop) {L : List α} (hL : L ≠ []) :
    takeUntilPred P L ≠ [] := by
  cases L with
  | nil => exact False.elim (hL rfl)
  | cons x xs =>
    obtain ⟨t, ht⟩ := takeUntilPred_cons_head P x xs
    rw [ht]
    exact List.cons_ne_nil x t

private lemma takeUntilPred_head {α : Type*} (P : α → Prop) {L : List α} (hL : L ≠ []) :
    (takeUntilPred P L).head (takeUntilPred_ne_nil P hL) = L.head hL := by
  cases L with
  | nil => exact False.elim (hL rfl)
  | cons x xs =>
    obtain ⟨t, ht⟩ := takeUntilPred_cons_head P x xs
    simp [ht]

private lemma takeUntilPred_subset {α : Type*} (P : α → Prop) :
    ∀ {L : List α} {x : α}, x ∈ takeUntilPred P L → x ∈ L := by
  intro L
  induction L with
  | nil => intro x hx; simp [takeUntilPred] at hx
  | cons a rest ih =>
    intro x hx
    unfold takeUntilPred at hx
    split_ifs at hx
    · simp only [List.mem_singleton] at hx; simp [hx]
    · simp only [List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (ih hx)

private lemma takeUntilPred_nodup {α : Type*} (P : α → Prop) :
    ∀ {L : List α}, L.Nodup → (takeUntilPred P L).Nodup := by
  intro L
  induction L with
  | nil => intro _; simp [takeUntilPred]
  | cons a rest ih =>
    intro hnd
    unfold takeUntilPred
    split_ifs
    · exact List.nodup_singleton a
    · rcases List.nodup_cons.mp hnd with ⟨ha, hr⟩
      exact List.nodup_cons.mpr ⟨fun hmem => ha (takeUntilPred_subset P hmem), ih hr⟩

private lemma takeUntilPred_getLast_pred {α : Type*} (P : α → Prop) :
    ∀ {L : List α} (hL : L ≠ []), (∃ x ∈ L, P x) →
      P ((takeUntilPred P L).getLast (takeUntilPred_ne_nil P hL)) := by
  intro L
  induction L with
  | nil => intro hL _; exact False.elim (hL rfl)
  | cons a rest ih =>
    intro _ ⟨x, hx, hPx⟩
    by_cases hPa : P a
    · simp [takeUntilPred, hPa]
    · have hrest_ex : ∃ y ∈ rest, P y := by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxr
        · exact False.elim (hPa hPx)
        · exact ⟨x, hxr, hPx⟩
      have hrest_ne : rest ≠ [] := by
        rintro rfl
        obtain ⟨y, hy, _⟩ := hrest_ex
        exact List.not_mem_nil hy
      have hsub_ne : takeUntilPred P rest ≠ [] := takeUntilPred_ne_nil P hrest_ne
      have heq : takeUntilPred P (a :: rest) = a :: takeUntilPred P rest := by
        simp [takeUntilPred, hPa]
      simp only [heq, List.getLast_cons hsub_ne]
      exact ih hrest_ne hrest_ex

private lemma chainStep_takeUntilPred {n k : ℕ} {c c' : Sym2 (Fin n) → Option (Fin k)}
    {u : Fin n} (P : Fin n → Prop) :
    ∀ {L : List (Fin n)},
      ChainStep c u L →
      (∀ x ∈ L, ¬ P x → miss c' x = miss c x) →
      (∀ x ∈ L, c' s(u, x) = c s(u, x)) →
      ChainStep c' u (takeUntilPred P L) := by
  intro L
  induction L with
  | nil => intro _ _ _; simp [takeUntilPred, ChainStep]
  | cons a rest ih =>
    intro hstep hmiss hcol
    cases rest with
    | nil =>
      unfold takeUntilPred
      split_ifs <;> trivial
    | cons b rest' =>
      by_cases hPa : P a
      · simp [takeUntilPred, hPa, ChainStep]
      · have heq : takeUntilPred P (a :: b :: rest') = a :: takeUntilPred P (b :: rest') := by
          simp [takeUntilPred, hPa]
        rw [heq]
        obtain ⟨t, ht⟩ := takeUntilPred_cons_head P b rest'
        have hih := ih hstep.2 (fun x hx => hmiss x (by simp [hx]))
          (fun x hx => hcol x (by simp [hx]))
        rw [ht] at hih ⊢
        obtain ⟨γ, hγ, hcγ⟩ := hstep.1
        refine ⟨⟨γ, ?_, ?_⟩, hih⟩
        · rw [hmiss a (by simp) hPa]; exact hγ
        · rw [hcol b (by simp)]; exact hcγ

private def IsVizingChain {n k : ℕ} (G : SimpleGraph (Fin n))
    (c : Sym2 (Fin n) → Option (Fin k)) (u v : Fin n) (L : List (Fin n)) : Prop :=
  L.Nodup ∧ (∃ h : L ≠ [], L.head h = v) ∧ (∀ x ∈ L, G.Adj u x) ∧ ChainStep c u L

private lemma chain_shift_contra {n k : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (huv : G.Adj u v) (hnc : ¬ IsEdgeColorable G k) :
    ∀ (L : List (Fin n)) (c : Sym2 (Fin n) → Option (Fin k)),
      IsProperColoring (G.deleteEdges {s(u, v)}) c →
      IsVizingChain G c u v L →
      ∀ (hL : L ≠ []) (β : Fin k),
        β ∈ miss c u → β ∈ miss c (L.getLast hL) → False := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _ _ _ hL
    exact False.elim (hL rfl)
  | append_singleton L' y ih =>
    intro c hc ⟨hnd, ⟨_, hhead⟩, hadj, hstep⟩ hL β hβu hβlast
    rw [List.getLast_append_singleton] at hβlast
    cases L' with
    | nil =>
      simp only [List.nil_append, List.head_cons] at hhead
      subst hhead
      exact hnc (isProperColoring_iff_isEdgeColorable.mp
        ⟨Function.update c s(u, y) (some β), isProperColoring_extend huv hc hβu hβlast⟩)
    | cons a rest =>
      have hL'_ne : a :: rest ≠ [] := List.cons_ne_nil a rest
      have hnd_split := List.nodup_append.mp hnd
      have hL'_nd : (a :: rest).Nodup := hnd_split.1
      have hy_not_mem : y ∉ a :: rest := by
        intro hy
        exact hnd_split.2.2 y hy y (by simp) rfl
      have hhead' : (a :: rest).head hL'_ne = v := by
        simpa using hhead
      have hadj' : ∀ x ∈ a :: rest, G.Adj u x := fun x hx => hadj x (List.mem_append_left [y] hx)
      have hstep_split := chainStep_append_singleton.mp hstep
      obtain ⟨γ, hγlast, hcuy⟩ := hstep_split.2 hL'_ne
      have huy_H : (G.deleteEdges {s(u, v)}).Adj u y := adj_of_eq_some hc hcuy
      let c₁ := Function.update c s(u, y) (some β)
      have hc₁ : IsProperColoring (G.deleteEdges {s(u, v)}) c₁ :=
        isProperColoring_recolor huy_H hc hβu hβlast
      have hγu : γ ∈ miss c₁ u := recolor_miss_u hc hcuy hβu
      have hmiss_eq : ∀ x ∈ a :: rest, miss c₁ x = miss c x := by
        intro x hx
        have hxu : x ≠ u := (hadj' x hx).ne.symm
        have hxy : x ≠ y := fun h => hy_not_mem (h ▸ hx)
        exact recolor_miss_of_ne hxu hxy
      have hcol_eq : ∀ x ∈ a :: rest, c₁ s(u, x) = c s(u, x) := by
        intro x hx
        have hxy : x ≠ y := fun h => hy_not_mem (h ▸ hx)
        apply Function.update_of_ne
        intro heq
        exact hxy (sym2_eq_of_mem_left heq)
      have hstep₁ : ChainStep c₁ u (a :: rest) :=
        chainStep_congr hmiss_eq hcol_eq hstep_split.1
      have hγlast₁ : γ ∈ miss c₁ ((a :: rest).getLast hL'_ne) := by
        rw [hmiss_eq _ (List.getLast_mem hL'_ne)]
        exact hγlast
      exact ih c₁ hc₁ ⟨hL'_nd, ⟨hL'_ne, hhead'⟩, hadj', hstep₁⟩ hL'_ne γ hγu hγlast₁

private noncomputable def multifan {n k : ℕ} (G : SimpleGraph (Fin n))
    (c : Sym2 (Fin n) → Option (Fin k)) (u v : Fin n) : Finset (Fin n) :=
  (G.neighborFinset u).filter
    (fun w => ∃ L, IsVizingChain G c u v L ∧ ∃ h : L ≠ [], L.getLast h = w)

private lemma mem_multifan_self {n k : ℕ} {G : SimpleGraph (Fin n)}
    {c : Sym2 (Fin n) → Option (Fin k)} {u v : Fin n} (huv : G.Adj u v) :
    v ∈ multifan G c u v := by
  simp only [multifan, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  refine ⟨huv, [v], ?_, List.cons_ne_nil v [], rfl⟩
  exact ⟨List.nodup_singleton v, ⟨List.cons_ne_nil v [], rfl⟩,
    fun x hx => by simpa [List.mem_singleton.mp hx] using huv, trivial⟩

private lemma mem_multifan_of_mem_chain {n k : ℕ} {G : SimpleGraph (Fin n)}
    {c : Sym2 (Fin n) → Option (Fin k)} {u v x : Fin n} {L : List (Fin n)}
    (hchain : IsVizingChain G c u v L) (hx : x ∈ L) :
    x ∈ multifan G c u v := by
  rcases hchain with ⟨hnd, ⟨hL, hhead⟩, hadj, hstep⟩
  simp only [multifan, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  refine ⟨hadj x hx, takeUntilPred (· = x) L, ?_, takeUntilPred_ne_nil _ hL, ?_⟩
  · refine ⟨takeUntilPred_nodup _ hnd,
      ⟨takeUntilPred_ne_nil _ hL, (takeUntilPred_head _ hL).trans hhead⟩,
      fun y hy => hadj y (takeUntilPred_subset _ hy),
      chainStep_takeUntilPred (· = x) hstep (fun _ _ _ => rfl) (fun _ _ => rfl)⟩
  · exact takeUntilPred_getLast_pred (· = x) hL ⟨x, hx, rfl⟩

private lemma multifan_closed {n k : ℕ} {G : SimpleGraph (Fin n)}
    {c : Sym2 (Fin n) → Option (Fin k)} {u v y w : Fin n} {γ : Fin k}
    (hy : y ∈ multifan G c u v) (hγ : γ ∈ miss c y)
    (huw : G.Adj u w) (hcol : c s(u, w) = some γ) :
    w ∈ multifan G c u v := by
  simp only [multifan, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
  obtain ⟨_, L, hchain, hL, hlast⟩ := hy
  by_cases hwL : w ∈ L
  · exact mem_multifan_of_mem_chain hchain hwL
  · rcases hchain with ⟨hnd, ⟨_, hhead⟩, hadj, hstep⟩
    simp only [multifan, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    refine ⟨huw, L ++ [w], ?_, List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil w []),
      List.getLast_append_singleton L⟩
    refine ⟨List.nodup_append.mpr ⟨hnd, List.nodup_singleton w, fun a ha b hb hab => ?_⟩,
      ⟨List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil w []), ?_⟩,
      fun x hx => ?_, chainStep_append_singleton.mpr ⟨hstep, fun _ => ⟨γ, hlast ▸ hγ, hcol⟩⟩⟩
    · subst hab
      rw [List.mem_singleton] at hb
      exact hwL (hb ▸ ha)
    · rw [List.head_append_of_ne_nil hL]
      exact hhead
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hxL | rfl
      · exact hadj x hxL
      · exact huw

private lemma multifan_disjoint_miss_u {n k : ℕ} {G : SimpleGraph (Fin n)}
    {u v : Fin n} (huv : G.Adj u v) (hnc : ¬ IsEdgeColorable G k)
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring (G.deleteEdges {s(u, v)}) c)
    {y : Fin n} (hy : y ∈ multifan G c u v) :
    Disjoint (miss c u) (miss c y) := by
  rw [Finset.disjoint_left]
  intro β hβu hβy
  simp only [multifan, Finset.mem_filter] at hy
  obtain ⟨_, L, hchain, hL, hlast⟩ := hy
  exact chain_shift_contra huv hnc L c hc hchain hL β hβu (hlast.symm ▸ hβy)

private lemma multifan_pairwiseDisjoint_miss {n k : ℕ} {G : SimpleGraph (Fin n)}
    {u v : Fin n} (huv : G.Adj u v) (hnc : ¬ IsEdgeColorable G k)
    (hmax : G.maxDegree ≤ k)
    {c : Sym2 (Fin n) → Option (Fin k)} (hc : IsProperColoring (G.deleteEdges {s(u, v)}) c) :
    ((multifan G c u v : Set (Fin n)).PairwiseDisjoint (miss c)) := by
  intro y hy z hz hyz
  have hy' : y ∈ multifan G c u v := Finset.mem_coe.mp hy
  have hz' : z ∈ multifan G c u v := Finset.mem_coe.mp hz
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro α hαy hαz
  have hdu : (G.deleteEdges {s(u, v)}).degree u < k :=
    (degree_deleteEdge_lt huv).trans_le ((G.degree_le_maxDegree u).trans hmax)
  obtain ⟨β, hβu⟩ := miss_nonempty_of_degree_lt hc hdu
  have hβ_not_W : ∀ w ∈ multifan G c u v, β ∉ miss c w := fun w hw hβw =>
    Finset.disjoint_left.mp (multifan_disjoint_miss_u huv hnc hc hw) hβu hβw
  have hy_ne_u : y ≠ u :=
    ((G.mem_neighborFinset u y).mp (Finset.mem_filter.mp hy').1).ne.symm
  have hz_ne_u : z ≠ u :=
    ((G.mem_neighborFinset u z).mp (Finset.mem_filter.mp hz').1).ne.symm
  have hnot_both : ¬ ((kempeGraph c α β).Reachable u y ∧ (kempeGraph c α β).Reachable u z) := by
    rintro ⟨huy, huz⟩
    exact hyz (kempe_at_most_one_other_endpoint hc (Or.inr hβu) (Or.inl hαy) (Or.inl hαz)
      hy_ne_u hz_ne_u huy huz)
  have hex_unreach : ∃ w ∈ multifan G c u v, α ∈ miss c w ∧ ¬ (kempeGraph c α β).Reachable w u := by
    by_cases huy : (kempeGraph c α β).Reachable u y
    · have hnuz : ¬ (kempeGraph c α β).Reachable u z := fun huz => hnot_both ⟨huy, huz⟩
      exact ⟨z, hz', hαz, fun hzu => hnuz hzu.symm⟩
    · exact ⟨y, hy', hαy, fun hyu => huy hyu.symm⟩
  obtain ⟨w₀, hw₀, hαw₀, hnr_u⟩ := hex_unreach
  let c' := kempeSwap c α β w₀
  have hc' : IsProperColoring (G.deleteEdges {s(u, v)}) c' :=
    isProperColoring_kempeSwap hc α β w₀
  have hβu' : β ∈ miss c' u := by
    rw [miss_kempeSwap_of_not_reachable hc hnr_u]
    exact hβu
  have hw₀' := hw₀
  simp only [multifan, Finset.mem_filter] at hw₀'
  obtain ⟨_, L, hchain, hL, hlast⟩ := hw₀'
  let P : Fin n → Prop := fun x => (kempeGraph c α β).Reachable w₀ x ∧ α ∈ miss c x
  have hexP : ∃ x ∈ L, P x :=
    ⟨w₀, hlast ▸ List.getLast_mem hL, SimpleGraph.Reachable.refl w₀, hαw₀⟩
  let L' := takeUntilPred P L
  have hL'_ne : L' ≠ [] := takeUntilPred_ne_nil P hL
  have hL'_chain : IsVizingChain G c' u v L' := by
    rcases hchain with ⟨hnd, ⟨_, hhead⟩, hadj, hstep⟩
    refine ⟨takeUntilPred_nodup P hnd,
      ⟨hL'_ne, (takeUntilPred_head P hL).trans hhead⟩,
      fun x hx => hadj x (takeUntilPred_subset P hx), ?_⟩
    refine chainStep_takeUntilPred P hstep ?_ ?_
    · intro x hxL hnPx
      have hxW : x ∈ multifan G c u v :=
        mem_multifan_of_mem_chain ⟨hnd, ⟨hL, hhead⟩, hadj, hstep⟩ hxL
      by_cases hrx : (kempeGraph c α β).Reachable w₀ x
      · have hαx : α ∉ miss c x := fun h => hnPx ⟨hrx, h⟩
        exact miss_kempeSwap_of_not_mem hc hαx (hβ_not_W x hxW)
      · exact miss_kempeSwap_of_not_reachable hc hrx
    · intro x _
      exact kempeSwap_eq_of_not_reachable hc hnr_u x
  have hPlast : P (L'.getLast hL'_ne) := takeUntilPred_getLast_pred P hL hexP
  have hβlast' : β ∈ miss c' (L'.getLast hL'_ne) := by
    rw [mem_miss_kempeSwap_of_reachable hPlast.1, swapColor_right]
    exact hPlast.2
  exact chain_shift_contra huv hnc L' c' hc' hL'_chain hL'_ne β hβu' hβlast'

private lemma vizing_adjacency_lemma {n : ℕ} {G : SimpleGraph (Fin n)}
    (hcrit : IsCritical G) {u v : Fin n} (huv : G.Adj u v) :
    max 2 (G.maxDegree - G.degree v + 1) ≤
      ((G.neighborFinset u).filter (fun w => G.degree w = G.maxDegree)).card := by
  let Δ := G.maxDegree
  let H := G.deleteEdges {s(u, v)}
  have hH_col : IsEdgeColorable H Δ :=
    hcrit.2.2 s(u, v) (G.mem_edgeSet.mpr huv)
  obtain ⟨c, hc⟩ := isProperColoring_iff_isEdgeColorable.mpr hH_col
  let W := multifan G c u v
  let W' := W.erase v
  let M := W.biUnion (miss c)
  have hvW : v ∈ W := mem_multifan_self huv
  have hW_sub : W ⊆ G.neighborFinset u := Finset.filter_subset _ _
  have hM_le_W' : M.card ≤ W'.card := by
    have hspec : ∀ γ ∈ M, ∃ w ∈ W', c s(u, w) = some γ := by
      intro γ hγ
      rw [Finset.mem_biUnion] at hγ
      obtain ⟨y, hyW, hγy⟩ := hγ
      have hγ_not_u : γ ∉ miss c u :=
        Finset.disjoint_right.mp (multifan_disjoint_miss_u huv hcrit.2.1 hc hyW) hγy
      rw [mem_miss_iff] at hγ_not_u
      push Not at hγ_not_u
      obtain ⟨w, hw⟩ := hγ_not_u
      have huw_H : H.Adj u w := adj_of_eq_some hc hw
      have huw_G : G.Adj u w := (SimpleGraph.deleteEdges_adj.mp huw_H).1
      have hw_ne_v : w ≠ v := by
        intro hwv
        subst hwv
        exact (SimpleGraph.deleteEdges_adj.mp huw_H).2 (by simp)
      have hwW : w ∈ W := multifan_closed hyW hγy huw_G hw
      exact ⟨w, Finset.mem_erase.mpr ⟨hw_ne_v, hwW⟩, hw⟩
    let f : Fin Δ → Fin n := fun γ =>
      if h : γ ∈ M then Classical.choose (hspec γ h) else u
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro γ hγ
      have hγ' : γ ∈ M := Finset.mem_coe.mp hγ
      simp only [Finset.mem_coe, f, dif_pos hγ']
      exact (Classical.choose_spec (hspec γ hγ')).1
    · intro γ₁ hγ₁ γ₂ hγ₂ heq
      have hγ₁' : γ₁ ∈ M := Finset.mem_coe.mp hγ₁
      have hγ₂' : γ₂ ∈ M := Finset.mem_coe.mp hγ₂
      simp only [f, dif_pos hγ₁', dif_pos hγ₂'] at heq
      have h1 := (Classical.choose_spec (hspec γ₁ hγ₁')).2
      have h2 := (Classical.choose_spec (hspec γ₂ hγ₂')).2
      rw [heq] at h1
      exact Option.some.inj (h1.symm.trans h2)
  have hM_eq : M.card = ∑ y ∈ W, (miss c y).card :=
    Finset.card_biUnion (multifan_pairwiseDisjoint_miss huv hcrit.2.1 le_rfl hc)
  have hmiss_v : (miss c v).card = Δ - G.degree v + 1 := by
    rw [card_miss hc v]
    dsimp only [H]
    rw [degree_deleteEdge_eq_sub_one huv]
    have hdv1 : 1 ≤ G.degree v := critical_one_le_degree hcrit v
    have hdvΔ : G.degree v ≤ Δ := G.degree_le_maxDegree v
    omega
  have hmiss_other : ∀ y ∈ W', (miss c y).card = Δ - G.degree y := by
    intro y hy
    have hy_ne_v : y ≠ v := (Finset.mem_erase.mp hy).1
    have hyW : y ∈ W := (Finset.mem_erase.mp hy).2
    have hy_ne_u : y ≠ u :=
      ((G.mem_neighborFinset u y).mp (hW_sub hyW)).ne.symm
    rw [card_miss hc y]
    dsimp only [H]
    rw [degree_deleteEdge_eq_of_ne hy_ne_u hy_ne_v]
  let W_max := W'.filter (fun y => G.degree y = Δ)
  let W_lt := W'.filter (fun y => ¬ G.degree y = Δ)
  have hW'_split : W_max.card + W_lt.card = W'.card :=
    Finset.card_filter_add_card_filter_not (fun y => G.degree y = Δ)
  have hWlt_le : W_lt.card ≤ ∑ y ∈ W', (miss c y).card := by
    calc
      W_lt.card = ∑ _y ∈ W_lt, 1 := by simp
      _ ≤ ∑ y ∈ W_lt, (miss c y).card := by
        apply Finset.sum_le_sum
        intro y hy
        have hyW' : y ∈ W' := (Finset.mem_filter.mp hy).1
        have hne : G.degree y ≠ Δ := (Finset.mem_filter.mp hy).2
        have hle : G.degree y ≤ Δ := G.degree_le_maxDegree y
        rw [hmiss_other y hyW']
        omega
      _ ≤ ∑ y ∈ W', (miss c y).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_split : (miss c v).card + ∑ y ∈ W', (miss c y).card = M.card := by
    rw [hM_eq]
    exact Finset.add_sum_erase W (fun y => (miss c y).card) hvW
  have hbound_Wmax : Δ - G.degree v + 1 ≤ W_max.card := by
    omega
  let N_max := (G.neighborFinset u).filter (fun w => G.degree w = Δ)
  have hWmax_sub : W_max ⊆ N_max.erase v := by
    intro y hy
    simp only [W_max, W', N_max, Finset.mem_filter, Finset.mem_erase] at hy ⊢
    exact ⟨hy.1.1, hW_sub hy.1.2, hy.2⟩
  have hbound_erase : Δ - G.degree v + 1 ≤ (N_max.erase v).card :=
    hbound_Wmax.trans (Finset.card_le_card hWmax_sub)
  have hdvΔ : G.degree v ≤ Δ := G.degree_le_maxDegree v
  by_cases hdv_eq : G.degree v = Δ
  · have hvN : v ∈ N_max := by
      simp only [N_max, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨huv, hdv_eq⟩
    have hcard_N : N_max.card = (N_max.erase v).card + 1 := by
      have := Finset.card_erase_add_one hvN
      omega
    change max 2 (Δ - G.degree v + 1) ≤ N_max.card
    omega
  · have hcard_le : (N_max.erase v).card ≤ N_max.card :=
      Finset.card_le_card (Finset.erase_subset v N_max)
    change max 2 (Δ - G.degree v + 1) ≤ N_max.card
    omega

/-! ### Section 6: Resolved regimes of H1.2 -/

private lemma sum_degree_indep_le_compl {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    ∑ x ∈ S, G.degree x ≤ ∑ y ∈ Sᶜ, G.degree y := by
  have hleft : ∑ x ∈ S, G.degree x = ∑ x ∈ S, ∑ y ∈ Sᶜ, if G.Adj x y then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_compl]
    exact ⟨fun hxy => ⟨fun hy => hind x hx y hy hxy, hxy⟩, fun h => h.2⟩
  rw [hleft, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hx ⊢
  exact hx.2.symm

private lemma indep_bound_of_all_maxDegree {n : ℕ} {G : SimpleGraph (Fin n)}
    (hpos : 0 < G.maxDegree)
    {S : Finset (Fin n)} (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (hall : ∀ x ∈ S, G.degree x = G.maxDegree) :
    2 * S.card ≤ n := by
  have h1 : G.maxDegree * S.card = ∑ x ∈ S, G.degree x := by
    calc
      G.maxDegree * S.card = S.card * G.maxDegree := Nat.mul_comm _ _
      _ = ∑ _x ∈ S, G.maxDegree := by simp
      _ = ∑ x ∈ S, G.degree x := Finset.sum_congr rfl (fun x hx => (hall x hx).symm)
  have h2 : ∑ x ∈ S, G.degree x ≤ ∑ y ∈ Sᶜ, G.degree y :=
    sum_degree_indep_le_compl G S hind
  have h3 : ∑ y ∈ Sᶜ, G.degree y ≤ G.maxDegree * Sᶜ.card := by
    calc
      ∑ y ∈ Sᶜ, G.degree y ≤ ∑ _y ∈ Sᶜ, G.maxDegree :=
        Finset.sum_le_sum (fun y _ => G.degree_le_maxDegree y)
      _ = Sᶜ.card * G.maxDegree := by simp
      _ = G.maxDegree * Sᶜ.card := Nat.mul_comm _ _
  have hmul : G.maxDegree * S.card ≤ G.maxDegree * Sᶜ.card := by omega
  have hcard_le : S.card ≤ Sᶜ.card := Nat.le_of_mul_le_mul_left hmul hpos
  have hcompl : S.card + Sᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  omega

private lemma indep_bound_of_overfull {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (hover : G.maxDegree * (n - 1) < 2 * G.edgeFinset.card) :
    2 * S.card ≤ n := by
  have hhand : ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v : Fin n, G.degree v =
      (∑ x ∈ S, G.degree x) + (∑ y ∈ Sᶜ, G.degree y) :=
    (Finset.sum_add_sum_compl S (fun v => G.degree v)).symm
  have hdouble : ∑ x ∈ S, G.degree x ≤ ∑ y ∈ Sᶜ, G.degree y :=
    sum_degree_indep_le_compl G S hind
  have hupper : ∑ y ∈ Sᶜ, G.degree y ≤ G.maxDegree * Sᶜ.card := by
    calc
      ∑ y ∈ Sᶜ, G.degree y ≤ ∑ _y ∈ Sᶜ, G.maxDegree :=
        Finset.sum_le_sum (fun y _ => G.degree_le_maxDegree y)
      _ = Sᶜ.card * G.maxDegree := by simp
      _ = G.maxDegree * Sᶜ.card := Nat.mul_comm _ _
  have hlt : G.maxDegree * (n - 1) < G.maxDegree * (2 * Sᶜ.card) := by
    have : 2 * G.edgeFinset.card ≤ 2 * (G.maxDegree * Sᶜ.card) := by omega
    calc
      G.maxDegree * (n - 1) < 2 * G.edgeFinset.card := hover
      _ ≤ 2 * (G.maxDegree * Sᶜ.card) := this
      _ = G.maxDegree * (2 * Sᶜ.card) := by ring
  have hlt' : n - 1 < 2 * Sᶜ.card := Nat.lt_of_mul_lt_mul_left hlt
  have hcompl : S.card + Sᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  omega

/-! ### Section 7: Assembly of H1 -/

private lemma h1_proof : OMA.R_vizing_independence_critical_graphs_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro n G hcrit
    exact ⟨critical_not_isBipartite hcrit,
      critical_two_le_degree hcrit,
      fun u v huv => vizing_adjacency_lemma hcrit huv⟩
  · intro n G hcrit S hind hcase
    have hpos : 0 < G.maxDegree := by
      have := critical_two_le_maxDegree hcrit
      omega
    rcases hcase with hle2 | hover | hall
    · apply indep_bound_of_all_maxDegree hpos hind
      intro x _
      have h2x : 2 ≤ G.degree x := critical_two_le_degree hcrit x
      have hxΔ : G.degree x ≤ G.maxDegree := G.degree_le_maxDegree x
      omega
    · exact indep_bound_of_overfull hind hover
    · exact indep_bound_of_all_maxDegree hpos hind hall

end OMA.P_vizing_independence_critical_graphs_R1_H1

theorem OMA.solution : OMA.R_vizing_independence_critical_graphs_R1.H1 :=
  OMA.P_vizing_independence_critical_graphs_R1_H1.h1_proof
