import OMAReductions.R_arxiv_2005_01272_R1

-- Credit: @dynamicwebpaige

/-!
# Combinatorial Involution Proof of `OMA.R_arxiv_2005_01272_R1.H1`

Proves the unconditional exact involution identities and modulo-`k` congruences
relating `NT(m, k, n)` and `Mω(m, k, n)` to ordinary Dyson rank counts `N(m, k, n)`
and Andrews-Garvan crank counts `M(m, k, n)`:

1. Ferrers conjugation on multisets (`conjParts`) and partitions (`conj`), establishing
   `conj (conj p) = p`, `rank (conj p) = -rank p`, and
   `p.parts.card - (conj p).parts.card = -rank p` for every partition `p : Nat.Partition n`.
2. The explicit Andrews-Garvan-Kim crank involution (`tau`) for all `n ≥ 2`, establishing
   `tau (tau p) = p`, `crank (tau p) = -crank p`, and
   `numOnes p - numOnes (tau p) = -crank p`.
3. Reindexing sums along an arbitrary sign-reversing involution (`sum_sub_involution` and
   `sum_sub_involution_modEq`) yields both the exact sum identities and the mod-`k`
   congruences for `NT` (all `n`) and `Mω` (all `n ≥ 2`).
4. Direct verification of the degenerate cases `n = 0` (`1 ≤ m < k`) and `n = 1`
   (`2 ≤ m`, `m + 2 ≤ k`), where all filtered sets are empty.
-/

section

open OMA.S_arxiv_2005_01272 OMA.R_arxiv_2005_01272_R1
open Classical

/-! ### Section 1: Multiset utilities and Ferrers conjugation -/

private lemma exists_mem_eq_sup {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, x = s.sup := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | @cons a t ih =>
    rcases eq_or_ne t 0 with rfl | ht
    · exact ⟨a, Multiset.mem_cons_self a 0, by simp⟩
    · obtain ⟨y, hy, hyeq⟩ := ih ht
      by_cases h : a ≤ t.sup
      · refine ⟨y, Multiset.mem_cons_of_mem hy, ?_⟩
        rw [Multiset.sup_cons, sup_eq_right.mpr h, hyeq]
      · refine ⟨a, Multiset.mem_cons_self a t, ?_⟩
        rw [Multiset.sup_cons, sup_eq_left.mpr (le_of_not_ge h)]

private lemma le_sup_of_mem {s : Multiset ℕ} {x : ℕ} (hx : x ∈ s) : x ≤ s.sup :=
  Multiset.le_sup hx

private lemma sup_le_of_forall {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, x ≤ m) : s.sup ≤ m :=
  Multiset.sup_le.mpr h

private lemma count_map_add (t : Multiset ℕ) (c x : ℕ) :
    (t.map (fun y => y + c)).count x = if c ≤ x then t.count (x - c) else 0 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
    split_ifs with h1 h2 h3 <;> omega

private lemma card_filter_le (p : ℕ → Prop) [DecidablePred p] (s : Multiset ℕ) :
    (s.filter p).card ≤ s.card :=
  Multiset.card_le_card (Multiset.filter_le p s)

private lemma count_map_sub_filter (t : Multiset ℕ) (c x : ℕ) (hx : 0 < x) :
    ((t.map (fun y => y - c)).filter (fun y => 0 < y)).count x = t.count (x + c) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons]
    by_cases hpos : 0 < a - c
    · rw [Multiset.filter_cons_of_pos _ hpos, Multiset.count_cons, Multiset.count_cons, ih]
      split_ifs <;> omega
    · rw [Multiset.filter_cons_of_neg _ hpos, Multiset.count_cons, ih]
      split_ifs <;> omega

private lemma sum_map_add_const (t : Multiset ℕ) (c : ℕ) :
    (t.map (fun y => y + c)).sum = t.sum + t.card * c := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    ring

private def peel (s : Multiset ℕ) : Multiset ℕ :=
  (s.filter (fun x => 1 < x)).map (fun x => x - 1)

private lemma peel_pos (s : Multiset ℕ) : ∀ y ∈ peel s, 0 < y := by
  intro y hy
  simp only [peel, Multiset.mem_map, Multiset.mem_filter] at hy
  obtain ⟨x, ⟨_, hx1⟩, rfl⟩ := hy
  omega

private lemma peel_card_le (s : Multiset ℕ) : (peel s).card ≤ s.card := by
  simp only [peel, Multiset.card_map]
  exact card_filter_le _ _

private lemma peel_sup {s : Multiset ℕ} (hs : s ≠ 0) : (peel s).sup = s.sup - 1 := by
  apply le_antisymm
  · apply sup_le_of_forall
    intro y hy
    simp only [peel, Multiset.mem_map, Multiset.mem_filter] at hy
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hy
    have := le_sup_of_mem hx
    omega
  · by_cases h1 : s.sup ≤ 1
    · omega
    · obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_sup hs
      have hx1 : 1 < x := by omega
      have hmem : x - 1 ∈ peel s := by
        simp only [peel, Multiset.mem_map, Multiset.mem_filter]
        exact ⟨x, ⟨hx, hx1⟩, rfl⟩
      have := le_sup_of_mem hmem
      omega

private lemma peel_sum {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) :
    s.sum = s.card + (peel s).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [peel]
  | @cons a t ih =>
    have ha : 0 < a := hs_pos a (Multiset.mem_cons_self a t)
    have ht : ∀ x ∈ t, 0 < x := fun x hx => hs_pos x (Multiset.mem_cons_of_mem hx)
    have ih' := ih ht
    unfold peel at ih' ⊢
    by_cases h1 : 1 < a
    · rw [Multiset.filter_cons_of_pos (p := fun x => 1 < x) _ h1, Multiset.map_cons,
        Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons]
      omega
    · rw [Multiset.filter_cons_of_neg (p := fun x => 1 < x) _ h1,
        Multiset.sum_cons, Multiset.card_cons]
      omega

private lemma peel_recover {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) :
    (peel s).map (fun x => x + 1) + Multiset.replicate (s.card - (peel s).card) 1 = s := by
  have hcard : s.card - (peel s).card = s.count 1 := by
    have hsplit : s = s.filter (fun x => 1 < x) + s.filter (fun x => ¬ 1 < x) :=
      (Multiset.filter_add_not _ s).symm
    have hfilt : s.filter (fun x => ¬ 1 < x) = Multiset.replicate (s.count 1) 1 := by
      ext x
      simp only [Multiset.count_filter, Multiset.count_replicate]
      by_cases hx : x = 0
      · subst hx
        have h0 : s.count 0 = 0 :=
          Multiset.count_eq_zero.mpr (fun h => by have := hs_pos 0 h; omega)
        simp [h0]
      · by_cases hx1 : x = 1
        · subst hx1; simp
        · simp [show ¬ (1 : ℕ) = x by omega, show (1 : ℕ) < x by omega]
    have hcards := congrArg Multiset.card hsplit
    rw [Multiset.card_add, hfilt, Multiset.card_replicate] at hcards
    simp only [peel, Multiset.card_map]
    omega
  rw [hcard]
  ext x
  rw [Multiset.count_add, count_map_add, Multiset.count_replicate]
  by_cases hx : x = 0
  · subst hx
    have h0 : s.count 0 = 0 :=
      Multiset.count_eq_zero.mpr (fun h => by have := hs_pos 0 h; omega)
    simp [h0]
  · by_cases hx1 : x = 1
    · subst hx1
      have h0 : (peel s).count 0 = 0 :=
        Multiset.count_eq_zero.mpr (fun h => by have := peel_pos s 0 h; omega)
      simp [h0]
    · have hpeel : (peel s).count (x - 1) = s.count x := by
        have hpos : 0 < x - 1 := by omega
        have heq : peel s = ((s.map (fun y => y - 1)).filter (fun y => 0 < y)) := by
          rw [peel, Multiset.filter_map]
          congr 1
          ext y
          simp only [Multiset.count_filter, Function.comp]
          split_ifs <;> omega
        rw [heq, count_map_sub_filter s 1 (x - 1) hpos]
        congr 1
        omega
      simp only [show (1 : ℕ) ≤ x by omega, ↓reduceIte, show (1 : ℕ) ≠ x by omega, add_zero, hpeel]

private def conjParts (s : Multiset ℕ) : Multiset ℕ :=
  (Finset.Icc 1 s.sup).val.map (fun j => (s.filter (fun x => j ≤ x)).card)

private lemma conjParts_zero : conjParts 0 = 0 := by
  simp [conjParts]

private lemma conjParts_card (s : Multiset ℕ) : (conjParts s).card = s.sup := by
  simp [conjParts]

private lemma conjParts_pos (s : Multiset ℕ) : ∀ y ∈ conjParts s, 0 < y := by
  intro y hy
  simp only [conjParts, Multiset.mem_map, Finset.mem_val, Finset.mem_Icc] at hy
  obtain ⟨j, ⟨hj1, hjsup⟩, rfl⟩ := hy
  have hs : s ≠ 0 := by
    intro h0
    subst h0
    simp at hjsup
    omega
  obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_sup hs
  exact Multiset.card_pos_iff_exists_mem.mpr ⟨x, Multiset.mem_filter.mpr ⟨hx, by omega⟩⟩

private lemma conjParts_le_card (s : Multiset ℕ) : ∀ y ∈ conjParts s, y ≤ s.card := by
  intro y hy
  simp only [conjParts, Multiset.mem_map] at hy
  obtain ⟨j, _, rfl⟩ := hy
  exact card_filter_le _ _

private lemma conjParts_eq_cons_peel {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) (hs : s ≠ 0) :
    conjParts s = s.card ::ₘ conjParts (peel s) := by
  obtain ⟨x0, hx0, hx0eq⟩ := exists_mem_eq_sup hs
  have hsup1 : 1 ≤ s.sup := by
    have := hs_pos x0 hx0
    omega
  have hIcc : Finset.Icc 1 s.sup =
      insert 1 ((Finset.Icc 1 (s.sup - 1)).image (fun j => j + 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro ⟨hj1, hjs⟩
      by_cases h : j = 1
      · left; exact h
      · right; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, ⟨hk1, hks⟩, rfl⟩)
      · exact ⟨le_rfl, hsup1⟩
      · omega
  have h1not : (1 : ℕ) ∉ (Finset.Icc 1 (s.sup - 1)).image (fun j => j + 1) := by
    simp only [Finset.mem_image, Finset.mem_Icc]
    rintro ⟨k, ⟨hk1, _⟩, hk⟩
    omega
  have hinj : Set.InjOn (fun j : ℕ => j + 1) (Finset.Icc 1 (s.sup - 1)) :=
    fun _ _ _ _ h => Nat.succ.inj h
  have hval : (Finset.Icc 1 s.sup).val =
      1 ::ₘ ((Finset.Icc 1 (s.sup - 1)).val.map (fun j => j + 1)) := by
    rw [hIcc, Finset.insert_val_of_notMem h1not, Finset.image_val_of_injOn hinj]
  unfold conjParts
  rw [hval, Multiset.map_cons, Multiset.map_map, peel_sup hs]
  congr 1
  · have hfilt : s.filter (fun x => 1 ≤ x) = s :=
      Multiset.filter_eq_self.mpr (fun x hx => hs_pos x hx)
    rw [hfilt]
  · apply Multiset.map_congr rfl
    intro j hj
    simp only [Finset.mem_val, Finset.mem_Icc] at hj
    simp only [Function.comp, peel]
    rw [Multiset.filter_map, Multiset.card_map, Multiset.filter_filter]
    congr 1
    ext x
    simp only [Multiset.count_filter, Function.comp]
    split_ifs <;> omega

private lemma conjParts_sum (s : Multiset ℕ) (hs_pos : ∀ x ∈ s, 0 < x) :
    (conjParts s).sum = s.sum := by
  generalize hm : s.sup = m
  induction m using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    rcases eq_or_ne s 0 with rfl | hs
    · simp [conjParts_zero]
    · obtain ⟨x0, hx0, hx0eq⟩ := exists_mem_eq_sup hs
      have hsup_pos : 0 < s.sup := by have := hs_pos x0 hx0; omega
      rw [conjParts_eq_cons_peel hs_pos hs, Multiset.sum_cons, peel_sum hs_pos]
      congr 1
      exact ih (s.sup - 1) (by omega) (peel s) (peel_pos s) (peel_sup hs)

private lemma conjParts_sup (s : Multiset ℕ) (hs_pos : ∀ x ∈ s, 0 < x) :
    (conjParts s).sup = s.card := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [conjParts_zero]
  · rw [conjParts_eq_cons_peel hs_pos hs, Multiset.sup_cons]
    apply sup_eq_left.mpr
    apply sup_le_of_forall
    intro y hy
    exact le_trans (conjParts_le_card (peel s) y hy) (peel_card_le s)

private lemma conjParts_cons_of_ge {a : ℕ} {t : Multiset ℕ}
    (ht : ∀ x ∈ t, x ≤ a) :
    conjParts (a ::ₘ t) = (conjParts t).map (fun x => x + 1) + Multiset.replicate (a - t.sup) 1 := by
  have htsup : t.sup ≤ a := sup_le_of_forall ht
  have hsup : (a ::ₘ t).sup = a := by
    rw [Multiset.sup_cons, sup_eq_left.mpr htsup]
  have hdisj : Disjoint (Finset.Icc 1 t.sup) (Finset.Icc (t.sup + 1) a) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2
    omega
  have hunion : Finset.Icc 1 a = Finset.Icc 1 t.sup ∪ Finset.Icc (t.sup + 1) a := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hval : (Finset.Icc 1 a).val = (Finset.Icc 1 t.sup).val + (Finset.Icc (t.sup + 1) a).val := by
    rw [hunion, ← Finset.disjUnion_eq_union _ _ hdisj]
    rfl
  unfold conjParts
  rw [hsup, hval, Multiset.map_add]
  congr 1
  · rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro j hj
    simp only [Finset.mem_val, Finset.mem_Icc] at hj
    simp only [Function.comp, Multiset.filter_cons_of_pos _ (show j ≤ a by omega),
      Multiset.card_cons]
  · have hconst : (Finset.Icc (t.sup + 1) a).val.map
        (fun j => ((a ::ₘ t).filter (fun x => j ≤ x)).card) =
        (Finset.Icc (t.sup + 1) a).val.map (fun _ => 1) := by
      apply Multiset.map_congr rfl
      intro j hj
      simp only [Finset.mem_val, Finset.mem_Icc] at hj
      rw [Multiset.filter_cons_of_pos _ (show j ≤ a by omega), Multiset.card_cons]
      have hfilt0 : t.filter (fun x => j ≤ x) = 0 := by
        apply Multiset.filter_eq_nil.mpr
        intro x hx
        have := le_sup_of_mem hx
        omega
      rw [hfilt0, Multiset.card_zero]
    rw [hconst, Multiset.map_const', Finset.card_val, Nat.card_Icc]
    congr 1
    omega

private lemma conjParts_invol (s : Multiset ℕ) (hs_pos : ∀ x ∈ s, 0 < x) :
    conjParts (conjParts s) = s := by
  generalize hm : s.sup = m
  induction m using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    rcases eq_or_ne s 0 with rfl | hs
    · simp [conjParts_zero]
    · obtain ⟨x0, hx0, _⟩ := exists_mem_eq_sup hs
      have hsup_pos : 0 < s.sup := by have := hs_pos x0 hx0; omega
      rw [conjParts_eq_cons_peel hs_pos hs]
      rw [conjParts_cons_of_ge (fun y hy => le_trans (conjParts_le_card _ y hy) (peel_card_le s))]
      rw [conjParts_sup (peel s) (peel_pos s)]
      rw [ih (s.sup - 1) (by omega) (peel s) (peel_pos s) (peel_sup hs)]
      exact peel_recover hs_pos

/-! ### Section 2: General sign-reversing involution reindexing -/

private lemma modEq_sub_iff_neg {k m : ℕ} (hmk : m ≤ k) (z : ℤ) :
    z ≡ (m : ℤ) [ZMOD k] ↔ -z ≡ ((k - m : ℕ) : ℤ) [ZMOD k] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, Nat.cast_sub hmk]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨1 - q, by linarith⟩
  · rintro ⟨q, hq⟩
    exact ⟨1 - q, by linarith⟩

private lemma finset_sum_modEq {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (k : ℤ)
    (h : ∀ x ∈ s, f x ≡ g x [ZMOD k]) :
    ∑ x ∈ s, f x ≡ ∑ x ∈ s, g x [ZMOD k] := by
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

private lemma sum_sub_involution {n k m : ℕ}
    (f : Nat.Partition n → Nat.Partition n)
    (stat : Nat.Partition n → ℤ)
    (wt : Nat.Partition n → ℤ)
    (hmk : m ≤ k)
    (hinv : ∀ p, f (f p) = p)
    (hstat : ∀ p, stat (f p) = -stat p)
    (hwt : ∀ p, wt p - wt (f p) = -stat p) :
    (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => stat p ≡ (m : ℤ) [ZMOD k]), wt p) -
    (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => stat p ≡ ((k - m : ℕ) : ℤ) [ZMOD k]), wt p) =
      -(∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => stat p ≡ (m : ℤ) [ZMOD k]), stat p) := by
  have hsum2 :
      (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => stat p ≡ ((k - m : ℕ) : ℤ) [ZMOD k]), wt p) =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => stat p ≡ (m : ℤ) [ZMOD k]), wt (f p) := by
    symm
    refine Finset.sum_nbij f ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [hstat p]
      exact (modEq_sub_iff_neg hmk (stat p)).mp hp
    · intro p₁ _ p₂ _ heq
      have := congrArg f heq
      rwa [hinv p₁, hinv p₂] at this
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨f q, ?_, hinv q⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsq : -stat (f q) = stat q := by rw [hstat q, neg_neg]
      exact (modEq_sub_iff_neg hmk (stat (f q))).mpr (hsq.symm ▸ hq)
  rw [hsum2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  exact hwt p

private lemma sum_sub_involution_modEq {n k m : ℕ}
    (f : Nat.Partition n → Nat.Partition n)
    (stat : Nat.Partition n → ℤ)
    (wt : Nat.Partition n → ℤ)
    (hmk : m ≤ k)
    (hinv : ∀ p, f (f p) = p)
    (hstat : ∀ p, stat (f p) = -stat p)
    (hwt : ∀ p, wt p - wt (f p) = -stat p) :
    (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => stat p ≡ (m : ℤ) [ZMOD k]), wt p) -
    (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => stat p ≡ ((k - m : ℕ) : ℤ) [ZMOD k]), wt p) ≡
      -(m : ℤ) * (((Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => stat p ≡ (m : ℤ) [ZMOD k])).card : ℤ) [ZMOD k] := by
  rw [sum_sub_involution f stat wt hmk hinv hstat hwt]
  have hsum :
      (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => stat p ≡ (m : ℤ) [ZMOD k]), stat p) ≡
      (m : ℤ) * (((Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => stat p ≡ (m : ℤ) [ZMOD k])).card : ℤ) [ZMOD k] := by
    have hconst :
        (m : ℤ) * (((Finset.univ : Finset (Nat.Partition n)).filter
            (fun p => stat p ≡ (m : ℤ) [ZMOD k])).card : ℤ) =
        ∑ _p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
            (fun p => stat p ≡ (m : ℤ) [ZMOD k]), (m : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hconst]
    apply finset_sum_modEq
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  simpa [neg_mul] using hsum.neg

/-! ### Section 3: Dyson rank Ferrers conjugation on `Nat.Partition n` -/

private def conj {n : ℕ} (p : Nat.Partition n) : Nat.Partition n where
  parts := conjParts p.parts
  parts_pos hi := conjParts_pos p.parts _ hi
  parts_sum := by
    rw [conjParts_sum p.parts (fun x hx => p.parts_pos hx), p.parts_sum]

private lemma conj_invol {n : ℕ} (p : Nat.Partition n) : conj (conj p) = p :=
  Nat.Partition.ext (conjParts_invol p.parts (fun _ hx => p.parts_pos hx))

private lemma rank_conj {n : ℕ} (p : Nat.Partition n) : rank (conj p) = -rank p := by
  unfold rank conj
  dsimp only
  rw [conjParts_sup p.parts (fun x hx => p.parts_pos hx), conjParts_card p.parts]
  ring

private lemma card_sub_conj_card {n : ℕ} (p : Nat.Partition n) :
    (Multiset.card p.parts : ℤ) - (Multiset.card (conj p).parts : ℤ) = -rank p := by
  unfold rank conj
  dsimp only
  rw [conjParts_card p.parts]
  ring

private lemma NT_involution_identities (n k m : ℕ) (_hk : 1 ≤ k) (_hm : 1 ≤ m) (hmk : m < k) :
    NT m k n - NT (k - m) k n =
      -(∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => rank p ≡ (m : ℤ) [ZMOD k]), rank p) ∧
    NT m k n - NT (k - m) k n ≡
      -(m : ℤ) * (((Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => rank p ≡ (m : ℤ) [ZMOD k])).card : ℤ) [ZMOD k] := by
  refine ⟨?_, ?_⟩
  · exact sum_sub_involution conj rank (fun p => (Multiset.card p.parts : ℤ))
      (le_of_lt hmk) conj_invol rank_conj card_sub_conj_card
  · exact sum_sub_involution_modEq conj rank (fun p => (Multiset.card p.parts : ℤ))
      (le_of_lt hmk) conj_invol rank_conj card_sub_conj_card

/-! ### Section 4: Explicit Andrews-Garvan-Kim crank involution for `n ≥ 2` -/

private def crankParts (s : Multiset ℕ) : ℤ :=
  if s.count 1 = 0 then (s.sup : ℤ)
  else ((s.filter (fun x => s.count 1 < x)).card : ℤ) - (s.count 1 : ℤ)

private def tau1 (s : Multiset ℕ) : Multiset ℕ :=
  s.erase s.sup + Multiset.replicate s.sup 1

private def tau2 (s : Multiset ℕ) : Multiset ℕ :=
  s.count 1 ::ₘ s.filter (fun x => 1 < x)

private def tau3 (s : Multiset ℕ) : Multiset ℕ :=
  let a := s.count 1
  let gt := s.filter (fun x => a < x)
  let b := gt.card
  let alpha := (gt.map (fun x => x - (a + 1))).filter (fun x => 0 < x)
  let beta := s.filter (fun x => 2 ≤ x ∧ x ≤ a)
  let alphaT := conjParts alpha
  let k := alphaT.count 1
  let betaNew := alphaT.filter (fun x => 2 ≤ x)
  let alphaNewT := beta + Multiset.replicate k 1
  let alphaNew := conjParts alphaNewT
  let gtNew := alphaNew.map (fun x => x + (b + 1)) +
    Multiset.replicate (a - alphaNew.card) (b + 1)
  gtNew + betaNew + Multiset.replicate b 1

private def tauParts (s : Multiset ℕ) : Multiset ℕ :=
  if s.count 1 = 0 then tau1 s
  else if (s.filter (fun x => s.count 1 < x)).card = 0 then tau2 s
  else tau3 s

/-! #### Branch 1 (`a = 0`) -/

private lemma tau1_sup_ge_two {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) (hs_sum : 2 ≤ s.sum)
    (ha : s.count 1 = 0) : 2 ≤ s.sup ∧ s.sup ∈ s := by
  have hsne : s ≠ 0 := by
    intro h0; subst h0; simp at hs_sum
  obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_sup hsne
  have hxpos : 0 < x := hs_pos x hx
  have hxne1 : x ≠ 1 := by
    intro h1; subst h1
    exact (Multiset.count_eq_zero.mp ha) hx
  exact ⟨by omega, hxeq ▸ hx⟩

private lemma tau1_pos {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) :
    ∀ y ∈ tau1 s, 0 < y := by
  intro y hy
  simp only [tau1, Multiset.mem_add, Multiset.mem_replicate] at hy
  rcases hy with hy | ⟨_, rfl⟩
  · exact hs_pos y (Multiset.mem_of_mem_erase hy)
  · omega

private lemma tau1_sum {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) (hs_sum : 2 ≤ s.sum)
    (ha : s.count 1 = 0) : (tau1 s).sum = s.sum := by
  have hmem := (tau1_sup_ge_two hs_pos hs_sum ha).2
  have hsum : s.sup + (s.erase s.sup).sum = s.sum := by
    rw [← Multiset.sum_cons, Multiset.cons_erase hmem]
  simp only [tau1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
  omega

private lemma tau1_count_one {s : Multiset ℕ} (ha : s.count 1 = 0) :
    (tau1 s).count 1 = s.sup := by
  have her : (s.erase s.sup).count 1 = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro h
    exact (Multiset.count_eq_zero.mp ha) (Multiset.mem_of_mem_erase h)
  simp [tau1, Multiset.count_add, her]

private lemma tau1_gt_card {s : Multiset ℕ} (ha : s.count 1 = 0) :
    ((tau1 s).filter (fun x => (tau1 s).count 1 < x)).card = 0 := by
  rw [tau1_count_one ha]
  apply Multiset.card_eq_zero.mpr
  apply Multiset.filter_eq_nil.mpr
  intro y hy
  simp only [tau1, Multiset.mem_add, Multiset.mem_replicate] at hy
  rcases hy with hy | ⟨hsup, rfl⟩
  · have := le_sup_of_mem (Multiset.mem_of_mem_erase hy)
    omega
  · omega

private lemma tau2_tau1 {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) (hs_sum : 2 ≤ s.sum)
    (ha : s.count 1 = 0) : tau2 (tau1 s) = s := by
  have hmem := (tau1_sup_ge_two hs_pos hs_sum ha).2
  unfold tau2
  rw [tau1_count_one ha]
  have hfilt : (tau1 s).filter (fun x => 1 < x) = s.erase s.sup := by
    unfold tau1
    rw [Multiset.filter_add]
    have h1 : (s.erase s.sup).filter (fun x => 1 < x) = s.erase s.sup := by
      apply Multiset.filter_eq_self.mpr
      intro x hx
      have hx' := Multiset.mem_of_mem_erase hx
      have hpos := hs_pos x hx'
      have hne1 : x ≠ 1 := fun h => (Multiset.count_eq_zero.mp ha) (h ▸ hx')
      omega
    have h2 : (Multiset.replicate s.sup 1).filter (fun x => 1 < x) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro x hx
      rw [(Multiset.mem_replicate.mp hx).2]
      omega
    rw [h1, h2, add_zero]
  rw [hfilt, Multiset.cons_erase hmem]

/-! #### Branch 2 (`a ≥ 1`, `b = 0`) -/

private lemma tau2_count_ge_two {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) (hs_sum : 2 ≤ s.sum)
    (ha : s.count 1 ≠ 0) (hb : (s.filter (fun x => s.count 1 < x)).card = 0) :
    2 ≤ s.count 1 := by
  by_contra hlt
  have ha1 : s.count 1 = 1 := by omega
  have hle1 : ∀ x ∈ s, x = 1 := by
    intro x hx
    have hnot : ¬ s.count 1 < x := by
      intro hgt
      have hmem : x ∈ s.filter (fun y => s.count 1 < y) := Multiset.mem_filter.mpr ⟨hx, hgt⟩
      have := Multiset.card_pos_iff_exists_mem.mpr ⟨x, hmem⟩
      omega
    have hpos := hs_pos x hx
    omega
  have hs_eq : s = Multiset.replicate (s.count 1) 1 := by
    ext x
    rw [Multiset.count_replicate]
    split_ifs with h
    · subst h; rfl
    · exact Multiset.count_eq_zero.mpr (fun hx => h (hle1 x hx).symm)
  rw [hs_eq, ha1] at hs_sum
  simp at hs_sum

private lemma tau2_pos {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) (hs_sum : 2 ≤ s.sum)
    (ha : s.count 1 ≠ 0) (hb : (s.filter (fun x => s.count 1 < x)).card = 0) :
    ∀ y ∈ tau2 s, 0 < y := by
  have ha2 := tau2_count_ge_two hs_pos hs_sum ha hb
  intro y hy
  simp only [tau2, Multiset.mem_cons, Multiset.mem_filter] at hy
  rcases hy with rfl | ⟨_, hy1⟩ <;> omega

private lemma split_gt_one {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) :
    s = s.filter (fun x => 1 < x) + Multiset.replicate (s.count 1) 1 := by
  ext x
  simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  by_cases hx : x = 0
  · subst hx
    have h0 : s.count 0 = 0 :=
      Multiset.count_eq_zero.mpr (fun h => by have := hs_pos 0 h; omega)
    simp [h0]
  · by_cases hx1 : x = 1
    · subst hx1; simp
    · simp [show (1 : ℕ) < x by omega, show (1 : ℕ) ≠ x by omega]

private lemma tau2_sum {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) :
    (tau2 s).sum = s.sum := by
  have hsp := split_gt_one hs_pos
  have hsum := congrArg Multiset.sum hsp
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
  simp only [tau2, Multiset.sum_cons]
  omega

private lemma tau2_count_one {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) (hs_sum : 2 ≤ s.sum)
    (ha : s.count 1 ≠ 0) (hb : (s.filter (fun x => s.count 1 < x)).card = 0) :
    (tau2 s).count 1 = 0 := by
  have ha2 := tau2_count_ge_two hs_pos hs_sum ha hb
  simp only [tau2, Multiset.count_cons, Multiset.count_filter]
  split_ifs <;> omega

private lemma tau2_sup {s : Multiset ℕ}
    (hb : (s.filter (fun x => s.count 1 < x)).card = 0) :
    (tau2 s).sup = s.count 1 := by
  simp only [tau2, Multiset.sup_cons]
  apply sup_eq_left.mpr
  apply sup_le_of_forall
  intro x hx
  have hxs := (Multiset.mem_filter.mp hx).1
  by_contra hgt
  have hmem : x ∈ s.filter (fun y => s.count 1 < y) :=
    Multiset.mem_filter.mpr ⟨hxs, by omega⟩
  have := Multiset.card_pos_iff_exists_mem.mpr ⟨x, hmem⟩
  omega

private lemma tau1_tau2 {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x)
    (hb : (s.filter (fun x => s.count 1 < x)).card = 0) :
    tau1 (tau2 s) = s := by
  unfold tau1
  rw [tau2_sup hb]
  simp only [tau2, Multiset.erase_cons_head]
  exact (split_gt_one hs_pos).symm

/-! #### Branch 3 (`a ≥ 1`, `b ≥ 1`) -/

private lemma split_three {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) (ha : 1 ≤ s.count 1) :
    s = s.filter (fun x => s.count 1 < x) +
      s.filter (fun x => 2 ≤ x ∧ x ≤ s.count 1) +
      Multiset.replicate (s.count 1) 1 := by
  ext x
  simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  by_cases hx : x = 0
  · subst hx
    have h0 : s.count 0 = 0 :=
      Multiset.count_eq_zero.mpr (fun h => by have := hs_pos 0 h; omega)
    simp [h0]
  · by_cases hx1 : x = 1
    · subst hx1
      simp only [show ¬ s.count 1 < 1 by omega, show ¬ (2 ≤ 1 ∧ 1 ≤ s.count 1) by omega,
        ↓reduceIte, zero_add]
    · simp only [show (1 : ℕ) ≠ x by omega, ↓reduceIte, add_zero]
      split_ifs <;> omega

private lemma gt_decompose {gt : Multiset ℕ} {a : ℕ} (hgt : ∀ x ∈ gt, a < x) :
    let alpha := (gt.map (fun x => x - (a + 1))).filter (fun x => 0 < x)
    alpha.card ≤ gt.card ∧
    alpha.map (fun x => x + (a + 1)) + Multiset.replicate (gt.card - alpha.card) (a + 1) = gt ∧
    gt.sum = alpha.sum + gt.card * (a + 1) := by
  intro alpha
  have halpha_eq : alpha = (gt.filter (fun x => a + 1 < x)).map (fun x => x - (a + 1)) := by
    simp only [alpha, Multiset.filter_map]
    congr 1
    ext x
    simp only [Multiset.count_filter, Function.comp]
    split_ifs <;> omega
  have hcard_le : alpha.card ≤ gt.card := by
    rw [halpha_eq, Multiset.card_map]
    exact card_filter_le _ _
  have hcnt : gt.card - alpha.card = gt.count (a + 1) := by
    have hsp : gt = gt.filter (fun x => a + 1 < x) + gt.filter (fun x => ¬ a + 1 < x) :=
      (Multiset.filter_add_not _ gt).symm
    have hfilt : gt.filter (fun x => ¬ a + 1 < x) = Multiset.replicate (gt.count (a + 1)) (a + 1) := by
      ext x
      simp only [Multiset.count_filter, Multiset.count_replicate]
      by_cases hxeq : x = a + 1
      · subst hxeq; simp
      · by_cases hx : a < x
        · simp [show a + 1 < x by omega, show a + 1 ≠ x by omega]
        · have h0 : gt.count x = 0 :=
            Multiset.count_eq_zero.mpr (fun h => hx (hgt x h))
          simp [show ¬ a + 1 < x by omega, show a + 1 ≠ x by omega, h0]
    have hc := congrArg Multiset.card hsp
    rw [Multiset.card_add, hfilt, Multiset.card_replicate] at hc
    rw [halpha_eq, Multiset.card_map]
    omega
  have hrec : alpha.map (fun x => x + (a + 1)) + Multiset.replicate (gt.card - alpha.card) (a + 1) = gt := by
    rw [hcnt]
    ext x
    rw [Multiset.count_add, count_map_add, Multiset.count_replicate]
    by_cases hx : x < a + 1
    · have h0 : gt.count x = 0 :=
        Multiset.count_eq_zero.mpr (fun h => by have := hgt x h; omega)
      simp [show ¬ a + 1 ≤ x by omega, show a + 1 ≠ x by omega, h0]
    · by_cases hxeq : x = a + 1
      · subst hxeq
        have ha0 : alpha.count 0 = 0 :=
          Multiset.count_eq_zero.mpr (fun h => by
            have := (Multiset.mem_filter.mp h).2; omega)
        simp [ha0]
      · have hpos : 0 < x - (a + 1) := by omega
        have h1 : alpha.count (x - (a + 1)) = gt.count x := by
          rw [count_map_sub_filter gt (a + 1) (x - (a + 1)) hpos]
          congr 1; omega
        simp only [show a + 1 ≤ x by omega, ↓reduceIte, show a + 1 ≠ x by omega, add_zero, h1]
  have hsum : gt.sum = alpha.sum + gt.card * (a + 1) := by
    have hs := congrArg Multiset.sum hrec
    rw [Multiset.sum_add, sum_map_add_const, Multiset.sum_replicate, smul_eq_mul] at hs
    have hmul : alpha.card * (a + 1) + (gt.card - alpha.card) * (a + 1) = gt.card * (a + 1) := by
      rw [← add_mul, Nat.add_sub_of_le hcard_le]
    omega
  exact ⟨hcard_le, hrec, hsum⟩

private lemma tau3_properties {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x)
    (ha : s.count 1 ≠ 0) (hb : (s.filter (fun x => s.count 1 < x)).card ≠ 0) :
    let a := s.count 1
    let gt := s.filter (fun x => a < x)
    let b := gt.card
    let alpha := (gt.map (fun x => x - (a + 1))).filter (fun x => 0 < x)
    let beta := s.filter (fun x => 2 ≤ x ∧ x ≤ a)
    let alphaT := conjParts alpha
    let k := alphaT.count 1
    let betaNew := alphaT.filter (fun x => 2 ≤ x)
    let alphaNewT := beta + Multiset.replicate k 1
    let alphaNew := conjParts alphaNewT
    let gtNew := alphaNew.map (fun x => x + (b + 1)) +
      Multiset.replicate (a - alphaNew.card) (b + 1)
    (∀ y ∈ tau3 s, 0 < y) ∧
    (tau3 s).sum = s.sum ∧
    (tau3 s).count 1 = b ∧
    (tau3 s).filter (fun x => b < x) = gtNew ∧
    gtNew.card = a ∧
    (tau3 s).filter (fun x => 2 ≤ x ∧ x ≤ b) = betaNew ∧
    (gtNew.map (fun x => x - (b + 1))).filter (fun x => 0 < x) = alphaNew := by
  intro a gt b alpha beta alphaT k betaNew alphaNewT alphaNew gtNew
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
  have hgt_mem : ∀ x ∈ gt, a < x := fun x hx => (Multiset.mem_filter.mp hx).2
  obtain ⟨halpha_le, _, hgt_sum⟩ := gt_decompose hgt_mem
  change gt.sum = alpha.sum + b * (a + 1) at hgt_sum
  have halpha_pos : ∀ x ∈ alpha, 0 < x := fun x hx => (Multiset.mem_filter.mp hx).2
  have halphaT_pos : ∀ x ∈ alphaT, 0 < x := conjParts_pos alpha
  have halphaT_le : ∀ x ∈ alphaT, x ≤ b := fun x hx =>
    le_trans (conjParts_le_card alpha x hx) halpha_le
  have halphaT_split : alphaT = betaNew + Multiset.replicate k 1 := by
    ext x
    simp only [betaNew, k, Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hx : x = 0
    · subst hx
      have h0 : alphaT.count 0 = 0 :=
        Multiset.count_eq_zero.mpr (fun h => by have := halphaT_pos 0 h; omega)
      simp [h0]
    · by_cases hx1 : x = 1
      · subst hx1; simp
      · simp [show (2 : ℕ) ≤ x by omega, show (1 : ℕ) ≠ x by omega]
  have halphaT_sum : betaNew.sum + k = alpha.sum := by
    have hs := congrArg Multiset.sum halphaT_split
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
    rw [conjParts_sum alpha halpha_pos] at hs
    omega
  have halphaNewT_pos : ∀ x ∈ alphaNewT, 0 < x := by
    intro x hx
    simp only [alphaNewT, Multiset.mem_add, beta, Multiset.mem_filter, Multiset.mem_replicate] at hx
    rcases hx with ⟨_, hx2, _⟩ | ⟨_, rfl⟩ <;> omega
  have halphaNewT_le : ∀ x ∈ alphaNewT, x ≤ a := by
    intro x hx
    simp only [alphaNewT, Multiset.mem_add, beta, Multiset.mem_filter, Multiset.mem_replicate] at hx
    rcases hx with ⟨_, _, hxa⟩ | ⟨_, rfl⟩ <;> omega
  have halphaNew_card_le : alphaNew.card ≤ a := by
    rw [conjParts_card alphaNewT]
    exact sup_le_of_forall halphaNewT_le
  have halphaNew_pos : ∀ x ∈ alphaNew, 0 < x := conjParts_pos alphaNewT
  have halphaNew_sum : alphaNew.sum = beta.sum + k := by
    rw [conjParts_sum alphaNewT halphaNewT_pos]
    simp [alphaNewT]
  have hgtNew_gt : ∀ x ∈ gtNew, b < x := by
    intro x hx
    simp only [gtNew, Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate] at hx
    rcases hx with ⟨y, _, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hbetaNew_bounds : ∀ x ∈ betaNew, 2 ≤ x ∧ x ≤ b := by
    intro x hx
    have h1 := Multiset.mem_filter.mp hx
    exact ⟨h1.2, halphaT_le x h1.1⟩
  have hgtNew_card : gtNew.card = a := by
    simp only [gtNew, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
    omega
  have hgtNew_sum : gtNew.sum = beta.sum + k + a * (b + 1) := by
    simp only [gtNew, Multiset.sum_add, sum_map_add_const, Multiset.sum_replicate, smul_eq_mul]
    rw [halphaNew_sum]
    have hmul : alphaNew.card * (b + 1) + (a - alphaNew.card) * (b + 1) = a * (b + 1) := by
      rw [← add_mul, Nat.add_sub_of_le halphaNew_card_le]
    omega
  have htau3_eq : tau3 s = gtNew + betaNew + Multiset.replicate b 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, hgtNew_card, ?_, ?_⟩
  · intro y hy
    rw [htau3_eq] at hy
    simp only [Multiset.mem_add, Multiset.mem_replicate] at hy
    rcases hy with (hy | hy) | ⟨_, rfl⟩
    · have := hgtNew_gt y hy; omega
    · have := (hbetaNew_bounds y hy).1; omega
    · omega
  · have hsp := congrArg Multiset.sum (split_three hs_pos ha1)
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsp
    change s.sum = gt.sum + beta.sum + a at hsp
    rw [htau3_eq]
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    rw [hgtNew_sum]
    have hcross : a * (b + 1) + b = b * (a + 1) + a := by ring
    omega
  · rw [htau3_eq]
    simp only [Multiset.count_add, Multiset.count_replicate_self]
    have h1 : gtNew.count 1 = 0 :=
      Multiset.count_eq_zero.mpr (fun h => by have := hgtNew_gt 1 h; omega)
    have h2 : betaNew.count 1 = 0 :=
      Multiset.count_eq_zero.mpr (fun h => by have := (hbetaNew_bounds 1 h).1; omega)
    omega
  · rw [htau3_eq, Multiset.filter_add, Multiset.filter_add]
    have h1 : gtNew.filter (fun x => b < x) = gtNew :=
      Multiset.filter_eq_self.mpr hgtNew_gt
    have h2 : betaNew.filter (fun x => b < x) = 0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => by have := (hbetaNew_bounds x hx).2; omega)
    have h3 : (Multiset.replicate b 1).filter (fun x => b < x) = 0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega)
    rw [h1, h2, h3, add_zero, add_zero]
  · rw [htau3_eq, Multiset.filter_add, Multiset.filter_add]
    have h1 : gtNew.filter (fun x => 2 ≤ x ∧ x ≤ b) = 0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => by have := hgtNew_gt x hx; omega)
    have h2 : betaNew.filter (fun x => 2 ≤ x ∧ x ≤ b) = betaNew :=
      Multiset.filter_eq_self.mpr hbetaNew_bounds
    have h3 : (Multiset.replicate b 1).filter (fun x => 2 ≤ x ∧ x ≤ b) = 0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega)
    rw [h1, h2, h3, zero_add, add_zero]
  · ext x
    by_cases hx : x = 0
    · subst hx
      have h1 : ((gtNew.map (fun y => y - (b + 1))).filter (fun y => 0 < y)).count 0 = 0 :=
        Multiset.count_eq_zero.mpr (fun h => by have := (Multiset.mem_filter.mp h).2; omega)
      have h2 : alphaNew.count 0 = 0 :=
        Multiset.count_eq_zero.mpr (fun h => by have := halphaNew_pos 0 h; omega)
      rw [h1, h2]
    · have hpos : 0 < x := by omega
      rw [count_map_sub_filter gtNew (b + 1) x hpos]
      simp only [gtNew, Multiset.count_add, count_map_add, Multiset.count_replicate]
      simp only [show b + 1 ≤ x + (b + 1) by omega, ↓reduceIte,
        show b + 1 ≠ x + (b + 1) by omega, add_zero, Nat.add_sub_cancel]

private lemma tau3_eq_of_eq {t : Multiset ℕ} {a' b' k' : ℕ}
    {gt' alpha' beta' alphaT' betaNew' alphaNewT' alphaNew' gtNew' : Multiset ℕ}
    (ha' : t.count 1 = a')
    (hgt' : t.filter (fun x => a' < x) = gt')
    (hb' : gt'.card = b')
    (halpha' : (gt'.map (fun x => x - (a' + 1))).filter (fun x => 0 < x) = alpha')
    (hbeta' : t.filter (fun x => 2 ≤ x ∧ x ≤ a') = beta')
    (halphaT' : conjParts alpha' = alphaT')
    (hk' : alphaT'.count 1 = k')
    (hbetaNew' : alphaT'.filter (fun x => 2 ≤ x) = betaNew')
    (halphaNewT' : beta' + Multiset.replicate k' 1 = alphaNewT')
    (halphaNew' : conjParts alphaNewT' = alphaNew')
    (hgtNew' : alphaNew'.map (fun x => x + (b' + 1)) +
      Multiset.replicate (a' - alphaNew'.card) (b' + 1) = gtNew') :
    tau3 t = gtNew' + betaNew' + Multiset.replicate b' 1 := by
  subst ha' hgt' hb' halpha' hbeta' halphaT' hk' hbetaNew' halphaNewT' halphaNew' hgtNew'
  rfl

private lemma tau3_invol {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x)
    (ha : s.count 1 ≠ 0) (hb : (s.filter (fun x => s.count 1 < x)).card ≠ 0) :
    tau3 (tau3 s) = s := by
  have ha1 : 1 ≤ s.count 1 := by omega
  set a := s.count 1
  set gt := s.filter (fun x => a < x)
  set b := gt.card
  set alpha := (gt.map (fun x => x - (a + 1))).filter (fun x => 0 < x)
  set beta := s.filter (fun x => 2 ≤ x ∧ x ≤ a)
  set alphaT := conjParts alpha
  set k := alphaT.count 1
  set betaNew := alphaT.filter (fun x => 2 ≤ x)
  set alphaNewT := beta + Multiset.replicate k 1
  set alphaNew := conjParts alphaNewT
  set gtNew := alphaNew.map (fun x => x + (b + 1)) +
    Multiset.replicate (a - alphaNew.card) (b + 1)
  obtain ⟨_, _, hcnt1, hflt_gt, hgtNew_card, hflt_beta, halpha'⟩ :=
    tau3_properties hs_pos ha hb
  have hgt_mem : ∀ x ∈ gt, a < x := fun x hx => (Multiset.mem_filter.mp hx).2
  have halpha_pos : ∀ x ∈ alpha, 0 < x := fun x hx => (Multiset.mem_filter.mp hx).2
  have halphaT_pos : ∀ x ∈ alphaT, 0 < x := conjParts_pos alpha
  have halphaNewT_pos : ∀ x ∈ alphaNewT, 0 < x := by
    intro x hx
    simp only [alphaNewT, Multiset.mem_add, beta, Multiset.mem_filter, Multiset.mem_replicate] at hx
    rcases hx with ⟨_, hx2, _⟩ | ⟨_, rfl⟩ <;> omega
  have hconj_alphaNew : conjParts alphaNew = alphaNewT :=
    conjParts_invol alphaNewT halphaNewT_pos
  have hk' : alphaNewT.count 1 = k := by
    have hbeta1 : beta.count 1 = 0 :=
      Multiset.count_eq_zero.mpr (fun h => by
        have := (Multiset.mem_filter.mp h).2; omega)
    simp [alphaNewT, Multiset.count_add, hbeta1]
  have hbetaNew' : alphaNewT.filter (fun x => 2 ≤ x) = beta := by
    simp only [alphaNewT, Multiset.filter_add]
    have h1 : beta.filter (fun x => 2 ≤ x) = beta :=
      Multiset.filter_eq_self.mpr (fun x hx => (Multiset.mem_filter.mp hx).2.1)
    have h2 : (Multiset.replicate k 1).filter (fun x => 2 ≤ x) = 0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega)
    rw [h1, h2, add_zero]
  have halphaNewT' : betaNew + Multiset.replicate k 1 = alphaT := by
    ext x
    simp only [betaNew, k, Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hx : x = 0
    · subst hx
      have h0 : alphaT.count 0 = 0 :=
        Multiset.count_eq_zero.mpr (fun h => by have := halphaT_pos 0 h; omega)
      simp [h0]
    · by_cases hx1 : x = 1
      · subst hx1; simp
      · simp [show (2 : ℕ) ≤ x by omega, show (1 : ℕ) ≠ x by omega]
  have halphaNew' : conjParts alphaT = alpha :=
    conjParts_invol alpha halpha_pos
  have hgtNew' : alpha.map (fun x => x + (a + 1)) +
      Multiset.replicate (b - alpha.card) (a + 1) = gt :=
    (gt_decompose hgt_mem).2.1
  rw [tau3_eq_of_eq hcnt1 hflt_gt hgtNew_card halpha' hflt_beta hconj_alphaNew hk' hbetaNew'
    halphaNewT' halphaNew' hgtNew']
  exact (split_three hs_pos ha1).symm

/-! #### Combined properties of `tauParts` and `tau` -/

private lemma tauParts_pos {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) (hs_sum : 2 ≤ s.sum) :
    ∀ y ∈ tauParts s, 0 < y := by
  unfold tauParts
  split_ifs with ha hb
  · exact tau1_pos hs_pos
  · exact tau2_pos hs_pos hs_sum ha hb
  · exact (tau3_properties hs_pos ha hb).1

private lemma tauParts_sum {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) (hs_sum : 2 ≤ s.sum) :
    (tauParts s).sum = s.sum := by
  unfold tauParts
  split_ifs with ha hb
  · exact tau1_sum hs_pos hs_sum ha
  · exact tau2_sum hs_pos
  · exact (tau3_properties hs_pos ha hb).2.1

private lemma tauParts_invol {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x) (hs_sum : 2 ≤ s.sum) :
    tauParts (tauParts s) = s := by
  by_cases ha : s.count 1 = 0
  · have hstep : tauParts s = tau1 s := by rw [tauParts, if_pos ha]
    have hsup2 := (tau1_sup_ge_two hs_pos hs_sum ha).1
    have hc1 : (tau1 s).count 1 ≠ 0 := by rw [tau1_count_one ha]; omega
    have hgt0 : ((tau1 s).filter (fun x => (tau1 s).count 1 < x)).card = 0 := tau1_gt_card ha
    rw [hstep, tauParts, if_neg hc1, if_pos hgt0]
    exact tau2_tau1 hs_pos hs_sum ha
  · by_cases hb : (s.filter (fun x => s.count 1 < x)).card = 0
    · have hstep : tauParts s = tau2 s := by rw [tauParts, if_neg ha, if_pos hb]
      have hc0 : (tau2 s).count 1 = 0 := tau2_count_one hs_pos hs_sum ha hb
      rw [hstep, tauParts, if_pos hc0]
      exact tau1_tau2 hs_pos hb
    · have hstep : tauParts s = tau3 s := by rw [tauParts, if_neg ha, if_neg hb]
      obtain ⟨_, _, hcnt1, hflt_gt, hgtNew_card, _, _⟩ := tau3_properties hs_pos ha hb
      have hc1 : (tau3 s).count 1 ≠ 0 := by rw [hcnt1]; exact hb
      have hgt1 : ((tau3 s).filter (fun x => (tau3 s).count 1 < x)).card ≠ 0 := by
        rw [hcnt1, hflt_gt, hgtNew_card]; exact ha
      rw [hstep, tauParts, if_neg hc1, if_neg hgt1]
      exact tau3_invol hs_pos ha hb

private lemma tauParts_crank_and_ones {s : Multiset ℕ} (hs_pos : ∀ x ∈ s, 0 < x)
    (hs_sum : 2 ≤ s.sum) :
    crankParts (tauParts s) = -crankParts s ∧
    (s.count 1 : ℤ) - ((tauParts s).count 1 : ℤ) = -crankParts s := by
  by_cases ha : s.count 1 = 0
  · have hstep : tauParts s = tau1 s := by rw [tauParts, if_pos ha]
    have hsup2 := (tau1_sup_ge_two hs_pos hs_sum ha).1
    have hc1 : (tau1 s).count 1 = s.sup := tau1_count_one ha
    have hne : (tau1 s).count 1 ≠ 0 := by omega
    have hgt0 : ((tau1 s).filter (fun x => (tau1 s).count 1 < x)).card = 0 := tau1_gt_card ha
    rw [hstep, crankParts, if_neg hne, crankParts, if_pos ha, hgt0, hc1, ha]
    simp
  · by_cases hb : (s.filter (fun x => s.count 1 < x)).card = 0
    · have hstep : tauParts s = tau2 s := by rw [tauParts, if_neg ha, if_pos hb]
      have hc0 : (tau2 s).count 1 = 0 := tau2_count_one hs_pos hs_sum ha hb
      have hsup : (tau2 s).sup = s.count 1 := tau2_sup hb
      rw [hstep, crankParts, if_pos hc0, crankParts, if_neg ha, hsup, hc0, hb]
      simp
    · have hstep : tauParts s = tau3 s := by rw [tauParts, if_neg ha, if_neg hb]
      obtain ⟨_, _, hcnt1, hflt_gt, hgtNew_card, _, _⟩ := tau3_properties hs_pos ha hb
      have hne : (tau3 s).count 1 ≠ 0 := by rw [hcnt1]; exact hb
      rw [hstep, crankParts, if_neg hne, crankParts, if_neg ha, hcnt1, hflt_gt, hgtNew_card]
      constructor <;> ring

private def tau {n : ℕ} (hn : 2 ≤ n) (p : Nat.Partition n) : Nat.Partition n where
  parts := tauParts p.parts
  parts_pos hi := tauParts_pos (fun _ hx => p.parts_pos hx) (by rw [p.parts_sum]; exact hn) _ hi
  parts_sum := by
    rw [tauParts_sum (fun _ hx => p.parts_pos hx) (by rw [p.parts_sum]; exact hn), p.parts_sum]

private lemma tau_invol {n : ℕ} (hn : 2 ≤ n) (p : Nat.Partition n) :
    tau hn (tau hn p) = p :=
  Nat.Partition.ext (tauParts_invol (fun _ hx => p.parts_pos hx) (by rw [p.parts_sum]; exact hn))

private lemma crank_tau {n : ℕ} (hn : 2 ≤ n) (p : Nat.Partition n) :
    crank (tau hn p) = -crank p :=
  (tauParts_crank_and_ones (fun _ hx => p.parts_pos hx) (by rw [p.parts_sum]; exact hn)).1

private lemma numOnes_sub_tau {n : ℕ} (hn : 2 ≤ n) (p : Nat.Partition n) :
    (numOnes p : ℤ) - (numOnes (tau hn p) : ℤ) = -crank p :=
  (tauParts_crank_and_ones (fun _ hx => p.parts_pos hx) (by rw [p.parts_sum]; exact hn)).2

private lemma Mω_involution_identities (n k m : ℕ) (hn : 2 ≤ n) (_hk : 1 ≤ k) (_hm : 1 ≤ m)
    (hmk : m < k) :
    Mω m k n - Mω (k - m) k n =
      -(∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => crank p ≡ (m : ℤ) [ZMOD k]), crank p) ∧
    Mω m k n - Mω (k - m) k n ≡
      -(m : ℤ) * (((Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => crank p ≡ (m : ℤ) [ZMOD k])).card : ℤ) [ZMOD k] := by
  refine ⟨?_, ?_⟩
  · exact sum_sub_involution (tau hn) crank (fun p => (numOnes p : ℤ))
      (le_of_lt hmk) (tau_invol hn) (crank_tau hn) (numOnes_sub_tau hn)
  · exact sum_sub_involution_modEq (tau hn) crank (fun p => (numOnes p : ℤ))
      (le_of_lt hmk) (tau_invol hn) (crank_tau hn) (numOnes_sub_tau hn)

/-! ### Section 5: Degenerate edge cases `n = 0` and `n = 1` -/

private lemma not_zero_modEq {k a : ℕ} (ha1 : 1 ≤ a) (hak : a < k) :
    ¬ ((0 : ℤ) ≡ (a : ℤ) [ZMOD k]) := by
  rw [Int.modEq_iff_dvd, sub_zero]
  intro hdvd
  have hle := Int.le_of_dvd (by omega) hdvd
  omega

private lemma Mω_zero_modEq (k m : ℕ) (_hk : 1 ≤ k) (hm : 1 ≤ m) (hmk : m < k) :
    Mω m k 0 - Mω (k - m) k 0 ≡
      -(m : ℤ) * (((Finset.univ : Finset (Nat.Partition 0)).filter
          (fun p => crank p ≡ (m : ℤ) [ZMOD k])).card : ℤ) [ZMOD k] := by
  have hcrank : ∀ p : Nat.Partition 0, crank p = 0 := by
    intro p
    simp [crank, numOnes]
  have hf1 : (Finset.univ : Finset (Nat.Partition 0)).filter
      (fun p => crank p ≡ (m : ℤ) [ZMOD k]) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _
    rw [hcrank p]
    exact not_zero_modEq hm hmk
  have hf2 : (Finset.univ : Finset (Nat.Partition 0)).filter
      (fun p => crank p ≡ ((k - m : ℕ) : ℤ) [ZMOD k]) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _
    rw [hcrank p]
    exact not_zero_modEq (by omega) (by omega)
  unfold Mω
  rw [hf1, hf2]
  simp [Int.ModEq.refl]

private lemma not_neg_one_modEq {k a : ℕ} (ha : a + 1 < k) :
    ¬ ((-1 : ℤ) ≡ (a : ℤ) [ZMOD k]) := by
  rw [Int.modEq_iff_dvd]
  intro hdvd
  have hle := Int.le_of_dvd (by omega) hdvd
  omega

private lemma Mω_one_modEq (k m : ℕ) (_hk : 1 ≤ k) (hm : 2 ≤ m) (hmk : m + 2 ≤ k) :
    Mω m k 1 - Mω (k - m) k 1 ≡
      -(m : ℤ) * (((Finset.univ : Finset (Nat.Partition 1)).filter
          (fun p => crank p ≡ (m : ℤ) [ZMOD k])).card : ℤ) [ZMOD k] := by
  have hcrank : ∀ p : Nat.Partition 1, crank p = -1 := by
    intro p
    simp [crank, numOnes]
  have hf1 : (Finset.univ : Finset (Nat.Partition 1)).filter
      (fun p => crank p ≡ (m : ℤ) [ZMOD k]) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _
    rw [hcrank p]
    exact not_neg_one_modEq (by omega)
  have hf2 : (Finset.univ : Finset (Nat.Partition 1)).filter
      (fun p => crank p ≡ ((k - m : ℕ) : ℤ) [ZMOD k]) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _
    rw [hcrank p]
    exact not_neg_one_modEq (by omega)
  unfold Mω
  rw [hf1, hf2]
  simp [Int.ModEq.refl]

end

/-! ### Main theorem -/

theorem OMA.solution : OMA.R_arxiv_2005_01272_R1.H1 := by
  refine ⟨NT_involution_identities, Mω_involution_identities, Mω_zero_modEq, Mω_one_modEq⟩
