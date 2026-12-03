import OMAStatements.S_arxiv_2502_18065

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for Dreier–Toruńczyk Conjecture 1.17

We prove unconditionally:
1. Bounded merge-width implies bounded flip-width (Dreier–Toruńczyk Theorem 7.6):
   for every `n`, every `G : SimpleGraph (Fin (n + 1))`, and all `r k : ℕ`,
   `HasMergeWidth G (2 * r) k → HasFlipWidth G r (k + 2 ^ k)`.
2. At radius `r = 0`, every graph on `Fin (n + 1)` has merge-width at most `1`.

The remaining forward direction (`bounded flip-width → bounded merge-width`) is
split into two hypotheses:
- `H1`: every class of bounded flips of bounded-degree graphs has bounded
  merge-width at every radius `r`.
- `H2`: every remaining class of bounded flip-width has bounded merge-width at
  every radius `r ≥ 1`.
-/

namespace OMA.R_arxiv_2502_18065_R1

open OMA.S_arxiv_2502_18065

private lemma within_mono_radius {V : Type} {H : SimpleGraph V} {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) {v w : V} (h : Within H r₁ v w) : Within H r₂ v w :=
  let ⟨p, hp⟩ := h
  ⟨p, hp.trans hr⟩

private lemma walk_of_le {V : Type} {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    {v w : V} (p : H₁.Walk v w) : ∃ q : H₂.Walk v w, q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | cons hadj _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.cons (hle hadj) q, by simp [hq]⟩

private lemma within_mono_graph {V : Type} {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    {r : ℕ} {v w : V} (h : Within H₁ r v w) : Within H₂ r v w := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := walk_of_le hle p
  exact ⟨q, hq.le.trans hp⟩

private lemma within_zero_eq {V : Type} {H : SimpleGraph V} {v w : V}
    (h : Within H 0 v w) : v = w := by
  obtain ⟨p, hp⟩ := h
  cases p with
  | nil => rfl
  | cons _ _ => simp at hp

private lemma exists_symm_uniformUnresolved {V : Type} {G R : SimpleGraph V} {P : V → V}
    (hu : UniformUnresolved G R P) :
    ∃ adj : V → V → Bool,
      (∀ a b, adj a b = adj b a) ∧
      ∀ v w, v ≠ w → ¬ R.Adj v w → (G.Adj v w ↔ adj (P v) (P w) = true) := by
  obtain ⟨d, hd⟩ := hu
  refine ⟨fun a b => d a b && d b a, fun a b => Bool.and_comm _ _, ?_⟩
  intro v w hne hnr
  have h1 : G.Adj v w ↔ d (P v) (P w) = true := hd v w hne hnr
  have h2 : G.Adj w v ↔ d (P w) (P v) = true :=
    hd w v hne.symm (fun h => hnr ((R.adj_comm w v).mp h))
  rw [Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨h1.mp h, h2.mp ((G.adj_comm v w).mp h)⟩
  · intro h
    exact h1.mpr h.1

private lemma exists_isFlip_of_color {V α : Type} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (m : ℕ) (f : V → α) (g : α → α → Bool)
    (hcard : (Set.range f).ncard ≤ m) (hsym : ∀ a b, g a b = g b a) :
    ∃ H : SimpleGraph V, IsFlip G H m ∧
      ∀ v w, v ≠ w → (H.Adj v w ↔ if g (f v) (f w) then ¬ G.Adj v w else G.Adj v w) := by
  classical
  let v₀ : V := Classical.arbitrary V
  let rep : α → V := fun a => if h : ∃ u : V, f u = a then Classical.choose h else v₀
  let Q : V → V := fun x => rep (f x)
  have hfQ : ∀ x : V, f (Q x) = f x := by
    intro x
    have hx : ∃ u : V, f u = f x := ⟨x, rfl⟩
    change f (if h : ∃ u : V, f u = f x then Classical.choose h else v₀) = f x
    rw [dif_pos hx]
    exact Classical.choose_spec hx
  have hQcard : (Set.range Q).ncard ≤ m := by
    have hsub : Set.range Q ⊆ rep '' Set.range f := by
      rintro y ⟨x, rfl⟩
      exact ⟨f x, ⟨x, rfl⟩, rfl⟩
    calc (Set.range Q).ncard
        ≤ (rep '' Set.range f).ncard :=
          Set.ncard_le_ncard hsub ((Set.finite_range f).image rep)
      _ ≤ (Set.range f).ncard := Set.ncard_image_le (Set.finite_range f)
      _ ≤ m := hcard
  let H : SimpleGraph V :=
    { Adj := fun v w => v ≠ w ∧ if g (f v) (f w) then ¬ G.Adj v w else G.Adj v w
      symm := ⟨by
        intro v w ⟨hne, h⟩
        refine ⟨hne.symm, ?_⟩
        rw [hsym (f w) (f v)]
        cases hgf : g (f v) (f w) with
        | false =>
          simp only [hgf, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact (G.adj_comm v w).mp h
        | true =>
          simp only [hgf, ↓reduceIte] at h ⊢
          exact fun hadj => h ((G.adj_comm w v).mp hadj)⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  refine ⟨H, ⟨Q, fun a b => g (f a) (f b), hQcard, ?_⟩, fun v w hne => by
    show (v ≠ w ∧ _) ↔ _
    exact and_iff_right hne⟩
  intro v w hne
  show (v ≠ w ∧ if g (f v) (f w) then ¬ G.Adj v w else G.Adj v w) ↔
    if g (f (Q v)) (f (Q w)) then ¬ G.Adj v w else G.Adj v w
  rw [hfQ v, hfQ w]
  exact and_iff_right hne

private lemma range_ncard_le_sum_pow {V : Type} [Fintype V] (s : Set V) (k : ℕ)
    (hs : s.ncard ≤ k) (f : V → s ⊕ (s → Bool)) :
    (Set.range f).ncard ≤ k + 2 ^ k := by
  classical
  have hscard : Fintype.card s = s.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hα : Fintype.card (s ⊕ (s → Bool)) ≤ k + 2 ^ k := by
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_bool, hscard]
    exact Nat.add_le_add hs (Nat.pow_le_pow_right (by omega) hs)
  calc (Set.range f).ncard
      ≤ (Set.univ : Set (s ⊕ (s → Bool))).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card (s ⊕ (s → Bool)) := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ ≤ k + 2 ^ k := hα

private lemma winsIn_base_one {V : Type} [Fintype V] [Nonempty V]
    {G prev R₁ : SimpleGraph V} {r k : ℕ} {P₀ : V → V}
    (hP₀ : Function.Injective P₀)
    (hwidth : ∀ v, (P₀ '' {w | Within R₁ (2 * r) v w}).ncard ≤ k)
    (v : V) (hsub : ∀ w, Within prev r v w → Within R₁ r v w) :
    WinsIn G r (k + 2 ^ k) 1 prev v := by
  classical
  let W : Set V := {w | Within R₁ r v w}
  have hWcard : W.ncard ≤ k := by
    have hWsub : W ⊆ {w | Within R₁ (2 * r) v w} :=
      fun _ hw => within_mono_radius (by omega) hw
    calc W.ncard
        = (P₀ '' W).ncard := (Set.ncard_image_of_injective W hP₀).symm
      _ ≤ (P₀ '' {w | Within R₁ (2 * r) v w}).ncard :=
          Set.ncard_le_ncard (Set.image_mono hWsub) (Set.toFinite _)
      _ ≤ k := hwidth v
  let f : V → W ⊕ (W → Bool) := fun u =>
    if hu : u ∈ W then Sum.inl ⟨u, hu⟩ else Sum.inr (fun w => decide (G.Adj w.1 u))
  let g : (W ⊕ (W → Bool)) → (W ⊕ (W → Bool)) → Bool
    | Sum.inl w₁, Sum.inl w₂ => decide (G.Adj w₁.1 w₂.1)
    | Sum.inl w₁, Sum.inr sig => sig w₁
    | Sum.inr sig, Sum.inl w₂ => sig w₂
    | Sum.inr _, Sum.inr _ => false
  have hsym : ∀ a b, g a b = g b a := by
    intro a b
    cases a with
    | inl w₁ =>
      cases b with
      | inl w₂ =>
        change decide (G.Adj w₁.1 w₂.1) = decide (G.Adj w₂.1 w₁.1)
        exact decide_eq_decide.mpr (G.adj_comm w₁.1 w₂.1)
      | inr sig => rfl
    | inr sig =>
      cases b with
      | inl w₂ => rfl
      | inr sig₂ => rfl
  obtain ⟨next, hflip, hadj⟩ :=
    exists_isFlip_of_color G (k + 2 ^ k) f g (range_ncard_le_sum_pow W k hWcard f) hsym
  refine ⟨next, hflip, fun w hw => Or.inl (fun z hnz => ?_)⟩
  have hwW : w ∈ W := hsub w hw
  have hgf : g (f w) (f z) = decide (G.Adj w z) := by
    by_cases hzW : z ∈ W
    · simp only [f, dif_pos hwW, dif_pos hzW, g]
    · simp only [f, dif_pos hwW, dif_neg hzW, g]
  have hcond := (hadj w z (next.ne_of_adj hnz)).mp hnz
  rw [hgf] at hcond
  by_cases hG : G.Adj w z
  · simp [hG] at hcond
  · simp [hG] at hcond

private lemma winsIn_step {V : Type} [Fintype V] [Nonempty V]
    {G prev R_cur R_next : SimpleGraph V} {r k i : ℕ} {P_cur : V → V}
    (hR_le : R_cur ≤ R_next)
    (hunif : UniformUnresolved G R_cur P_cur)
    (hwidth : ∀ v, (P_cur '' {u | Within R_next (2 * r) v u}).ncard ≤ k)
    (ih : ∀ (prev' : SimpleGraph V) (w : V),
      (∀ z, Within prev' r w z → Within R_cur r w z) →
      WinsIn G r (k + 2 ^ k) i prev' w)
    (v : V) (hsub : ∀ w, Within prev r v w → Within R_next r v w) :
    WinsIn G r (k + 2 ^ k) (i + 1) prev v := by
  classical
  obtain ⟨adj, hsym_adj, hadj_unif⟩ := exists_symm_uniformUnresolved hunif
  let U : Set V := {u | Within R_next (2 * r) v u}
  let S : Set V := P_cur '' U
  have hScard : S.ncard ≤ k := hwidth v
  let f : V → S ⊕ (S → Bool) := fun x =>
    if hx : P_cur x ∈ S then Sum.inl ⟨P_cur x, hx⟩
    else Sum.inr (fun b => adj b.1 (P_cur x))
  let g : (S ⊕ (S → Bool)) → (S ⊕ (S → Bool)) → Bool
    | Sum.inl b₁, Sum.inl b₂ => adj b₁.1 b₂.1
    | Sum.inl b₁, Sum.inr sig => sig b₁
    | Sum.inr sig, Sum.inl b₂ => sig b₂
    | Sum.inr _, Sum.inr _ => false
  have hsym : ∀ a b, g a b = g b a := by
    intro a b
    cases a with
    | inl b₁ =>
      cases b with
      | inl b₂ => exact hsym_adj b₁.1 b₂.1
      | inr sig => rfl
    | inr sig =>
      cases b with
      | inl b₂ => rfl
      | inr sig₂ => rfl
  obtain ⟨next, hflip, hnext_adj⟩ :=
    exists_isFlip_of_color G (k + 2 ^ k) f g (range_ncard_le_sum_pow S k hScard f) hsym
  have hedge : ∀ x y : V, P_cur x ∈ S → next.Adj x y → R_cur.Adj x y := by
    intro x y hx hxy
    by_contra hnotR
    have hne : x ≠ y := next.ne_of_adj hxy
    have hgf : g (f x) (f y) = adj (P_cur x) (P_cur y) := by
      by_cases hy : P_cur y ∈ S
      · simp only [f, dif_pos hx, dif_pos hy, g]
      · simp only [f, dif_pos hx, dif_neg hy, g]
    have hcond := (hnext_adj x y hne).mp hxy
    rw [hgf] at hcond
    have hu := hadj_unif x y hne hnotR
    cases ha : adj (P_cur x) (P_cur y) with
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at hcond
      have htrue := hu.mp hcond
      rw [ha] at htrue
      exact Bool.false_ne_true htrue
    | true =>
      simp only [ha, ↓reduceIte] at hcond
      exact hcond (hu.mpr ha)
  have walk_lift : ∀ {a b : V} (q : next.Walk a b),
      (∃ p₀ : R_next.Walk v a, p₀.length + q.length ≤ 2 * r) →
      ∃ q' : R_cur.Walk a b, q'.length = q.length := by
    intro a b q
    induction q with
    | nil =>
      intro _
      exact ⟨.nil, rfl⟩
    | @cons a a' b haa' qtail ihq =>
      rintro ⟨p₀, hlen⟩
      have haU : a ∈ U := ⟨p₀, by simp only [SimpleGraph.Walk.length_cons] at hlen; omega⟩
      have hRa : R_cur.Adj a a' := hedge a a' ⟨a, haU, rfl⟩ haa'
      have hRna : R_next.Adj a a' := hR_le hRa
      have hp₀' : ∃ p₁ : R_next.Walk v a', p₁.length + qtail.length ≤ 2 * r := by
        refine ⟨p₀.concat hRna, ?_⟩
        rw [SimpleGraph.Walk.length_concat]
        simp only [SimpleGraph.Walk.length_cons] at hlen
        omega
      obtain ⟨qtail', hqtail'⟩ := ihq hp₀'
      exact ⟨.cons hRa qtail', by simp [hqtail']⟩
  refine ⟨next, hflip, fun w hw => Or.inr (ih next w (fun z hz => ?_))⟩
  obtain ⟨p₀, hp₀⟩ := hsub w hw
  obtain ⟨q, hq⟩ := hz
  obtain ⟨q', hq'⟩ := walk_lift q ⟨p₀, by omega⟩
  exact ⟨q', hq'.le.trans hq⟩

private lemma hasFlipWidth_of_hasMergeWidth {n r k : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (hmw : HasMergeWidth G (2 * r) k) : HasFlipWidth G r (k + 2 ^ k) := by
  obtain ⟨t, P, R, hP₀, hPt, hUnif, hStep⟩ := hmw
  have h1le : 1 ≤ k + 2 ^ k := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  cases t with
  | zero =>
    have hsubsing : ∀ x y : Fin (n + 1), x = y := fun x y => hP₀ (hPt x y)
    intro v
    refine ⟨1, ?_⟩
    obtain ⟨next, hflip, _⟩ := exists_isFlip_of_color G (k + 2 ^ k)
      (fun _ => ()) (fun _ _ => false)
      (by
        have hsub : Set.range (fun _ : Fin (n + 1) => ()) ⊆ {()} :=
          by rintro _ ⟨_, rfl⟩; rfl
        calc (Set.range (fun _ : Fin (n + 1) => ())).ncard
            ≤ ({()} : Set Unit).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton ())
          _ = 1 := Set.ncard_singleton ()
          _ ≤ k + 2 ^ k := h1le)
      (fun _ _ => rfl)
    exact ⟨next, hflip, fun w _ => Or.inl (fun z hnz => next.ne_of_adj hnz (hsubsing w z))⟩
  | succ t' =>
    have hind : ∀ i : ℕ, 1 ≤ i → (hit : i ≤ t' + 1) →
        ∀ (prev : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)),
          (∀ w, Within prev r v w → Within (R ⟨i, Nat.lt_succ_of_le hit⟩) r v w) →
          WinsIn G r (k + 2 ^ k) i prev v := by
      intro i hi1
      induction i with
      | zero => omega
      | succ j ihj =>
        intro hjt prev v hsub
        cases j with
        | zero =>
          have h0 := hStep ⟨0, Nat.zero_lt_succ t'⟩
          exact winsIn_base_one hP₀ h0.2.2 v hsub
        | succ j' =>
          have hjlt : j' + 1 < t' + 1 := by omega
          have hst := hStep ⟨j' + 1, hjlt⟩
          exact winsIn_step hst.1 (hUnif ⟨j' + 1, Nat.lt_succ_of_lt hjlt⟩) hst.2.2
            (ihj (Nat.succ_le_succ (Nat.zero_le j')) (Nat.le_of_lt hjlt)) v hsub
    intro v
    obtain ⟨d, hd⟩ := hUnif (Fin.last (t' + 1))
    let c : Fin (n + 1) := P (Fin.last (t' + 1)) v
    obtain ⟨H₀, hflip₀, hadj₀⟩ := exists_isFlip_of_color G (k + 2 ^ k)
      (fun _ => ()) (fun _ _ => d c c)
      (by
        have hsub : Set.range (fun _ : Fin (n + 1) => ()) ⊆ {()} :=
          by rintro _ ⟨_, rfl⟩; rfl
        calc (Set.range (fun _ : Fin (n + 1) => ())).ncard
            ≤ ({()} : Set Unit).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton ())
          _ = 1 := Set.ncard_singleton ()
          _ ≤ k + 2 ^ k := h1le)
      (fun _ _ => rfl)
    have hH₀_le : H₀ ≤ R (Fin.last (t' + 1)) := by
      intro x y hxy
      by_contra hnotR
      have hne : x ≠ y := H₀.ne_of_adj hxy
      have hu := hd x y hne hnotR
      rw [hPt x v, hPt y v] at hu
      have hcond := (hadj₀ x y hne).mp hxy
      cases hdc : d c c with
      | false =>
        simp only [hdc, Bool.false_eq_true, ↓reduceIte] at hcond
        have ht := hu.mp hcond
        rw [hdc] at ht
        exact Bool.false_ne_true ht
      | true =>
        simp only [hdc, ↓reduceIte] at hcond
        exact hcond (hu.mpr hdc)
    refine ⟨t' + 2, H₀, hflip₀, fun w _ => Or.inr ?_⟩
    exact hind (t' + 1) (Nat.succ_le_succ (Nat.zero_le t')) le_rfl H₀ w
      (fun z hz => within_mono_graph hH₀_le hz)

private lemma hasMergeWidth_zero {n : ℕ} (G : SimpleGraph (Fin (n + 1))) :
    HasMergeWidth G 0 1 := by
  let P : Fin 2 → Fin (n + 1) → Fin (n + 1) := fun i x =>
    if i.val = 0 then x else ⟨0, Nat.zero_lt_succ n⟩
  let R : Fin 2 → SimpleGraph (Fin (n + 1)) := fun _ => ⊤
  refine ⟨1, P, R, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    simpa [P] using hxy
  · intro v w
    simp [P, Fin.last]
  · intro i
    refine ⟨fun _ _ => false, fun v w hne hnr => ?_⟩
    exact False.elim (hnr hne)
  · intro i
    have hi : i.val = 0 := by omega
    refine ⟨le_rfl, ?_, ?_⟩
    · intro v w _
      simp [P]
    · intro v
      have hsub : P i.castSucc '' {w | Within (R i.succ) 0 v w} ⊆ {P i.castSucc v} := by
        rintro _ ⟨w, hw, rfl⟩
        have hvw : v = w := within_zero_eq hw
        rw [hvw]
        rfl
      calc (P i.castSucc '' {w | Within (R i.succ) 0 v w}).ncard
          ≤ ({P i.castSucc v} : Set (Fin (n + 1))).ncard :=
            Set.ncard_le_ncard hsub (Set.finite_singleton _)
        _ = 1 := Set.ncard_singleton _

def H1 : Prop :=
  ∀ C : (n : ℕ) → SimpleGraph (Fin (n + 1)) → Prop,
    (∃ k D : ℕ, ∀ n G, C n G →
      ∃ H : SimpleGraph (Fin (n + 1)),
        IsFlip G H k ∧ ∀ v, {w | H.Adj v w}.ncard ≤ D) →
    ∀ r : ℕ, ∃ m : ℕ, ∀ n G, C n G → HasMergeWidth G r m

def H2 : Prop :=
  ∀ C : (n : ℕ) → SimpleGraph (Fin (n + 1)) → Prop,
    ¬ (∃ k D : ℕ, ∀ n G, C n G →
      ∃ H : SimpleGraph (Fin (n + 1)),
        IsFlip G H k ∧ ∀ v, {w | H.Adj v w}.ncard ≤ D) →
    (∀ r : ℕ, ∃ k : ℕ, ∀ n G, C n G → HasFlipWidth G r k) →
    ∀ r : ℕ, 1 ≤ r → ∃ m : ℕ, ∀ n G, C n G → HasMergeWidth G r m

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_18065.main := by
  intro h1 h2 C
  constructor
  · intro hfw
    by_cases hbfd :
        ∃ k D : ℕ, ∀ n G, C n G →
          ∃ H : SimpleGraph (Fin (n + 1)),
            IsFlip G H k ∧ ∀ v, {w | H.Adj v w}.ncard ≤ D
    · exact h1 C hbfd
    · intro r
      cases r with
      | zero => exact ⟨1, fun _ G _ => hasMergeWidth_zero G⟩
      | succ r' => exact h2 C hbfd hfw (r' + 1) (Nat.succ_le_succ (Nat.zero_le r'))
  · intro hmw r
    obtain ⟨k, hk⟩ := hmw (2 * r)
    exact ⟨k + 2 ^ k, fun n G hC => hasFlipWidth_of_hasMergeWidth (hk n G hC)⟩

end OMA.R_arxiv_2502_18065_R1
