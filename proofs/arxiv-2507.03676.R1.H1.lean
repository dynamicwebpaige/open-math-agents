import OMAReductions.R_arxiv_2507_03676_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for the extension threshold (`arxiv-2507.03676.R1.H1`)

We prove `ExtensionAt 1 (1 / 2)` completely elementarily:
given `γ > 0`, set `η = min (γ / 4) (1 / 4)` and `N = 1`.

1. **Greedy extension to `H`-neighbors of `S`**: Since `Δ(H) ≤ 1`, the set `U₁`
   of vertices outside `S` adjacent in `H` to `S` satisfies `|U₁| ≤ |S|`, and
   each `u ∈ U₁` has a unique `H`-neighbor `s(u) ∈ S` and no other `H`-neighbor.
   Extending `f` greedily across `U₁` one vertex at a time always succeeds
   because `|S ∪ U₁| ≤ 2 * η * n ≤ (γ / 2) * n < (1 / 2 + γ) * n ≤ deg_G(f(s))`.
   Afterwards, no `H`-edge crosses between `S' = S ∪ U₁` and `A = univ \ S'`.
2. **Near-perfect matching in `G[B]`**: On `B = univ \ im(f')` of size
   `|B| = |A| = n - |S'|`, every vertex has degree in `G[B]` at least
   `(1 / 2 + γ) * n - 2 * η * n ≥ |B| / 2`. Modeling a matching as an involution
   `σ` on `B`, an augmenting-pair argument shows a maximum matching leaves at
   most one vertex of `B` unmatched.
3. **Gluing `H[A]` into `G[B]`**: Since `Δ(H) ≤ 1`, `H[A]` defines an involution
   `τ` on `A` whose moved-vertex count is even and hence at most that of `σ`.
   Matching 2-cycles of `τ` to 2-cycles of `σ` and mapping the remaining
   vertices bijectively yields a full `H`-embedding extending `f`.
-/

namespace OMA.Proof_arxiv_2507_03676_R1_H1

open OMA.S_arxiv_2507_03676

private lemma adj_unique_of_deg_le_one {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : ∀ v, (H.neighborSet v).ncard ≤ 1) {u v w : Fin n}
    (hv : H.Adj u v) (hw : H.Adj u w) : v = w := by
  by_contra hne
  have hsub : ({v, w} : Set (Fin n)) ⊆ H.neighborSet u := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hv
    · exact hw
  have hcard : ({v, w} : Set (Fin n)).ncard ≤ (H.neighborSet u).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hne] at hcard
  have := hH u
  omega

private lemma even_card_moved_of_involution {n : ℕ} (τ : Fin n → Fin n)
    (hτ : ∀ x, τ (τ x) = x) :
    ∀ (k : ℕ) (P : Finset (Fin n)), P.card ≤ k →
      (∀ x ∈ P, τ x ∈ P) → Even (P.filter (fun x => τ x ≠ x)).card := by
  intro k
  induction k with
  | zero =>
    intro P hP _
    have hP0 : P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hP)
    subst hP0
    simp
  | succ k ih =>
    intro P hP hclosed
    by_cases hempty : P.filter (fun x => τ x ≠ x) = ∅
    · rw [hempty, Finset.card_empty]
      exact ⟨0, rfl⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      rw [Finset.mem_filter] at ha
      rcases ha with ⟨haP, ha_ne⟩
      set a' := τ a
      have ha'P : a' ∈ P := hclosed a haP
      have ha'_ne : τ a' ≠ a' := by
        dsimp [a']
        rw [hτ a]
        exact ha_ne.symm
      have haa' : a ≠ a' := ha_ne.symm
      set P' := (P.erase a).erase a'
      have ha'_mem_erase : a' ∈ P.erase a := Finset.mem_erase.mpr ⟨haa'.symm, ha'P⟩
      have hP'_card : P'.card + 2 = P.card := by
        have h1 : P'.card + 1 = (P.erase a).card := Finset.card_erase_add_one ha'_mem_erase
        have h2 : (P.erase a).card + 1 = P.card := Finset.card_erase_add_one haP
        omega
      have hP'_closed : ∀ x ∈ P', τ x ∈ P' := by
        intro x hx
        simp only [P', Finset.mem_erase] at hx ⊢
        rcases hx with ⟨hxa', hxa, hxP⟩
        refine ⟨?_, ?_, hclosed x hxP⟩
        · intro heq
          apply hxa
          have := congrArg τ heq
          rw [hτ x] at this
          simpa [a', hτ a] using this
        · intro heq
          apply hxa'
          have := congrArg τ heq
          rw [hτ x] at this
          simpa [a'] using this
      have hfilt : P.filter (fun x => τ x ≠ x) =
          insert a (insert a' (P'.filter (fun x => τ x ≠ x))) := by
        ext x
        simp only [P', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro ⟨hxP, hxne⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · by_cases hxa' : x = a'
            · exact Or.inr (Or.inl hxa')
            · exact Or.inr (Or.inr ⟨⟨hxa', hxa, hxP⟩, hxne⟩)
        · rintro (rfl | rfl | ⟨⟨_, _, hxP⟩, hxne⟩)
          · exact ⟨haP, ha_ne⟩
          · exact ⟨ha'P, ha'_ne⟩
          · exact ⟨hxP, hxne⟩
      have ha_not : a ∉ insert a' (P'.filter (fun x => τ x ≠ x)) := by
        simp [P', haa']
      have ha'_not : a' ∉ P'.filter (fun x => τ x ≠ x) := by
        simp [P']
      have hcard_eq : (P.filter (fun x => τ x ≠ x)).card =
          (P'.filter (fun x => τ x ≠ x)).card + 2 := by
        rw [hfilt, Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem ha'_not]
      rw [hcard_eq]
      exact (ih P' (by omega) hP'_closed).add ⟨1, rfl⟩

private lemma exists_involution_match {n : ℕ}
    (τ σ : Fin n → Fin n)
    (hτ : ∀ x, τ (τ x) = x) (hσ : ∀ y, σ (σ y) = y) :
    ∀ (k : ℕ) (P Q : Finset (Fin n)), P.card ≤ k →
      (∀ x ∈ P, τ x ∈ P) → (∀ y ∈ Q, σ y ∈ Q) →
      P.card = Q.card →
      (P.filter (fun x => τ x ≠ x)).card ≤ (Q.filter (fun y => σ y ≠ y)).card →
      ∃ g : Fin n → Fin n,
        Set.InjOn g (↑P) ∧
        (∀ x ∈ P, g x ∈ Q) ∧
        (∀ x ∈ P, τ x ≠ x → σ (g x) = g (τ x)) := by
  intro k
  induction k with
  | zero =>
    intro P Q hP _ _ hcard _
    have hP0 : P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hP)
    subst hP0
    exact ⟨id, by simp, by simp, by simp⟩
  | succ k ih =>
    intro P Q hP hP_closed hQ_closed hcard hle
    by_cases hempty : P.filter (fun x => τ x ≠ x) = ∅
    · have hcard_sub : Fintype.card {x // x ∈ P} = Fintype.card {y // y ∈ Q} := by
        simp [hcard]
      let e : {x // x ∈ P} ≃ {y // y ∈ Q} := Fintype.equivOfCardEq hcard_sub
      let g : Fin n → Fin n := fun x => if hx : x ∈ P then (e ⟨x, hx⟩).val else x
      refine ⟨g, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        have hx' : x ∈ P := hx
        have hy' : y ∈ P := hy
        dsimp [g] at hxy
        rw [dif_pos hx', dif_pos hy'] at hxy
        have heq : e ⟨x, hx'⟩ = e ⟨y, hy'⟩ := Subtype.ext hxy
        exact congrArg Subtype.val (e.injective heq)
      · intro x hx
        dsimp [g]
        rw [dif_pos hx]
        exact (e ⟨x, hx⟩).property
      · intro x hx hne
        have hmem : x ∈ P.filter (fun x => τ x ≠ x) := Finset.mem_filter.mpr ⟨hx, hne⟩
        rw [hempty] at hmem
        exact False.elim (Finset.notMem_empty x hmem)
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      rw [Finset.mem_filter] at ha
      rcases ha with ⟨haP, ha_ne⟩
      have hQ_nonempty : (Q.filter (fun y => σ y ≠ y)).Nonempty := by
        have hpos : 0 < (P.filter (fun x => τ x ≠ x)).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haP, ha_ne⟩⟩
        exact Finset.card_pos.mp (lt_of_lt_of_le hpos hle)
      obtain ⟨b, hb⟩ := hQ_nonempty
      rw [Finset.mem_filter] at hb
      rcases hb with ⟨hbQ, hb_ne⟩
      set a' := τ a
      set b' := σ b
      have ha'P : a' ∈ P := hP_closed a haP
      have hb'Q : b' ∈ Q := hQ_closed b hbQ
      have haa' : a ≠ a' := ha_ne.symm
      have hbb' : b ≠ b' := hb_ne.symm
      have ha'_ne : τ a' ≠ a' := by
        dsimp [a']; rw [hτ a]; exact ha_ne.symm
      have hb'_ne : σ b' ≠ b' := by
        dsimp [b']; rw [hσ b]; exact hb_ne.symm
      set P' := (P.erase a).erase a'
      set Q' := (Q.erase b).erase b'
      have ha'_mem : a' ∈ P.erase a := Finset.mem_erase.mpr ⟨haa'.symm, ha'P⟩
      have hb'_mem : b' ∈ Q.erase b := Finset.mem_erase.mpr ⟨hbb'.symm, hb'Q⟩
      have hP'_card : P'.card + 2 = P.card := by
        have h1 : P'.card + 1 = (P.erase a).card := Finset.card_erase_add_one ha'_mem
        have h2 : (P.erase a).card + 1 = P.card := Finset.card_erase_add_one haP
        omega
      have hQ'_card : Q'.card + 2 = Q.card := by
        have h1 : Q'.card + 1 = (Q.erase b).card := Finset.card_erase_add_one hb'_mem
        have h2 : (Q.erase b).card + 1 = Q.card := Finset.card_erase_add_one hbQ
        omega
      have hP'_closed : ∀ x ∈ P', τ x ∈ P' := by
        intro x hx
        simp only [P', Finset.mem_erase] at hx ⊢
        rcases hx with ⟨hxa', hxa, hxP⟩
        refine ⟨?_, ?_, hP_closed x hxP⟩
        · intro heq
          apply hxa
          have := congrArg τ heq
          rw [hτ x] at this
          simpa [a', hτ a] using this
        · intro heq
          apply hxa'
          have := congrArg τ heq
          rw [hτ x] at this
          simpa [a'] using this
      have hQ'_closed : ∀ y ∈ Q', σ y ∈ Q' := by
        intro y hy
        simp only [Q', Finset.mem_erase] at hy ⊢
        rcases hy with ⟨hyb', hyb, hyQ⟩
        refine ⟨?_, ?_, hQ_closed y hyQ⟩
        · intro heq
          apply hyb
          have := congrArg σ heq
          rw [hσ y] at this
          simpa [b', hσ b] using this
        · intro heq
          apply hyb'
          have := congrArg σ heq
          rw [hσ y] at this
          simpa [b'] using this
      have hP_filt : P.filter (fun x => τ x ≠ x) =
          insert a (insert a' (P'.filter (fun x => τ x ≠ x))) := by
        ext x
        simp only [P', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro ⟨hxP, hxne⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · by_cases hxa' : x = a'
            · exact Or.inr (Or.inl hxa')
            · exact Or.inr (Or.inr ⟨⟨hxa', hxa, hxP⟩, hxne⟩)
        · rintro (rfl | rfl | ⟨⟨_, _, hxP⟩, hxne⟩)
          · exact ⟨haP, ha_ne⟩
          · exact ⟨ha'P, ha'_ne⟩
          · exact ⟨hxP, hxne⟩
      have hQ_filt : Q.filter (fun y => σ y ≠ y) =
          insert b (insert b' (Q'.filter (fun y => σ y ≠ y))) := by
        ext y
        simp only [Q', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro ⟨hyQ, hyne⟩
          by_cases hyb : y = b
          · exact Or.inl hyb
          · by_cases hyb' : y = b'
            · exact Or.inr (Or.inl hyb')
            · exact Or.inr (Or.inr ⟨⟨hyb', hyb, hyQ⟩, hyne⟩)
        · rintro (rfl | rfl | ⟨⟨_, _, hyQ⟩, hyne⟩)
          · exact ⟨hbQ, hb_ne⟩
          · exact ⟨hb'Q, hb'_ne⟩
          · exact ⟨hyQ, hyne⟩
      have hP_filt_card : (P.filter (fun x => τ x ≠ x)).card =
          (P'.filter (fun x => τ x ≠ x)).card + 2 := by
        have h1 : a ∉ insert a' (P'.filter (fun x => τ x ≠ x)) := by simp [P', haa']
        have h2 : a' ∉ P'.filter (fun x => τ x ≠ x) := by simp [P']
        rw [hP_filt, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
      have hQ_filt_card : (Q.filter (fun y => σ y ≠ y)).card =
          (Q'.filter (fun y => σ y ≠ y)).card + 2 := by
        have h1 : b ∉ insert b' (Q'.filter (fun y => σ y ≠ y)) := by simp [Q', hbb']
        have h2 : b' ∉ Q'.filter (fun y => σ y ≠ y) := by simp [Q']
        rw [hQ_filt, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
      obtain ⟨g, hg_inj, hg_mem, hg_comm⟩ :=
        ih P' Q' (by omega) hP'_closed hQ'_closed (by omega) (by omega)
      let g' : Fin n → Fin n := Function.update (Function.update g a b) a' b'
      have hg'_a' : g' a' = b' := by simp [g']
      have hg'_a : g' a = b := by simp [g', haa']
      have hg'_of_mem : ∀ x ∈ P', g' x = g x := by
        intro x hx
        simp only [P', Finset.mem_erase] at hx
        simp [g', hx.1, hx.2.1]
      have hb_not_Q' : b ∉ Q' := by simp [Q']
      have hb'_not_Q' : b' ∉ Q' := by simp [Q']
      refine ⟨g', ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        have hxP : x ∈ P := hx
        have hyP : y ∈ P := hy
        by_cases hxa' : x = a'
        · rw [hxa', hg'_a'] at hxy
          by_cases hya' : y = a'
          · exact hxa'.trans hya'.symm
          · by_cases hya : y = a
            · rw [hya, hg'_a] at hxy
              exact False.elim (hbb' hxy.symm)
            · have hyP' : y ∈ P' := by simp [P', hya', hya, hyP]
              rw [hg'_of_mem y hyP'] at hxy
              exact False.elim (hb'_not_Q' (hxy ▸ hg_mem y hyP'))
        · by_cases hxa : x = a
          · rw [hxa, hg'_a] at hxy
            by_cases hya' : y = a'
            · rw [hya', hg'_a'] at hxy
              exact False.elim (hbb' hxy)
            · by_cases hya : y = a
              · exact hxa.trans hya.symm
              · have hyP' : y ∈ P' := by simp [P', hya', hya, hyP]
                rw [hg'_of_mem y hyP'] at hxy
                exact False.elim (hb_not_Q' (hxy ▸ hg_mem y hyP'))
          · have hxP' : x ∈ P' := by simp [P', hxa', hxa, hxP]
            rw [hg'_of_mem x hxP'] at hxy
            by_cases hya' : y = a'
            · rw [hya', hg'_a'] at hxy
              exact False.elim (hb'_not_Q' (hxy ▸ hg_mem x hxP'))
            · by_cases hya : y = a
              · rw [hya, hg'_a] at hxy
                exact False.elim (hb_not_Q' (hxy ▸ hg_mem x hxP'))
              · have hyP' : y ∈ P' := by simp [P', hya', hya, hyP]
                rw [hg'_of_mem y hyP'] at hxy
                exact hg_inj hxP' hyP' hxy
      · intro x hx
        by_cases hxa' : x = a'
        · rw [hxa', hg'_a']; exact hb'Q
        · by_cases hxa : x = a
          · rw [hxa, hg'_a]; exact hbQ
          · have hxP' : x ∈ P' := by simp [P', hxa', hxa, hx]
            rw [hg'_of_mem x hxP']
            have hq' := hg_mem x hxP'
            simp only [Q', Finset.mem_erase] at hq'
            exact hq'.2.2
      · intro x hx hne
        by_cases hxa' : x = a'
        · rw [hxa', hg'_a']
          have hτa' : τ a' = a := by dsimp [a']; exact hτ a
          rw [hτa', hg'_a]
          dsimp [b']
          exact hσ b
        · by_cases hxa : x = a
          · rw [hxa, hg'_a]
            change σ b = g' a'
            rw [hg'_a']
          · have hxP' : x ∈ P' := by simp [P', hxa', hxa, hx]
            have hτxP' : τ x ∈ P' := hP'_closed x hxP'
            rw [hg'_of_mem x hxP', hg'_of_mem (τ x) hτxP']
            exact hg_comm x hxP' hne

private lemma augment_involution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n))
    (hdeg : ∀ v ∈ B, B.card ≤ 2 * (B.filter (fun w => G.Adj v w)).card)
    (σ : Fin n → Fin n)
    (hinv : ∀ y, σ (σ y) = y)
    (hB : ∀ y ∈ B, σ y ∈ B)
    (hadj : ∀ y ∈ B, σ y ≠ y → G.Adj y (σ y))
    (hsmall : (B.filter (fun y => σ y ≠ y)).card + 2 ≤ B.card) :
    ∃ σ' : Fin n → Fin n,
      (∀ y, σ' (σ' y) = y) ∧
      (∀ y ∈ B, σ' y ∈ B) ∧
      (∀ y ∈ B, σ' y ≠ y → G.Adj y (σ' y)) ∧
      (B.filter (fun y => σ' y ≠ y)).card = (B.filter (fun y => σ y ≠ y)).card + 2 := by
  classical
  set M := B.filter (fun y => σ y ≠ y)
  set U := B.filter (fun y => σ y = y)
  have hMU : U.card + M.card = B.card := by
    have hdisj : Disjoint U M := by
      rw [Finset.disjoint_filter]
      intro y _ h1 h2
      exact h2 h1
    have hunion : U ∪ M = B := by
      ext y
      simp only [U, M, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hU2 : 2 ≤ U.card := by omega
  by_cases hUadj : ∃ x ∈ U, ∃ y ∈ U, G.Adj x y
  · obtain ⟨x, hxU, y, hyU, hxy⟩ := hUadj
    rw [Finset.mem_filter] at hxU hyU
    rcases hxU with ⟨hxB, hσx⟩
    rcases hyU with ⟨hyB, hσy⟩
    have hne : x ≠ y := G.ne_of_adj hxy
    let σ' : Fin n → Fin n := fun z =>
      if z = x then y else if z = y then x else σ z
    have hσ'_x : σ' x = y := by simp [σ']
    have hσ'_y : σ' y = x := by simp [σ', hne.symm]
    have hσ'_other : ∀ z, z ≠ x → z ≠ y → σ' z = σ z := fun z hzx hzy => by
      simp [σ', hzx, hzy]
    have hσ_out : ∀ z, z ≠ x → z ≠ y → σ z ≠ x ∧ σ z ≠ y := by
      intro z hzx hzy
      refine ⟨?_, ?_⟩
      · intro h; apply hzx; have := congrArg σ h; rw [hinv z, hσx] at this; exact this
      · intro h; apply hzy; have := congrArg σ h; rw [hinv z, hσy] at this; exact this
    refine ⟨σ', ?_, ?_, ?_, ?_⟩
    · intro z
      by_cases hzx : z = x
      · rw [hzx, hσ'_x, hσ'_y]
      · by_cases hzy : z = y
        · rw [hzy, hσ'_y, hσ'_x]
        · obtain ⟨h1, h2⟩ := hσ_out z hzx hzy
          rw [hσ'_other z hzx hzy, hσ'_other (σ z) h1 h2, hinv z]
    · intro z hz
      by_cases hzx : z = x
      · rw [hzx, hσ'_x]; exact hyB
      · by_cases hzy : z = y
        · rw [hzy, hσ'_y]; exact hxB
        · rw [hσ'_other z hzx hzy]; exact hB z hz
    · intro z hz hne'
      by_cases hzx : z = x
      · rw [hzx, hσ'_x]; exact hxy
      · by_cases hzy : z = y
        · rw [hzy, hσ'_y]; exact hxy.symm
        · rw [hσ'_other z hzx hzy] at hne' ⊢
          exact hadj z hz hne'
    · have hfilt : B.filter (fun z => σ' z ≠ z) = insert x (insert y M) := by
        ext z
        simp only [M, Finset.mem_filter, Finset.mem_insert]
        constructor
        · intro ⟨hzB, hne'⟩
          by_cases hzx : z = x
          · exact Or.inl hzx
          · by_cases hzy : z = y
            · exact Or.inr (Or.inl hzy)
            · rw [hσ'_other z hzx hzy] at hne'
              exact Or.inr (Or.inr ⟨hzB, hne'⟩)
        · rintro (rfl | rfl | ⟨hzB, hne'⟩)
          · exact ⟨hxB, by rw [hσ'_x]; exact hne.symm⟩
          · exact ⟨hyB, by rw [hσ'_y]; exact hne⟩
          · refine ⟨hzB, ?_⟩
            have hzx : z ≠ x := by rintro rfl; exact hne' hσx
            have hzy : z ≠ y := by rintro rfl; exact hne' hσy
            rw [hσ'_other z hzx hzy]
            exact hne'
      have hx_not : x ∉ insert y M := by simp [M, hne, hσx]
      have hy_not : y ∉ M := by simp [M, hσy]
      rw [hfilt, Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not]
  · push Not at hUadj
    obtain ⟨u, huU, v, hvU, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
    have huU' := huU
    have hvU' := hvU
    rw [Finset.mem_filter] at huU' hvU'
    rcases huU' with ⟨huB, hσu⟩
    rcases hvU' with ⟨hvB, hσv⟩
    have hNu_eq : B.filter (fun w => G.Adj u w) = M.filter (fun w => G.Adj u w) := by
      ext w
      simp only [M, Finset.mem_filter]
      constructor
      · intro ⟨hwB, huw⟩
        refine ⟨⟨hwB, ?_⟩, huw⟩
        intro hσw
        exact hUadj u huU w (Finset.mem_filter.mpr ⟨hwB, hσw⟩) huw
      · intro ⟨⟨hwB, _⟩, huw⟩
        exact ⟨hwB, huw⟩
    have hNv_eq : B.filter (fun w => G.Adj v w) = M.filter (fun w => G.Adj v w) := by
      ext w
      simp only [M, Finset.mem_filter]
      constructor
      · intro ⟨hwB, hvw⟩
        refine ⟨⟨hwB, ?_⟩, hvw⟩
        intro hσw
        exact hUadj v hvU w (Finset.mem_filter.mpr ⟨hwB, hσw⟩) hvw
      · intro ⟨⟨hwB, _⟩, hvw⟩
        exact ⟨hwB, hvw⟩
    have hM_closed : ∀ a ∈ M, σ a ∈ M := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨hB a ha.1, ?_⟩
      rw [hinv a]
      exact ha.2.symm
    have hsum1 : ∑ a ∈ M, (if G.Adj u a then (1 : ℕ) else 0) =
        (B.filter (fun w => G.Adj u w)).card := by
      rw [hNu_eq, Finset.card_filter]
    have hsum2 : ∑ a ∈ M, (if G.Adj v (σ a) then (1 : ℕ) else 0) =
        (B.filter (fun w => G.Adj v w)).card := by
      have hbij : ∑ a ∈ M, (if G.Adj v (σ a) then (1 : ℕ) else 0) =
          ∑ b ∈ M, (if G.Adj v b then (1 : ℕ) else 0) := by
        refine Finset.sum_bij (fun a _ => σ a) ?_ ?_ ?_ ?_
        · intro a ha; exact hM_closed a ha
        · intro a₁ _ a₂ _ heq
          have := congrArg σ heq
          simpa [hinv] using this
        · intro b hb
          exact ⟨σ b, hM_closed b hb, hinv b⟩
        · intro a _; rfl
      rw [hbij, hNv_eq, Finset.card_filter]
    have hsum_total :
        ∑ a ∈ M, ((if G.Adj u a then (1 : ℕ) else 0) + (if G.Adj v (σ a) then 1 else 0)) =
          (B.filter (fun w => G.Adj u w)).card + (B.filter (fun w => G.Adj v w)).card := by
      rw [Finset.sum_add_distrib, hsum1, hsum2]
    have hdu := hdeg u huB
    have hdv := hdeg v hvB
    have hsum_lt :
        ∑ _a ∈ M, (1 : ℕ) <
          ∑ a ∈ M, ((if G.Adj u a then (1 : ℕ) else 0) + (if G.Adj v (σ a) then 1 else 0)) := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, hsum_total]
      omega
    obtain ⟨a, haM, hlt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
    have hua : G.Adj u a := by
      by_contra h
      simp [h] at hlt
      split_ifs at hlt <;> omega
    have hvσa : G.Adj v (σ a) := by
      by_contra h
      simp [h, hua] at hlt
    set b := σ a
    have hbM : b ∈ M := hM_closed a haM
    rw [Finset.mem_filter] at haM hbM
    rcases haM with ⟨haB, ha_ne⟩
    rcases hbM with ⟨hbB, hb_ne⟩
    have hσb : σ b = a := hinv a
    have hab : a ≠ b := ha_ne.symm
    have hua_ne : u ≠ a := by rintro rfl; exact ha_ne hσu
    have hub_ne : u ≠ b := by rintro rfl; exact hb_ne hσu
    have hva_ne : v ≠ a := by rintro rfl; exact ha_ne hσv
    have hvb_ne : v ≠ b := by rintro rfl; exact hb_ne hσv
    let σ' : Fin n → Fin n := fun z =>
      if z = u then a
      else if z = a then u
      else if z = v then b
      else if z = b then v
      else σ z
    have hσ'_u : σ' u = a := by simp [σ']
    have hσ'_a : σ' a = u := by simp [σ', hua_ne.symm]
    have hσ'_v : σ' v = b := by simp [σ', huv.symm, hva_ne]
    have hσ'_b : σ' b = v := by simp [σ', hub_ne.symm, hab.symm, hvb_ne.symm]
    have hσ'_other : ∀ z, z ≠ u → z ≠ a → z ≠ v → z ≠ b → σ' z = σ z :=
      fun z hzu hza hzv hzb => by simp [σ', hzu, hza, hzv, hzb]
    have hσ_out : ∀ z, z ≠ u → z ≠ a → z ≠ v → z ≠ b →
        σ z ≠ u ∧ σ z ≠ a ∧ σ z ≠ v ∧ σ z ≠ b := by
      intro z hzu hza hzv hzb
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; apply hzu; have := congrArg σ h; rw [hinv z, hσu] at this; exact this
      · intro h; apply hzb; have := congrArg σ h; rw [hinv z] at this; exact this
      · intro h; apply hzv; have := congrArg σ h; rw [hinv z, hσv] at this; exact this
      · intro h; apply hza; have := congrArg σ h; rw [hinv z, hσb] at this; exact this
    refine ⟨σ', ?_, ?_, ?_, ?_⟩
    · intro z
      by_cases hzu : z = u
      · rw [hzu, hσ'_u, hσ'_a]
      · by_cases hza : z = a
        · rw [hza, hσ'_a, hσ'_u]
        · by_cases hzv : z = v
          · rw [hzv, hσ'_v, hσ'_b]
          · by_cases hzb : z = b
            · rw [hzb, hσ'_b, hσ'_v]
            · obtain ⟨h1, h2, h3, h4⟩ := hσ_out z hzu hza hzv hzb
              rw [hσ'_other z hzu hza hzv hzb, hσ'_other (σ z) h1 h2 h3 h4, hinv z]
    · intro z hz
      by_cases hzu : z = u
      · rw [hzu, hσ'_u]; exact haB
      · by_cases hza : z = a
        · rw [hza, hσ'_a]; exact huB
        · by_cases hzv : z = v
          · rw [hzv, hσ'_v]; exact hbB
          · by_cases hzb : z = b
            · rw [hzb, hσ'_b]; exact hvB
            · rw [hσ'_other z hzu hza hzv hzb]; exact hB z hz
    · intro z hz hne'
      by_cases hzu : z = u
      · rw [hzu, hσ'_u]; exact hua
      · by_cases hza : z = a
        · rw [hza, hσ'_a]; exact hua.symm
        · by_cases hzv : z = v
          · rw [hzv, hσ'_v]; exact hvσa
          · by_cases hzb : z = b
            · rw [hzb, hσ'_b]; exact hvσa.symm
            · rw [hσ'_other z hzu hza hzv hzb] at hne' ⊢
              exact hadj z hz hne'
    · have hfilt : B.filter (fun z => σ' z ≠ z) = insert u (insert v M) := by
        ext z
        simp only [M, Finset.mem_filter, Finset.mem_insert]
        constructor
        · intro ⟨hzB, hne'⟩
          by_cases hzu : z = u
          · exact Or.inl hzu
          · by_cases hzv : z = v
            · exact Or.inr (Or.inl hzv)
            · by_cases hza : z = a
              · rw [hza]; exact Or.inr (Or.inr ⟨haB, ha_ne⟩)
              · by_cases hzb : z = b
                · rw [hzb]; exact Or.inr (Or.inr ⟨hbB, hb_ne⟩)
                · rw [hσ'_other z hzu hza hzv hzb] at hne'
                  exact Or.inr (Or.inr ⟨hzB, hne'⟩)
        · rintro (rfl | rfl | ⟨hzB, hne'⟩)
          · exact ⟨huB, by rw [hσ'_u]; exact hua_ne.symm⟩
          · exact ⟨hvB, by rw [hσ'_v]; exact hvb_ne.symm⟩
          · refine ⟨hzB, ?_⟩
            have hzu : z ≠ u := by rintro rfl; exact hne' hσu
            have hzv : z ≠ v := by rintro rfl; exact hne' hσv
            by_cases hza : z = a
            · rw [hza, hσ'_a]; exact hua_ne
            · by_cases hzb : z = b
              · rw [hzb, hσ'_b]; exact hvb_ne
              · rw [hσ'_other z hzu hza hzv hzb]
                exact hne'
      have hu_not : u ∉ insert v M := by simp [M, huv, hσu]
      have hv_not : v ∉ M := by simp [M, hσv]
      rw [hfilt, Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not]

private lemma exists_near_perfect_involution_aux {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (B : Finset (Fin n))
    (hdeg : ∀ v ∈ B, B.card ≤ 2 * (B.filter (fun w => G.Adj v w)).card) :
    ∀ (k : ℕ) (σ : Fin n → Fin n),
      (∀ y, σ (σ y) = y) →
      (∀ y ∈ B, σ y ∈ B) →
      (∀ y ∈ B, σ y ≠ y → G.Adj y (σ y)) →
      B.card - (B.filter (fun y => σ y ≠ y)).card ≤ k →
      ∃ σ' : Fin n → Fin n,
        (∀ y, σ' (σ' y) = y) ∧
        (∀ y ∈ B, σ' y ∈ B) ∧
        (∀ y ∈ B, σ' y ≠ y → G.Adj y (σ' y)) ∧
        B.card ≤ (B.filter (fun y => σ' y ≠ y)).card + 1 := by
  intro k
  induction k with
  | zero =>
    intro σ hinv hB hadj hle
    exact ⟨σ, hinv, hB, hadj, by omega⟩
  | succ k ih =>
    intro σ hinv hB hadj hle
    by_cases hdone : B.card ≤ (B.filter (fun y => σ y ≠ y)).card + 1
    · exact ⟨σ, hinv, hB, hadj, hdone⟩
    · obtain ⟨σ', hinv', hB', hadj', hcard'⟩ :=
        augment_involution G B hdeg σ hinv hB hadj (by omega)
      exact ih σ' hinv' hB' hadj' (by omega)

private lemma exists_near_perfect_involution {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (B : Finset (Fin n))
    (hdeg : ∀ v ∈ B, B.card ≤ 2 * (B.filter (fun w => G.Adj v w)).card) :
    ∃ σ : Fin n → Fin n,
      (∀ y, σ (σ y) = y) ∧
      (∀ y ∈ B, σ y ∈ B) ∧
      (∀ y ∈ B, σ y ≠ y → G.Adj y (σ y)) ∧
      B.card ≤ (B.filter (fun y => σ y ≠ y)).card + 1 :=
  exists_near_perfect_involution_aux G B hdeg B.card id
    (fun _ => rfl) (fun _ hy => hy) (fun _ _ h => False.elim (h rfl)) (Nat.sub_le _ _)

private lemma greedy_extend_neighbors {n : ℕ} (hn : 1 ≤ n)
    (G H : SimpleGraph (Fin n))
    (hH : ∀ v, (H.neighborSet v).ncard ≤ 1)
    (S : Finset (Fin n))
    (f : (↑S : Set (Fin n)) ↪ Fin n)
    (hf : ∀ x y, H.Adj x.val y.val → G.Adj (f x) (f y))
    (U₁ : Finset (Fin n))
    (hU₁_disj : ∀ u ∈ U₁, u ∉ S)
    (hU₁_nbr : ∀ u ∈ U₁, ∃ s ∈ S, H.Adj u s)
    (hdeg_large : ∀ v : Fin n, (S ∪ U₁).card < (G.neighborSet v).ncard) :
    ∀ T : Finset (Fin n), T ⊆ U₁ →
      ∃ g : Fin n → Fin n,
        Set.InjOn g (↑(S ∪ T)) ∧
        (∀ x : (↑S : Set (Fin n)), g x.val = f x) ∧
        (∀ u ∈ S ∪ T, ∀ v ∈ S ∪ T, H.Adj u v → G.Adj (g u) (g v)) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    let v0 : Fin n := ⟨0, by omega⟩
    let g : Fin n → Fin n := fun u => if hu : u ∈ S then f ⟨u, hu⟩ else v0
    refine ⟨g, ?_, ?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.union_empty, Finset.mem_coe] at hu hv
      dsimp [g] at huv
      rw [dif_pos hu, dif_pos hv] at huv
      exact congrArg Subtype.val (f.injective huv)
    · intro x
      dsimp [g]
      exact dif_pos x.property
    · intro u hu v hv hadj
      simp only [Finset.union_empty] at hu hv
      dsimp [g]
      rw [dif_pos hu, dif_pos hv]
      exact hf ⟨u, hu⟩ ⟨v, hv⟩ hadj
  | @insert a T' haT' ih =>
    intro hsub
    have haU₁ : a ∈ U₁ := hsub (Finset.mem_insert_self a T')
    have hT'U₁ : T' ⊆ U₁ := fun u hu => hsub (Finset.mem_insert_of_mem hu)
    obtain ⟨g, hg_inj, hg_f, hg_adj⟩ := ih hT'U₁
    have ha_not_S : a ∉ S := hU₁_disj a haU₁
    have ha_not_ST' : a ∉ S ∪ T' := by
      simp [ha_not_S, haT']
    obtain ⟨s, hsS, has⟩ := hU₁_nbr a haU₁
    have hs_ST' : s ∈ S ∪ T' := Finset.mem_union_left T' hsS
    set used : Finset (Fin n) := (S ∪ T').image g
    set Ngs : Finset (Fin n) := Finset.univ.filter (fun w => G.Adj (g s) w)
    have hNgs_card : Ngs.card = (G.neighborSet (g s)).ncard := by
      have hcoe : (Ngs : Set (Fin n)) = G.neighborSet (g s) := by
        ext w
        simp [Ngs, SimpleGraph.mem_neighborSet]
      rw [← hcoe, Set.ncard_coe_finset]
    have hused_lt : used.card < Ngs.card := by
      have h1 : used.card ≤ (S ∪ T').card := Finset.card_image_le
      have h2 : (S ∪ T').card ≤ (S ∪ U₁).card :=
        Finset.card_le_card (Finset.union_subset_union_right hT'U₁)
      have h3 : (S ∪ U₁).card < (G.neighborSet (g s)).ncard := hdeg_large (g s)
      omega
    have hdiff_nonempty : (Ngs \ used).Nonempty :=
      Finset.card_pos.mp (by
        have := Finset.card_sdiff_add_card_inter Ngs used
        have : (Ngs ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
        omega)
    obtain ⟨w, hw⟩ := hdiff_nonempty
    rw [Finset.mem_sdiff] at hw
    rcases hw with ⟨hwNgs, hw_not_used⟩
    rw [Finset.mem_filter] at hwNgs
    have hgs_w : G.Adj (g s) w := hwNgs.2
    let g' : Fin n → Fin n := Function.update g a w
    have hg'_a : g' a = w := Function.update_self a w g
    have hg'_ne : ∀ u, u ≠ a → g' u = g u := fun u hu => Function.update_of_ne hu w g
    have hunion : S ∪ insert a T' = insert a (S ∪ T') := by
      ext u; simp
    refine ⟨g', ?_, ?_, ?_⟩
    · rw [hunion]
      intro u hu v hv huv
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
      rcases hu with hua | hu
      · rcases hv with hva | hv
        · exact hua.trans hva.symm
        · have hva : v ≠ a := fun h => ha_not_ST' (h ▸ hv)
          rw [hua, hg'_a, hg'_ne v hva] at huv
          exact False.elim (hw_not_used (Finset.mem_image.mpr ⟨v, hv, huv.symm⟩))
      · rcases hv with hva | hv
        · have hua : u ≠ a := fun h => ha_not_ST' (h ▸ hu)
          rw [hva, hg'_a, hg'_ne u hua] at huv
          exact False.elim (hw_not_used (Finset.mem_image.mpr ⟨u, hu, huv⟩))
        · have hua : u ≠ a := fun h => ha_not_ST' (h ▸ hu)
          have hva : v ≠ a := fun h => ha_not_ST' (h ▸ hv)
          rw [hg'_ne u hua, hg'_ne v hva] at huv
          exact hg_inj hu hv huv
    · intro x
      have hxa : x.val ≠ a := fun h => ha_not_S (h ▸ x.property)
      rw [hg'_ne x.val hxa]
      exact hg_f x
    · rw [hunion]
      intro u hu v hv hadj
      simp only [Finset.mem_insert] at hu hv
      rcases hu with hua | hu
      · rw [hua] at hadj
        have hvs : v = s := adj_unique_of_deg_le_one hH hadj has
        have hsa : s ≠ a := fun h => ha_not_S (h ▸ hsS)
        rw [hua, hvs, hg'_a, hg'_ne s hsa]
        exact hgs_w.symm
      · rcases hv with hva | hv
        · rw [hva] at hadj
          have hus : u = s := adj_unique_of_deg_le_one hH hadj.symm has
          have hsa : s ≠ a := fun h => ha_not_S (h ▸ hsS)
          rw [hus, hva, hg'_a, hg'_ne s hsa]
          exact hgs_w
        · have hua : u ≠ a := fun h => ha_not_ST' (h ▸ hu)
          have hva : v ≠ a := fun h => ha_not_ST' (h ▸ hv)
          rw [hg'_ne u hua, hg'_ne v hva]
          exact hg_adj u hu v hv hadj

end OMA.Proof_arxiv_2507_03676_R1_H1

theorem OMA.solution : OMA.R_arxiv_2507_03676_R1.H1 := by
  classical
  open OMA.Proof_arxiv_2507_03676_R1_H1 in
  intro γ hγ
  refine ⟨min (γ / 4) (1 / 4), lt_min (by linarith) (by norm_num), 1, ?_⟩
  intro n hn G H hG hH S f hS hf
  set η : ℝ := min (γ / 4) (1 / 4)
  have hη_le_γ : η ≤ γ / 4 := min_le_left _ _
  set U₁ : Finset (Fin n) := Finset.univ.filter (fun u => u ∉ S ∧ ∃ s ∈ S, H.Adj u s)
  have hU₁_disj : ∀ u ∈ U₁, u ∉ S := fun u hu => (Finset.mem_filter.mp hu).2.1
  have hU₁_nbr : ∀ u ∈ U₁, ∃ s ∈ S, H.Adj u s := fun u hu => (Finset.mem_filter.mp hu).2.2
  have hU₁_card : U₁.card ≤ S.card := by
    let pick : Fin n → Fin n := fun u =>
      if h : ∃ s ∈ S, H.Adj u s then Classical.choose h else u
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro u hu
      have hnbr : ∃ s ∈ S, H.Adj u s := hU₁_nbr u hu
      dsimp [pick]
      rw [dif_pos hnbr]
      exact (Classical.choose_spec hnbr).1
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : ∃ s ∈ S, H.Adj u₁ s := hU₁_nbr u₁ hu₁
      have h2 : ∃ s ∈ S, H.Adj u₂ s := hU₁_nbr u₂ hu₂
      dsimp [pick] at heq
      rw [dif_pos h1, dif_pos h2] at heq
      have hadj1 : H.Adj (Classical.choose h1) u₁ := (Classical.choose_spec h1).2.symm
      have hadj2 : H.Adj (Classical.choose h1) u₂ := by
        rw [heq]
        exact (Classical.choose_spec h2).2.symm
      exact adj_unique_of_deg_le_one hH hadj1 hadj2
  set S' : Finset (Fin n) := S ∪ U₁
  have hS'_card_nat : S'.card ≤ 2 * S.card := by
    calc S'.card ≤ S.card + U₁.card := Finset.card_union_le S U₁
      _ ≤ S.card + S.card := Nat.add_le_add_left hU₁_card S.card
      _ = 2 * S.card := (two_mul S.card).symm
  have hS'_card_real : (S'.card : ℝ) ≤ 2 * η * (n : ℝ) := by
    have h1 : (S'.card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hS'_card_nat
    linarith
  have hdeg_large : ∀ v : Fin n, S'.card < (G.neighborSet v).ncard := by
    intro v
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hv := hG v
    have hreal : (S'.card : ℝ) < ((G.neighborSet v).ncard : ℝ) := by
      have : 2 * η * (n : ℝ) ≤ (γ / 2) * (n : ℝ) := by nlinarith
      nlinarith
    exact_mod_cast hreal
  obtain ⟨g₁, hg₁_inj, hg₁_f, hg₁_adj⟩ :=
    greedy_extend_neighbors hn G H hH S f hf U₁ hU₁_disj hU₁_nbr hdeg_large U₁ (Finset.Subset.refl U₁)
  have hno_cross : ∀ u ∈ S', ∀ v, v ∉ S' → ¬ H.Adj u v := by
    intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with huS | huU₁
    · have hv_not_S : v ∉ S := fun h => hv (Finset.mem_union_left U₁ h)
      have hvU₁ : v ∈ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_not_S, u, huS, hadj.symm⟩
      exact hv (Finset.mem_union_right S hvU₁)
    · obtain ⟨s, hsS, hus⟩ := hU₁_nbr u huU₁
      have hvs : v = s := adj_unique_of_deg_le_one hH hadj hus
      subst hvs
      exact hv (Finset.mem_union_left U₁ hsS)
  set A : Finset (Fin n) := Finset.univ \ S'
  set B : Finset (Fin n) := Finset.univ \ S'.image g₁
  have hcard_AB : A.card = B.card := by
    have hA : A.card + S'.card = (Finset.univ : Finset (Fin n)).card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.subset_univ S')]
    have hB : B.card + (S'.image g₁).card = (Finset.univ : Finset (Fin n)).card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.subset_univ (S'.image g₁))]
    have him : (S'.image g₁).card = S'.card := Finset.card_image_of_injOn hg₁_inj
    omega
  have hB_deg : ∀ v ∈ B, B.card ≤ 2 * (B.filter (fun w => G.Adj v w)).card := by
    intro v _
    have hsub : Finset.univ.filter (fun w => G.Adj v w) ⊆
        B.filter (fun w => G.Adj v w) ∪ S'.image g₁ := by
      intro w hw
      rw [Finset.mem_filter] at hw
      by_cases hwim : w ∈ S'.image g₁
      · exact Finset.mem_union_right _ hwim
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwim⟩, hw.2⟩)
    have hcoe : ((Finset.univ.filter (fun w => G.Adj v w) : Finset (Fin n)) : Set (Fin n)) =
        G.neighborSet v := by
      ext w; simp [SimpleGraph.mem_neighborSet]
    have hdeg_le : (G.neighborSet v).ncard ≤ (B.filter (fun w => G.Adj v w)).card + S'.card := by
      rw [← hcoe, Set.ncard_coe_finset]
      calc (Finset.univ.filter (fun w => G.Adj v w)).card
          ≤ (B.filter (fun w => G.Adj v w) ∪ S'.image g₁).card := Finset.card_le_card hsub
        _ ≤ (B.filter (fun w => G.Adj v w)).card + (S'.image g₁).card := Finset.card_union_le _ _
        _ = (B.filter (fun w => G.Adj v w)).card + S'.card := by rw [Finset.card_image_of_injOn hg₁_inj]
    have hB_le_n : B.card ≤ n := by
      calc B.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    have hdeg_real : ((G.neighborSet v).ncard : ℝ) ≤
        ((B.filter (fun w => G.Adj v w)).card : ℝ) + (S'.card : ℝ) := by
      exact_mod_cast hdeg_le
    have hB_real : (B.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hB_le_n
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hvG := hG v
    have h2 : (B.card : ℝ) ≤ 2 * ((B.filter (fun w => G.Adj v w)).card : ℝ) := by
      nlinarith
    exact_mod_cast h2
  obtain ⟨σ, hσ_inv, hσ_B, hσ_adj, hσ_large⟩ := exists_near_perfect_involution G B hB_deg
  let τ : Fin n → Fin n := fun u =>
    if h : u ∈ A ∧ ∃ w ∈ A, H.Adj u w then Classical.choose h.2 else u
  have hτ_inv : ∀ u, τ (τ u) = u := by
    intro u
    by_cases h : u ∈ A ∧ ∃ w ∈ A, H.Adj u w
    · have hτu : τ u = Classical.choose h.2 := dif_pos h
      set w := Classical.choose h.2
      have hw : w ∈ A ∧ H.Adj u w := Classical.choose_spec h.2
      have hw_cond : w ∈ A ∧ ∃ z ∈ A, H.Adj w z := ⟨hw.1, u, h.1, hw.2.symm⟩
      rw [hτu]
      dsimp [τ]
      rw [dif_pos hw_cond]
      have hz := Classical.choose_spec hw_cond.2
      exact adj_unique_of_deg_le_one hH hz.2 hw.2.symm
    · dsimp [τ]
      rw [dif_neg h, dif_neg h]
  have hτ_A : ∀ u ∈ A, τ u ∈ A := by
    intro u hu
    by_cases h : u ∈ A ∧ ∃ w ∈ A, H.Adj u w
    · dsimp [τ]; rw [dif_pos h]; exact (Classical.choose_spec h.2).1
    · dsimp [τ]; rw [dif_neg h]; exact hu
  have hτ_adj : ∀ u ∈ A, ∀ v ∈ A, H.Adj u v → τ u = v := by
    intro u hu v hv hadj
    have h : u ∈ A ∧ ∃ w ∈ A, H.Adj u w := ⟨hu, v, hv, hadj⟩
    dsimp [τ]
    rw [dif_pos h]
    exact adj_unique_of_deg_le_one hH (Classical.choose_spec h.2).2 hadj
  have hτ_even : Even (A.filter (fun x => τ x ≠ x)).card :=
    even_card_moved_of_involution τ hτ_inv A.card A le_rfl hτ_A
  have hσ_even : Even (B.filter (fun y => σ y ≠ y)).card :=
    even_card_moved_of_involution σ hσ_inv B.card B le_rfl hσ_B
  have hmoved_le : (A.filter (fun x => τ x ≠ x)).card ≤ (B.filter (fun y => σ y ≠ y)).card := by
    have hA_bound : (A.filter (fun x => τ x ≠ x)).card ≤ A.card := Finset.card_filter_le _ _
    obtain ⟨p, hp⟩ := hτ_even
    obtain ⟨q, hq⟩ := hσ_even
    omega
  obtain ⟨g₂, hg₂_inj, hg₂_mem, hg₂_comm⟩ :=
    exists_involution_match τ σ hτ_inv hσ_inv A.card A B le_rfl hτ_A hσ_B hcard_AB hmoved_le
  let g : Fin n → Fin n := fun u => if u ∈ S' then g₁ u else g₂ u
  have hg_inj : Function.Injective g := by
    intro u v huv
    dsimp [g] at huv
    by_cases hu : u ∈ S'
    · by_cases hv : v ∈ S'
      · rw [if_pos hu, if_pos hv] at huv
        exact hg₁_inj hu hv huv
      · rw [if_pos hu, if_neg hv] at huv
        have hvA : v ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        have hvB : g₂ v ∈ B := hg₂_mem v hvA
        rw [Finset.mem_sdiff] at hvB
        exact False.elim (hvB.2 (huv ▸ Finset.mem_image_of_mem g₁ hu))
    · by_cases hv : v ∈ S'
      · rw [if_neg hu, if_pos hv] at huv
        have huA : u ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
        have huB : g₂ u ∈ B := hg₂_mem u huA
        rw [Finset.mem_sdiff] at huB
        exact False.elim (huB.2 (huv.symm ▸ Finset.mem_image_of_mem g₁ hv))
      · rw [if_neg hu, if_neg hv] at huv
        have huA : u ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
        have hvA : v ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        exact hg₂_inj huA hvA huv
  refine ⟨⟨g, hg_inj⟩, ?_, ?_⟩
  · intro u v hadj
    change G.Adj (g u) (g v)
    dsimp [g]
    by_cases hu : u ∈ S'
    · by_cases hv : v ∈ S'
      · rw [if_pos hu, if_pos hv]
        exact hg₁_adj u hu v hv hadj
      · exact False.elim (hno_cross u hu v hv hadj)
    · by_cases hv : v ∈ S'
      · exact False.elim (hno_cross v hv u hu hadj.symm)
      · rw [if_neg hu, if_neg hv]
        have huA : u ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
        have hvA : v ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        have hτu : τ u = v := hτ_adj u huA v hvA hadj
        have hne : τ u ≠ u := by rw [hτu]; exact (H.ne_of_adj hadj).symm
        have hσeq : σ (g₂ u) = g₂ v := by
          rw [← hτu]
          exact hg₂_comm u huA hne
        have hσne : σ (g₂ u) ≠ g₂ u := by
          rw [hσeq]
          intro heq
          exact (H.ne_of_adj hadj).symm (hg₂_inj hvA huA heq)
        rw [← hσeq]
        exact hσ_adj (g₂ u) (hg₂_mem u huA) hσne
  · intro x
    change g x.val = f x
    dsimp [g]
    have hxS' : x.val ∈ S' := Finset.mem_union_left U₁ x.property
    rw [if_pos hxS']
    exact hg₁_f x
