import OMAReductions.R_wp_conference_graph_R1

-- Credit: @dynamicwebpaige

/-!
Proof of `OMA.R_wp_conference_graph_R1.H1`:

We construct a strongly regular conference graph with parameters
`(v, (v - 1) / 2, (v - 5) / 4, (v - 1) / 4)` for every `v > 1` with `v ≡ 1 (mod 4)` belonging to
either of two infinite algebraic families:

1. All prime powers `IsPrimePow v` via the Paley graph on `GaloisField p k`.
2. Infinite composite square families `v = (2 ^ r - 1) ^ 2` (`r ≥ 2`) and
   `v = (2 ^ r * (q + 1) - 1) ^ 2` (`q` a prime power with `q ≡ 3 (mod 4)`) via
   skew-Hadamard matrices (Paley skew-Hadamard + doubling `n ↦ 2 * n`), normalization to a
   skew-conference core `M`, and the Goethals-Seidel / Turyn Kronecker Seidel matrix.

Both families feed into a single unified Seidel-to-SRG bridge lemma.
-/

namespace ConferenceGraphH1

open SimpleGraph Finset
open scoped Classical

/-! ### Section 1: Unified Seidel-to-SRG Bridge -/

private structure IsRegularConferenceSeidel {α : Type*} [Fintype α] [DecidableEq α]
    (S : α → α → ℤ) : Prop where
  diag : ∀ i, S i i = 0
  off_diag : ∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1
  symm : ∀ i j, S i j = S j i
  row_sum : ∀ i, ∑ j, S i j = 0
  sq_eq : ∀ i j, ∑ k, S i k * S k j = if i = j then (Fintype.card α : ℤ) - 1 else -1

private lemma IsRegularConferenceSeidel.reindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {S : α → α → ℤ}
    (hS : IsRegularConferenceSeidel S) (e : α ≃ β) :
    IsRegularConferenceSeidel (fun i j => S (e.symm i) (e.symm j)) where
  diag i := hS.diag (e.symm i)
  off_diag i j hij := hS.off_diag _ _ (fun h => hij (e.symm.injective h))
  symm i j := hS.symm _ _
  row_sum i := by
    rw [Equiv.sum_comp e.symm (fun a => S (e.symm i) a)]
    exact hS.row_sum (e.symm i)
  sq_eq i j := by
    rw [Equiv.sum_comp e.symm (fun a => S (e.symm i) a * S a (e.symm j)),
      hS.sq_eq, Fintype.card_congr e]
    simp [e.symm.injective.eq_iff]

private def seidelGraph {v : ℕ} (S : Fin v → Fin v → ℤ) (hS : IsRegularConferenceSeidel S) :
    SimpleGraph (Fin v) where
  Adj i j := S i j = -1
  symm := ⟨fun _ _ h => by rw [hS.symm]; exact h⟩
  loopless := ⟨fun i h => by have := hS.diag i; omega⟩

private lemma seidelGraph_commonNeighbors_identity {v : ℕ} (hv : 1 < v)
    (S : Fin v → Fin v → ℤ) (hS : IsRegularConferenceSeidel S)
    {i j : Fin v} (hij : i ≠ j) :
    4 * (Fintype.card ((seidelGraph S hS).commonNeighbors i j) : ℤ) =
      (v : ℤ) - 3 + 2 * S i j := by
  let G := seidelGraph S hS
  let U : Finset (Fin v) := (Finset.univ.erase i).erase j
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hU_card : (#U : ℤ) = (v : ℤ) - 2 := by
    have hcard : #U = v - 2 := by
      simp [U, Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i)]
      omega
    rw [hcard]
    omega
  have hU_filter :
      U.filter (fun k => k ∈ G.commonNeighbors i j) = (G.commonNeighbors i j).toFinset := by
    ext k
    simp only [Finset.mem_filter, U, Finset.mem_erase, Finset.mem_univ, and_true,
      Set.mem_toFinset, SimpleGraph.mem_commonNeighbors]
    refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
    · exact (G.ne_of_adj h.2).symm
    · exact (G.ne_of_adj h.1).symm
  have h_lhs :
      ∑ k ∈ U, (1 - S i k) * (1 - S k j) =
        4 * (Fintype.card (G.commonNeighbors i j) : ℤ) := by
    have hterm : ∀ k ∈ U,
        (1 - S i k) * (1 - S k j) = if k ∈ G.commonNeighbors i j then (4 : ℤ) else 0 := by
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have h1 := hS.off_diag i k hki.symm
      have h2 := hS.off_diag j k hkj.symm
      have hsym : S k j = S j k := hS.symm k j
      by_cases hmem : k ∈ G.commonNeighbors i j
      · simp only [hmem, if_true]
        rw [SimpleGraph.mem_commonNeighbors] at hmem
        have ha1 : S i k = -1 := hmem.1
        have ha2 : S j k = -1 := hmem.2
        rw [hsym, ha1, ha2]
        norm_num
      · simp only [hmem, if_false]
        rw [SimpleGraph.mem_commonNeighbors] at hmem
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · rw [hsym, h1, h2]; norm_num
        · rw [hsym, h1, h2]; norm_num
        · rw [hsym, h1, h2]; norm_num
        · exfalso; exact hmem ⟨h1, h2⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm, hU_filter, Set.toFinset_card]
  have h_sum1 : ∑ k ∈ U, S i k = -S i j := by
    rw [Finset.sum_erase_eq_sub hj_mem, Finset.sum_erase_eq_sub (Finset.mem_univ i),
      hS.row_sum i, hS.diag i]
    ring
  have h_sum2 : ∑ k ∈ U, S k j = -S i j := by
    rw [Finset.sum_erase_eq_sub hj_mem, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    have hrow : ∑ k : Fin v, S k j = 0 := by
      simpa [hS.symm] using hS.row_sum j
    rw [hrow, hS.diag j, hS.symm i j]
    ring
  have h_sum3 : ∑ k ∈ U, S i k * S k j = -1 := by
    rw [Finset.sum_erase_eq_sub hj_mem, Finset.sum_erase_eq_sub (Finset.mem_univ i),
      hS.sq_eq i j, if_neg hij, hS.diag i, hS.diag j]
    ring
  have h_rhs :
      ∑ k ∈ U, (1 - S i k) * (1 - S k j) = (v : ℤ) - 3 + 2 * S i j := by
    have hexp :
        ∀ k ∈ U, (1 - S i k) * (1 - S k j) = 1 - S i k - S k j + S i k * S k j := by
      intro k _; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      hU_card, h_sum1, h_sum2, h_sum3]
    ring
  linarith

private lemma seidelGraph_isSRGWith {v : ℕ} (hv : 1 < v) (hmod : v % 4 = 1)
    (S : Fin v → Fin v → ℤ) (hS : IsRegularConferenceSeidel S) :
    (seidelGraph S hS).IsSRGWith v ((v - 1) / 2) ((v - 5) / 4) ((v - 1) / 4) := by
  let G := seidelGraph S hS
  refine ⟨Fintype.card_fin v, ?_, ?_, ?_⟩
  · intro i
    have hfilt :
        (Finset.univ.erase i).filter (fun j => G.Adj i j) = G.neighborFinset i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
    have hterm : ∀ j ∈ Finset.univ.erase i,
        (1 - S i j : ℤ) = if G.Adj i j then 2 else 0 := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rcases hS.off_diag i j hji.symm with h1 | h1
      · have hna : ¬ G.Adj i j := by change S i j ≠ -1; omega
        simp [hna, h1]
      · have ha : G.Adj i j := h1
        simp [ha, h1]
    have h1 : ∑ j ∈ Finset.univ.erase i, (1 - S i j : ℤ) = 2 * (G.degree i : ℤ) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_comm, hfilt, SimpleGraph.card_neighborFinset_eq_degree]
    have h2 : ∑ j ∈ Finset.univ.erase i, (1 - S i j : ℤ) = (v : ℤ) - 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.sum_erase_eq_sub (Finset.mem_univ i), hS.row_sum i, hS.diag i]
      have hcard : #(Finset.univ.erase i) = v - 1 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      rw [hcard]
      omega
    change G.degree i = (v - 1) / 2
    omega
  · intro i j hadj
    have hij : i ≠ j := G.ne_of_adj hadj
    have hid := seidelGraph_commonNeighbors_identity hv S hS hij
    have hval : S i j = -1 := hadj
    rw [hval] at hid
    omega
  · intro i j hij hna
    have hid := seidelGraph_commonNeighbors_identity hv S hS hij
    have hval : S i j = 1 := by
      rcases hS.off_diag i j hij with h1 | h1
      · exact h1
      · exfalso; exact hna h1
    rw [hval] at hid
    omega

/-! ### Section 2: Quadratic Character Inner Product and Finite Field Helpers -/

private lemma quadraticChar_mul_sub_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {x z : F} (hxz : x ≠ z) :
    ∑ y : F, quadraticChar F (x - y) * quadraticChar F (z - y) = -1 := by
  let d : F := x - z
  have hd : d ≠ 0 := sub_ne_zero.mpr hxz
  have h1 :
      ∑ y : F, quadraticChar F (x - y) * quadraticChar F (z - y) =
        ∑ u : F, quadraticChar F u * quadraticChar F (u - d) := by
    rw [← Equiv.sum_comp (Equiv.subLeft x)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsub1 : x - (x - u) = u := by ring
    have hsub2 : z - (x - u) = u - d := by dsimp only [d]; ring
    rw [Equiv.subLeft_apply, hsub1, hsub2]
  have h2 :
      ∑ u : F, quadraticChar F u * quadraticChar F (u - d) =
        ∑ t : F, quadraticChar F t * quadraticChar F (t - 1) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ d hd)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfac : d * t - d = d * (t - 1) := by ring
    rw [Equiv.mulLeft₀_apply, hfac, map_mul, map_mul]
    have hdsq : quadraticChar F d ^ 2 = 1 := quadraticChar_sq_one hd
    calc
      quadraticChar F d * quadraticChar F t * (quadraticChar F d * quadraticChar F (t - 1))
          = quadraticChar F d ^ 2 * (quadraticChar F t * quadraticChar F (t - 1)) := by ring
      _ = quadraticChar F t * quadraticChar F (t - 1) := by rw [hdsq, one_mul]
  have h3 :
      ∑ t : F, quadraticChar F t * quadraticChar F (t - 1) =
        ∑ t ∈ Finset.univ.erase (0 : F), quadraticChar F (1 - t⁻¹) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), quadraticChar_zero, zero_mul,
      zero_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have hinv : quadraticChar F t⁻¹ = quadraticChar F t := by
      have hmul : quadraticChar F t * quadraticChar F t⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ ht0, map_one]
      rcases quadraticChar_dichotomy ht0 with h | h <;> rw [h] at hmul ⊢ <;> omega
    rw [← hinv, ← map_mul, show t⁻¹ * (t - 1) = 1 - t⁻¹ by rw [mul_sub, inv_mul_cancel₀ ht0, mul_one]]
  have h4 :
      ∑ t ∈ Finset.univ.erase (0 : F), quadraticChar F (1 - t⁻¹) =
        ∑ w ∈ Finset.univ.erase (1 : F), quadraticChar F w := by
    refine Finset.sum_bij (fun t _ => 1 - t⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hEq
      have : t⁻¹ = 0 := by linear_combination -hEq
      exact inv_ne_zero ht0 this
    · intro t₁ _ t₂ _ hEq
      have hinv : t₁⁻¹ = t₂⁻¹ := by linear_combination -hEq
      exact inv_injective hinv
    · intro w hw
      have hw1 : w ≠ 1 := (Finset.mem_erase.mp hw).1
      have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
      refine ⟨(1 - w)⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero h1w, Finset.mem_univ _⟩, ?_⟩
      rw [inv_inv]
      ring
  rw [h1, h2, h3, h4, Finset.sum_erase_eq_sub (Finset.mem_univ (1 : F)),
    quadraticChar_sum_zero hF, map_one]
  ring

private lemma exists_field_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) (hodd : q % 2 = 1) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Fintype.card F = q ∧ ringChar F ≠ 2 := by
  rw [isPrimePow_nat_iff] at hq
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  have hchar : ringChar F = p := ringChar.eq F p
  have hp_ne2 : p ≠ 2 := by
    intro h2
    subst h2
    have hdiv : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
    omega
  exact ⟨F, inferInstance, inferInstance, Classical.decEq F, hcard, by rw [hchar]; exact hp_ne2⟩

private lemma quadraticChar_neg_one_of_mod_four {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    quadraticChar F (-1) = if Fintype.card F % 4 = 1 then 1 else -1 := by
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  rw [quadraticChar_neg_one hF, ZMod.χ₄_nat_eq_if_mod_four]
  simp [hodd]

/-! ### Section 3: Paley Conference Graphs for All Prime Powers `v ≡ 1 (mod 4)` -/

private lemma exists_seidel_of_primePow {v : ℕ} (hpp : IsPrimePow v) (hmod : v % 4 = 1) :
    ∃ S : Fin v → Fin v → ℤ, IsRegularConferenceSeidel S := by
  obtain ⟨F, _, _, _, hcard, hchar⟩ := exists_field_of_isPrimePow hpp (by omega)
  have hneg1 : quadraticChar F (-1) = 1 := by
    rw [quadraticChar_neg_one_of_mod_four hchar, hcard, hmod]
    simp
  have hchi_symm : ∀ a b : F, quadraticChar F (b - a) = quadraticChar F (a - b) := by
    intro a b
    rw [show b - a = (-1) * (a - b) by ring, map_mul, hneg1, one_mul]
  let S : F → F → ℤ := fun x y => -quadraticChar F (x - y)
  have hS : IsRegularConferenceSeidel S := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simp [S]
    · intro x y hxy
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr hxy) with h | h
      · right; dsimp only [S]; rw [h]
      · left; dsimp only [S]; rw [h]; norm_num
    · intro x y
      simp only [S, hchi_symm x y]
    · intro x
      simp only [S, Finset.sum_neg_distrib]
      rw [← Equiv.sum_comp (Equiv.subLeft x)]
      have : ∀ u : F, x - (x - u) = u := fun u => by ring
      simp only [Equiv.subLeft_apply, this, quadraticChar_sum_zero hchar, neg_zero]
    · intro x z
      have hterm : ∀ y : F,
          S x y * S y z = quadraticChar F (x - y) * quadraticChar F (z - y) := by
        intro y
        simp only [S, neg_mul_neg, hchi_symm z y]
      rw [Finset.sum_congr rfl fun y _ => hterm y]
      by_cases hxz : x = z
      · subst hxz
        rw [if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          sub_self, quadraticChar_zero, zero_mul, zero_add]
        have h1 : ∀ y ∈ Finset.univ.erase x,
            quadraticChar F (x - y) * quadraticChar F (x - y) = 1 := by
          intro y hy
          have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm
          simpa [pow_two] using quadraticChar_sq_one hxy
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
        have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
        omega
      · rw [if_neg hxz]
        exact quadraticChar_mul_sub_sum hchar hxz
  let e : F ≃ Fin v := Fintype.equivFinOfCardEq hcard
  exact ⟨_, hS.reindex e⟩

/-! ### Section 4: Skew-Hadamard Matrices, Doubling, Core, and Kronecker Construction -/

private structure IsSkewHadamard {α : Type*} [Fintype α] [DecidableEq α]
    (H : α → α → ℤ) : Prop where
  diag : ∀ i, H i i = 1
  entries : ∀ i j, H i j = 1 ∨ H i j = -1
  skew : ∀ i j, i ≠ j → H j i = -H i j
  orth : ∀ i j, ∑ k, H i k * H j k = if i = j then (Fintype.card α : ℤ) else 0

private lemma IsSkewHadamard.reindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {H : α → α → ℤ}
    (hH : IsSkewHadamard H) (e : α ≃ β) :
    IsSkewHadamard (fun i j => H (e.symm i) (e.symm j)) where
  diag i := hH.diag (e.symm i)
  entries i j := hH.entries (e.symm i) (e.symm j)
  skew i j hij := hH.skew _ _ (fun h => hij (e.symm.injective h))
  orth i j := by
    rw [Equiv.sum_comp e.symm (fun a => H (e.symm i) a * H (e.symm j) a),
      hH.orth, Fintype.card_congr e]
    simp [e.symm.injective.eq_iff]

private lemma IsSkewHadamard.transpose_eq {α : Type*} [Fintype α] [DecidableEq α]
    {H : α → α → ℤ} (hH : IsSkewHadamard H) (i j : α) :
    H j i = -H i j + if j = i then 2 else 0 := by
  by_cases hji : j = i
  · subst hji; simp [hH.diag]
  · simp [hji, hH.skew i j (Ne.symm hji)]

private lemma IsSkewHadamard.col_orth {α : Type*} [Fintype α] [DecidableEq α]
    {H : α → α → ℤ} (hH : IsSkewHadamard H) (i j : α) :
    ∑ k, H k i * H k j = if i = j then (Fintype.card α : ℤ) else 0 := by
  have hexp : ∀ k : α,
      H k i * H k j =
        H i k * H j k - (if k = j then 2 * H i k else 0) -
          (if k = i then 2 * H j k else 0) +
          if k = i then (if k = j then 4 else 0) else 0 := by
    intro k
    rw [hH.transpose_eq i k, hH.transpose_eq j k]
    by_cases hki : k = i
    · by_cases hkj : k = j
      · simp only [if_pos hki, if_pos hkj]; ring
      · simp only [if_pos hki, if_neg hkj]; ring
    · by_cases hkj : k = j
      · simp only [if_neg hki, if_pos hkj]; ring
      · simp only [if_neg hki, if_neg hkj]; ring
  rw [Finset.sum_congr rfl fun k _ => hexp k,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    hH.orth i j, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  by_cases hij : i = j
  · subst hij
    simp [hH.diag i]
    ring
  · simp only [hij, if_false]
    rw [hH.skew i j hij]
    ring

private lemma exists_skewHadamard_one :
    ∃ H : Fin 1 → Fin 1 → ℤ, IsSkewHadamard H := by
  refine ⟨fun _ _ => 1, ?_, ?_, ?_, ?_⟩
  · intro _; rfl
  · intro _ _; exact Or.inl rfl
  · intro i j hij; exfalso; exact hij (Subsingleton.elim i j)
  · intro i j
    have hij : i = j := Subsingleton.elim i j
    simp [hij]

private lemma exists_skewHadamard_primePow_add_one {q : ℕ} (hq : IsPrimePow q) (hmod : q % 4 = 3) :
    ∃ H : Fin (q + 1) → Fin (q + 1) → ℤ, IsSkewHadamard H := by
  obtain ⟨F, _, _, _, hcard, hchar⟩ := exists_field_of_isPrimePow hq (by omega)
  have hneg1 : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one_of_mod_four hchar, hcard, hmod]
    simp
  have hchi_skew : ∀ a b : F, quadraticChar F (b - a) = -quadraticChar F (a - b) := by
    intro a b
    rw [show b - a = (-1) * (a - b) by ring, map_mul, hneg1, neg_one_mul]
  let H : Option F → Option F → ℤ
    | none, none => 1
    | none, some _ => 1
    | some _, none => -1
    | some x, some y => quadraticChar F (x - y) + if x = y then 1 else 0
  have hH : IsSkewHadamard H := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      cases a with
      | none => rfl
      | some x => simp [H]
    · intro a b
      cases a with
      | none =>
        cases b <;> simp [H]
      | some x =>
        cases b with
        | none => simp [H]
        | some y =>
          by_cases hxy : x = y
          · subst hxy; simp [H]
          · simp only [H, hxy, if_false, add_zero]
            exact quadraticChar_dichotomy (sub_ne_zero.mpr hxy)
    · intro a b hab
      cases a with
      | none =>
        cases b with
        | none => exact absurd rfl hab
        | some y => simp [H]
      | some x =>
        cases b with
        | none => simp [H]
        | some y =>
          have hxy : x ≠ y := fun h => hab (congrArg some h)
          simp only [H, hxy, hxy.symm, if_false, add_zero, hchi_skew x y]
    · intro a b
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl]
        have hsq : ∀ c : Option F, H a c * H a c = 1 := by
          intro c
          cases a with
          | none => cases c <;> simp [H]
          | some x =>
            cases c with
            | none => simp [H]
            | some y =>
              by_cases hxy : x = y
              · subst hxy; simp [H]
              · simp only [H, hxy, if_false, add_zero]
                simpa [pow_two] using quadraticChar_sq_one (sub_ne_zero.mpr hxy)
        simp [hsq]
      · rw [if_neg hab, Fintype.sum_option]
        have hsum_chi : ∀ x : F, ∑ y : F, quadraticChar F (x - y) = 0 := by
          intro x
          rw [← Equiv.sum_comp (Equiv.subLeft x)]
          have : ∀ u : F, x - (x - u) = u := fun u => by ring
          simp only [Equiv.subLeft_apply, this, quadraticChar_sum_zero hchar]
        cases a with
        | none =>
          cases b with
          | none => exact absurd rfl hab
          | some z =>
            simp only [H, one_mul, Finset.sum_add_distrib, hsum_chi z,
              Finset.sum_ite_eq, Finset.mem_univ, if_true]
            ring
        | some x =>
          cases b with
          | none =>
            simp only [H, mul_one, Finset.sum_add_distrib, hsum_chi x,
              Finset.sum_ite_eq, Finset.mem_univ, if_true]
            ring
          | some z =>
            have hxz : x ≠ z := fun h => hab (congrArg some h)
            simp only [H]
            have hexp : ∀ y : F,
                (quadraticChar F (x - y) + if x = y then 1 else 0) *
                    (quadraticChar F (z - y) + if z = y then 1 else 0) =
                  quadraticChar F (x - y) * quadraticChar F (z - y) +
                    (if z = y then quadraticChar F (x - y) else 0) +
                    (if x = y then quadraticChar F (z - y) else 0) +
                    if x = y then (if z = y then 1 else 0) else 0 := by
              intro y
              by_cases hxy : x = y <;> by_cases hzy : z = y <;> simp [hxy, hzy]
            rw [Finset.sum_congr rfl fun y _ => hexp y,
              Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
              quadraticChar_mul_sub_sum hchar hxz,
              Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_eq]
            simp only [Finset.mem_univ, if_true, hxz.symm, if_false, hchi_skew x z]
            ring
  have hcard' : Fintype.card (Option F) = q + 1 := by simp [hcard]
  exact ⟨_, hH.reindex (Fintype.equivFinOfCardEq hcard')⟩

private lemma exists_skewHadamard_two_mul {n : ℕ}
    (h : ∃ H : Fin n → Fin n → ℤ, IsSkewHadamard H) :
    ∃ K : Fin (2 * n) → Fin (2 * n) → ℤ, IsSkewHadamard K := by
  obtain ⟨H, hH⟩ := h
  let K : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℤ
    | Sum.inl i, Sum.inl j => H i j
    | Sum.inl i, Sum.inr j => H i j
    | Sum.inr i, Sum.inl j => -H j i
    | Sum.inr i, Sum.inr j => H j i
  have hK : IsSkewHadamard K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      cases a with
      | inl i => exact hH.diag i
      | inr i => exact hH.diag i
    · intro a b
      cases a with
      | inl i => cases b with
        | inl j => exact hH.entries i j
        | inr j => exact hH.entries i j
      | inr i => cases b with
        | inl j =>
          rcases hH.entries j i with h1 | h1 <;> simp [K, h1]
        | inr j => exact hH.entries j i
    · intro a b hab
      cases a with
      | inl i => cases b with
        | inl j => exact hH.skew i j (fun h => hab (congrArg Sum.inl h))
        | inr j => simp [K]
      | inr i => cases b with
        | inl j => simp [K]
        | inr j =>
          have hij : i ≠ j := fun h => hab (congrArg Sum.inr h)
          simp only [K]
          have := hH.skew i j hij
          linarith
    · intro a b
      rw [Fintype.sum_sum_type]
      cases a with
      | inl i => cases b with
        | inl j =>
          simp only [K, hH.orth i j, Fintype.card_sum, Fintype.card_fin, Sum.inl.injEq]
          by_cases hij : i = j
          · simp only [hij, if_true, Nat.cast_add]
          · simp [hij]
        | inr j =>
          simp only [K, mul_neg, Finset.sum_neg_distrib, neg_add_cancel, reduceCtorEq, if_false]
      | inr i => cases b with
        | inl j =>
          simp only [K, neg_mul, Finset.sum_neg_distrib, neg_add_cancel, reduceCtorEq, if_false]
        | inr j =>
          simp only [K, neg_mul_neg, hH.col_orth i j, Fintype.card_sum, Fintype.card_fin,
            Sum.inr.injEq]
          by_cases hij : i = j
          · simp only [hij, if_true, Nat.cast_add]
          · simp [hij]
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp [two_mul]
  exact ⟨_, hK.reindex (Fintype.equivFinOfCardEq hcard)⟩

private lemma exists_skewHadamard_two_pow_mul {n : ℕ} (r : ℕ)
    (h : ∃ H : Fin n → Fin n → ℤ, IsSkewHadamard H) :
    ∃ K : Fin (2 ^ r * n) → Fin (2 ^ r * n) → ℤ, IsSkewHadamard K := by
  induction r with
  | zero =>
    obtain ⟨H, hH⟩ := h
    exact ⟨_, hH.reindex (Fintype.equivFinOfCardEq (by simp))⟩
  | succ r ih =>
    obtain ⟨K, hK⟩ := exists_skewHadamard_two_mul ih
    have hcard : 2 * (2 ^ r * n) = 2 ^ (r + 1) * n := by ring
    exact ⟨_, hK.reindex (Fintype.equivFinOfCardEq (by simp [hcard]))⟩

private structure IsSkewConference {α : Type*} [Fintype α] [DecidableEq α]
    (M : α → α → ℤ) : Prop where
  diag : ∀ i, M i i = 0
  off_diag : ∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1
  skew : ∀ i j, M j i = -M i j
  row_sum : ∀ i, ∑ j, M i j = 0
  sq_eq : ∀ i j, ∑ k, M i k * M k j = if i = j then 1 - (Fintype.card α : ℤ) else 1

private lemma skewConferenceCore {m : ℕ} (H : Fin (m + 1) → Fin (m + 1) → ℤ)
    (hH : IsSkewHadamard H) :
    ∃ M : Fin m → Fin m → ℤ, IsSkewConference M := by
  have h0sq : ∀ i : Fin (m + 1), H 0 i * H 0 i = 1 := by
    intro i
    rcases hH.entries 0 i with h | h <;> simp [h]
  let H' : Fin (m + 1) → Fin (m + 1) → ℤ := fun i j => H 0 i * H i j * H 0 j
  have hH' : IsSkewHadamard H' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      simp only [H', hH.diag i, mul_one, h0sq i]
    · intro i j
      rcases hH.entries 0 i with h1 | h1 <;>
        rcases hH.entries i j with h2 | h2 <;>
        rcases hH.entries 0 j with h3 | h3 <;>
        simp [H', h1, h2, h3]
    · intro i j hij
      simp only [H', hH.skew i j hij]
      ring
    · intro i j
      have hterm : ∀ k : Fin (m + 1),
          H' i k * H' j k = (H 0 i * H 0 j) * (H i k * H j k) := by
        intro k
        calc
          H' i k * H' j k = (H 0 i * H 0 j) * (H i k * H j k) * (H 0 k * H 0 k) := by
            dsimp only [H']; ring
          _ = (H 0 i * H 0 j) * (H i k * H j k) := by rw [h0sq k, mul_one]
      rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum, hH.orth i j]
      by_cases hij : i = j
      · subst hij; simp [h0sq i]
      · simp [hij]
  have hH'_row0 : ∀ j : Fin (m + 1), H' 0 j = 1 := by
    intro j
    simp only [H', hH.diag 0, one_mul, h0sq j]
  have hH'_col0 : ∀ i : Fin m, H' i.succ 0 = -1 := by
    intro i
    rw [hH'.skew 0 i.succ (Fin.succ_ne_zero i).symm, hH'_row0]
  let M : Fin m → Fin m → ℤ := fun i j => if i = j then 0 else H' i.succ j.succ
  have hH'_succ : ∀ i j : Fin m, H' i.succ j.succ = M i j + if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [M, hH'.diag]
    · simp [M, hij]
  have hM_skew : ∀ i j : Fin m, M j i = -M i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [M]
    · simp only [M, hij, Ne.symm hij, if_false]
      exact hH'.skew i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
  refine ⟨M, ?_, ?_, hM_skew, ?_, ?_⟩
  · intro i; simp [M]
  · intro i j hij
    simp only [M, hij, if_false]
    exact hH'.entries i.succ j.succ
  · intro i
    have h0 := hH'.orth 0 i.succ
    rw [if_neg (Fin.succ_ne_zero i).symm, Fin.sum_univ_succ] at h0
    simp only [hH'_row0, hH'_col0, one_mul, hH'_succ, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h0
    linarith
  · intro i j
    have h1 := hH'.orth i.succ j.succ
    rw [Fin.sum_univ_succ] at h1
    simp only [hH'_col0, hH'_succ, Fin.succ_inj, Fintype.card_fin] at h1
    have hexp : ∀ l : Fin m,
        (M i l + if i = l then 1 else 0) * (M j l + if j = l then 1 else 0) =
          M i l * M j l + (if j = l then M i l else 0) + (if i = l then M j l else 0) +
            if i = l then (if j = l then 1 else 0) else 0 := by
      intro l
      by_cases hil : i = l <;> by_cases hjl : j = l <;> simp [hil, hjl] <;> ring
    rw [Finset.sum_congr rfl fun l _ => hexp l,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_eq] at h1
    simp only [Finset.mem_univ, if_true] at h1
    have hneg : ∑ l : Fin m, M i l * M l j = -∑ l : Fin m, M i l * M j l := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hM_skew j l]
      ring
    have hcancel : M i j + M j i = 0 := by rw [hM_skew i j]; ring
    rw [hneg]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, Nat.cast_add, Nat.cast_one] at h1
      simp only [if_true, Fintype.card_fin]
      linarith
    · simp only [hij, Ne.symm hij, if_false] at h1
      simp only [hij, if_false]
      linarith

private lemma kroneckerSeidel {m : ℕ} (M : Fin m → Fin m → ℤ) (hM : IsSkewConference M) :
    IsRegularConferenceSeidel (fun (x y : Fin m × Fin m) =>
      M x.1 y.1 * M x.2 y.2 + (if x.1 = y.1 then 1 else 0) - (if x.2 = y.2 then 1 else 0)) := by
  let S : (Fin m × Fin m) → (Fin m × Fin m) → ℤ := fun x y =>
    M x.1 y.1 * M x.2 y.2 + (if x.1 = y.1 then 1 else 0) - (if x.2 = y.2 then 1 else 0)
  suffices IsRegularConferenceSeidel S from this
  have hcol : ∀ j : Fin m, ∑ i : Fin m, M i j = 0 := by
    intro j
    have : ∑ i : Fin m, M i j = -∑ i : Fin m, M j i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hM.skew j i]
    rw [this, hM.row_sum j, neg_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [S, hM.diag]
  · intro x y hxy
    rcases x with ⟨x₁, x₂⟩
    rcases y with ⟨y₁, y₂⟩
    by_cases h1 : x₁ = y₁
    · have h2 : x₂ ≠ y₂ := fun h => hxy (Prod.ext h1 h)
      simp [S, h1, h2, hM.diag]
    · by_cases h2 : x₂ = y₂
      · simp [S, h1, h2, hM.diag]
      · simp only [S, h1, h2, if_false, add_zero, sub_zero]
        rcases hM.off_diag x₁ y₁ h1 with ha | ha <;>
          rcases hM.off_diag x₂ y₂ h2 with hb | hb <;>
          simp [ha, hb]
  · intro x y
    simp only [S, hM.skew x.1 y.1, hM.skew x.2 y.2, neg_mul_neg, eq_comm]
  · intro x
    rcases x with ⟨i₁, i₂⟩
    rw [Fintype.sum_prod_type]
    simp only [S, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ j₁ : Fin m, ∑ j₂ : Fin m, M i₁ j₁ * M i₂ j₂ = 0 := by
      rw [← Finset.sum_mul_sum, hM.row_sum i₁, zero_mul]
    have h2 : ∑ j₁ : Fin m, ∑ j₂ : Fin m, (if i₁ = j₁ then (1 : ℤ) else 0) = (m : ℤ) := by
      simp [Finset.sum_ite_eq]
    have h3 : ∑ j₁ : Fin m, ∑ j₂ : Fin m, (if i₂ = j₂ then (1 : ℤ) else 0) = (m : ℤ) := by
      simp [Finset.sum_ite_eq]
    rw [h1, h2, h3]
    ring
  · intro x y
    rcases x with ⟨i₁, i₂⟩
    rcases y with ⟨j₁, j₂⟩
    rw [Fintype.sum_prod_type]
    let d : Fin m → Fin m → ℤ := fun a b => if a = b then 1 else 0
    have hexp : ∀ k₁ k₂ : Fin m,
        S (i₁, i₂) (k₁, k₂) * S (k₁, k₂) (j₁, j₂) =
          (M i₁ k₁ * M k₁ j₁) * (M i₂ k₂ * M k₂ j₂) +
            (M i₁ k₁ * d k₁ j₁) * M i₂ k₂ - M i₁ k₁ * (M i₂ k₂ * d k₂ j₂) +
            (d i₁ k₁ * M k₁ j₁) * M k₂ j₂ - M k₁ j₁ * (d i₂ k₂ * M k₂ j₂) +
            (d i₁ k₁ * d k₁ j₁) * 1 - d i₁ k₁ * d k₂ j₂ - d k₁ j₁ * d i₂ k₂ +
            1 * (d i₂ k₂ * d k₂ j₂) := by
      intro k₁ k₂
      dsimp only [S, d]
      ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul_sum]
    have hdd : ∀ a b : Fin m, ∑ k : Fin m, d a k * d k b = d a b := by
      intro a b
      have hterm : ∀ k : Fin m, d a k * d k b = if a = k then d k b else 0 := by
        intro k
        by_cases hak : a = k <;> simp [d, hak]
      rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_eq]
      simp
    have hd_row : ∀ a : Fin m, ∑ k : Fin m, d a k = 1 := by
      intro a; simp [d, Finset.sum_ite_eq]
    have hd_col : ∀ b : Fin m, ∑ k : Fin m, d k b = 1 := by
      intro b; simp [d, Finset.sum_ite_eq']
    have hcard_one : ∑ _ : Fin m, (1 : ℤ) = (m : ℤ) := by simp
    rw [hM.sq_eq i₁ j₁, hM.sq_eq i₂ j₂, hM.row_sum i₁, hM.row_sum i₂,
      hcol j₁, hcol j₂, hdd i₁ j₁, hdd i₂ j₂, hd_row i₁, hd_row i₂,
      hd_col j₁, hd_col j₂, hcard_one]
    simp only [Fintype.card_prod, Fintype.card_fin, Prod.mk.injEq, Nat.cast_mul, d]
    by_cases h1 : i₁ = j₁
    · by_cases h2 : i₂ = j₂
      · simp [h1, h2]; ring
      · simp [h1, h2]
    · by_cases h2 : i₂ = j₂
      · simp [h1, h2]; ring
      · simp [h1, h2]

private lemma exists_seidel_of_skewHadamard {m v : ℕ} (hv : v = m ^ 2)
    (hH : ∃ H : Fin (m + 1) → Fin (m + 1) → ℤ, IsSkewHadamard H) :
    ∃ S : Fin v → Fin v → ℤ, IsRegularConferenceSeidel S := by
  obtain ⟨H, hH⟩ := hH
  obtain ⟨M, hM⟩ := skewConferenceCore H hH
  have hS := kroneckerSeidel M hM
  have hcard : Fintype.card (Fin m × Fin m) = v := by
    simp [hv, sq]
  exact ⟨_, hS.reindex (Fintype.equivFinOfCardEq hcard)⟩

private lemma exists_seidel_of_composite_family {v : ℕ}
    (hcomp : ∃ r : ℕ, (2 ≤ r ∧ v = (2 ^ r - 1) ^ 2) ∨
      ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ v = (2 ^ r * (q + 1) - 1) ^ 2) :
    ∃ S : Fin v → Fin v → ℤ, IsRegularConferenceSeidel S := by
  obtain ⟨r, ⟨_, rfl⟩ | ⟨q, hq, hqmod, rfl⟩⟩ := hcomp
  · have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    obtain ⟨H, hH⟩ := exists_skewHadamard_two_pow_mul r exists_skewHadamard_one
    have heq : 2 ^ r * 1 = (2 ^ r - 1) + 1 := by omega
    refine exists_seidel_of_skewHadamard rfl ?_
    exact ⟨_, hH.reindex (Fintype.equivFinOfCardEq ((Fintype.card_fin _).trans heq))⟩
  · have hpos : 1 ≤ 2 ^ r * (q + 1) := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have h2 : 1 ≤ q + 1 := Nat.succ_pos q
      exact Nat.mul_pos h1 h2
    obtain ⟨H, hH⟩ :=
      exists_skewHadamard_two_pow_mul r (exists_skewHadamard_primePow_add_one hq hqmod)
    have heq : 2 ^ r * (q + 1) = (2 ^ r * (q + 1) - 1) + 1 := by omega
    refine exists_seidel_of_skewHadamard rfl ?_
    exact ⟨_, hH.reindex (Fintype.equivFinOfCardEq ((Fintype.card_fin _).trans heq))⟩

end ConferenceGraphH1

theorem OMA.solution : OMA.R_wp_conference_graph_R1.H1 := by
  intro v hv hmod _ hfam
  have hseidel : ∃ S : Fin v → Fin v → ℤ, ConferenceGraphH1.IsRegularConferenceSeidel S := by
    rcases hfam with hpp | hcomp
    · exact ConferenceGraphH1.exists_seidel_of_primePow hpp hmod
    · exact ConferenceGraphH1.exists_seidel_of_composite_family hcomp
  obtain ⟨S, hS⟩ := hseidel
  exact ⟨ConferenceGraphH1.seidelGraph S hS,
    ConferenceGraphH1.seidelGraph_isSRGWith hv hmod S hS⟩
