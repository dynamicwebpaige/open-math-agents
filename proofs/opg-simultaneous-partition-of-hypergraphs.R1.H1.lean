-- Credit: @dynamicwebpaige
import OMAReductions.R_opg_simultaneous_partition_of_hypergraphs_R1

/-!
Proof of `OMA.R_opg_simultaneous_partition_of_hypergraphs_R1.H1`.

We establish both conjuncts with the explicit error function `g m := Real.sqrt (m : ℝ) = o(m)`:
1. Exact first-moment and second-moment identities over all `r`-colorings `c : V → Fin r`
   via elementary finite-set bijections (no measure-theory overhead).
2. For any linear `r`-uniform hypergraph `H`, distinct edges intersect in at most one vertex,
   yielding pairwise independence of their rainbow indicators and the exact variance identity
   `∑ c, (X(c) - p * m)^2 = m * p * (1 - p) * N ≤ (m / 4) * N`.
3. Chebyshev's inequality and a union bound show that fewer than `N / 2` colorings fail either
   bound for a pair of linear hypergraphs `(H₁, H₂)`.
4. For arbitrary `r`-uniform hypergraphs, the first-moment method directly handles `H₁ = H₂`,
   `H₁ = ∅`, `H₂ = ∅`, and vertex-disjoint supports (combining optimal colorings on each support).
5. Every 2-uniform simple graph is automatically linear, so the full `r = 2` case
   (Bollobas-Scott) follows immediately as a corollary.
-/

open Finset OMA.S_opg_simultaneous_partition_of_hypergraphs

private noncomputable def ind {V : Type*} {r : ℕ} (e : Finset V) (c : V → Fin r) : ℝ :=
  if ∀ j : Fin r, ∃ v ∈ e, c v = j then 1 else 0

private lemma isLittleO_sqrt_id :
    (fun m : ℕ => Real.sqrt (m : ℝ)) =o[Filter.atTop] (fun m : ℕ => (m : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / c ^ 2)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun m hm => ?_⟩
  have hmN : 1 / c ^ 2 ≤ (m : ℝ) := hN.trans (Nat.cast_le.mpr hm)
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have h1 : 1 ≤ (m : ℝ) * c ^ 2 := (div_le_iff₀ hc2).mp hmN
  have hmn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsq : (m : ℝ) ≤ (c * (m : ℝ)) ^ 2 := by nlinarith
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hmn]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma numMeetingAll_eq_sum_ind {V : Type*} {r : ℕ} (c : V → Fin r)
    (H : Finset (Finset V)) :
    (numMeetingAll c H : ℝ) = ∑ e ∈ H, ind e c := by
  unfold numMeetingAll ind
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : ∀ j : Fin r, ∃ v ∈ e, c v = j <;> simp [h]

private lemma sum_ind_eq_card {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (e : Finset V) :
    ∑ c : V → Fin r, ind e c =
      ((Finset.univ.filter (fun c : V → Fin r => ∀ j : Fin r, ∃ v ∈ e, c v = j)).card : ℝ) := by
  unfold ind
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : ∀ j : Fin r, ∃ v ∈ e, c v = j <;> simp [h]

private lemma sum_ind_mul_ind_eq_card {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (e₁ e₂ : Finset V) :
    ∑ c : V → Fin r, ind e₁ c * ind e₂ c =
      ((Finset.univ.filter (fun c : V → Fin r =>
        (∀ j : Fin r, ∃ v ∈ e₁, c v = j) ∧ (∀ j : Fin r, ∃ v ∈ e₂, c v = j))).card : ℝ) := by
  unfold ind
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h1 : ∀ j : Fin r, ∃ v ∈ e₁, c v = j <;>
    by_cases h2 : ∀ j : Fin r, ∃ v ∈ e₂, c v = j <;>
    simp [h1, h2]

private lemma card_surjective_eq_factorial {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (hcard : Fintype.card α = Fintype.card β) :
    Fintype.card {f : α → β // Function.Surjective f} = (Fintype.card β).factorial := by
  classical
  let e₁ : {f : α → β // Function.Surjective f} ≃ (α ≃ β) :=
    { toFun := fun ⟨f, hf⟩ =>
        Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, hcard⟩)
      invFun := fun g => ⟨g, g.surjective⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
      right_inv := fun _ => Equiv.ext fun _ => rfl }
  let e₀ : α ≃ β := Fintype.equivOfCardEq hcard
  let e₂ : (α ≃ β) ≃ Equiv.Perm β := Equiv.equivCongr e₀ (Equiv.refl β)
  rw [Fintype.card_congr (e₁.trans e₂), Fintype.card_perm]

private lemma card_meetsAll_single {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (e : Finset V) (he : e.card = r) :
    (Finset.univ.filter (fun c : V → Fin r => ∀ j : Fin r, ∃ v ∈ e, c v = j)).card =
      r.factorial * r ^ (Fintype.card V - r) := by
  classical
  let φ : {c : V → Fin r // ∀ j : Fin r, ∃ v ∈ e, c v = j} ≃
      {f : {v : V // v ∈ e} → Fin r // Function.Surjective f} × ({v : V // v ∉ e} → Fin r) :=
    { toFun := fun ⟨c, hc⟩ =>
        (⟨fun v => c v.1, fun j => let ⟨v, hv, hcv⟩ := hc j; ⟨⟨v, hv⟩, hcv⟩⟩,
         fun v => c v.1)
      invFun := fun ⟨⟨f, hf⟩, g⟩ =>
        ⟨fun v => if hv : v ∈ e then f ⟨v, hv⟩ else g ⟨v, hv⟩,
         fun j => let ⟨⟨v, hv⟩, hfv⟩ := hf j; ⟨v, hv, by simp [hv, hfv]⟩⟩
      left_inv := fun ⟨c, _⟩ => Subtype.ext (funext fun v => by by_cases hv : v ∈ e <;> simp [hv])
      right_inv := fun ⟨⟨f, _⟩, g⟩ =>
        Prod.ext (Subtype.ext (funext fun ⟨v, hv⟩ => by simp [hv]))
          (funext fun ⟨v, hv⟩ => by simp [hv]) }
  have hsub : (Finset.univ.filter (fun c : V → Fin r => ∀ j : Fin r, ∃ v ∈ e, c v = j)).card =
      Fintype.card {c : V → Fin r // ∀ j : Fin r, ∃ v ∈ e, c v = j} := by
    convert (Fintype.card_subtype _).symm
  rw [hsub, Fintype.card_congr φ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hcard_e : Fintype.card {v : V // v ∈ e} = Fintype.card (Fin r) := by
    rw [Fintype.card_coe, Fintype.card_fin, he]
  rw [card_surjective_eq_factorial hcard_e, Fintype.card_fin,
    Fintype.card_subtype_compl (fun v : V => v ∈ e), Fintype.card_coe, he]

private lemma sum_ind_eq_prob_mul_total {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 0 < r) (e : Finset V) (he : e.card = r) :
    ∑ c : V → Fin r, ind e c =
      ((r.factorial : ℝ) / (r : ℝ) ^ r) * (r : ℝ) ^ Fintype.card V := by
  rw [sum_ind_eq_card, card_meetsAll_single e he]
  have hle : r ≤ Fintype.card V := he ▸ Finset.card_le_univ e
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hpow : ((r : ℝ) ^ r) ≠ 0 := pow_ne_zero r hr0
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff hpow]
  calc (r.factorial : ℝ) * (r : ℝ) ^ (Fintype.card V - r) * (r : ℝ) ^ r
      = (r.factorial : ℝ) * ((r : ℝ) ^ (Fintype.card V - r) * (r : ℝ) ^ r) := by ring
    _ = (r.factorial : ℝ) * (r : ℝ) ^ (Fintype.card V - r + r) := by rw [← pow_add]
    _ = (r.factorial : ℝ) * (r : ℝ) ^ Fintype.card V := by rw [Nat.sub_add_cancel hle]

private lemma card_meetsAll_disjoint {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (e₁ e₂ : Finset V) (he₁ : e₁.card = r) (he₂ : e₂.card = r) (hdisj : Disjoint e₁ e₂) :
    (Finset.univ.filter (fun c : V → Fin r =>
      (∀ j : Fin r, ∃ v ∈ e₁, c v = j) ∧ (∀ j : Fin r, ∃ v ∈ e₂, c v = j))).card =
      r.factorial * r.factorial * r ^ (Fintype.card V - 2 * r) := by
  classical
  let φ : {c : V → Fin r //
      (∀ j : Fin r, ∃ v ∈ e₁, c v = j) ∧ (∀ j : Fin r, ∃ v ∈ e₂, c v = j)} ≃
      ({f₁ : {v : V // v ∈ e₁} → Fin r // Function.Surjective f₁} ×
       {f₂ : {v : V // v ∈ e₂} → Fin r // Function.Surjective f₂}) ×
      ({v : V // v ∉ e₁ ∪ e₂} → Fin r) :=
    { toFun := fun ⟨c, hc₁, hc₂⟩ =>
        ((⟨fun v => c v.1, fun j => let ⟨v, hv, hcv⟩ := hc₁ j; ⟨⟨v, hv⟩, hcv⟩⟩,
          ⟨fun v => c v.1, fun j => let ⟨v, hv, hcv⟩ := hc₂ j; ⟨⟨v, hv⟩, hcv⟩⟩),
         fun v => c v.1)
      invFun := fun ⟨⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩, g⟩ =>
        ⟨fun v => if h1 : v ∈ e₁ then f₁ ⟨v, h1⟩
          else if h2 : v ∈ e₂ then f₂ ⟨v, h2⟩
          else g ⟨v, by simp [h1, h2]⟩,
         ⟨fun j => let ⟨⟨v, hv⟩, hfv⟩ := hf₁ j; ⟨v, hv, by simp [hv, hfv]⟩,
          fun j => let ⟨⟨v, hv⟩, hfv⟩ := hf₂ j
            have h1 : v ∉ e₁ := Finset.disjoint_right.mp hdisj hv
            ⟨v, hv, by simp [h1, hv, hfv]⟩⟩⟩
      left_inv := fun ⟨c, _, _⟩ => Subtype.ext (funext fun v => by
        by_cases h1 : v ∈ e₁
        · simp [h1]
        · by_cases h2 : v ∈ e₂ <;> simp [h1, h2])
      right_inv := fun ⟨⟨⟨f₁, _⟩, ⟨f₂, _⟩⟩, g⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · exact Subtype.ext (funext fun ⟨v, hv⟩ => by simp [hv])
        · exact Subtype.ext (funext fun ⟨v, hv⟩ => by
            have h1 : v ∉ e₁ := Finset.disjoint_right.mp hdisj hv
            simp [h1, hv])
        · exact funext fun ⟨v, hv⟩ => by
            have h1 : v ∉ e₁ := fun h => hv (Finset.mem_union_left e₂ h)
            have h2 : v ∉ e₂ := fun h => hv (Finset.mem_union_right e₁ h)
            simp [h1, h2] }
  have hsub : (Finset.univ.filter (fun c : V → Fin r =>
      (∀ j : Fin r, ∃ v ∈ e₁, c v = j) ∧ (∀ j : Fin r, ∃ v ∈ e₂, c v = j))).card =
      Fintype.card {c : V → Fin r //
        (∀ j : Fin r, ∃ v ∈ e₁, c v = j) ∧ (∀ j : Fin r, ∃ v ∈ e₂, c v = j)} := by
    convert (Fintype.card_subtype _).symm
  rw [hsub, Fintype.card_congr φ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]
  have hcard₁ : Fintype.card {v : V // v ∈ e₁} = Fintype.card (Fin r) := by
    rw [Fintype.card_coe, Fintype.card_fin, he₁]
  have hcard₂ : Fintype.card {v : V // v ∈ e₂} = Fintype.card (Fin r) := by
    rw [Fintype.card_coe, Fintype.card_fin, he₂]
  have hunion : (e₁ ∪ e₂).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj, he₁, he₂]; omega
  rw [card_surjective_eq_factorial hcard₁, card_surjective_eq_factorial hcard₂,
    Fintype.card_fin, Fintype.card_subtype_compl (fun v : V => v ∈ e₁ ∪ e₂),
    Fintype.card_coe, hunion]

private lemma meetsAll_erase_spec {V : Type*} [DecidableEq V] {r : ℕ}
    (e : Finset V) (u : V) (he : e.card = r) (hu : u ∈ e) (c : V → Fin r)
    (hc : ∀ j : Fin r, ∃ v ∈ e, c v = j) :
    (∀ v ∈ e.erase u, c v ≠ c u) ∧ (∀ j : Fin r, j ≠ c u → ∃ v ∈ e.erase u, c v = j) := by
  have hsurj : Function.Surjective (fun v : {v : V // v ∈ e} => c v.1) := fun j =>
    let ⟨v, hv, hcv⟩ := hc j; ⟨⟨v, hv⟩, hcv⟩
  have hcard : Fintype.card {v : V // v ∈ e} = Fintype.card (Fin r) := by
    rw [Fintype.card_coe, Fintype.card_fin, he]
  have hinj : Function.Injective (fun v : {v : V // v ∈ e} => c v.1) :=
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩).1
  refine ⟨fun v hv hcv => ?_, fun j hj => ?_⟩
  · have hv' := Finset.mem_erase.mp hv
    have heq : (⟨v, hv'.2⟩ : {v : V // v ∈ e}) = ⟨u, hu⟩ := hinj hcv
    exact hv'.1 (congrArg Subtype.val heq)
  · obtain ⟨v, hv, hcv⟩ := hc j
    have hvu : v ≠ u := fun h => hj (hcv ▸ congrArg c h)
    exact ⟨v, Finset.mem_erase.mpr ⟨hvu, hv⟩, hcv⟩

private lemma card_meetsAll_inter_one {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (e₁ e₂ : Finset V) (he₁ : e₁.card = r) (he₂ : e₂.card = r)
    (hinter : (e₁ ∩ e₂).card = 1) :
    (Finset.univ.filter (fun c : V → Fin r =>
      (∀ j : Fin r, ∃ v ∈ e₁, c v = j) ∧ (∀ j : Fin r, ∃ v ∈ e₂, c v = j))).card =
      r * ((r - 1).factorial * (r - 1).factorial * r ^ (Fintype.card V - (2 * r - 1))) := by
  classical
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hinter
  have hu_mem : u ∈ e₁ ∩ e₂ := hu_eq ▸ Finset.mem_singleton_self u
  have hu₁ : u ∈ e₁ := (Finset.mem_inter.mp hu_mem).1
  have hu₂ : u ∈ e₂ := (Finset.mem_inter.mp hu_mem).2
  set s₁ : Finset V := e₁.erase u
  set s₂ : Finset V := e₂.erase u
  have hs₁_card : s₁.card = r - 1 := by rw [Finset.card_erase_of_mem hu₁, he₁]
  have hs₂_card : s₂.card = r - 1 := by rw [Finset.card_erase_of_mem hu₂, he₂]
  have hs_disj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 := Finset.mem_erase.mp hv₁
    have h2 := Finset.mem_erase.mp hv₂
    have hmem : v ∈ ({u} : Finset V) := hu_eq ▸ Finset.mem_inter.mpr ⟨h1.2, h2.2⟩
    exact h1.1 (Finset.mem_singleton.mp hmem)
  have hunion : (e₁ ∪ e₂).card = 2 * r - 1 := by
    have h := Finset.card_union_add_card_inter e₁ e₂
    rw [he₁, he₂, hinter] at h
    omega
  set S := Finset.univ.filter (fun c : V → Fin r =>
    (∀ j : Fin r, ∃ v ∈ e₁, c v = j) ∧ (∀ j : Fin r, ∃ v ∈ e₂, c v = j))
  have hfib : S.card = ∑ a : Fin r, (S.filter (fun c => c u = a)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (f := fun c : V → Fin r => c u)
      (s := S) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [hfib]
  have hfiber_card : ∀ a : Fin r, (S.filter (fun c => c u = a)).card =
      (r - 1).factorial * (r - 1).factorial * r ^ (Fintype.card V - (2 * r - 1)) := by
    intro a
    let φ : {c : V → Fin r // c ∈ S.filter (fun c => c u = a)} ≃
        ({f₁ : {v : V // v ∈ s₁} → {j : Fin r // j ≠ a} // Function.Surjective f₁} ×
         {f₂ : {v : V // v ∈ s₂} → {j : Fin r // j ≠ a} // Function.Surjective f₂}) ×
        ({v : V // v ∉ e₁ ∪ e₂} → Fin r) :=
      { toFun := fun ⟨c, hc⟩ =>
          have hmem := Finset.mem_filter.mp hc
          have hS := (Finset.mem_filter.mp hmem.1).2
          have hcu : c u = a := hmem.2
          have hsp₁ := meetsAll_erase_spec e₁ u he₁ hu₁ c hS.1
          have hsp₂ := meetsAll_erase_spec e₂ u he₂ hu₂ c hS.2
          ((⟨fun v => ⟨c v.1, hcu ▸ hsp₁.1 v.1 v.2⟩,
             fun ⟨j, hj⟩ =>
               let ⟨v, hv, hcv⟩ := hsp₁.2 j (hcu.symm ▸ hj)
               ⟨⟨v, hv⟩, Subtype.ext hcv⟩⟩,
            ⟨fun v => ⟨c v.1, hcu ▸ hsp₂.1 v.1 v.2⟩,
             fun ⟨j, hj⟩ =>
               let ⟨v, hv, hcv⟩ := hsp₂.2 j (hcu.symm ▸ hj)
               ⟨⟨v, hv⟩, Subtype.ext hcv⟩⟩),
           fun v => c v.1)
        invFun := fun ⟨⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩, g⟩ =>
          ⟨fun v => if h0 : v = u then a
            else if h1 : v ∈ s₁ then (f₁ ⟨v, h1⟩).1
            else if h2 : v ∈ s₂ then (f₂ ⟨v, h2⟩).1
            else g ⟨v, by
              intro hv
              rcases Finset.mem_union.mp hv with hv1 | hv2
              · exact h1 (Finset.mem_erase.mpr ⟨h0, hv1⟩)
              · exact h2 (Finset.mem_erase.mpr ⟨h0, hv2⟩)⟩,
           by
             rw [Finset.mem_filter, Finset.mem_filter]
             refine ⟨⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, by simp⟩
             · intro j
               by_cases hja : j = a
               · exact ⟨u, hu₁, by simp [hja]⟩
               · obtain ⟨⟨v, hv⟩, hfv⟩ := hf₁ ⟨j, hja⟩
                 have hv' := Finset.mem_erase.mp hv
                 refine ⟨v, hv'.2, ?_⟩
                 simp [hv'.1, hv, congrArg Subtype.val hfv]
             · intro j
               by_cases hja : j = a
               · exact ⟨u, hu₂, by simp [hja]⟩
               · obtain ⟨⟨v, hv⟩, hfv⟩ := hf₂ ⟨j, hja⟩
                 have hv' := Finset.mem_erase.mp hv
                 have hns₁ : v ∉ s₁ := Finset.disjoint_right.mp hs_disj hv
                 refine ⟨v, hv'.2, ?_⟩
                 simp [hv'.1, hns₁, hv, congrArg Subtype.val hfv]⟩
        left_inv := fun ⟨c, hc⟩ => Subtype.ext (funext fun v => by
          have hcu : c u = a := (Finset.mem_filter.mp hc).2
          by_cases h0 : v = u
          · subst h0; simp [hcu]
          · by_cases h1 : v ∈ s₁
            · simp [h0, h1]
            · by_cases h2 : v ∈ s₂ <;> simp [h0, h1, h2])
        right_inv := fun ⟨⟨⟨f₁, _⟩, ⟨f₂, _⟩⟩, g⟩ => by
          refine Prod.ext (Prod.ext ?_ ?_) ?_
          · exact Subtype.ext (funext fun ⟨v, hv⟩ => Subtype.ext (by
              have h0 : v ≠ u := (Finset.mem_erase.mp hv).1
              simp [h0, hv]))
          · exact Subtype.ext (funext fun ⟨v, hv⟩ => Subtype.ext (by
              have h0 : v ≠ u := (Finset.mem_erase.mp hv).1
              have h1 : v ∉ s₁ := Finset.disjoint_right.mp hs_disj hv
              simp [h0, h1, hv]))
          · exact funext fun ⟨v, hv⟩ => by
              have h0 : v ≠ u := fun h => hv (Finset.mem_union_left e₂ (h ▸ hu₁))
              have h1 : v ∉ s₁ := fun h => hv (Finset.mem_union_left e₂ (Finset.mem_erase.mp h).2)
              have h2 : v ∉ s₂ := fun h => hv (Finset.mem_union_right e₁ (Finset.mem_erase.mp h).2)
              simp [h0, h1, h2] }
    have hcard_eq : (S.filter (fun c => c u = a)).card =
        Fintype.card (({f₁ : {v : V // v ∈ s₁} → {j : Fin r // j ≠ a} // Function.Surjective f₁} ×
         {f₂ : {v : V // v ∈ s₂} → {j : Fin r // j ≠ a} // Function.Surjective f₂}) ×
        ({v : V // v ∉ e₁ ∪ e₂} → Fin r)) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr φ
    have hcard_fin_ne : Fintype.card {j : Fin r // j ≠ a} = r - 1 := by
      rw [Fintype.card_subtype_compl (fun j : Fin r => j = a),
        Fintype.card_subtype_eq a, Fintype.card_fin]
    have hcard₁ : Fintype.card {v : V // v ∈ s₁} = Fintype.card {j : Fin r // j ≠ a} := by
      rw [Fintype.card_coe, hs₁_card, hcard_fin_ne]
    have hcard₂ : Fintype.card {v : V // v ∈ s₂} = Fintype.card {j : Fin r // j ≠ a} := by
      rw [Fintype.card_coe, hs₂_card, hcard_fin_ne]
    rw [hcard_eq, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin,
      card_surjective_eq_factorial hcard₁, card_surjective_eq_factorial hcard₂,
      hcard_fin_ne, Fintype.card_subtype_compl (fun v : V => v ∈ e₁ ∪ e₂),
      Fintype.card_coe, hunion]
  simp_rw [hfiber_card]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma sum_ind_mul_ind_of_inter_le_one {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 1 ≤ r) (e₁ e₂ : Finset V) (he₁ : e₁.card = r) (he₂ : e₂.card = r)
    (hle : (e₁ ∩ e₂).card ≤ 1) :
    ∑ c : V → Fin r, ind e₁ c * ind e₂ c =
      ((r.factorial : ℝ) / (r : ℝ) ^ r) ^ 2 * (r : ℝ) ^ Fintype.card V := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow0 : ((r : ℝ) ^ r) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero r hr0)
  have h01 : (e₁ ∩ e₂).card = 0 ∨ (e₁ ∩ e₂).card = 1 := by omega
  rcases h01 with h0 | h1
  · have hdisj : Disjoint e₁ e₂ :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    have h2r : 2 * r ≤ Fintype.card V := by
      have hu : (e₁ ∪ e₂).card = 2 * r := by
        rw [Finset.card_union_of_disjoint hdisj, he₁, he₂]; omega
      exact hu ▸ Finset.card_le_univ (e₁ ∪ e₂)
    rw [sum_ind_mul_ind_eq_card, card_meetsAll_disjoint e₁ e₂ he₁ he₂ hdisj]
    push_cast
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff hpow0]
    have hpow2r : ((r : ℝ) ^ r) ^ 2 = (r : ℝ) ^ (2 * r) := by
      rw [← pow_mul, mul_comm]
    rw [hpow2r]
    calc (r.factorial : ℝ) * (r.factorial : ℝ) * (r : ℝ) ^ (Fintype.card V - 2 * r) *
          (r : ℝ) ^ (2 * r)
        = (r.factorial : ℝ) ^ 2 * ((r : ℝ) ^ (Fintype.card V - 2 * r) * (r : ℝ) ^ (2 * r)) := by
          ring
      _ = (r.factorial : ℝ) ^ 2 * (r : ℝ) ^ (Fintype.card V - 2 * r + 2 * r) := by rw [← pow_add]
      _ = (r.factorial : ℝ) ^ 2 * (r : ℝ) ^ Fintype.card V := by rw [Nat.sub_add_cancel h2r]
  · have h2r1 : 2 * r - 1 ≤ Fintype.card V := by
      have hu := Finset.card_union_add_card_inter e₁ e₂
      have hle_univ := Finset.card_le_univ (e₁ ∪ e₂)
      rw [he₁, he₂, h1] at hu
      omega
    rw [sum_ind_mul_ind_eq_card, card_meetsAll_inter_one e₁ e₂ he₁ he₂ h1]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
    have hsub_eq : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub_eq] at h2r1 ⊢
    simp only [Nat.factorial_succ]
    push_cast
    have hpow0' : (((k : ℝ) + 1) ^ (k + 1)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (pow_ne_zero (k + 1) (by positivity))
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff hpow0']
    have hpow_split : (((k : ℝ) + 1) ^ (k + 1)) ^ 2 =
        ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (2 * k + 1) := by
      rw [← pow_succ', ← pow_mul]
      congr 1
      omega
    rw [hpow_split]
    calc ((k : ℝ) + 1) * ((k.factorial : ℝ) * (k.factorial : ℝ) *
            ((k : ℝ) + 1) ^ (Fintype.card V - (2 * k + 1))) *
          (((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (2 * k + 1))
        = (((k : ℝ) + 1) * (k.factorial : ℝ)) ^ 2 *
          (((k : ℝ) + 1) ^ (Fintype.card V - (2 * k + 1)) * ((k : ℝ) + 1) ^ (2 * k + 1)) := by
          ring
      _ = (((k : ℝ) + 1) * (k.factorial : ℝ)) ^ 2 *
          ((k : ℝ) + 1) ^ (Fintype.card V - (2 * k + 1) + (2 * k + 1)) := by rw [← pow_add]
      _ = (((k : ℝ) + 1) * (k.factorial : ℝ)) ^ 2 * ((k : ℝ) + 1) ^ Fintype.card V := by
          rw [Nat.sub_add_cancel h2r1]

private lemma sum_numMeetingAll {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 0 < r) (H : Finset (Finset V)) (hH : ∀ e ∈ H, e.card = r) :
    ∑ c : V → Fin r, (numMeetingAll c H : ℝ) =
      ((r.factorial : ℝ) / (r : ℝ) ^ r) * (H.card : ℝ) * (r : ℝ) ^ Fintype.card V := by
  simp_rw [numMeetingAll_eq_sum_ind]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ H, ∑ c : V → Fin r, ind e c =
      ((r.factorial : ℝ) / (r : ℝ) ^ r) * (r : ℝ) ^ Fintype.card V :=
    fun e he => sum_ind_eq_prob_mul_total hr e (hH e he)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma sum_sq_numMeetingAll_linear {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 1 ≤ r) (H : Finset (Finset V)) (hH : ∀ e ∈ H, e.card = r)
    (hlin : ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1) :
    ∑ c : V → Fin r, ((numMeetingAll c H : ℝ) ^ 2) =
      ((H.card : ℝ) * ((r.factorial : ℝ) / (r : ℝ) ^ r) *
        (1 - (r.factorial : ℝ) / (r : ℝ) ^ r) +
        (((r.factorial : ℝ) / (r : ℝ) ^ r) * (H.card : ℝ)) ^ 2) *
        (r : ℝ) ^ Fintype.card V := by
  set p : ℝ := (r.factorial : ℝ) / (r : ℝ) ^ r
  set N : ℝ := (r : ℝ) ^ Fintype.card V
  have hsq : ∀ c : V → Fin r, (numMeetingAll c H : ℝ) ^ 2 =
      ∑ e₁ ∈ H, ∑ e₂ ∈ H, ind e₁ c * ind e₂ c := by
    intro c
    rw [sq, numMeetingAll_eq_sum_ind, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hinner : ∀ e₁ ∈ H, ∑ c : V → Fin r, ∑ e₂ ∈ H, ind e₁ c * ind e₂ c =
      p * N + ((H.card : ℝ) - 1) * (p ^ 2 * N) := by
    intro e₁ he₁
    rw [Finset.sum_comm, ← Finset.add_sum_erase H _ he₁]
    have hdiag : ∑ c : V → Fin r, ind e₁ c * ind e₁ c = p * N := by
      have hsq_ind : ∀ c : V → Fin r, ind e₁ c * ind e₁ c = ind e₁ c := fun c => by
        unfold ind
        split_ifs <;> simp
      simp_rw [hsq_ind]
      exact sum_ind_eq_prob_mul_total (by omega) e₁ (hH e₁ he₁)
    have hoff : ∀ e₂ ∈ H.erase e₁, ∑ c : V → Fin r, ind e₁ c * ind e₂ c = p ^ 2 * N := by
      intro e₂ he₂
      have hne : e₁ ≠ e₂ := (Finset.mem_erase.mp he₂).1.symm
      have he₂H : e₂ ∈ H := (Finset.mem_erase.mp he₂).2
      exact sum_ind_mul_ind_of_inter_le_one hr e₁ e₂ (hH e₁ he₁) (hH e₂ he₂H)
        (hlin e₁ he₁ e₂ he₂H hne)
    rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem he₁]
    have hpos : 1 ≤ H.card := Finset.one_le_card.mpr ⟨e₁, he₁⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma variance_linear_le {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 1 ≤ r) (H : Finset (Finset V)) (hH : ∀ e ∈ H, e.card = r)
    (hlin : ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1) :
    ∑ c : V → Fin r,
        ((numMeetingAll c H : ℝ) - ((r.factorial : ℝ) / (r : ℝ) ^ r) * H.card) ^ 2 ≤
      ((H.card : ℝ) / 4) * (r : ℝ) ^ Fintype.card V := by
  set p : ℝ := (r.factorial : ℝ) / (r : ℝ) ^ r
  set N : ℝ := (r : ℝ) ^ Fintype.card V
  have hexp : ∀ c : V → Fin r,
      ((numMeetingAll c H : ℝ) - p * H.card) ^ 2 =
        (numMeetingAll c H : ℝ) ^ 2 - 2 * (p * H.card) * (numMeetingAll c H : ℝ) +
          (p * H.card) ^ 2 := fun c => by ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_sq_numMeetingAll_linear hr H hH hlin, sum_numMeetingAll (by omega) H hH]
  have hconst : ∑ _c : V → Fin r, (p * (H.card : ℝ)) ^ 2 = N * (p * (H.card : ℝ)) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    simp [N]
  rw [hconst]
  have heq :
      ((H.card : ℝ) * p * (1 - p) + (p * H.card) ^ 2) * N -
        2 * (p * H.card) * (p * H.card * N) + N * (p * H.card) ^ 2 =
      (H.card : ℝ) * (p * (1 - p)) * N := by ring
  rw [heq]
  have hp_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hHN : 0 ≤ (H.card : ℝ) * N := by positivity
  calc (H.card : ℝ) * (p * (1 - p)) * N
      = (p * (1 - p)) * ((H.card : ℝ) * N) := by ring
    _ ≤ (1 / 4) * ((H.card : ℝ) * N) := mul_le_mul_of_nonneg_right hp_le hHN
    _ = ((H.card : ℝ) / 4) * N := by ring

private lemma card_bad_linear_le {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 1 ≤ r) (H : Finset (Finset V)) (hH : ∀ e ∈ H, e.card = r)
    (hlin : ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1) :
    4 * ((Finset.univ.filter (fun c : V → Fin r =>
      (numMeetingAll c H : ℝ) <
        ((r.factorial : ℝ) / (r : ℝ) ^ r) * H.card - Real.sqrt H.card)).card : ℝ) ≤
      (r : ℝ) ^ Fintype.card V := by
  set p : ℝ := (r.factorial : ℝ) / (r : ℝ) ^ r
  set N : ℝ := (r : ℝ) ^ Fintype.card V
  set B := Finset.univ.filter (fun c : V → Fin r =>
    (numMeetingAll c H : ℝ) < p * H.card - Real.sqrt H.card)
  by_cases hcard : H.card = 0
  · have hB : B = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c _
      simp only [hcard, Nat.cast_zero, mul_zero, Real.sqrt_zero, sub_zero, not_lt]
      exact Nat.cast_nonneg _
    rw [hB, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  · have hm_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hstep : ((B.card : ℝ) * (H.card : ℝ)) ≤ ((H.card : ℝ) / 4) * N := by
      calc (B.card : ℝ) * (H.card : ℝ)
          = ∑ _c ∈ B, (H.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ c ∈ B, ((numMeetingAll c H : ℝ) - p * H.card) ^ 2 := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hlt : (numMeetingAll c H : ℝ) < p * H.card - Real.sqrt H.card :=
              (Finset.mem_filter.mp hc).2
            have hdiff : Real.sqrt (H.card : ℝ) < p * H.card - (numMeetingAll c H : ℝ) := by
              linarith
            have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (H.card : ℝ)]) hdiff.le
            rw [Real.sq_sqrt hm_pos.le] at hsq
            linarith [show ((numMeetingAll c H : ℝ) - p * H.card) ^ 2 =
              (p * H.card - (numMeetingAll c H : ℝ)) ^ 2 by ring]
        _ ≤ ∑ c : V → Fin r, ((numMeetingAll c H : ℝ) - p * H.card) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ ≤ ((H.card : ℝ) / 4) * N := variance_linear_le hr H hH hlin
    nlinarith

private lemma exists_coloring_linear_pair {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 1 ≤ r) (H₁ H₂ : Finset (Finset V))
    (hH₁ : ∀ e ∈ H₁, e.card = r) (hH₂ : ∀ e ∈ H₂, e.card = r)
    (hlin₁ : ∀ e₁ ∈ H₁, ∀ e₂ ∈ H₁, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1)
    (hlin₂ : ∀ e₁ ∈ H₂, ∀ e₂ ∈ H₂, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1) :
    ∃ c : V → Fin r,
      (r.factorial : ℝ) * H₁.card / (r : ℝ) ^ r - Real.sqrt H₁.card ≤ numMeetingAll c H₁ ∧
      (r.factorial : ℝ) * H₂.card / (r : ℝ) ^ r - Real.sqrt H₂.card ≤ numMeetingAll c H₂ := by
  set p : ℝ := (r.factorial : ℝ) / (r : ℝ) ^ r
  set N : ℝ := (r : ℝ) ^ Fintype.card V
  set B₁ := Finset.univ.filter (fun c : V → Fin r =>
    (numMeetingAll c H₁ : ℝ) < p * H₁.card - Real.sqrt H₁.card)
  set B₂ := Finset.univ.filter (fun c : V → Fin r =>
    (numMeetingAll c H₂ : ℝ) < p * H₂.card - Real.sqrt H₂.card)
  have h1 := card_bad_linear_le hr H₁ hH₁ hlin₁
  have h2 := card_bad_linear_le hr H₂ hH₂ hlin₂
  have hN_pos : (0 : ℝ) < N := pow_pos (Nat.cast_pos.mpr (by omega)) _
  have hunion_le : ((B₁ ∪ B₂).card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by
    exact_mod_cast Finset.card_union_le B₁ B₂
  have hlt_real : ((B₁ ∪ B₂).card : ℝ) < N := by linarith
  have huniv_card : ((Finset.univ : Finset (V → Fin r)).card : ℝ) = N := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp [N]
  have hlt_nat : (B₁ ∪ B₂).card < (Finset.univ : Finset (V → Fin r)).card := by
    exact_mod_cast huniv_card.symm ▸ hlt_real
  obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
  have hc₁ : c ∉ B₁ := fun h => hc_not (Finset.mem_union_left B₂ h)
  have hc₂ : c ∉ B₂ := fun h => hc_not (Finset.mem_union_right B₁ h)
  have hle₁ : p * H₁.card - Real.sqrt H₁.card ≤ (numMeetingAll c H₁ : ℝ) := by
    by_contra h
    exact hc₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, lt_of_not_ge h⟩)
  have hle₂ : p * H₂.card - Real.sqrt H₂.card ≤ (numMeetingAll c H₂ : ℝ) := by
    by_contra h
    exact hc₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, lt_of_not_ge h⟩)
  refine ⟨c, ?_, ?_⟩
  · simpa [p, div_mul_eq_mul_div] using hle₁
  · simpa [p, div_mul_eq_mul_div] using hle₂

private lemma exists_coloring_first_moment {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 0 < r) (H : Finset (Finset V)) (hH : ∀ e ∈ H, e.card = r) :
    ∃ c : V → Fin r,
      (r.factorial : ℝ) * H.card / (r : ℝ) ^ r ≤ (numMeetingAll c H : ℝ) := by
  by_contra h
  push Not at h
  have hne : (Finset.univ : Finset (V → Fin r)).Nonempty := by
    refine ⟨fun _ => ⟨0, hr⟩, Finset.mem_univ _⟩
  have hlt : ∑ c : V → Fin r, (numMeetingAll c H : ℝ) <
      ∑ _c : V → Fin r, ((r.factorial : ℝ) * H.card / (r : ℝ) ^ r) :=
    Finset.sum_lt_sum_of_nonempty hne fun c _ => h c
  rw [sum_numMeetingAll hr H hH, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at hlt
  have heq : ((r.factorial : ℝ) / (r : ℝ) ^ r) * (H.card : ℝ) * (r : ℝ) ^ Fintype.card V =
      (r : ℝ) ^ Fintype.card V * ((r.factorial : ℝ) * (H.card : ℝ) / (r : ℝ) ^ r) := by
    rw [div_mul_eq_mul_div]; ring
  linarith

private lemma two_uniform_linear {V : Type*} [DecidableEq V] (H : Finset (Finset V))
    (hH : ∀ e ∈ H, e.card = 2) :
    ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1 := by
  intro e₁ he₁ e₂ he₂ hne
  by_contra h
  have hge : 2 ≤ (e₁ ∩ e₂).card := by omega
  have h1 : e₁ ∩ e₂ = e₁ :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hH e₁ he₁]; exact hge)
  have h2 : e₁ ∩ e₂ = e₂ :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hH e₂ he₂]; exact hge)
  exact hne (h1.symm.trans h2)

private lemma h1_general :
    ∀ r : ℕ, 2 ≤ r → ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun m : ℕ => (m : ℝ)) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (H₁ H₂ : Finset (Finset V)),
        (∀ e ∈ H₁, e.card = r) → (∀ e ∈ H₂, e.card = r) →
          (((∀ e₁ ∈ H₁, ∀ e₂ ∈ H₁, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1) ∧
            (∀ e₁ ∈ H₂, ∀ e₂ ∈ H₂, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1)) ∨
            H₁ = H₂ ∨ H₁ = ∅ ∨ H₂ = ∅ ∨ (∀ e₁ ∈ H₁, ∀ e₂ ∈ H₂, Disjoint e₁ e₂)) →
          ∃ c : V → Fin r,
            (r.factorial : ℝ) * H₁.card / (r : ℝ) ^ r - g H₁.card ≤ numMeetingAll c H₁ ∧
            (r.factorial : ℝ) * H₂.card / (r : ℝ) ^ r - g H₂.card ≤ numMeetingAll c H₂ := by
  intro r hr
  refine ⟨fun m => Real.sqrt (m : ℝ), isLittleO_sqrt_id, ?_⟩
  intro V _ _ H₁ H₂ hH₁ hH₂ hcond
  rcases hcond with ⟨hlin₁, hlin₂⟩ | heq | hempty₁ | hempty₂ | hdisj
  · exact exists_coloring_linear_pair (by omega) H₁ H₂ hH₁ hH₂ hlin₁ hlin₂
  · subst heq
    obtain ⟨c, hc⟩ := exists_coloring_first_moment (by omega) H₁ hH₁
    have hnn : 0 ≤ Real.sqrt (H₁.card : ℝ) := Real.sqrt_nonneg _
    exact ⟨c, by linarith, by linarith⟩
  · subst hempty₁
    obtain ⟨c, hc⟩ := exists_coloring_first_moment (by omega) H₂ hH₂
    refine ⟨c, ?_, by linarith [Real.sqrt_nonneg (H₂.card : ℝ)]⟩
    simp
  · subst hempty₂
    obtain ⟨c, hc⟩ := exists_coloring_first_moment (by omega) H₁ hH₁
    refine ⟨c, by linarith [Real.sqrt_nonneg (H₁.card : ℝ)], ?_⟩
    simp
  · classical
    obtain ⟨c₁, hc₁⟩ := exists_coloring_first_moment (by omega) H₁ hH₁
    obtain ⟨c₂, hc₂⟩ := exists_coloring_first_moment (by omega) H₂ hH₂
    let c : V → Fin r := fun v => if ∃ e ∈ H₁, v ∈ e then c₁ v else c₂ v
    have hnum₁ : numMeetingAll c H₁ = numMeetingAll c₁ H₁ := by
      unfold numMeetingAll
      congr 1
      refine Finset.filter_congr fun e he => ?_
      refine forall_congr' fun j => exists_congr fun v => and_congr_right fun hv => ?_
      simp [c, show ∃ e' ∈ H₁, v ∈ e' from ⟨e, he, hv⟩]
    have hnum₂ : numMeetingAll c H₂ = numMeetingAll c₂ H₂ := by
      unfold numMeetingAll
      congr 1
      refine Finset.filter_congr fun e he => ?_
      refine forall_congr' fun j => exists_congr fun v => and_congr_right fun hv => ?_
      have hnot : ¬ ∃ e' ∈ H₁, v ∈ e' := by
        rintro ⟨e', he', hv'⟩
        exact Finset.disjoint_left.mp (hdisj e' he' e he) hv' hv
      simp [c, hnot]
    refine ⟨c, ?_, ?_⟩
    · rw [hnum₁]; linarith [Real.sqrt_nonneg (H₁.card : ℝ)]
    · rw [hnum₂]; linarith [Real.sqrt_nonneg (H₂.card : ℝ)]

theorem OMA.solution : OMA.R_opg_simultaneous_partition_of_hypergraphs_R1.H1 := by
  refine ⟨?_, h1_general⟩
  obtain ⟨g, hg, h⟩ := h1_general 2 (by omega)
  refine ⟨g, hg, fun V _ _ H₁ H₂ hH₁ hH₂ => ?_⟩
  have hres := h V H₁ H₂ hH₁ hH₂ (Or.inl ⟨two_uniform_linear H₁ hH₁, two_uniform_linear H₂ hH₂⟩)
  simpa using hres
