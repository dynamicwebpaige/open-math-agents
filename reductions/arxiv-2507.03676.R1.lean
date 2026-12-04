import OMAStatements.S_arxiv_2507_03676

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for the extension threshold for bounded-degree spanning graphs

We prove unconditionally the sharp lower bound for every `Δ ≥ 1`:
if `ExtensionAt Δ d`, then `(Δ : ℝ) / (Δ + 1) ≤ d`.

The proof takes `n = (Δ + 1) * q` for sufficiently large `q`, lets `G` be the
complete `(Δ + 1)`-partite graph on `Fin n` with part sizes `q - 1`, `q + 1`,
and `q, …, q`, lets `H` be `q` vertex-disjoint copies of `K_{Δ+1}`, and takes
the empty partial embedding `S = ∅`. Every vertex of `G` has degree at least
`n - (q + 1) = (Δ / (Δ + 1)) * n - 1`, whereas any embedding of `H` into `G`
must place one vertex of each of the `q` cliques in the smallest part of size
`q - 1`, a contradiction.

Consequently, `IsLeast {d : ℝ | ExtensionAt Δ d} ((Δ : ℝ) / (Δ + 1))` reduces
to proving the upper bound `ExtensionAt Δ ((Δ : ℝ) / (Δ + 1))`, which we split
into:
- `H1`: the `Δ = 1` case, `ExtensionAt 1 (1 / 2)`.
- `H2`: the `Δ ≥ 2` cases, `∀ Δ : ℕ, 2 ≤ Δ → ExtensionAt Δ ((Δ : ℝ) / (Δ + 1))`.
-/

namespace OMA.R_arxiv_2507_03676_R1

open OMA.S_arxiv_2507_03676

private lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_filter]
    intro x _ hp hnp
    exact hnp hp
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma div_interval {a b k : ℕ} (hb : 0 < b) (h : a / b = k) :
    k * b ≤ a ∧ a < (k + 1) * b := by
  have hdm : b * k + a % b = a := by
    have := Nat.div_add_mod a b
    rwa [h] at this
  have hmod : a % b < b := Nat.mod_lt a hb
  have hcomm : b * k = k * b := Nat.mul_comm b k
  have hsucc : (k + 1) * b = k * b + b := by rw [add_mul, one_mul]
  omega

private lemma exists_obstruction (Δ q : ℕ) (hΔ : 0 < Δ) (hq : 2 ≤ q) :
    ∃ G H : SimpleGraph (Fin ((Δ + 1) * q)),
      (∀ v, (Δ + 1) * q ≤ (G.neighborSet v).ncard + (q + 1)) ∧
      (∀ v, (H.neighborSet v).ncard ≤ Δ) ∧
      ¬ ∃ g : Fin ((Δ + 1) * q) ↪ Fin ((Δ + 1) * q),
        ∀ x y, H.Adj x y → G.Adj (g x) (g y) := by
  let part : Fin ((Δ + 1) * q) → Fin (Δ + 1) := fun v =>
    if v.val < q - 1 then ⟨0, by omega⟩
    else if v.val < 2 * q then ⟨1, by omega⟩
    else ⟨v.val / q, by
      have hv : v.val < q * (Δ + 1) :=
        lt_of_lt_of_eq v.isLt (Nat.mul_comm (Δ + 1) q)
      exact Nat.div_lt_of_lt_mul hv⟩
  have hpart0 : ∀ v : Fin ((Δ + 1) * q), part v = ⟨0, by omega⟩ ↔ v.val < q - 1 := by
    intro v
    dsimp [part]
    split_ifs with h1 h2
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · constructor
      · intro heq
        have : (1 : ℕ) = 0 := congrArg Fin.val heq
        omega
      · intro h; exact absurd h h1
    · constructor
      · intro heq
        have hdiv : v.val / q = 0 := congrArg Fin.val heq
        have hge : 2 ≤ v.val / q := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          omega
        omega
      · intro h; exact absurd h h1
  have hpart1 : ∀ v : Fin ((Δ + 1) * q),
      part v = ⟨1, by omega⟩ → q - 1 ≤ v.val ∧ v.val < 2 * q := by
    intro v hv
    dsimp [part] at hv
    split_ifs at hv with h1 h2
    · have : (0 : ℕ) = 1 := congrArg Fin.val hv
      omega
    · exact ⟨by omega, h2⟩
    · have hdiv : v.val / q = 1 := congrArg Fin.val hv
      have hge : 2 ≤ v.val / q := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        omega
      omega
  have hpart_ge2 : ∀ v : Fin ((Δ + 1) * q), ∀ i : Fin (Δ + 1), 2 ≤ i.val → part v = i →
      i.val * q ≤ v.val ∧ v.val < (i.val + 1) * q := by
    intro v i hi hv
    dsimp [part] at hv
    split_ifs at hv with h1 h2
    · have : (0 : ℕ) = i.val := congrArg Fin.val hv
      omega
    · have : (1 : ℕ) = i.val := congrArg Fin.val hv
      omega
    · have hdiv : v.val / q = i.val := congrArg Fin.val hv
      exact div_interval (by omega) hdiv
  have hfiber0_card :
      (Finset.univ.filter (fun v : Fin ((Δ + 1) * q) => part v = ⟨0, by omega⟩)).card ≤ q - 1 := by
    have hsub :
        (Finset.univ.filter (fun v : Fin ((Δ + 1) * q) => part v = ⟨0, by omega⟩)).image Fin.val ⊆
          Finset.range (q - 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      rw [Finset.mem_filter] at hv
      rw [Finset.mem_range]
      exact (hpart0 v).mp hv.2
    calc (Finset.univ.filter (fun v : Fin ((Δ + 1) * q) => part v = ⟨0, by omega⟩)).card
        = ((Finset.univ.filter (fun v : Fin ((Δ + 1) * q) => part v = ⟨0, by omega⟩)).image
            Fin.val).card := by
            rw [Finset.card_image_of_injective _ Fin.val_injective]
      _ ≤ (Finset.range (q - 1)).card := Finset.card_le_card hsub
      _ = q - 1 := Finset.card_range _
  have hfiber_card : ∀ i : Fin (Δ + 1),
      (Finset.univ.filter (fun v : Fin ((Δ + 1) * q) => part v = i)).card ≤ q + 1 := by
    intro i
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      omega
    · by_cases hi1 : i.val = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi]
        have hsub :
            (Finset.univ.filter (fun v : Fin ((Δ + 1) * q) =>
              part v = ⟨1, by omega⟩)).image Fin.val ⊆
              Finset.Ico (q - 1) (2 * q) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
          rw [Finset.mem_filter] at hv
          rw [Finset.mem_Ico]
          exact hpart1 v hv.2
        calc (Finset.univ.filter (fun v : Fin ((Δ + 1) * q) => part v = ⟨1, by omega⟩)).card
            = ((Finset.univ.filter (fun v : Fin ((Δ + 1) * q) =>
                part v = ⟨1, by omega⟩)).image Fin.val).card := by
                rw [Finset.card_image_of_injective _ Fin.val_injective]
          _ ≤ (Finset.Ico (q - 1) (2 * q)).card := Finset.card_le_card hsub
          _ = 2 * q - (q - 1) := Nat.card_Ico _ _
          _ = q + 1 := by omega
      · have hi2 : 2 ≤ i.val := by omega
        have hsub :
            (Finset.univ.filter (fun v : Fin ((Δ + 1) * q) => part v = i)).image Fin.val ⊆
              Finset.Ico (i.val * q) ((i.val + 1) * q) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
          rw [Finset.mem_filter] at hv
          rw [Finset.mem_Ico]
          exact hpart_ge2 v i hi2 hv.2
        calc (Finset.univ.filter (fun v : Fin ((Δ + 1) * q) => part v = i)).card
            = ((Finset.univ.filter (fun v : Fin ((Δ + 1) * q) =>
                part v = i)).image Fin.val).card := by
                rw [Finset.card_image_of_injective _ Fin.val_injective]
          _ ≤ (Finset.Ico (i.val * q) ((i.val + 1) * q)).card := Finset.card_le_card hsub
          _ = (i.val + 1) * q - i.val * q := Nat.card_Ico _ _
          _ = q := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
          _ ≤ q + 1 := Nat.le_succ q
  let G : SimpleGraph (Fin ((Δ + 1) * q)) := {
    Adj := fun u v => part u ≠ part v
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => h rfl⟩
  }
  let H : SimpleGraph (Fin ((Δ + 1) * q)) := {
    Adj := fun u v => u ≠ v ∧ u.val / (Δ + 1) = v.val / (Δ + 1)
    symm := ⟨fun _ _ ⟨hne, heq⟩ => ⟨hne.symm, heq.symm⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  refine ⟨G, H, ?_, ?_, ?_⟩
  · intro v
    have hcoe :
        ((Finset.univ.filter (fun u : Fin ((Δ + 1) * q) => part u ≠ part v) :
          Finset (Fin ((Δ + 1) * q))) : Set (Fin ((Δ + 1) * q))) = G.neighborSet v := by
      ext u
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborSet, G]
      exact ne_comm
    have hncard : (G.neighborSet v).ncard =
        (Finset.univ.filter (fun u : Fin ((Δ + 1) * q) => part u ≠ part v)).card := by
      rw [← hcoe, Set.ncard_coe_finset]
    have hsplit := card_filter_add_card_filter_not
      (Finset.univ : Finset (Fin ((Δ + 1) * q))) (fun u => part u = part v)
    simp only [Finset.card_univ, Fintype.card_fin] at hsplit
    have hsplit' :
        (Finset.univ.filter (fun u : Fin ((Δ + 1) * q) => part u = part v)).card +
        (Finset.univ.filter (fun u : Fin ((Δ + 1) * q) => part u ≠ part v)).card =
        (Δ + 1) * q := hsplit
    have hle_fib := hfiber_card (part v)
    rw [hncard]
    omega
  · intro v
    let k : ℕ := v.val / (Δ + 1)
    have hcoe :
        ((Finset.univ.filter (fun u : Fin ((Δ + 1) * q) => H.Adj v u) :
          Finset (Fin ((Δ + 1) * q))) : Set (Fin ((Δ + 1) * q))) = H.neighborSet v := by
      ext u
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborSet]
    have hncard : (H.neighborSet v).ncard =
        (Finset.univ.filter (fun u : Fin ((Δ + 1) * q) => H.Adj v u)).card := by
      rw [← hcoe, Set.ncard_coe_finset]
    have hsub :
        (Finset.univ.filter (fun u : Fin ((Δ + 1) * q) => H.Adj v u)).image Fin.val ⊆
          (Finset.Ico (k * (Δ + 1)) ((k + 1) * (Δ + 1))).erase v.val := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rw [Finset.mem_filter] at hu
      rcases hu.2 with ⟨hvu, hdiv⟩
      rw [Finset.mem_erase, Finset.mem_Ico]
      refine ⟨fun h => hvu (Fin.ext h.symm), ?_⟩
      exact div_interval (by omega) hdiv.symm
    have hv_mem : v.val ∈ Finset.Ico (k * (Δ + 1)) ((k + 1) * (Δ + 1)) := by
      rw [Finset.mem_Ico]
      exact div_interval (by omega) rfl
    rw [hncard, ← Finset.card_image_of_injective _ Fin.val_injective]
    calc ((Finset.univ.filter (fun u : Fin ((Δ + 1) * q) => H.Adj v u)).image Fin.val).card
        ≤ ((Finset.Ico (k * (Δ + 1)) ((k + 1) * (Δ + 1))).erase v.val).card :=
          Finset.card_le_card hsub
      _ = (Finset.Ico (k * (Δ + 1)) ((k + 1) * (Δ + 1))).card - 1 :=
          Finset.card_erase_of_mem hv_mem
      _ = (k + 1) * (Δ + 1) - k * (Δ + 1) - 1 := by rw [Nat.card_Ico]
      _ = Δ := by
          rw [add_mul, one_mul, Nat.add_sub_cancel_left]
          omega
  · rintro ⟨g, hg_adj⟩
    have hidx : ∀ (k : Fin q) (j : Fin (Δ + 1)), k.val * (Δ + 1) + j.val < (Δ + 1) * q := by
      intro k j
      have hk : k.val + 1 ≤ q := k.isLt
      have hj : j.val < Δ + 1 := j.isLt
      have h1 : k.val * (Δ + 1) + j.val < (k.val + 1) * (Δ + 1) := by
        rw [add_mul, one_mul]; omega
      have h2 : (k.val + 1) * (Δ + 1) ≤ q * (Δ + 1) := Nat.mul_le_mul_right _ hk
      rw [Nat.mul_comm (Δ + 1) q]
      exact lt_of_lt_of_le h1 h2
    have hclique_hit : ∀ k : Fin q, ∃ j : Fin (Δ + 1),
        part (g ⟨k.val * (Δ + 1) + j.val, hidx k j⟩) = ⟨0, by omega⟩ := by
      intro k
      let u : Fin (Δ + 1) → Fin ((Δ + 1) * q) := fun j => ⟨k.val * (Δ + 1) + j.val, hidx k j⟩
      let φ : Fin (Δ + 1) → Fin (Δ + 1) := fun j => part (g (u j))
      have hφ_inj : Function.Injective φ := by
        intro j₁ j₂ hjeq
        by_contra hne
        have hu_ne : u j₁ ≠ u j₂ := by
          intro hu
          apply hne
          apply Fin.ext
          have hval := congrArg Fin.val hu
          dsimp [u] at hval
          omega
        have hu_div : (u j₁).val / (Δ + 1) = (u j₂).val / (Δ + 1) := by
          dsimp [u]
          have h1 : (k.val * (Δ + 1) + j₁.val) / (Δ + 1) = k.val := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j₁.isLt, add_zero]
          have h2 : (k.val * (Δ + 1) + j₂.val) / (Δ + 1) = k.val := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j₂.isLt, add_zero]
          rw [h1, h2]
        have hHadj : H.Adj (u j₁) (u j₂) := ⟨hu_ne, hu_div⟩
        have hGadj : G.Adj (g (u j₁)) (g (u j₂)) := hg_adj (u j₁) (u j₂) hHadj
        exact hGadj hjeq
      have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
      exact hφ_surj ⟨0, by omega⟩
    choose jk hjk using hclique_hit
    let ψ : Fin q → Fin ((Δ + 1) * q) := fun k => g ⟨k.val * (Δ + 1) + (jk k).val, hidx k (jk k)⟩
    have hψ_inj : Function.Injective ψ := by
      intro k₁ k₂ hk
      have hu := g.injective hk
      have hval := congrArg Fin.val hu
      dsimp at hval
      have h1 : (k₁.val * (Δ + 1) + (jk k₁).val) / (Δ + 1) = k₁.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (jk k₁).isLt, add_zero]
      have h2 : (k₂.val * (Δ + 1) + (jk k₂).val) / (Δ + 1) = k₂.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (jk k₂).isLt, add_zero]
      have hkeq : k₁.val = k₂.val := by
        rw [← h1, hval, h2]
      exact Fin.ext hkeq
    have hψ_mem : Finset.univ.image ψ ⊆
        Finset.univ.filter (fun v : Fin ((Δ + 1) * q) => part v = ⟨0, by omega⟩) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hjk k⟩
    have hq_le : q ≤ q - 1 := by
      calc q = (Finset.univ : Finset (Fin q)).card := by simp
        _ = (Finset.univ.image ψ).card := (Finset.card_image_of_injective _ hψ_inj).symm
        _ ≤ (Finset.univ.filter (fun v : Fin ((Δ + 1) * q) => part v = ⟨0, by omega⟩)).card :=
          Finset.card_le_card hψ_mem
        _ ≤ q - 1 := hfiber0_card
    omega

private lemma lower_bound (Δ : ℕ) (hΔ : 0 < Δ) (d : ℝ)
    (hext : ExtensionAt Δ d) : (Δ : ℝ) / (Δ + 1) ≤ d := by
  by_contra hlt
  have hlt' : d < (Δ : ℝ) / (Δ + 1) := not_le.mp hlt
  set γ : ℝ := ((Δ : ℝ) / (Δ + 1) - d) / 2
  have hγ : 0 < γ := by
    dsimp [γ]
    linarith
  obtain ⟨η, hη, N, hN⟩ := hext γ hγ
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / γ)
  let q : ℕ := max 2 (max N M)
  have hq2 : 2 ≤ q := le_max_left _ _
  have hqN : N ≤ q := le_trans (le_max_left _ _) (le_max_right _ _)
  have hqM : M ≤ q := le_trans (le_max_right _ _) (le_max_right _ _)
  have hnN : N ≤ (Δ + 1) * q := by
    calc N ≤ q := hqN
      _ = 1 * q := (one_mul q).symm
      _ ≤ (Δ + 1) * q := Nat.mul_le_mul_right q (by omega)
  have hγn : 1 ≤ γ * (((Δ + 1) * q : ℕ) : ℝ) := by
    have hM_le_n : (M : ℝ) ≤ (((Δ + 1) * q : ℕ) : ℝ) := by
      exact_mod_cast (calc M ≤ q := hqM
        _ = 1 * q := (one_mul q).symm
        _ ≤ (Δ + 1) * q := Nat.mul_le_mul_right q (by omega))
    have h1 : 1 < γ * (M : ℝ) := by
      have := (div_lt_iff₀ hγ).mp hM
      linarith
    have h2 : γ * (M : ℝ) ≤ γ * (((Δ + 1) * q : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hM_le_n hγ.le
    linarith
  obtain ⟨G, H, hG_nat, hH_deg, hno_emb⟩ := exists_obstruction Δ q hΔ hq2
  have hG_deg : ∀ v : Fin ((Δ + 1) * q),
      (d + γ) * (((Δ + 1) * q : ℕ) : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) := by
    intro v
    have hreal : (((Δ + 1) * q : ℕ) : ℝ) - (q : ℝ) - 1 ≤ ((G.neighborSet v).ncard : ℝ) := by
      have hcast : (((Δ + 1) * q : ℕ) : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) + ((q : ℝ) + 1) := by
        exact_mod_cast hG_nat v
      linarith
    have hΔpos : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
    have hnq : (((Δ + 1) * q : ℕ) : ℝ) - (q : ℝ) =
        (Δ : ℝ) / ((Δ : ℝ) + 1) * (((Δ + 1) * q : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    have hdγ : d + γ = (Δ : ℝ) / ((Δ : ℝ) + 1) - γ := by
      dsimp [γ]
      ring
    rw [hdγ]
    nlinarith
  let f0 : (↑(∅ : Finset (Fin ((Δ + 1) * q))) : Set (Fin ((Δ + 1) * q))) ↪ Fin ((Δ + 1) * q) :=
    ⟨fun x => False.elim (by simpa using x.property),
     fun x => False.elim (by simpa using x.property)⟩
  have hS0 : (((∅ : Finset (Fin ((Δ + 1) * q))).card : ℕ) : ℝ) ≤
      η * (((Δ + 1) * q : ℕ) : ℝ) := by
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨g, hg_adj, _⟩ := hN ((Δ + 1) * q) hnN G H hG_deg hH_deg ∅ f0 hS0
    (fun x => False.elim (by simpa using x.property))
  exact hno_emb ⟨g, hg_adj⟩

def H1 : Prop :=
  OMA.S_arxiv_2507_03676.ExtensionAt 1 (1 / 2)

def H2 : Prop :=
  ∀ Δ : ℕ, 2 ≤ Δ → OMA.S_arxiv_2507_03676.ExtensionAt Δ ((Δ : ℝ) / (Δ + 1))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2507_03676.main := by
  intro h1 h2 Δ hΔ
  refine ⟨?_, fun d hd => lower_bound Δ hΔ d hd⟩
  by_cases hΔ1 : Δ = 1
  · subst hΔ1
    have hval : ((1 : ℕ) : ℝ) / ((1 : ℕ) + 1) = 1 / 2 := by norm_num
    change ExtensionAt 1 (((1 : ℕ) : ℝ) / ((1 : ℕ) + 1))
    rw [hval]
    exact h1
  · exact h2 Δ (by omega)

end OMA.R_arxiv_2507_03676_R1
