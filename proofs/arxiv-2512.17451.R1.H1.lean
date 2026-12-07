-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2512_17451_R1

open scoped BigOperators ENNReal NNReal

namespace OMA.Proof_arxiv_2512_17451_R1_H1

open OMA.S_arxiv_2512_17451

/-! ### Part 1: Ahlswede-Daykin Four Functions Theorem and FKG on Finite Power Sets -/

private lemma four_functions_step {a0 a1 b0 b1 c0 c1 d0 d1 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1)
    (h00 : a0 * b0 ≤ c0 * d0) (h11 : a1 * b1 ≤ c1 * d1)
    (h01 : a0 * b1 ≤ c1 * d0) (h10 : a1 * b0 ≤ c1 * d0) :
    (a0 + a1) * (b0 + b1) ≤ (c0 + c1) * (d0 + d1) := by
  have hcross : a0 * b1 + a1 * b0 ≤ c1 * d0 + c0 * d1 := by
    by_cases hcd : c1 * d0 = 0
    · have ha0b1 : a0 * b1 = 0 := le_antisymm (h01.trans_eq hcd) (mul_nonneg ha0 hb1)
      have ha1b0 : a1 * b0 = 0 := le_antisymm (h10.trans_eq hcd) (mul_nonneg ha1 hb0)
      have hc0d1 : 0 ≤ c0 * d1 := mul_nonneg hc0 hd1
      linarith
    · have hpos : 0 < c1 * d0 := lt_of_le_of_ne (mul_nonneg hc1 hd0) (Ne.symm hcd)
      have hsq : 0 ≤ (c1 * d0 - a0 * b1) * (c1 * d0 - a1 * b0) :=
        mul_nonneg (sub_nonneg.mpr h01) (sub_nonneg.mpr h10)
      have hprod : (a0 * b0) * (a1 * b1) ≤ (c0 * d0) * (c1 * d1) :=
        mul_le_mul h00 h11 (mul_nonneg ha1 hb1) (mul_nonneg hc0 hd0)
      have hmul : (c1 * d0) * (a0 * b1 + a1 * b0) ≤ (c1 * d0) * (c1 * d0 + c0 * d1) := by
        nlinarith
      exact le_of_mul_le_mul_left hmul hpos
  linarith

private lemma sum_powerset_insert {α : Type*} [DecidableEq α]
    (e : α) (E : Finset α) (he : e ∉ E) (f : Finset α → ℝ) :
    ∑ s ∈ (insert e E).powerset, f s = ∑ s ∈ E.powerset, (f s + f (insert e s)) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image, Finset.sum_add_distrib]
    intro s hs t ht hst
    have hes : e ∉ s := fun h => he (Finset.mem_powerset.mp hs h)
    have het : e ∉ t := fun h => he (Finset.mem_powerset.mp ht h)
    have h1 := congrArg (fun u => u.erase e) hst
    simpa [Finset.erase_insert hes, Finset.erase_insert het] using h1
  · rw [Finset.disjoint_left]
    intro s hs himg
    rcases Finset.mem_image.mp himg with ⟨t, _, rfl⟩
    exact he (Finset.mem_powerset.mp hs (Finset.mem_insert_self e t))

private lemma ahlswede_daykin {α : Type*} [DecidableEq α]
    (E : Finset α) (a b c d : Finset α → ℝ)
    (ha : ∀ s ∈ E.powerset, 0 ≤ a s)
    (hb : ∀ s ∈ E.powerset, 0 ≤ b s)
    (hc : ∀ s ∈ E.powerset, 0 ≤ c s)
    (hd : ∀ s ∈ E.powerset, 0 ≤ d s)
    (h : ∀ s ∈ E.powerset, ∀ t ∈ E.powerset, a s * b t ≤ c (s ∪ t) * d (s ∩ t)) :
    (∑ s ∈ E.powerset, a s) * (∑ s ∈ E.powerset, b s) ≤
      (∑ s ∈ E.powerset, c s) * (∑ s ∈ E.powerset, d s) := by
  induction E using Finset.induction_on generalizing a b c d with
  | empty =>
    simpa using h ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))
      ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))
  | @insert e E he ih =>
    rw [sum_powerset_insert e E he a, sum_powerset_insert e E he b,
      sum_powerset_insert e E he c, sum_powerset_insert e E he d]
    have hsub : ∀ s ∈ E.powerset, s ∈ (insert e E).powerset := fun s hs =>
      Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hs).trans (Finset.subset_insert e E))
    have hins : ∀ s ∈ E.powerset, insert e s ∈ (insert e E).powerset := fun s hs =>
      Finset.mem_powerset.mpr (Finset.insert_subset_insert e (Finset.mem_powerset.mp hs))
    refine ih (fun s => a s + a (insert e s)) (fun s => b s + b (insert e s))
      (fun s => c s + c (insert e s)) (fun s => d s + d (insert e s)) ?_ ?_ ?_ ?_ ?_
    · intro s hs; exact add_nonneg (ha s (hsub s hs)) (ha _ (hins s hs))
    · intro s hs; exact add_nonneg (hb s (hsub s hs)) (hb _ (hins s hs))
    · intro s hs; exact add_nonneg (hc s (hsub s hs)) (hc _ (hins s hs))
    · intro s hs; exact add_nonneg (hd s (hsub s hs)) (hd _ (hins s hs))
    · intro s hs t ht
      have hes : e ∉ s := fun hmem => he (Finset.mem_powerset.mp hs hmem)
      have het : e ∉ t := fun hmem => he (Finset.mem_powerset.mp ht hmem)
      have hst_mem : s ∪ t ∈ E.powerset :=
        Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp ht))
      have hsit_mem : s ∩ t ∈ E.powerset :=
        Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.mem_powerset.mp hs))
      have hu11 : insert e s ∪ insert e t = insert e (s ∪ t) := by
        ext x; simp
      have hi11 : insert e s ∩ insert e t = insert e (s ∩ t) := by
        ext x; simp; tauto
      have hu01 : s ∪ insert e t = insert e (s ∪ t) := by
        ext x; simp
      have hi01 : s ∩ insert e t = s ∩ t := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hxs, rfl | hxt⟩
          · exact absurd hxs hes
          · exact ⟨hxs, hxt⟩
        · rintro ⟨hxs, hxt⟩
          exact ⟨hxs, Or.inr hxt⟩
      have hu10 : insert e s ∪ t = insert e (s ∪ t) := by
        ext x; simp
      have hi10 : insert e s ∩ t = s ∩ t := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxs, hxt⟩
          · exact absurd hxt het
          · exact ⟨hxs, hxt⟩
        · rintro ⟨hxs, hxt⟩
          exact ⟨Or.inr hxs, hxt⟩
      have h00 := h s (hsub s hs) t (hsub t ht)
      have h11 := h (insert e s) (hins s hs) (insert e t) (hins t ht)
      rw [hu11, hi11] at h11
      have h01 := h s (hsub s hs) (insert e t) (hins t ht)
      rw [hu01, hi01] at h01
      have h10 := h (insert e s) (hins s hs) t (hsub t ht)
      rw [hu10, hi10] at h10
      exact four_functions_step
        (ha s (hsub s hs)) (ha _ (hins s hs))
        (hb t (hsub t ht)) (hb _ (hins t ht))
        (hc _ (hsub _ hst_mem)) (hc _ (hins _ hst_mem))
        (hd _ (hsub _ hsit_mem)) (hd _ (hins _ hsit_mem))
        h00 h11 h01 h10

private lemma fkg_powerset {α : Type*} [DecidableEq α]
    (E : Finset α) (μ f g : Finset α → ℝ)
    (hμ_nonneg : ∀ s ∈ E.powerset, 0 ≤ μ s)
    (hμ_lat : ∀ s ∈ E.powerset, ∀ t ∈ E.powerset, μ s * μ t ≤ μ (s ∪ t) * μ (s ∩ t))
    (hf_nonneg : ∀ s ∈ E.powerset, 0 ≤ f s)
    (hg_nonneg : ∀ s ∈ E.powerset, 0 ≤ g s)
    (hf_mono : ∀ s ∈ E.powerset, ∀ t ∈ E.powerset, s ⊆ t → f s ≤ f t)
    (hg_mono : ∀ s ∈ E.powerset, ∀ t ∈ E.powerset, s ⊆ t → g s ≤ g t) :
    (∑ s ∈ E.powerset, μ s * f s) * (∑ s ∈ E.powerset, μ s * g s) ≤
      (∑ s ∈ E.powerset, μ s * f s * g s) * (∑ s ∈ E.powerset, μ s) := by
  refine ahlswede_daykin E (fun s => μ s * f s) (fun s => μ s * g s)
    (fun s => μ s * f s * g s) μ ?_ ?_ ?_ hμ_nonneg ?_
  · intro s hs; exact mul_nonneg (hμ_nonneg s hs) (hf_nonneg s hs)
  · intro s hs; exact mul_nonneg (hμ_nonneg s hs) (hg_nonneg s hs)
  · intro s hs; exact mul_nonneg (mul_nonneg (hμ_nonneg s hs) (hf_nonneg s hs)) (hg_nonneg s hs)
  · intro s hs t ht
    have hust : s ∪ t ∈ E.powerset :=
      Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp ht))
    have hfg : f s * g t ≤ f (s ∪ t) * g (s ∪ t) :=
      mul_le_mul (hf_mono s hs (s ∪ t) hust Finset.subset_union_left)
        (hg_mono t ht (s ∪ t) hust Finset.subset_union_right)
        (hg_nonneg t ht) (hf_nonneg (s ∪ t) hust)
    have hmul := mul_le_mul (hμ_lat s hs t ht) hfg
      (mul_nonneg (hf_nonneg s hs) (hg_nonneg t ht))
      (mul_nonneg (hμ_nonneg (s ∪ t) hust)
        (hμ_nonneg (s ∩ t) (Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.mem_powerset.mp hs)))))
    linarith

private lemma fkg_increasing_subbox {α : Type*} [DecidableEq α]
    {E1 E2 : Finset α} (hE : E1 ⊆ E2) (μ : Finset α → ℝ)
    (hμ_nonneg : ∀ s ∈ E2.powerset, 0 ≤ μ s)
    (hμ_lat : ∀ s ∈ E2.powerset, ∀ t ∈ E2.powerset, μ s * μ t ≤ μ (s ∪ t) * μ (s ∩ t))
    (P : Finset α → Prop) [DecidablePred P]
    (hP_mono : ∀ s ∈ E2.powerset, ∀ t ∈ E2.powerset, s ⊆ t → P s → P t) :
    (∑ s ∈ E1.powerset.filter P, μ s) * (∑ s ∈ E2.powerset, μ s) ≤
      (∑ s ∈ E2.powerset.filter P, μ s) * (∑ s ∈ E1.powerset, μ s) := by
  let f : Finset α → ℝ := fun s => if P s then 1 else 0
  let h : Finset α → ℝ := fun s => if s ⊆ E1 then 1 else 0
  let g : Finset α → ℝ := fun s => if s ⊆ E1 then 0 else 1
  have hfkg : (∑ s ∈ E2.powerset, μ s * f s) * (∑ s ∈ E2.powerset, μ s * g s) ≤
      (∑ s ∈ E2.powerset, μ s * f s * g s) * (∑ s ∈ E2.powerset, μ s) := by
    refine fkg_powerset E2 μ f g hμ_nonneg hμ_lat ?_ ?_ ?_ ?_
    · intro s _; dsimp [f]; split_ifs <;> norm_num
    · intro s _; dsimp [g]; split_ifs <;> norm_num
    · intro s hs t ht hst
      dsimp [f]
      by_cases hPs : P s
      · rw [if_pos hPs, if_pos (hP_mono s hs t ht hst hPs)]
      · rw [if_neg hPs]; split_ifs <;> norm_num
    · intro s _ t _ hst
      dsimp [g]
      by_cases hs1 : s ⊆ E1
      · rw [if_pos hs1]; split_ifs <;> norm_num
      · have ht1 : ¬ t ⊆ E1 := fun ht1 => hs1 (hst.trans ht1)
        rw [if_neg hs1, if_neg ht1]
  have hfg_sum : ∑ s ∈ E2.powerset, μ s * f s * g s =
      (∑ s ∈ E2.powerset, μ s * f s) - (∑ s ∈ E2.powerset, μ s * f s * h s) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [g, h]; split_ifs <;> ring
  have hg_sum : ∑ s ∈ E2.powerset, μ s * g s =
      (∑ s ∈ E2.powerset, μ s) - (∑ s ∈ E2.powerset, μ s * h s) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [g, h]; split_ifs <;> ring
  have h1 : ∑ s ∈ E2.powerset, μ s * f s = ∑ s ∈ E2.powerset.filter P, μ s := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [f]; split_ifs <;> ring
  have h2 : ∑ s ∈ E2.powerset, μ s * h s = ∑ s ∈ E1.powerset, μ s := by
    have hfilt : E2.powerset.filter (fun s => s ⊆ E1) = E1.powerset := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun hs => hs.2, fun hs => ⟨hs.trans hE, hs⟩⟩
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [h]; split_ifs <;> ring
  have h3 : ∑ s ∈ E2.powerset, μ s * f s * h s = ∑ s ∈ E1.powerset.filter P, μ s := by
    have hfilt : E2.powerset.filter (fun s => P s ∧ s ⊆ E1) = E1.powerset.filter P := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun hs => ⟨hs.2.2, hs.2.1⟩, fun hs => ⟨hs.1.trans hE, hs.2, hs.1⟩⟩
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [f, h]
    by_cases hPs : P s <;> by_cases hs1 : s ⊆ E1 <;> simp [hPs, hs1]
  rw [hfg_sum, hg_sum, h1, h2, h3] at hfkg
  linarith

/-! ### Part 2: Connected Component Supermodularity under Single-Edge Addition -/

private lemma reachable_add_edge_iff {α : Type*} {G G' : SimpleGraph α} {a b : α}
    (hAdj : ∀ x y, G'.Adj x y ↔ G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (x y : α) :
    G'.Reachable x y ↔
      G.Reachable x y ∨ (G.Reachable x a ∧ G.Reachable b y) ∨ (G.Reachable x b ∧ G.Reachable a y) := by
  have hle : G ≤ G' := fun u v huv => (hAdj u v).mpr (Or.inl huv)
  have hab : G'.Adj a b := (hAdj a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  constructor
  · intro hxy
    rcases hxy with ⟨p⟩
    induction p with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons u v w huv p ih =>
      rcases (hAdj u v).mp huv with huvG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hvw | ⟨hva, hbw⟩ | ⟨hvb, haw⟩
        · exact Or.inl (huvG.reachable.trans hvw)
        · exact Or.inr (Or.inl ⟨huvG.reachable.trans hva, hbw⟩)
        · exact Or.inr (Or.inr ⟨huvG.reachable.trans hvb, haw⟩)
      · rcases ih with hbw | ⟨hba, hbw⟩ | ⟨hbb, haw⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hbw⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hbw⟩)
        · exact Or.inl haw
      · rcases ih with haw | ⟨haa, hbw⟩ | ⟨hab', haw⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, haw⟩)
        · exact Or.inl hbw
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, haw⟩)
  · rintro (hxy | ⟨hxa, hby⟩ | ⟨hxb, hay⟩)
    · exact hxy.mono hle
    · exact (hxa.mono hle).trans (hab.reachable.trans (hby.mono hle))
    · exact (hxb.mono hle).trans (hab.symm.reachable.trans (hay.mono hle))

private lemma card_connectedComponent_add_edge_of_reachable {α : Type*} [Finite α]
    {G G' : SimpleGraph α} {a b : α}
    (hAdj : ∀ x y, G'.Adj x y ↔ G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (hr : G.Reachable a b) :
    Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent := by
  have hle : G ≤ G' := fun u v huv => (hAdj u v).mpr (Or.inl huv)
  let f : G.ConnectedComponent → G'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have hf_bij : Function.Bijective f := by
    constructor
    · intro c1 c2 hEq
      refine SimpleGraph.ConnectedComponent.ind (fun x => ?_) c1 c2 hEq
      intro c2 hEq
      refine SimpleGraph.ConnectedComponent.ind (fun y => ?_) c2 hEq
      intro hEq
      have hreach : G'.Reachable x y := SimpleGraph.ConnectedComponent.eq.mp hEq
      rw [SimpleGraph.ConnectedComponent.eq]
      rcases (reachable_add_edge_iff hAdj x y).mp hreach with hxy | ⟨hxa, hby⟩ | ⟨hxb, hay⟩
      · exact hxy
      · exact hxa.trans (hr.trans hby)
      · exact hxb.trans (hr.symm.trans hay)
    · intro c
      rcases c.exists_rep with ⟨x, rfl⟩
      exact ⟨G.connectedComponentMk x, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm

private lemma card_connectedComponent_add_edge_of_not_reachable {α : Type*} [Finite α]
    {G G' : SimpleGraph α} {a b : α}
    (hAdj : ∀ x y, G'.Adj x y ↔ G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (hnr : ¬ G.Reachable a b) :
    Nat.card G'.ConnectedComponent + 1 = Nat.card G.ConnectedComponent := by
  have hle : G ≤ G' := fun u v huv => (hAdj u v).mpr (Or.inl huv)
  let f : G.ConnectedComponent → G'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  let cb : G.ConnectedComponent := G.connectedComponentMk b
  let ca : G.ConnectedComponent := G.connectedComponentMk a
  have hcab : ca ≠ cb := fun h => hnr (SimpleGraph.ConnectedComponent.eq.mp h)
  have hfab : f ca = f cb := by
    apply SimpleGraph.ConnectedComponent.eq.mpr
    exact ((hAdj a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))).reachable
  let g : {c : G.ConnectedComponent // c ≠ cb} → G'.ConnectedComponent := fun c => f c.val
  have hg_bij : Function.Bijective g := by
    constructor
    · rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩ hEq
      apply Subtype.ext
      refine SimpleGraph.ConnectedComponent.ind (fun x => ?_) c1 hc1 c2 hc2 hEq
      intro hc1 c2 hc2 hEq
      refine SimpleGraph.ConnectedComponent.ind (fun y => ?_) c2 hc2 hEq
      intro hc2 hEq
      have hreach : G'.Reachable x y := SimpleGraph.ConnectedComponent.eq.mp hEq
      rcases (reachable_add_edge_iff hAdj x y).mp hreach with hxy | ⟨hxa, hby⟩ | ⟨hxb, hay⟩
      · exact SimpleGraph.ConnectedComponent.eq.mpr hxy
      · exact absurd (SimpleGraph.ConnectedComponent.eq.mpr hby.symm) hc2
      · exact absurd (SimpleGraph.ConnectedComponent.eq.mpr hxb) hc1
    · intro c
      rcases c.exists_rep with ⟨x, rfl⟩
      by_cases hx : G.connectedComponentMk x = cb
      · refine ⟨⟨ca, hcab⟩, ?_⟩
        change f ca = f (G.connectedComponentMk x)
        rw [hx, hfab]
      · exact ⟨⟨G.connectedComponentMk x, hx⟩, rfl⟩
  have hfin : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk fun c => c.exists_rep
  have hcard1 : Nat.card {c : G.ConnectedComponent // c ≠ cb} = Nat.card G'.ConnectedComponent :=
    Nat.card_congr (Equiv.ofBijective g hg_bij)
  have hcard2 : Nat.card G.ConnectedComponent =
      Nat.card {c : G.ConnectedComponent // c = cb} + Nat.card {c : G.ConnectedComponent // c ≠ cb} := by
    classical
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl (fun c : G.ConnectedComponent => c = cb))).symm
  have : Nonempty {c : G.ConnectedComponent // c = cb} := ⟨⟨cb, rfl⟩⟩
  have : Subsingleton {c : G.ConnectedComponent // c = cb} :=
    ⟨fun ⟨_, h1⟩ ⟨_, h2⟩ => Subtype.ext (h1.trans h2.symm)⟩
  have hcard3 : Nat.card {c : G.ConnectedComponent // c = cb} = 1 := Nat.card_unique
  omega

private lemma finiteGraph_insert_adj (V : Finset ℤ) (s : Finset (ℤ × ℤ))
    {e : ℤ × ℤ} (he : e ∈ edgeUniverse V) :
    let a : {v : ℤ // v ∈ V} := ⟨e.1, (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1⟩
    let b : {v : ℤ // v ∈ V} := ⟨e.2, (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2⟩
    ∀ x y : {v : ℤ // v ∈ V},
      (finiteGraph V (insert e s)).Adj x y ↔
        (finiteGraph V s).Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have he12 : e.1 < e.2 := (Finset.mem_filter.mp he).2
  intro a b x y
  simp only [finiteGraph, Finset.mem_insert]
  constructor
  · rintro ⟨hxy, (h1 | h1) | (h2 | h2)⟩
    · right; left
      have hx : x.val = e.1 := congrArg Prod.fst h1
      have hy : y.val = e.2 := congrArg Prod.snd h1
      exact ⟨Subtype.ext hx, Subtype.ext hy⟩
    · left; exact ⟨hxy, Or.inl h1⟩
    · right; right
      have hy : y.val = e.1 := congrArg Prod.fst h2
      have hx : x.val = e.2 := congrArg Prod.snd h2
      exact ⟨Subtype.ext hx, Subtype.ext hy⟩
    · left; exact ⟨hxy, Or.inr h2⟩
  · rintro (⟨hxy, h1 | h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hxy, Or.inl (Or.inr h1)⟩
    · exact ⟨hxy, Or.inr (Or.inr h2)⟩
    · refine ⟨fun h => ne_of_lt he12 (congrArg Subtype.val h), Or.inl (Or.inl ?_)⟩
      exact Prod.ext rfl rfl
    · refine ⟨fun h => ne_of_gt he12 (congrArg Subtype.val h), Or.inr (Or.inl ?_)⟩
      exact Prod.ext rfl rfl

private lemma finiteGraph_mono {V : Finset ℤ} {s t : Finset (ℤ × ℤ)} (hst : s ⊆ t) :
    finiteGraph V s ≤ finiteGraph V t := by
  intro x y ⟨hxy, h⟩
  exact ⟨hxy, h.elim (fun h1 => Or.inl (hst h1)) (fun h2 => Or.inr (hst h2))⟩

private lemma card_comp_insert_supermod (V : Finset ℤ) {A B : Finset (ℤ × ℤ)} (hAB : A ⊆ B)
    {e : ℤ × ℤ} (he : e ∈ edgeUniverse V) :
    Nat.card (finiteGraph V (insert e A)).ConnectedComponent +
        Nat.card (finiteGraph V B).ConnectedComponent ≤
      Nat.card (finiteGraph V A).ConnectedComponent +
        Nat.card (finiteGraph V (insert e B)).ConnectedComponent := by
  let a : {v : ℤ // v ∈ V} := ⟨e.1, (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1⟩
  let b : {v : ℤ // v ∈ V} := ⟨e.2, (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2⟩
  have hAdjA := finiteGraph_insert_adj V A he
  have hAdjB := finiteGraph_insert_adj V B he
  by_cases hA : (finiteGraph V A).Reachable a b
  · have hB : (finiteGraph V B).Reachable a b := hA.mono (finiteGraph_mono hAB)
    rw [card_connectedComponent_add_edge_of_reachable hAdjA hA,
      card_connectedComponent_add_edge_of_reachable hAdjB hB]
  · have hdropA := card_connectedComponent_add_edge_of_not_reachable hAdjA hA
    by_cases hB : (finiteGraph V B).Reachable a b
    · have hkeepB := card_connectedComponent_add_edge_of_reachable hAdjB hB
      omega
    · have hdropB := card_connectedComponent_add_edge_of_not_reachable hAdjB hB
      omega

private lemma card_comp_union_supermod (V : Finset ℤ) {A B D : Finset (ℤ × ℤ)}
    (hAB : A ⊆ B) (hD : D ⊆ edgeUniverse V) :
    Nat.card (finiteGraph V (A ∪ D)).ConnectedComponent +
        Nat.card (finiteGraph V B).ConnectedComponent ≤
      Nat.card (finiteGraph V A).ConnectedComponent +
        Nat.card (finiteGraph V (B ∪ D)).ConnectedComponent := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D _ ih =>
    have he : e ∈ edgeUniverse V := hD (Finset.mem_insert_self e D)
    have hD' : D ⊆ edgeUniverse V := fun x hx => hD (Finset.mem_insert_of_mem hx)
    have h1 := ih hD'
    have h2 := card_comp_insert_supermod V (Finset.union_subset_union_left hAB : A ∪ D ⊆ B ∪ D) he
    rw [Finset.union_insert, Finset.union_insert]
    omega

private lemma card_comp_supermod (V : Finset ℤ) {s t : Finset (ℤ × ℤ)}
    (ht : t ⊆ edgeUniverse V) :
    Nat.card (finiteGraph V s).ConnectedComponent +
        Nat.card (finiteGraph V t).ConnectedComponent ≤
      Nat.card (finiteGraph V (s ∪ t)).ConnectedComponent +
        Nat.card (finiteGraph V (s ∩ t)).ConnectedComponent := by
  have hsub : s ∩ t ⊆ s := Finset.inter_subset_left
  have hD : t \ s ⊆ edgeUniverse V := Finset.sdiff_subset.trans ht
  have h := card_comp_union_supermod V hsub hD
  have h1 : (s ∩ t) ∪ (t \ s) = t := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have h2 : s ∪ (t \ s) = s ∪ t := Finset.union_sdiff_self_eq_union
  rw [h1, h2] at h
  omega

/-! ### Part 3: Weight Positivity, Lattice Condition, and Subbox Scaling -/

private lemma edgeWeight_nonneg (β : ℝ≥0) (e : ℤ × ℤ) :
    0 ≤ Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1 := by
  have harg : 0 ≤ (β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2 :=
    div_nonneg β.coe_nonneg (sq_nonneg _)
  linarith [Real.one_le_exp harg]

private lemma weight_nonneg (β : ℝ≥0) (V : Finset ℤ) (s : Finset (ℤ × ℤ)) :
    0 ≤ weight β V s :=
  mul_nonneg (pow_nonneg (by norm_num) _) (Finset.prod_nonneg fun e _ => edgeWeight_nonneg β e)

private lemma sum_weight_pos (β : ℝ≥0) (V : Finset ℤ) :
    0 < ∑ s ∈ (edgeUniverse V).powerset, weight β V s := by
  have h0 : 0 < weight β V ∅ := by
    unfold weight
    rw [Finset.prod_empty, mul_one]
    exact pow_pos (by norm_num) _
  exact lt_of_lt_of_le h0
    (Finset.single_le_sum (fun s _ => weight_nonneg β V s)
      (Finset.mem_powerset.mpr (Finset.empty_subset _)))

private lemma weight_lattice (β : ℝ≥0) (V : Finset ℤ) {s t : Finset (ℤ × ℤ)}
    (ht : t ∈ (edgeUniverse V).powerset) :
    weight β V s * weight β V t ≤ weight β V (s ∪ t) * weight β V (s ∩ t) := by
  unfold weight
  have hprod :
      (∏ e ∈ s ∪ t, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1)) *
        (∏ e ∈ s ∩ t, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1)) =
      (∏ e ∈ s, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1)) *
        (∏ e ∈ t, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1)) :=
    Finset.prod_union_inter
  have hprod_nonneg :
      0 ≤ (∏ e ∈ s, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1)) *
        (∏ e ∈ t, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1)) :=
    mul_nonneg (Finset.prod_nonneg fun e _ => edgeWeight_nonneg β e)
      (Finset.prod_nonneg fun e _ => edgeWeight_nonneg β e)
  have hpow :
      (2 : ℝ) ^ Nat.card (finiteGraph V s).ConnectedComponent *
        (2 : ℝ) ^ Nat.card (finiteGraph V t).ConnectedComponent ≤
      (2 : ℝ) ^ Nat.card (finiteGraph V (s ∪ t)).ConnectedComponent *
        (2 : ℝ) ^ Nat.card (finiteGraph V (s ∩ t)).ConnectedComponent := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (card_comp_supermod V (Finset.mem_powerset.mp ht))
  calc
    (2 : ℝ) ^ Nat.card (finiteGraph V s).ConnectedComponent *
        (∏ e ∈ s, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1)) *
      ((2 : ℝ) ^ Nat.card (finiteGraph V t).ConnectedComponent *
        (∏ e ∈ t, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1)))
      = ((2 : ℝ) ^ Nat.card (finiteGraph V s).ConnectedComponent *
          (2 : ℝ) ^ Nat.card (finiteGraph V t).ConnectedComponent) *
        ((∏ e ∈ s, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1)) *
          (∏ e ∈ t, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1))) := by ring
    _ ≤ ((2 : ℝ) ^ Nat.card (finiteGraph V (s ∪ t)).ConnectedComponent *
          (2 : ℝ) ^ Nat.card (finiteGraph V (s ∩ t)).ConnectedComponent) *
        ((∏ e ∈ s, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1)) *
          (∏ e ∈ t, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1))) :=
      mul_le_mul_of_nonneg_right hpow hprod_nonneg
    _ = ((2 : ℝ) ^ Nat.card (finiteGraph V (s ∪ t)).ConnectedComponent *
          (2 : ℝ) ^ Nat.card (finiteGraph V (s ∩ t)).ConnectedComponent) *
        ((∏ e ∈ s ∪ t, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1)) *
          (∏ e ∈ s ∩ t, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1))) := by
      rw [hprod]
    _ = (2 : ℝ) ^ Nat.card (finiteGraph V (s ∪ t)).ConnectedComponent *
        (∏ e ∈ s ∪ t, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1)) *
      ((2 : ℝ) ^ Nat.card (finiteGraph V (s ∩ t)).ConnectedComponent *
        (∏ e ∈ s ∩ t, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1))) := by ring

private def finiteGraph_subbox_hom {V1 V2 : Finset ℤ} (hV : V1 ⊆ V2) (s : Finset (ℤ × ℤ)) :
    SimpleGraph.Hom (finiteGraph V1 s) (finiteGraph V2 s) where
  toFun v := ⟨v.val, hV v.property⟩
  map_rel' := by
    intro u v ⟨huv, h⟩
    exact ⟨fun hEq => huv (Subtype.ext (congrArg (Subtype.val : {w : ℤ // w ∈ V2} → ℤ) hEq)), h⟩

private lemma finiteGraph_subbox_isolated {V1 V2 : Finset ℤ} {s : Finset (ℤ × ℤ)}
    (hs : s ⊆ edgeUniverse V1) {x y : {u : ℤ // u ∈ V2}}
    (hreach : (finiteGraph V2 s).Reachable x y) (hx : x.val ∉ V1) :
    x = y := by
  rcases hreach with ⟨p⟩
  cases p with
  | nil => rfl
  | @cons _ z _ hxz _ =>
    rcases hxz.2 with h1 | h2
    · exact absurd (Finset.mem_product.mp (Finset.mem_filter.mp (hs h1)).1).1 hx
    · exact absurd (Finset.mem_product.mp (Finset.mem_filter.mp (hs h2)).1).2 hx

private lemma finiteGraph_subbox_reachable_back {V1 V2 : Finset ℤ} {s : Finset (ℤ × ℤ)}
    (hs : s ⊆ edgeUniverse V1) {x y : {u : ℤ // u ∈ V2}}
    (hreach : (finiteGraph V2 s).Reachable x y) (hx : x.val ∈ V1) :
    ∃ hy : y.val ∈ V1, (finiteGraph V1 s).Reachable ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
  rcases hreach with ⟨p⟩
  induction p with
  | nil => exact ⟨hx, SimpleGraph.Reachable.refl _⟩
  | @cons u v w huv p ih =>
    have hv : v.val ∈ V1 := by
      rcases huv.2 with h1 | h2
      · exact (Finset.mem_product.mp (Finset.mem_filter.mp (hs h1)).1).2
      · exact (Finset.mem_product.mp (Finset.mem_filter.mp (hs h2)).1).1
    obtain ⟨hw, hvw⟩ := ih hv
    have huv1 : (finiteGraph V1 s).Adj ⟨u.val, hx⟩ ⟨v.val, hv⟩ :=
      ⟨fun hEq => huv.1 (Subtype.ext (congrArg (Subtype.val : {z : ℤ // z ∈ V1} → ℤ) hEq)), huv.2⟩
    exact ⟨hw, huv1.reachable.trans hvw⟩

private lemma card_comp_subbox {V1 V2 : Finset ℤ} (hV : V1 ⊆ V2) {s : Finset (ℤ × ℤ)}
    (hs : s ⊆ edgeUniverse V1) :
    Nat.card (finiteGraph V2 s).ConnectedComponent =
      Nat.card (finiteGraph V1 s).ConnectedComponent + (V2 \ V1).card := by
  let hom := finiteGraph_subbox_hom hV s
  let φ : (finiteGraph V1 s).ConnectedComponent ⊕ {u : ℤ // u ∈ V2 \ V1} →
      (finiteGraph V2 s).ConnectedComponent :=
    Sum.elim (SimpleGraph.ConnectedComponent.map hom)
      (fun u => (finiteGraph V2 s).connectedComponentMk ⟨u.val, (Finset.mem_sdiff.mp u.property).1⟩)
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rintro (c1 | u1) (c2 | u2) hEq
      · congr 1
        refine SimpleGraph.ConnectedComponent.ind (fun x => ?_) c1 c2 hEq
        intro c2 hEq
        refine SimpleGraph.ConnectedComponent.ind (fun y => ?_) c2 hEq
        intro hEq
        have hreach : (finiteGraph V2 s).Reachable (hom x) (hom y) :=
          SimpleGraph.ConnectedComponent.eq.mp hEq
        obtain ⟨_, hr1⟩ := finiteGraph_subbox_reachable_back hs hreach x.property
        exact SimpleGraph.ConnectedComponent.eq.mpr hr1
      · exfalso
        refine SimpleGraph.ConnectedComponent.ind (fun x => ?_) c1 hEq
        intro hEq
        have hreach : (finiteGraph V2 s).Reachable
            ⟨u2.val, (Finset.mem_sdiff.mp u2.property).1⟩ (hom x) :=
          (SimpleGraph.ConnectedComponent.eq.mp hEq).symm
        have hEqv := finiteGraph_subbox_isolated hs hreach (Finset.mem_sdiff.mp u2.property).2
        have hu2 : u2.val = x.val := congrArg Subtype.val hEqv
        exact (Finset.mem_sdiff.mp u2.property).2 (hu2.symm ▸ x.property)
      · exfalso
        refine SimpleGraph.ConnectedComponent.ind (fun y => ?_) c2 hEq
        intro hEq
        have hreach : (finiteGraph V2 s).Reachable
            ⟨u1.val, (Finset.mem_sdiff.mp u1.property).1⟩ (hom y) :=
          SimpleGraph.ConnectedComponent.eq.mp hEq
        have hEqv := finiteGraph_subbox_isolated hs hreach (Finset.mem_sdiff.mp u1.property).2
        have hu1 : u1.val = y.val := congrArg Subtype.val hEqv
        exact (Finset.mem_sdiff.mp u1.property).2 (hu1.symm ▸ y.property)
      · congr 1
        have hreach : (finiteGraph V2 s).Reachable
            ⟨u1.val, (Finset.mem_sdiff.mp u1.property).1⟩
            ⟨u2.val, (Finset.mem_sdiff.mp u2.property).1⟩ :=
          SimpleGraph.ConnectedComponent.eq.mp hEq
        have hEqv := finiteGraph_subbox_isolated hs hreach (Finset.mem_sdiff.mp u1.property).2
        exact Subtype.ext (congrArg (Subtype.val : {w : ℤ // w ∈ V2} → ℤ) hEqv)
    · intro c
      rcases c.exists_rep with ⟨x, rfl⟩
      by_cases hx : x.val ∈ V1
      · exact ⟨Sum.inl ((finiteGraph V1 s).connectedComponentMk ⟨x.val, hx⟩), rfl⟩
      · exact ⟨Sum.inr ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩, rfl⟩
  have hfin1 : Finite (finiteGraph V1 s).ConnectedComponent :=
    Finite.of_surjective (finiteGraph V1 s).connectedComponentMk fun c => c.exists_rep
  have hcard_sdiff : Nat.card {u : ℤ // u ∈ V2 \ V1} = (V2 \ V1).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [(Nat.card_congr (Equiv.ofBijective φ hφ_bij)).symm, Nat.card_sum, hcard_sdiff]

private lemma weight_subbox (β : ℝ≥0) {V1 V2 : Finset ℤ} (hV : V1 ⊆ V2)
    {s : Finset (ℤ × ℤ)} (hs : s ⊆ edgeUniverse V1) :
    weight β V2 s = (2 : ℝ) ^ (V2 \ V1).card * weight β V1 s := by
  unfold weight
  rw [card_comp_subbox hV hs, pow_add]
  ring

/-! ### Part 4: Escape Probability Monotonicity and Critical Temperature Inequality -/

private lemma escapes_mono_edges {V : Finset ℤ} {s t : Finset (ℤ × ℤ)} {v : ℤ} {R : ℕ}
    (hst : s ⊆ t) (h : Escapes V s v R) : Escapes V t v R := by
  rcases h with ⟨x, y, hx, hR, hreach⟩
  exact ⟨x, y, hx, hR, hreach.mono (finiteGraph_mono hst)⟩

private lemma escapes_mono_box {V1 V2 : Finset ℤ} (hV : V1 ⊆ V2) {s : Finset (ℤ × ℤ)}
    {v : ℤ} {R : ℕ} (h : Escapes V1 s v R) : Escapes V2 s v R := by
  rcases h with ⟨x, y, hx, hR, hreach⟩
  let hom := finiteGraph_subbox_hom hV s
  exact ⟨hom x, hom y, hx, hR, hreach.map hom⟩

private lemma box_false_subset_true (n : ℕ) : box false n ⊆ box true n := by
  intro x hx
  simp only [box, Bool.false_eq_true, ↓reduceIte, Finset.mem_Icc] at hx ⊢
  omega

private lemma edgeUniverse_mono {V1 V2 : Finset ℤ} (hV : V1 ⊆ V2) :
    edgeUniverse V1 ⊆ edgeUniverse V2 := by
  intro e he
  simp only [edgeUniverse, Finset.mem_filter, Finset.mem_product] at he ⊢
  exact ⟨⟨hV he.1.1, hV he.1.2⟩, he.2⟩

private lemma escapeProbability_mono (β : ℝ≥0) (v : ℤ) (R n : ℕ) :
    escapeProbability false β v R n ≤ escapeProbability true β v R n := by
  classical
  unfold escapeProbability
  apply ENNReal.ofReal_le_ofReal
  set V1 := box false n
  set V2 := box true n
  have hV : V1 ⊆ V2 := box_false_subset_true n
  have hE : edgeUniverse V1 ⊆ edgeUniverse V2 := edgeUniverse_mono hV
  have hZ1 : 0 < ∑ s ∈ (edgeUniverse V1).powerset, weight β V1 s := sum_weight_pos β V1
  have hZ2 : 0 < ∑ s ∈ (edgeUniverse V2).powerset, weight β V2 s := sum_weight_pos β V2
  rw [div_le_div_iff₀ hZ1 hZ2]
  set C : ℝ := (2 : ℝ) ^ (V2 \ V1).card
  have hC : 0 < C := pow_pos (by norm_num) _
  apply le_of_mul_le_mul_left _ hC
  have hscaleZ :
      C * (∑ s ∈ (edgeUniverse V1).powerset, weight β V1 s) =
        ∑ s ∈ (edgeUniverse V1).powerset, weight β V2 s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    exact (weight_subbox β hV (Finset.mem_powerset.mp hs)).symm
  have hscaleN :
      C * (∑ s ∈ (edgeUniverse V1).powerset.filter (fun s => Escapes V1 s v R), weight β V1 s) =
        ∑ s ∈ (edgeUniverse V1).powerset.filter (fun s => Escapes V1 s v R), weight β V2 s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    exact (weight_subbox β hV (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)).symm
  have hN_box :
      ∑ s ∈ (edgeUniverse V1).powerset.filter (fun s => Escapes V1 s v R), weight β V2 s ≤
        ∑ s ∈ (edgeUniverse V1).powerset.filter (fun s => Escapes V2 s v R), weight β V2 s := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ => weight_nonneg β V2 s)
    intro s hs
    simp only [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, escapes_mono_box hV hs.2⟩
  have hfkg :
      (∑ s ∈ (edgeUniverse V1).powerset.filter (fun s => Escapes V2 s v R), weight β V2 s) *
          (∑ s ∈ (edgeUniverse V2).powerset, weight β V2 s) ≤
        (∑ s ∈ (edgeUniverse V2).powerset.filter (fun s => Escapes V2 s v R), weight β V2 s) *
          (∑ s ∈ (edgeUniverse V1).powerset, weight β V2 s) :=
    fkg_increasing_subbox hE (weight β V2)
      (fun s _ => weight_nonneg β V2 s)
      (fun _ _ _ ht => weight_lattice β V2 ht)
      (fun s => Escapes V2 s v R)
      (fun _ _ _ _ hst h => escapes_mono_edges hst h)
  calc
    C * ((∑ s ∈ (edgeUniverse V1).powerset.filter (fun s => Escapes V1 s v R), weight β V1 s) *
        (∑ s ∈ (edgeUniverse V2).powerset, weight β V2 s))
      = (C * (∑ s ∈ (edgeUniverse V1).powerset.filter (fun s => Escapes V1 s v R), weight β V1 s)) *
          (∑ s ∈ (edgeUniverse V2).powerset, weight β V2 s) := by ring
    _ = (∑ s ∈ (edgeUniverse V1).powerset.filter (fun s => Escapes V1 s v R), weight β V2 s) *
          (∑ s ∈ (edgeUniverse V2).powerset, weight β V2 s) := by rw [hscaleN]
    _ ≤ (∑ s ∈ (edgeUniverse V1).powerset.filter (fun s => Escapes V2 s v R), weight β V2 s) *
          (∑ s ∈ (edgeUniverse V2).powerset, weight β V2 s) :=
      mul_le_mul_of_nonneg_right hN_box hZ2.le
    _ ≤ (∑ s ∈ (edgeUniverse V2).powerset.filter (fun s => Escapes V2 s v R), weight β V2 s) *
          (∑ s ∈ (edgeUniverse V1).powerset, weight β V2 s) := hfkg
    _ = (∑ s ∈ (edgeUniverse V2).powerset.filter (fun s => Escapes V2 s v R), weight β V2 s) *
          (C * (∑ s ∈ (edgeUniverse V1).powerset, weight β V1 s)) := by rw [← hscaleZ]
    _ = C * ((∑ s ∈ (edgeUniverse V2).powerset.filter (fun s => Escapes V2 s v R), weight β V2 s) *
          (∑ s ∈ (edgeUniverse V1).powerset, weight β V1 s)) := by ring

private lemma noPercolation_mono (β : ℝ≥0) (h : NoPercolation true β) :
    NoPercolation false β := by
  intro v
  have hle :
      (⨅ R : ℕ, ⨆ n : ℕ, escapeProbability false β v R n) ≤
        ⨅ R : ℕ, ⨆ n : ℕ, escapeProbability true β v R n :=
    iInf_mono fun R => iSup_mono fun n => escapeProbability_mono β v R n
  rw [h v] at hle
  exact nonpos_iff_eq_zero.mp hle

end OMA.Proof_arxiv_2512_17451_R1_H1

theorem OMA.solution : OMA.R_arxiv_2512_17451_R1.H1 := by
  refine sSup_le_sSup ?_
  rintro b ⟨β, rfl, h⟩
  exact ⟨β, rfl, OMA.Proof_arxiv_2512_17451_R1_H1.noPercolation_mono β h⟩
