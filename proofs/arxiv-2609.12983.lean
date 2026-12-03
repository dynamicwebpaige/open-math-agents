-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2609_12983

open scoped BigOperators
open OMA.S_arxiv_2609_12983

namespace TamariRowmotion

/-! ### Section 1: General lattice, label, rowmotion, and orbit helpers -/

lemma covers_iff_of_order {L α : Type} [Lattice L] [PartialOrder α]
    (e : L ≃ α) (he : ∀ a b : L, a ≤ b ↔ e a ≤ e b) (a b : L) :
    Covers a b ↔ (e a < e b ∧ ∀ z : α, e a < z → ¬ z < e b) := by
  have hlt : ∀ x y : L, x < y ↔ e x < e y := by
    intro x y
    simp only [lt_iff_le_not_ge, he]
  constructor
  · rintro ⟨hab, hcov⟩
    refine ⟨(hlt a b).mp hab, fun z haz hzb => ?_⟩
    have h1 : a < e.symm z := (hlt a (e.symm z)).mpr (by simpa using haz)
    have h2 : e.symm z < b := (hlt (e.symm z) b).mpr (by simpa using hzb)
    exact hcov (e.symm z) h1 h2
  · rintro ⟨hab, hcov⟩
    refine ⟨(hlt a b).mpr hab, fun z haz hzb => ?_⟩
    exact hcov (e z) ((hlt a z).mp haz) ((hlt z b).mp hzb)

lemma sup_eq_of_covers {L : Type} [Lattice L] {a b z : L} (hc : Covers a b) :
    z ⊔ a = b ↔ (z ≤ b ∧ ¬ z ≤ a) := by
  constructor
  · intro h
    refine ⟨h ▸ le_sup_left, fun hza => ?_⟩
    have : z ⊔ a = a := sup_eq_right.mpr hza
    rw [this] at h
    exact hc.1.ne h
  · rintro ⟨hzb, hza⟩
    have hle : z ⊔ a ≤ b := sup_le hzb hc.1.le
    have hne : a ≠ z ⊔ a := fun h => hza (h ▸ le_sup_left)
    have hlt : a < z ⊔ a := lt_of_le_of_ne le_sup_right hne
    rcases lt_or_eq_of_le hle with hlt' | heq
    · exact (hc.2 (z ⊔ a) hlt hlt').elim
    · exact heq

lemma label_iff_of_order {L α : Type} [Lattice L] [PartialOrder α]
    (e : L ≃ α) (he : ∀ a b : L, a ≤ b ↔ e a ≤ e b) (a b j : L) :
    Label a b j ↔
      (e a < e b ∧ ∀ z : α, e a < z → ¬ z < e b) ∧
      (e j ≤ e b ∧ ¬ e j ≤ e a ∧ ∀ z : α, z ≤ e b → ¬ z ≤ e a → e j ≤ z) := by
  unfold Label
  constructor
  · rintro ⟨hc, hj⟩
    refine ⟨(covers_iff_of_order e he a b).mp hc, ?_⟩
    have hmem : j ≤ b ∧ ¬ j ≤ a := (sup_eq_of_covers hc).mp hj.1
    refine ⟨(he j b).mp hmem.1, fun h => hmem.2 ((he j a).mpr h), fun z hzb hza => ?_⟩
    have hzmem : e.symm z ⊔ a = b := (sup_eq_of_covers hc).mpr
      ⟨(he _ b).mpr (by simpa using hzb), fun h => hza (by simpa using (he _ a).mp h)⟩
    have hjle : j ≤ e.symm z := hj.2 hzmem
    simpa using (he j (e.symm z)).mp hjle
  · rintro ⟨hc', hjb, hja, hmin⟩
    have hc : Covers a b := (covers_iff_of_order e he a b).mpr hc'
    refine ⟨hc, (sup_eq_of_covers hc).mpr ⟨(he j b).mpr hjb, fun h => hja ((he j a).mp h)⟩, ?_⟩
    intro z hz
    have hzm := (sup_eq_of_covers hc).mp hz
    exact (he j z).mpr (hmin (e z) ((he z b).mp hzm.1) (fun h => hzm.2 ((he z a).mpr h)))

lemma label_inj_right {L : Type} [Lattice L] {x y₁ y₂ j : L}
    (h₁ : Label x y₁ j) (h₂ : Label x y₂ j) : y₁ = y₂ := by
  rw [← h₁.2.1, ← h₂.2.1]

lemma label_inj_left {L : Type} [Lattice L] {x y₁ y₂ j : L}
    (h₁ : Label y₁ x j) (h₂ : Label y₂ x j) : y₁ = y₂ := by
  by_contra hne
  have hnotle : ¬ y₂ ≤ y₁ := fun hle =>
    h₂.1.2 y₁ (lt_of_le_of_ne hle (Ne.symm hne)) h₁.1.1
  have hsup : y₂ ⊔ y₁ = x := (sup_eq_of_covers h₁.1).mpr ⟨h₂.1.1.le, hnotle⟩
  have hjle : j ≤ y₂ := h₁.2.2 hsup
  exact ((sup_eq_of_covers h₂.1).mp h₂.2.1).2 hjle

lemma label_unique_j {L : Type} [Lattice L] {a b j₁ j₂ : L}
    (h₁ : Label a b j₁) (h₂ : Label a b j₂) : j₁ = j₂ :=
  le_antisymm (h₁.2.2 h₂.2.1) (h₂.2.2 h₁.2.1)

noncomputable def upDegree {L : Type} [Lattice L] (x : L) : ℕ :=
  {y : L | Covers x y}.ncard

lemma upDegree_eq_downDegree_row {L : Type} [Fintype L] [Lattice L]
    (r : Equiv.Perm L) (hr : IsRowmotion r)
    (hcov : ∀ a b : L, Covers a b → ∃ j : L, Label a b j) (x : L) :
    upDegree x = downDegree (r x) := by
  classical
  have h1 : {y : L | Covers x y}.ncard = {j : L | ∃ y : L, Label x y j}.ncard := by
    symm
    refine Set.ncard_congr (fun j hj => (hj : ∃ y : L, Label x y j).choose) ?_ ?_ ?_
    · intro j hj
      exact hj.choose_spec.1
    · intro j₁ j₂ hj₁ hj₂ heq
      have h1 := hj₁.choose_spec
      have h2 := hj₂.choose_spec
      rw [heq] at h1
      exact label_unique_j h1 h2
    · intro y hy
      obtain ⟨j, hj⟩ := hcov x y hy
      refine ⟨j, ⟨y, hj⟩, ?_⟩
      exact label_inj_right (Exists.choose_spec (⟨y, hj⟩ : ∃ y', Label x y' j)) hj
  have h2 : {y : L | Covers y (r x)}.ncard = {j : L | ∃ y : L, Label y (r x) j}.ncard := by
    symm
    refine Set.ncard_congr (fun j hj => (hj : ∃ y : L, Label y (r x) j).choose) ?_ ?_ ?_
    · intro j hj
      exact hj.choose_spec.1
    · intro j₁ j₂ hj₁ hj₂ heq
      have h1 := hj₁.choose_spec
      have h2 := hj₂.choose_spec
      rw [heq] at h1
      exact label_unique_j h1 h2
    · intro y hy
      obtain ⟨j, hj⟩ := hcov y (r x) hy
      refine ⟨j, ⟨y, hj⟩, ?_⟩
      exact label_inj_left (Exists.choose_spec (⟨y, hj⟩ : ∃ y', Label y' (r x) j)) hj
  have hset : {j : L | ∃ y : L, Label x y j} = {j : L | ∃ y : L, Label y (r x) j} := by
    ext j
    exact hr x j
  unfold upDegree downDegree
  rw [h1, h2, hset]

lemma orbit_image_self {α : Type} [Fintype α] [DecidableEq α] (r : Equiv.Perm α) (x : α) :
    (orbit r x).image r = orbit r x := by
  classical
  have hsub : (orbit r x).image r ⊆ orbit r x := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rcases hz with ⟨k, rfl⟩
    exact ⟨k + 1, Function.iterate_succ_apply' r k x⟩
  have hcard : ((orbit r x).image r).card = (orbit r x).card :=
    Finset.card_image_of_injective _ r.injective
  exact Finset.eq_of_subset_of_card_le hsub hcard.ge

lemma orbit_sum_comp_row {α : Type} [Fintype α] (r : Equiv.Perm α) (g : α → ℕ) (x : α) :
    (∑ y ∈ orbit r x, g (r y)) = ∑ y ∈ orbit r x, g y := by
  classical
  conv_rhs => rw [← orbit_image_self r x]
  rw [Finset.sum_image (fun a _ b _ h => r.injective h)]

lemma orbit_sum_downDegree_eq_upDegree {L : Type} [Fintype L] [Lattice L]
    (r : Equiv.Perm L) (hr : IsRowmotion r)
    (hcov : ∀ a b : L, Covers a b → ∃ j : L, Label a b j) (x : L) :
    (∑ y ∈ orbit r x, downDegree y) = ∑ y ∈ orbit r x, upDegree y := by
  rw [← orbit_sum_comp_row r downDegree x]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact (upDegree_eq_downDegree_row r hr hcov y).symm

lemma orbit_image_equiv {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (r₁ : Equiv.Perm α) (r₂ : Equiv.Perm β) (f : α ≃ β)
    (hf : ∀ x, f (r₁ x) = r₂ (f x)) (x : α) :
    (orbit r₁ x).image f = orbit r₂ (f x) := by
  classical
  have hiter : ∀ k : ℕ, f ((r₁^[k]) x) = (r₂^[k]) (f x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]
  ext z
  simp only [Finset.mem_image, orbit, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, (hiter k).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(r₁^[k]) x, ⟨k, rfl⟩, hiter k⟩

lemma orbit_sum_trans {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (r₁ : Equiv.Perm α) (r₂ : Equiv.Perm β)
    (s₁ : α → ℕ) (s₂ : β → ℕ) (s₃ : γ → ℕ)
    (f : α ≃ β) (g : β ≃ γ)
    (hf : ∀ x, f (r₁ x) = r₂ (f x))
    (hsf : ∀ x, (∑ y ∈ orbit r₁ x, s₁ y) = ∑ y ∈ orbit r₁ x, s₂ (f y))
    (hsg : ∀ y, (∑ z ∈ orbit r₂ y, s₂ z) = ∑ z ∈ orbit r₂ y, s₃ (g z))
    (x : α) :
    (∑ y ∈ orbit r₁ x, s₁ y) = ∑ y ∈ orbit r₁ x, s₃ (g (f y)) := by
  classical
  rw [hsf x]
  have h1 : (∑ y ∈ orbit r₁ x, s₂ (f y)) = ∑ z ∈ orbit r₂ (f x), s₂ z := by
    rw [← orbit_image_equiv r₁ r₂ f hf x, Finset.sum_image (fun a _ b _ h => f.injective h)]
  have h2 : (∑ y ∈ orbit r₁ x, s₃ (g (f y))) = ∑ z ∈ orbit r₂ (f x), s₃ (g z) := by
    rw [← orbit_image_equiv r₁ r₂ f hf x, Finset.sum_image (fun a _ b _ h => f.injective h)]
  rw [h1, h2, hsg (f x)]

lemma orbit_sum_symm {α β : Type} [Fintype α] [Fintype β]
    (r₁ : Equiv.Perm α) (r₂ : Equiv.Perm β) (s₁ : α → ℕ) (s₂ : β → ℕ)
    (f : α ≃ β) (hf : ∀ x, f (r₁ x) = r₂ (f x))
    (hsf : ∀ x, (∑ y ∈ orbit r₁ x, s₁ y) = ∑ y ∈ orbit r₁ x, s₂ (f y)) (z : β) :
    (∑ y ∈ orbit r₂ z, s₂ y) = ∑ y ∈ orbit r₂ z, s₁ (f.symm y) := by
  classical
  have himg := orbit_image_equiv r₁ r₂ f hf (f.symm z)
  rw [Equiv.apply_symm_apply] at himg
  rw [← himg, Finset.sum_image (fun a _ b _ h => f.injective h),
    Finset.sum_image (fun a _ b _ h => f.injective h)]
  simpa using (hsf (f.symm z)).symm

/-! ### Section 2: Dyck path counts and rotation equivalence -/

lemma northCount_nil : northCount [] = 0 := rfl

lemma northCount_cons_east (l : List Step) : northCount (Step.east :: l) = northCount l := by
  simp [northCount]

lemma northCount_cons_north (l : List Step) : northCount (Step.north :: l) = northCount l + 1 := by
  simp [northCount]

lemma northCount_append (u v : List Step) : northCount (u ++ v) = northCount u + northCount v := by
  simp [northCount, List.count_append]

lemma northCount_replicate_east (m : ℕ) : northCount (List.replicate m Step.east) = 0 := by
  simp [northCount, List.count_replicate]

lemma count_east_add_northCount (l : List Step) :
    l.count Step.east + northCount l = l.length := by
  induction l with
  | nil => simp [northCount]
  | cons s t ih =>
    cases s <;> simp [northCount] at ih ⊢ <;> omega

lemma eastAfter_append (u v : List Step) (i : ℕ) :
    eastAfter (u ++ v) i =
      eastAfter u i + if northCount u ≤ i then eastAfter v (i - northCount u) else 0 := by
  unfold eastAfter
  rw [List.length_append, Finset.range_add]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  · congr 1
    · congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hj, hget, hnc⟩
        refine ⟨hj, ?_, ?_⟩
        · rwa [List.getElem?_append_left hj] at hget
        · rwa [List.take_append_of_le_length hj.le] at hnc
      · rintro ⟨hj, hget, hnc⟩
        refine ⟨hj, ?_, ?_⟩
        · rwa [List.getElem?_append_left hj]
        · rwa [List.take_append_of_le_length hj.le]
    · by_cases hle : northCount u ≤ i
      · rw [if_pos hle]
        refine Finset.card_bij (fun j _ => j - u.length) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range,
            addLeftEmbedding_apply] at hj ⊢
          rcases hj with ⟨⟨k, hk, rfl⟩, hget, hnc⟩
          have h1 : (u ++ v)[u.length + k]? = v[k]? := by
            rw [List.getElem?_append_right (Nat.le_add_right _ _)]
            simp
          have h2 : (u ++ v).take (u.length + k) = u ++ v.take k := by
            rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
          rw [h1] at hget
          rw [h2, northCount_append] at hnc
          refine ⟨by omega, by simpa using hget, ?_⟩
          rw [Nat.add_sub_cancel_left]
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_filter, Finset.mem_map, addLeftEmbedding_apply] at hj₁ hj₂
          rcases hj₁.1 with ⟨k₁, _, rfl⟩
          rcases hj₂.1 with ⟨k₂, _, rfl⟩
          omega
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          refine ⟨u.length + k, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
          refine ⟨⟨k, hk.1, rfl⟩, ?_, ?_⟩
          · rw [List.getElem?_append_right (Nat.le_add_right _ _)]
            simpa using hk.2.1
          · rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, northCount_append, hk.2.2]
            omega
      · rw [if_neg hle]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j hj
        simp only [Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply] at hj
        rcases hj with ⟨k, _, rfl⟩
        intro h
        have h2 : (u ++ v).take (u.length + k) = u ++ v.take k := by
          rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
        rw [h2, northCount_append] at h
        omega
  · rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map,
      addLeftEmbedding_apply] at hj₁ hj₂
    rcases hj₂.1 with ⟨k, _, rfl⟩
    omega

lemma eastAfter_nil (i : ℕ) : eastAfter [] i = 0 := by
  simp [eastAfter]

lemma eastAfter_singleton_east (i : ℕ) :
    eastAfter [Step.east] i = if i = 0 then 1 else 0 := by
  unfold eastAfter
  by_cases h : i = 0
  · subst h; decide
  · simp [h, northCount, Ne.symm h]

lemma eastAfter_singleton_north (i : ℕ) : eastAfter [Step.north] i = 0 := by
  simp [eastAfter]

lemma eastAfter_replicate_east (m i : ℕ) :
    eastAfter (List.replicate m Step.east) i = if i = 0 then m else 0 := by
  induction m with
  | zero => simp [eastAfter_nil]
  | succ m ih =>
    rw [List.replicate_succ', eastAfter_append, ih, northCount_replicate_east,
      eastAfter_singleton_east]
    by_cases h : i = 0 <;> simp [h]

lemma eastAfter_eq_zero_of_gt {l : List Step} {i : ℕ} (hi : northCount l < i) :
    eastAfter l i = 0 := by
  unfold eastAfter
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj
  simp only [Finset.mem_range] at hj
  intro h
  have hle : northCount (l.take j) ≤ northCount l := by
    have : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
    conv_rhs => rw [this]
    rw [northCount_append]
    omega
  omega

lemma sum_eastAfter (l : List Step) :
    (∑ i ∈ Finset.range (northCount l + 1), eastAfter l i) = l.count Step.east := by
  induction l using List.reverseRecOn with
  | nil => simp [northCount, eastAfter_nil]
  | append_singleton u s ih =>
    cases s with
    | east =>
      rw [northCount_append, show northCount [Step.east] = 0 from rfl, add_zero]
      simp_rw [eastAfter_append, eastAfter_singleton_east]
      rw [Finset.sum_add_distrib, ih, List.count_append]
      have h1 : (∑ i ∈ Finset.range (northCount u + 1),
          if northCount u ≤ i then if i - northCount u = 0 then 1 else 0 else 0) = 1 := by
        rw [Finset.sum_eq_single (northCount u)]
        · simp
        · intro b hb hne
          simp only [Finset.mem_range] at hb
          by_cases hle : northCount u ≤ b
          · simp [hle]; omega
          · simp [hle]
        · simp
      rw [h1]
      simp
    | north =>
      rw [northCount_append, show northCount [Step.north] = 1 from rfl]
      rw [Finset.sum_range_succ, eastAfter_append, eastAfter_singleton_north,
        eastAfter_eq_zero_of_gt (Nat.lt_succ_self _)]
      simp only [ite_self, add_zero]
      have : (∑ i ∈ Finset.range (northCount u + 1), eastAfter (u ++ [Step.north]) i) =
          ∑ i ∈ Finset.range (northCount u + 1), eastAfter u i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [eastAfter_append, eastAfter_singleton_north]
        simp
      rw [this, ih, List.count_append]
      simp

def pathOfCounts : (n : ℕ) → (Fin (n + 1) → ℕ) → List Step
  | 0, c => List.replicate (c 0) Step.east
  | n + 1, c =>
    pathOfCounts n (fun i => c i.castSucc) ++ [Step.north] ++
      List.replicate (c (Fin.last (n + 1))) Step.east

lemma northCount_pathOfCounts (n : ℕ) (c : Fin (n + 1) → ℕ) :
    northCount (pathOfCounts n c) = n := by
  induction n with
  | zero => simp [pathOfCounts, northCount_replicate_east]
  | succ n ih =>
    rw [pathOfCounts, northCount_append, northCount_append, ih, northCount_replicate_east]
    rfl

lemma eastAfter_pathOfCounts (n : ℕ) (c : Fin (n + 1) → ℕ) (i : ℕ) :
    eastAfter (pathOfCounts n c) i = if h : i ≤ n then c ⟨i, by omega⟩ else 0 := by
  induction n with
  | zero =>
    simp only [pathOfCounts, eastAfter_replicate_east, Nat.le_zero]
    by_cases h : i = 0 <;> simp [h]
  | succ n ih =>
    simp only [pathOfCounts]
    rw [eastAfter_append, eastAfter_append, eastAfter_singleton_north,
      northCount_append, northCount_pathOfCounts, show northCount [Step.north] = 1 from rfl,
      eastAfter_replicate_east, ih]
    by_cases hle : i ≤ n
    · have hle' : i ≤ n + 1 := by omega
      have hnot : ¬ n + 1 ≤ i := by omega
      simp [hle, hle', hnot]
    · by_cases heq : i = n + 1
      · subst heq
        simp only [Nat.not_succ_le_self, ↓reduceDIte, le_refl, ↓reduceIte,
          Nat.sub_self, ite_self, zero_add]
        rfl
      · have hnot1 : ¬ i ≤ n + 1 := by omega
        have hsub : i - (n + 1) ≠ 0 := by omega
        simp [hle, hnot1, hsub]

lemma pathOfCounts_length (n : ℕ) (c : Fin (n + 1) → ℕ) :
    (pathOfCounts n c).length = n + ∑ i : Fin (n + 1), c i := by
  have h1 := count_east_add_northCount (pathOfCounts n c)
  rw [northCount_pathOfCounts, ← sum_eastAfter, northCount_pathOfCounts] at h1
  have h2 : (∑ i ∈ Finset.range (n + 1), eastAfter (pathOfCounts n c) i) =
      ∑ i : Fin (n + 1), c i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => eastAfter (pathOfCounts n c) i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eastAfter_pathOfCounts]
    simp [Nat.le_of_lt_succ i.isLt]
  omega

lemma pathOfCounts_eq_of_eq {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (c₁ : Fin (n₁ + 1) → ℕ) (c₂ : Fin (n₂ + 1) → ℕ)
    (hc : ∀ i (hi₁ : i < n₁ + 1) (hi₂ : i < n₂ + 1), c₁ ⟨i, hi₁⟩ = c₂ ⟨i, hi₂⟩) :
    pathOfCounts n₁ c₁ = pathOfCounts n₂ c₂ := by
  subst hn
  congr 1
  funext i
  exact hc i.1 i.2 i.2

lemma eq_pathOfCounts (l : List Step) :
    l = pathOfCounts (northCount l) (fun i => eastAfter l i.1) := by
  induction l using List.reverseRecOn with
  | nil =>
    simp [northCount, pathOfCounts, eastAfter_nil]
  | append_singleton u s ih =>
    cases s with
    | east =>
      have hnc : northCount (u ++ [Step.east]) = northCount u := by
        simp [northCount]
      have hrec : ∀ (m : ℕ) (c₁ c₂ : Fin (m + 1) → ℕ),
          (∀ i : Fin m, c₁ i.castSucc = c₂ i.castSucc) →
          c₁ (Fin.last m) = c₂ (Fin.last m) + 1 →
          pathOfCounts m c₁ = pathOfCounts m c₂ ++ [Step.east] := by
        intro m c₁ c₂ hcast hlast
        cases m with
        | zero =>
          simp only [pathOfCounts]
          have : c₁ 0 = c₂ 0 + 1 := hlast
          rw [this, List.replicate_succ']
        | succ m =>
          simp only [pathOfCounts]
          have hf : (fun i : Fin (m + 1) => c₁ i.castSucc) = (fun i => c₂ i.castSucc) :=
            funext fun i => hcast i
          rw [hf, hlast, List.replicate_succ']
          simp [List.append_assoc]
      conv_lhs => rw [ih]
      symm
      rw [hnc]
      refine hrec (northCount u) _ _ ?_ ?_
      · intro i
        simp only [Fin.val_castSucc]
        rw [eastAfter_append, eastAfter_singleton_east]
        have : ¬ northCount u ≤ i.1 := by omega
        simp [this]
      · simp only [Fin.val_last]
        rw [eastAfter_append, eastAfter_singleton_east]
        simp
    | north =>
      have hnc : northCount (u ++ [Step.north]) = northCount u + 1 := by
        simp [northCount]
      conv_lhs => rw [ih]
      symm
      rw [hnc]
      simp only [pathOfCounts]
      have hlast : eastAfter (u ++ [Step.north]) (northCount u + 1) = 0 := by
        rw [eastAfter_append, eastAfter_singleton_north, eastAfter_eq_zero_of_gt (Nat.lt_succ_self _)]
        simp
      rw [Fin.val_last, hlast, List.replicate_zero, List.append_nil]
      congr 2
      funext i
      simp only [Fin.val_castSucc]
      rw [eastAfter_append, eastAfter_singleton_north]
      simp

lemma pathOfCounts_take_northCount (n : ℕ) (c : Fin (n + 1) → ℕ) (j r : ℕ) (hr : r < n) :
    r < northCount ((pathOfCounts n c).take j) ↔
      r + (∑ i ∈ Finset.range (r + 1), eastAfter (pathOfCounts n c) i) < j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    simp only [pathOfCounts]
    set p := pathOfCounts n (fun i => c i.castSucc)
    have hpnc : northCount p = n := northCount_pathOfCounts n _
    have hplen : p.length = n + ∑ i : Fin (n + 1), c i.castSucc := pathOfCounts_length n _
    have heq_sum : ∀ m ≤ n,
        (∑ i ∈ Finset.range (m + 1),
          eastAfter (p ++ [Step.north] ++ List.replicate (c (Fin.last (n + 1))) Step.east) i) =
        ∑ i ∈ Finset.range (m + 1), eastAfter p i := by
      intro m hm
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [eastAfter_append, eastAfter_append, eastAfter_singleton_north,
        northCount_append, hpnc, show northCount [Step.north] = 1 from rfl,
        eastAfter_replicate_east]
      have : ¬ n + 1 ≤ i := by omega
      simp [this]
    have hplen' : p.length = n + ∑ i ∈ Finset.range (n + 1), eastAfter p i := by
      rw [hplen]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun i => eastAfter p i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eastAfter_pathOfCounts]
      simp [Nat.le_of_lt_succ i.isLt]
    by_cases hlt : r < n
    · rw [heq_sum r (by omega)]
      by_cases hj : j ≤ p.length
      · rw [List.append_assoc, List.take_append_of_le_length hj]
        exact ih (fun i => c i.castSucc) j hlt
      · push Not at hj
        have h1 : r < northCount ((p ++ [Step.north] ++
            List.replicate (c (Fin.last (n + 1))) Step.east).take j) := by
          rw [List.append_assoc, List.take_append, List.take_of_length_le hj.le,
            northCount_append, hpnc]
          omega
        have h2 : r + ∑ i ∈ Finset.range (r + 1), eastAfter p i < j := by
          have hsub : ∑ i ∈ Finset.range (r + 1), eastAfter p i ≤
              ∑ i ∈ Finset.range (n + 1), eastAfter p i :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
          omega
        exact iff_of_true h1 h2
    · obtain rfl : r = n := by omega
      rw [heq_sum r le_rfl, ← hplen']
      rw [List.append_assoc, List.take_append]
      by_cases hj : j ≤ p.length
      · have h0 : j - p.length = 0 := by omega
        rw [h0, List.take_zero, List.append_nil]
        have hle : northCount (p.take j) ≤ northCount p := by
          have := List.take_append_drop j p
          conv_rhs => rw [← this]
          rw [northCount_append]; omega
        rw [hpnc] at hle
        exact iff_of_false (by omega) (by omega)
      · push Not at hj
        rw [List.take_of_length_le hj.le, northCount_append, hpnc]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - p.length ≠ 0)
        rw [hk]
        simp [northCount, hj]

lemma dyck_prefix_iff {w p : List Step} (hnc : northCount p = northCount w) :
    (∀ j : ℕ, northCount (w.take j) ≤ northCount (p.take j)) ↔
      ∀ r < northCount w,
        (∑ i ∈ Finset.range (r + 1), eastAfter p i) ≤
          ∑ i ∈ Finset.range (r + 1), eastAfter w i := by
  have hw := eq_pathOfCounts w
  have hp := eq_pathOfCounts p
  have hchar_w : ∀ j r, r < northCount w →
      (r < northCount (w.take j) ↔ r + ∑ i ∈ Finset.range (r + 1), eastAfter w i < j) := by
    intro j r hr
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    exact pathOfCounts_take_northCount _ _ j r hr
  have hchar_p : ∀ j r, r < northCount w →
      (r < northCount (p.take j) ↔ r + ∑ i ∈ Finset.range (r + 1), eastAfter p i < j) := by
    intro j r hr
    conv_lhs => rw [hp]
    conv_rhs => rw [hp]
    exact pathOfCounts_take_northCount _ _ j r (hnc.symm ▸ hr)
  constructor
  · intro h r hr
    have h1 := h (r + ∑ i ∈ Finset.range (r + 1), eastAfter w i + 1)
    have hlt_w : r < northCount (w.take (r + ∑ i ∈ Finset.range (r + 1), eastAfter w i + 1)) :=
      (hchar_w _ r hr).mpr (Nat.lt_succ_self _)
    have hlt_p := (hchar_p _ r hr).mp (lt_of_lt_of_le hlt_w h1)
    omega
  · intro h j
    by_contra hlt
    push Not at hlt
    set r := northCount (p.take j)
    have hr_le : northCount (w.take j) ≤ northCount w := by
      have : w = w.take j ++ w.drop j := (List.take_append_drop j w).symm
      conv_rhs => rw [this]
      rw [northCount_append]; omega
    have hr : r < northCount w := by omega
    have hw_lt : r + ∑ i ∈ Finset.range (r + 1), eastAfter w i < j := (hchar_w j r hr).mp hlt
    have hp_lt : r + ∑ i ∈ Finset.range (r + 1), eastAfter p i < j := by
      have := h r hr; omega
    have := (hchar_p j r hr).mpr hp_lt
    omega

lemma eastAfter_last_le_of_dyck {w : List Step} (p : Dyck w) :
    eastAfter w (northCount w) ≤ eastAfter (List.ofFn p.1) (northCount w) := by
  have hnc : northCount (List.ofFn p.1) = northCount w := p.2.1
  have hlen : (List.ofFn p.1).length = w.length := List.length_ofFn
  have heast_eq : (List.ofFn p.1).count Step.east = w.count Step.east := by
    have h1 := count_east_add_northCount (List.ofFn p.1)
    have h2 := count_east_add_northCount w
    omega
  have hsum_p := sum_eastAfter (List.ofFn p.1)
  have hsum_w := sum_eastAfter w
  rw [hnc, Finset.sum_range_succ] at hsum_p
  rw [Finset.sum_range_succ] at hsum_w
  by_cases h0 : northCount w = 0
  · have h0p : ∑ x ∈ Finset.range (northCount w), eastAfter (List.ofFn p.1) x = 0 := by
      simp [h0]
    have h0w : ∑ x ∈ Finset.range (northCount w), eastAfter w x = 0 := by
      simp [h0]
    omega
  · have hpref := (dyck_prefix_iff hnc).mp p.2.2 (northCount w - 1) (by omega)
    rw [show northCount w - 1 + 1 = northCount w from by omega] at hpref
    omega

/-- Safe lookup of a `Fin (n + 1) → ℕ` vector at any natural index. -/
def valAt {n : ℕ} (c : Fin (n + 1) → ℕ) (i : ℕ) : ℕ :=
  if h : i ≤ n then c ⟨i, Nat.lt_succ_of_le h⟩ else 0

lemma valAt_of_le {n : ℕ} (c : Fin (n + 1) → ℕ) {i : ℕ} (hi : i ≤ n) :
    valAt c i = c ⟨i, Nat.lt_succ_of_le hi⟩ := dif_pos hi

/-- Normalized east-step counts of a `Dyck w` path: `c y = eastAfter p y` for `y < n`,
and `c n = eastAfter p n - eastAfter w n`. -/
def DyckCount (w : List Step) :=
  {c : Fin (northCount w + 1) → ℕ //
    (∑ i : Fin (northCount w + 1), c i) = ∑ i ∈ Finset.range (northCount w), eastAfter w i ∧
    ∀ r < northCount w,
      (∑ i ∈ Finset.range (r + 1), valAt c i) ≤
        ∑ i ∈ Finset.range (r + 1), eastAfter w i}

def dyckToCount (w : List Step) (p : Dyck w) : DyckCount w :=
  ⟨fun i => if i.1 < northCount w then eastAfter (List.ofFn p.1) i.1
            else eastAfter (List.ofFn p.1) i.1 - eastAfter w (northCount w), by
    have hnc : northCount (List.ofFn p.1) = northCount w := p.2.1
    have hlen : (List.ofFn p.1).length = w.length := List.length_ofFn
    have heast_eq : (List.ofFn p.1).count Step.east = w.count Step.east := by
      have h1 := count_east_add_northCount (List.ofFn p.1)
      have h2 := count_east_add_northCount w
      omega
    have hsum_p := sum_eastAfter (List.ofFn p.1)
    have hsum_w := sum_eastAfter w
    rw [hnc] at hsum_p
    have hpref := (dyck_prefix_iff hnc).mp p.2.2
    have hlast_le := eastAfter_last_le_of_dyck p
    constructor
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false]
      rw [Fin.sum_univ_eq_sum_range (fun i => eastAfter (List.ofFn p.1) i)]
      rw [Finset.sum_range_succ] at hsum_p hsum_w
      omega
    · intro r hr
      have : (∑ i ∈ Finset.range (r + 1),
          valAt (fun j : Fin (northCount w + 1) =>
            if j.1 < northCount w then eastAfter (List.ofFn p.1) j.1
            else eastAfter (List.ofFn p.1) j.1 - eastAfter w (northCount w)) i) =
          ∑ i ∈ Finset.range (r + 1), eastAfter (List.ofFn p.1) i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_range] at hi
        rw [valAt_of_le _ (by omega)]
        simp [show i < northCount w by omega]
      rw [this]
      exact hpref r hr⟩

def countToDyck (w : List Step) (c : DyckCount w) : Dyck w :=
  let c' : Fin (northCount w + 1) → ℕ := fun i =>
    if i.1 < northCount w then c.1 i else c.1 i + eastAfter w (northCount w)
  let l := pathOfCounts (northCount w) c'
  have hl_len : l.length = w.length := by
    have h1 := pathOfCounts_length (northCount w) c'
    have h2 := count_east_add_northCount w
    have h3 := sum_eastAfter w
    rw [Finset.sum_range_succ] at h3
    have hsum_c' : (∑ i : Fin (northCount w + 1), c' i) =
        (∑ i : Fin (northCount w + 1), c.1 i) + eastAfter w (northCount w) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [c', Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false]
      omega
    have hcsum := c.2.1
    dsimp only [l]
    omega
  ⟨fun idx => l[idx.1]'(hl_len.symm ▸ idx.2), by
    have hofFn : List.ofFn (fun idx : Fin w.length => l[idx.1]'(hl_len.symm ▸ idx.2)) = l := by
      apply List.ext_getElem
      · simp [hl_len]
      · intro i hi₁ hi₂
        simp
    rw [hofFn]
    have hnc : northCount l = northCount w := northCount_pathOfCounts _ _
    refine ⟨hnc, (dyck_prefix_iff hnc).mpr fun r hr => ?_⟩
    have : (∑ i ∈ Finset.range (r + 1), eastAfter l i) =
        ∑ i ∈ Finset.range (r + 1), valAt c.1 i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [eastAfter_pathOfCounts, valAt_of_le _ (by omega)]
      have hle : i ≤ northCount w := by omega
      have hlt : i < northCount w := by omega
      simp [c', hle, hlt]
    rw [this]
    exact c.2.2 r hr⟩

def dyckCountEquiv (w : List Step) : Dyck w ≃ DyckCount w where
  toFun := dyckToCount w
  invFun := countToDyck w
  left_inv p := by
    apply Subtype.ext
    have hofFn : List.ofFn (countToDyck w (dyckToCount w p)).1 = List.ofFn p.1 := by
      have hlen_eq : (pathOfCounts (northCount w) fun i =>
          if i.1 < northCount w then (dyckToCount w p).1 i
          else (dyckToCount w p).1 i + eastAfter w (northCount w)).length = w.length := by
        have h1 := pathOfCounts_length (northCount w) (fun i =>
          if i.1 < northCount w then (dyckToCount w p).1 i
          else (dyckToCount w p).1 i + eastAfter w (northCount w))
        have h2 := count_east_add_northCount w
        have h3 := sum_eastAfter w
        rw [Finset.sum_range_succ] at h3
        have hsum_c' : (∑ i : Fin (northCount w + 1),
            if i.1 < northCount w then (dyckToCount w p).1 i
            else (dyckToCount w p).1 i + eastAfter w (northCount w)) =
            (∑ i : Fin (northCount w + 1), (dyckToCount w p).1 i) + eastAfter w (northCount w) := by
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false]
          omega
        have := (dyckToCount w p).2.1
        omega
      have hlist : List.ofFn (countToDyck w (dyckToCount w p)).1 =
          pathOfCounts (northCount w) (fun i =>
            if i.1 < northCount w then (dyckToCount w p).1 i
            else (dyckToCount w p).1 i + eastAfter w (northCount w)) := by
        apply List.ext_getElem
        · simp [hlen_eq]
        · intro i _ _; simp [countToDyck]
      rw [hlist]
      conv_rhs => rw [eq_pathOfCounts (List.ofFn p.1)]
      have hlast_le := eastAfter_last_le_of_dyck p
      refine pathOfCounts_eq_of_eq p.2.1.symm _ _ fun i hi₁ hi₂ => ?_
      simp only [dyckToCount]
      by_cases hilt : i < northCount w
      · simp [hilt]
      · have hieq : i = northCount w := by omega
        simp only [hieq, lt_self_iff_false, ↓reduceIte]
        omega
    funext idx
    have := congrArg (fun l => l[idx.1]?) hofFn
    simpa using this
  right_inv c := by
    apply Subtype.ext
    funext i
    have hofFn : List.ofFn (countToDyck w c).1 =
        pathOfCounts (northCount w) (fun j =>
          if j.1 < northCount w then c.1 j else c.1 j + eastAfter w (northCount w)) := by
      apply List.ext_getElem
      · simp only [List.length_ofFn]
        have h1 := pathOfCounts_length (northCount w) (fun j =>
          if j.1 < northCount w then c.1 j else c.1 j + eastAfter w (northCount w))
        have h2 := count_east_add_northCount w
        have h3 := sum_eastAfter w
        rw [Finset.sum_range_succ] at h3
        have hsum_c' : (∑ j : Fin (northCount w + 1),
            if j.1 < northCount w then c.1 j else c.1 j + eastAfter w (northCount w)) =
            (∑ j : Fin (northCount w + 1), c.1 j) + eastAfter w (northCount w) := by
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false]
          omega
        have := c.2.1
        omega
      · intro j _ _; simp [countToDyck]
    change (if i.1 < northCount w then eastAfter (List.ofFn (countToDyck w c).1) i.1
            else eastAfter (List.ofFn (countToDyck w c).1) i.1 - eastAfter w (northCount w)) = c.1 i
    rw [hofFn, eastAfter_pathOfCounts]
    have hle : i.1 ≤ northCount w := Nat.le_of_lt_succ i.isLt
    by_cases hlt : i.1 < northCount w
    · simp [hle, hlt]
    · simp [hle, hlt]

/-! ### Altitude closed form and RotationCount equivalence -/

lemma foldl_altitude_aux (δ : ℕ → ℕ) (l : List Step) :
    l.foldl (fun (s : ℕ × ℤ) t =>
      match t with
      | .east => (s.1, s.2 - 1)
      | .north => (s.1 + 1, s.2 + (δ (s.1 + 1) : ℤ))) (0, 0) =
    (northCount l, (∑ i ∈ Finset.Icc 1 (northCount l), (δ i : ℤ)) - (l.count Step.east : ℤ)) := by
  induction l using List.reverseRecOn with
  | nil => simp [northCount]
  | append_singleton u s ih =>
    rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    cases s with
    | east =>
      simp only [northCount_append, show northCount [Step.east] = 0 from rfl, add_zero,
        List.count_append, List.count_cons_self, List.count_nil, Nat.cast_add, Nat.cast_one]
      ext
      · simp
      · simp; ring
    | north =>
      simp only [northCount_append, show northCount [Step.north] = 1 from rfl,
        List.count_append, List.count_cons_of_ne (by decide : Step.north ≠ Step.east),
        List.count_nil, add_zero]
      have hsum : (∑ i ∈ Finset.Icc 1 (northCount u + 1), (δ i : ℤ)) =
          (∑ i ∈ Finset.Icc 1 (northCount u), (δ i : ℤ)) + (δ (northCount u + 1) : ℤ) := by
        rw [show Finset.Icc 1 (northCount u + 1) =
            insert (northCount u + 1) (Finset.Icc 1 (northCount u)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        ring
      ext
      · simp
      · simp [hsum]; ring

lemma altitude_eq (δ : ℕ → ℕ) (l : List Step) :
    altitude δ l = (∑ i ∈ Finset.Icc 1 (northCount l), (δ i : ℤ)) - (l.count Step.east : ℤ) :=
  congrArg Prod.snd (foldl_altitude_aux δ l)

lemma altitude_append_sub (δ : ℕ → ℕ) (u v : List Step) :
    altitude δ (u ++ v) - altitude δ u =
      (∑ i ∈ Finset.Icc (northCount u + 1) (northCount u + northCount v), (δ i : ℤ)) -
        (v.count Step.east : ℤ) := by
  rw [altitude_eq, altitude_eq, northCount_append, List.count_append, Nat.cast_add]
  have hsplit : (∑ i ∈ Finset.Icc 1 (northCount u + northCount v), (δ i : ℤ)) =
      (∑ i ∈ Finset.Icc 1 (northCount u), (δ i : ℤ)) +
      (∑ i ∈ Finset.Icc (northCount u + 1) (northCount u + northCount v), (δ i : ℤ)) := by
    rw [← Finset.sum_union]
    · congr 1; ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hsplit]
  ring

lemma altitude_pos_along_seg (δ : ℕ → ℕ) (start seg : List Step)
    (hseg : ∃ b, seg = Step.north :: b)
    (hne : ∀ i : ℕ, 0 < i → i < seg.length → altitude δ (start ++ seg.take i) ≠ altitude δ start) :
    ∀ i : ℕ, 0 < i → i < seg.length → altitude δ start < altitude δ (start ++ seg.take i) := by
  intro i hi hlt
  induction i with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rcases hseg with ⟨b, rfl⟩
      have h1 : altitude δ (start ++ (Step.north :: b).take 1) - altitude δ start =
          (δ (northCount start + 1) : ℤ) := by
        rw [List.take_succ_cons, List.take_zero, altitude_append_sub]
        simp [northCount]
      have hne1 := hne 1 (by omega) hlt
      change altitude δ start < altitude δ (start ++ (Step.north :: b).take 1)
      omega
    | succ m =>
      have ih' := ih (by omega) (by omega)
      have hstep : altitude δ (start ++ seg.take (m + 1)) - 1 ≤
          altitude δ (start ++ seg.take (m + 2)) := by
        have htake : seg.take (m + 2) = seg.take (m + 1) ++ [seg[m + 1]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        rw [htake, ← List.append_assoc]
        have hsub := altitude_append_sub δ (start ++ seg.take (m + 1)) [seg[m + 1]'(by omega)]
        cases hs : seg[m + 1]'(by omega) with
        | east =>
          rw [hs] at hsub
          simp only [show northCount [Step.east] = 0 from rfl, add_zero,
            Finset.Icc_eq_empty (by omega : ¬ (northCount (start ++ seg.take (m + 1)) + 1 ≤
              northCount (start ++ seg.take (m + 1)))),
            Finset.sum_empty, List.count_cons_self, List.count_nil, zero_add, Nat.cast_one,
            zero_sub] at hsub
          omega
        | north =>
          rw [hs] at hsub
          simp only [show northCount [Step.north] = 1 from rfl, Finset.Icc_self,
            Finset.sum_singleton, List.count_cons_of_ne (by decide : Step.north ≠ Step.east),
            List.count_nil, Nat.cast_zero, sub_zero] at hsub
          omega
      have hne' := hne (m + 2) (by omega) hlt
      change altitude δ start < altitude δ (start ++ seg.take (m + 2))
      omega

def RotationCount (w : List Step) (δ : ℕ → ℕ) (c₁ c₂ : DyckCount w) : Prop :=
  ∃ y : ℕ, y < northCount w ∧
    0 < valAt c₁.1 y ∧
    ∃ y' : ℕ, y' ≤ northCount w ∧
      y < y' ∧
      (y' = northCount w ∨
        (∑ j ∈ Finset.Icc (y + 1) y', δ j) ≤
          ∑ j ∈ Finset.Icc (y + 1) y', valAt c₁.1 j) ∧
      (∀ r : ℕ, y < r → r < y' →
        (∑ j ∈ Finset.Icc (y + 1) r, valAt c₁.1 j) <
          ∑ j ∈ Finset.Icc (y + 1) r, δ j) ∧
      ∀ i : Fin (northCount w + 1),
        c₂.1 i =
          (if i.1 = y then c₁.1 i - 1
           else if i.1 = y' then c₁.1 i + 1
           else c₁.1 i)

lemma count_east_take_north (l : List Step) (r : ℕ) (hr : r < northCount l) :
    let pos := r + ∑ i ∈ Finset.range (r + 1), eastAfter l i
    pos < l.length ∧
    l[pos]? = some Step.north ∧
    northCount (l.take pos) = r ∧
    (l.take pos).count Step.east = ∑ i ∈ Finset.range (r + 1), eastAfter l i ∧
    ∀ i, eastAfter (l.take pos) i = if i ≤ r then eastAfter l i else 0 := by
  have hl := eq_pathOfCounts l
  set n := northCount l
  set c : Fin (n + 1) → ℕ := fun i => eastAfter l i.1
  have h1 : ∀ (m : ℕ) (f : Fin (m + 1) → ℕ) (r : ℕ) (_hr : r < m),
      (r + ∑ i ∈ Finset.range (r + 1), eastAfter (pathOfCounts m f) i) < (pathOfCounts m f).length ∧
      (pathOfCounts m f)[r + ∑ i ∈ Finset.range (r + 1), eastAfter (pathOfCounts m f) i]? =
        some Step.north ∧
      northCount ((pathOfCounts m f).take
        (r + ∑ i ∈ Finset.range (r + 1), eastAfter (pathOfCounts m f) i)) = r ∧
      ((pathOfCounts m f).take
        (r + ∑ i ∈ Finset.range (r + 1), eastAfter (pathOfCounts m f) i)).count Step.east =
        ∑ i ∈ Finset.range (r + 1), eastAfter (pathOfCounts m f) i ∧
      ∀ i, eastAfter ((pathOfCounts m f).take
        (r + ∑ i ∈ Finset.range (r + 1), eastAfter (pathOfCounts m f) i)) i =
        if i ≤ r then eastAfter (pathOfCounts m f) i else 0 := by
    intro m f
    induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr
      set p := pathOfCounts m (fun i => f i.castSucc)
      have hpnc : northCount p = m := northCount_pathOfCounts m _
      have hplen : p.length = m + ∑ i ∈ Finset.range (m + 1), eastAfter p i := by
        rw [pathOfCounts_length]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range (fun i => eastAfter p i)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [eastAfter_pathOfCounts]
        simp [Nat.le_of_lt_succ i.isLt]
      have hea_eq : ∀ i ≤ m,
          eastAfter (pathOfCounts (m + 1) f) i = eastAfter p i := by
        intro i hi
        change eastAfter (p ++ [Step.north] ++
          List.replicate (f (Fin.last (m + 1))) Step.east) i = eastAfter p i
        rw [eastAfter_append, eastAfter_append, eastAfter_singleton_north,
          northCount_append, hpnc, show northCount [Step.north] = 1 from rfl,
          eastAfter_replicate_east]
        have : ¬ m + 1 ≤ i := by omega
        simp [this]
      have hsum_eq : ∀ k ≤ m,
          (∑ i ∈ Finset.range (k + 1), eastAfter (pathOfCounts (m + 1) f) i) =
          ∑ i ∈ Finset.range (k + 1), eastAfter p i := by
        intro k hk
        refine Finset.sum_congr rfl fun i hi => hea_eq i (by simp only [Finset.mem_range] at hi; omega)
      by_cases hlt : r < m
      · obtain ⟨hpos, hget, hnc, hce, hea⟩ := ih (fun i => f i.castSucc) r hlt
        rw [hsum_eq r (by omega)]
        have hpos' : r + ∑ i ∈ Finset.range (r + 1), eastAfter p i < p.length := hpos
        have hle : r + ∑ i ∈ Finset.range (r + 1), eastAfter p i ≤ p.length := hpos'.le
        have hsplit : pathOfCounts (m + 1) f =
            p ++ ([Step.north] ++ List.replicate (f (Fin.last (m + 1))) Step.east) := by
          simp [pathOfCounts, p, List.append_assoc]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hsplit, List.length_append]; omega
        · rw [hsplit, List.getElem?_append_left hpos']; exact hget
        · rw [hsplit, List.take_append_of_le_length hle]; exact hnc
        · rw [hsplit, List.take_append_of_le_length hle]; exact hce
        · intro i
          rw [hsplit, List.take_append_of_le_length hle, hea i]
          by_cases hir : i ≤ r
          · rw [if_pos hir, if_pos hir, ← hsplit]
            exact (hea_eq i (by omega)).symm
          · simp [hir]
      · obtain rfl : r = m := by omega
        rw [hsum_eq r le_rfl, ← hplen]
        have hsplit : pathOfCounts (r + 1) f =
            p ++ ([Step.north] ++ List.replicate (f (Fin.last (r + 1))) Step.east) := by
          simp [pathOfCounts, p, List.append_assoc]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hsplit, List.length_append]; simp
        · rw [hsplit, List.getElem?_append_right le_rfl]; simp
        · rw [hsplit, List.take_append_of_le_length le_rfl, List.take_length]; exact hpnc
        · rw [hsplit, List.take_append_of_le_length le_rfl, List.take_length]
          have := sum_eastAfter p
          rw [hpnc] at this
          exact this.symm
        · intro i
          rw [hsplit, List.take_append_of_le_length le_rfl, List.take_length]
          by_cases hir : i ≤ r
          · rw [if_pos hir, ← hsplit]
            exact (hea_eq i hir).symm
          · rw [if_neg hir, eastAfter_eq_zero_of_gt (by omega)]
  dsimp only
  have := h1 n c r hr
  rwa [← hl] at this

lemma rotation_iff_rotationCount (w : List Step) (δ : ℕ → ℕ) (hδ : IsIncrement w δ)
    (p q : Dyck w) :
    Rotation δ (List.ofFn p.1) (List.ofFn q.1) ↔
      RotationCount w δ (dyckToCount w p) (dyckToCount w q) := by
  have hpnc : northCount (List.ofFn p.1) = northCount w := p.2.1
  have hqnc : northCount (List.ofFn q.1) = northCount w := q.2.1
  have hplen : (List.ofFn p.1).length = w.length := List.length_ofFn
  have hqlen : (List.ofFn q.1).length = w.length := List.length_ofFn
  have hpref := (dyck_prefix_iff hpnc).mp p.2.2
  have hsum_p := sum_eastAfter (List.ofFn p.1)
  have hsum_w := sum_eastAfter w
  rw [hpnc] at hsum_p
  have heast_eq : (List.ofFn p.1).count Step.east = w.count Step.east := by
    have h1 := count_east_add_northCount (List.ofFn p.1)
    have h2 := count_east_add_northCount w
    omega
  have hlast_le_p := eastAfter_last_le_of_dyck p
  have hlast_le_q := eastAfter_last_le_of_dyck q
  constructor
  · rintro ⟨a, b, c, hp_eq, hq_eq, halt_eq, halt_ne⟩
    set start := a ++ [Step.east]
    set seg := Step.north :: b
    set y := northCount a
    have hstart_nc : northCount start = y := by simp [start, northCount, y]
    have hseg_nc_pos : 0 < northCount seg := by simp [seg, northCount]
    set y' := y + northCount seg
    have hy'le : y' ≤ northCount w := by
      have : northCount (List.ofFn p.1) = y + northCount seg + northCount c := by
        rw [hp_eq, northCount_append, northCount_append, hstart_nc]
      omega
    have hy_lt : y < northCount w := by omega
    have hy_lt_y' : y < y' := by omega
    have hea_pl : ∀ i, eastAfter (List.ofFn p.1) i =
        eastAfter a i + (if y = i then 1 else 0) +
        (if y ≤ i then eastAfter seg (i - y) else 0) +
        (if y' ≤ i then eastAfter c (i - y') else 0) := by
      intro i
      rw [hp_eq, eastAfter_append, eastAfter_append, eastAfter_append,
        eastAfter_singleton_east, hstart_nc, northCount_append, hstart_nc]
      have h1 : (if northCount a ≤ i then if i - northCount a = 0 then 1 else 0 else 0) =
          if y = i then 1 else 0 := by
        by_cases h : y = i
        · simp [y, h]
        · by_cases hle : y ≤ i
          · simp [y, h, hle]; omega
          · simp [y, h, hle]
      rw [h1]
    have hea_ql : ∀ i, eastAfter (List.ofFn q.1) i =
        eastAfter a i + (if y ≤ i then eastAfter seg (i - y) else 0) +
        (if y' = i then 1 else 0) +
        (if y' ≤ i then eastAfter c (i - y') else 0) := by
      intro i
      rw [hq_eq, show Step.east :: c = [Step.east] ++ c from rfl,
        eastAfter_append, eastAfter_append, eastAfter_append,
        eastAfter_singleton_east, northCount_append, show northCount [Step.east] = 0 from rfl]
      change (eastAfter a i + if y ≤ i then eastAfter seg (i - y) else 0) +
          (if y' ≤ i then
            (if i - y' = 0 then 1 else 0) +
              if 0 ≤ i - y' then eastAfter c (i - y' - 0) else 0
          else 0) = _
      by_cases hle : y' ≤ i
      · by_cases heq : y' = i
        · simp [heq]; ring
        · have : i - y' ≠ 0 := by omega
          simp [hle, heq, this]
      · have hne : y' ≠ i := by omega
        simp [hle, hne]
    have hey_pos : 0 < eastAfter (List.ofFn p.1) y := by rw [hea_pl y]; simp
    have hseg_ea_zero : eastAfter seg 0 = 0 := by
      rw [show seg = [Step.north] ++ b from rfl, eastAfter_append, eastAfter_singleton_north]
      simp [northCount]
    have hseg_sum : (∑ j ∈ Finset.Icc (y + 1) y', eastAfter seg (j - y)) = seg.count Step.east := by
      rw [← sum_eastAfter seg]
      have h0 : ∑ i ∈ Finset.range (northCount seg + 1), eastAfter seg i =
          ∑ i ∈ Finset.Icc 1 (northCount seg), eastAfter seg i := by
        rw [show Finset.range (northCount seg + 1) =
            insert 0 (Finset.Icc 1 (northCount seg)) by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp), hseg_ea_zero, zero_add]
      rw [h0]
      refine Finset.sum_bij (fun j _ => j - y) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨y + k, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro j _; rfl
    have hseg_le_pl : ∀ j ∈ Finset.Icc (y + 1) y', eastAfter seg (j - y) ≤ eastAfter (List.ofFn p.1) j := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hyl : y ≤ j := by omega
      rw [hea_pl j, if_pos hyl]
      omega
    have halt_sub := altitude_append_sub δ start seg
    rw [halt_eq, sub_self, hstart_nc] at halt_sub
    have hseg_ce_eq : (∑ j ∈ Finset.Icc (y + 1) y', δ j) = seg.count Step.east := by
      change 0 = (∑ i ∈ Finset.Icc (y + 1) y', (δ i : ℤ)) - (seg.count Step.east : ℤ) at halt_sub
      have : (∑ j ∈ Finset.Icc (y + 1) y', (δ j : ℤ)) = (seg.count Step.east : ℤ) := by omega
      exact_mod_cast this
    refine ⟨y, hy_lt, ?_, y', hy'le, hy_lt_y', ?_, ?_, ?_⟩
    · rw [valAt_of_le _ (by omega)]
      simpa [dyckToCount, hy_lt] using hey_pos
    · by_cases hyn : y' = northCount w
      · exact Or.inl hyn
      · right
        rw [hseg_ce_eq, ← hseg_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjlt : j < northCount w := by simp only [Finset.mem_Icc] at hj; omega
        rw [valAt_of_le _ (by omega)]
        simp only [dyckToCount, hjlt, ↓reduceIte]
        exact hseg_le_pl j hj
    · intro r hry hry'
      have hpos_seg := altitude_pos_along_seg δ start seg ⟨b, rfl⟩ halt_ne
      have hr_lt_seg : r - y < northCount seg := by omega
      obtain ⟨hpos_lt, _, htake_nc, htake_ce, _⟩ := count_east_take_north seg (r - y) hr_lt_seg
      set pos := (r - y) + ∑ i ∈ Finset.range (r - y + 1), eastAfter seg i
      have hpos_pos : 0 < pos := by omega
      have halt_pos := hpos_seg pos hpos_pos hpos_lt
      have hsub_pos := altitude_append_sub δ start (seg.take pos)
      rw [hstart_nc, htake_nc, show y + (r - y) = r from by omega, htake_ce] at hsub_pos
      have hea_pl_eq_seg : ∀ j ∈ Finset.Icc (y + 1) r, eastAfter (List.ofFn p.1) j = eastAfter seg (j - y) := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        rw [hea_pl j]
        have ha0 : eastAfter a j = 0 := eastAfter_eq_zero_of_gt (by omega)
        have hne1 : ¬ y = j := by omega
        have hle1 : y ≤ j := by omega
        have hnot2 : ¬ y' ≤ j := by omega
        simp [ha0, hne1, hle1, hnot2]
      have hsum_eq : (∑ j ∈ Finset.Icc (y + 1) r, valAt (dyckToCount w p).1 j) =
          ∑ i ∈ Finset.range (r - y + 1), eastAfter seg i := by
        have h1 : (∑ j ∈ Finset.Icc (y + 1) r, valAt (dyckToCount w p).1 j) =
            ∑ j ∈ Finset.Icc (y + 1) r, eastAfter seg (j - y) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjlt : j < northCount w := by simp only [Finset.mem_Icc] at hj; omega
          rw [valAt_of_le _ (by omega)]
          simp only [dyckToCount, hjlt, ↓reduceIte]
          exact hea_pl_eq_seg j hj
        rw [h1]
        have h0 : ∑ i ∈ Finset.range (r - y + 1), eastAfter seg i =
            ∑ i ∈ Finset.Icc 1 (r - y), eastAfter seg i := by
          rw [show Finset.range (r - y + 1) = insert 0 (Finset.Icc 1 (r - y)) by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
          rw [Finset.sum_insert (by simp), hseg_ea_zero, zero_add]
        rw [h0]
        refine Finset.sum_bij (fun j _ => j - y) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨y + k, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro j _; rfl
      rw [hsum_eq]
      have : ((∑ i ∈ Finset.range (r - y + 1), eastAfter seg i : ℕ) : ℤ) <
          (∑ j ∈ Finset.Icc (y + 1) r, (δ j : ℤ)) := by omega
      exact_mod_cast this
    · intro i
      have hdiff : eastAfter (List.ofFn q.1) i.1 =
          (if i.1 = y then eastAfter (List.ofFn p.1) i.1 - 1
           else if i.1 = y' then eastAfter (List.ofFn p.1) i.1 + 1
           else eastAfter (List.ofFn p.1) i.1) := by
        rw [hea_pl i.1, hea_ql i.1]
        by_cases h1 : i.1 = y
        · have h3 : y' ≠ y := by omega
          simp [h1, h3]
          omega
        · by_cases h2 : i.1 = y'
          · have h3 : y ≠ y' := by omega
            have h4 : y' ≠ y := by omega
            simp [h2, h3, h4]
            omega
          · have h1' : y ≠ i.1 := Ne.symm h1
            have h2' : y' ≠ i.1 := Ne.symm h2
            simp [h1, h2, h1', h2']
      simp only [dyckToCount]
      by_cases hilt : i.1 < northCount w
      · simp only [hilt, ↓reduceIte]
        exact hdiff
      · have hieq : i.1 = northCount w := by omega
        have hney : i.1 ≠ y := by omega
        simp only [hilt, ↓reduceIte, hney]
        rw [hdiff]
        simp only [hney, ↓reduceIte]
        by_cases hy'eq : i.1 = y'
        · simp only [hy'eq, ↓reduceIte]
          have hnw : northCount w = y' := by omega
          have hlp : eastAfter w y' ≤ eastAfter (List.ofFn p.1) y' := by
            simpa only [hnw] using hlast_le_p
          have hweq : eastAfter w (northCount w) = eastAfter w y' := by rw [hnw]
          omega
        · simp [hy'eq]
  · -- Backward direction: RotationCount -> Rotation!
    rintro ⟨y, hy_lt, hey_pos, y', hy'le, hy_lt_y', hreach, hmin, hq_cnt⟩
    have hey_pl : 0 < eastAfter (List.ofFn p.1) y := by
      rw [valAt_of_le _ (by omega)] at hey_pos
      simpa [dyckToCount, hy_lt] using hey_pos
    obtain ⟨hpos_y_lt, hget_y, hnc_y, _, hea_take_y⟩ :=
      count_east_take_north (List.ofFn p.1) y (hpnc.symm ▸ hy_lt)
    set pos_y := y + ∑ i ∈ Finset.range (y + 1), eastAfter (List.ofFn p.1) i
    have hpos_y_pos : 0 < pos_y := by
      have : eastAfter (List.ofFn p.1) y ≤ ∑ i ∈ Finset.range (y + 1), eastAfter (List.ofFn p.1) i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self y))
      omega
    have hprev_east : (List.ofFn p.1)[pos_y - 1]'(by omega) = Step.east := by
      by_contra hne
      have hprev_n : (List.ofFn p.1)[pos_y - 1]'(by omega) = Step.north := by
        cases h : (List.ofFn p.1)[pos_y - 1]'(by omega)
        · exact (hne h).elim
        · rfl
      have htake_eq : (List.ofFn p.1).take pos_y = (List.ofFn p.1).take (pos_y - 1) ++ [Step.north] := by
        have := List.take_succ_eq_append_getElem (l := List.ofFn p.1) (i := pos_y - 1) (by omega)
        rw [show pos_y - 1 + 1 = pos_y from by omega, hprev_n] at this
        exact this
      have hnc_prev : northCount ((List.ofFn p.1).take (pos_y - 1)) < y := by
        have := hnc_y
        rw [htake_eq, northCount_append, show northCount [Step.north] = 1 from rfl] at this
        omega
      have hea_y0 : eastAfter ((List.ofFn p.1).take pos_y) y = 0 := by
        rw [htake_eq, eastAfter_append, eastAfter_singleton_north,
          eastAfter_eq_zero_of_gt hnc_prev]
        simp
      have := hea_take_y y
      simp only [le_refl, ↓reduceIte] at this
      omega
    set a := (List.ofFn p.1).take (pos_y - 1)
    set start := a ++ [Step.east]
    have hstart_eq : start = (List.ofFn p.1).take pos_y := by
      have := List.take_succ_eq_append_getElem (l := List.ofFn p.1) (i := pos_y - 1) (by omega)
      rw [show pos_y - 1 + 1 = pos_y from by omega, hprev_east] at this
      exact this.symm
    have hstart_nc : northCount start = y := hstart_eq ▸ hnc_y
    have ha_nc : northCount a = y := by
      have := hstart_nc
      simp only [start, northCount_append, show northCount [Step.east] = 0 from rfl, add_zero] at this
      exact this
    have hsum_reach_pl : (∑ j ∈ Finset.Icc (y + 1) y', δ j) ≤
        ∑ j ∈ Finset.Icc (y + 1) y', eastAfter (List.ofFn p.1) j := by
      rcases hreach with rfl | hle
      · have h1 : (∑ j ∈ Finset.Icc (y + 1) (northCount w), δ j) ≤
            ∑ j ∈ Finset.Icc (y + 1) (northCount w), eastAfter w j := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [Finset.mem_Icc] at hj
          exact hδ j (by omega) hj.2
        have hsplit_p : (∑ j ∈ Finset.range (northCount w + 1), eastAfter (List.ofFn p.1) j) =
            (∑ j ∈ Finset.range (y + 1), eastAfter (List.ofFn p.1) j) +
            ∑ j ∈ Finset.Icc (y + 1) (northCount w), eastAfter (List.ofFn p.1) j := by
          rw [← Finset.sum_union]
          · congr 1; ext x; simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_union]; omega
          · rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2; omega
        have hsplit_w : (∑ j ∈ Finset.range (northCount w + 1), eastAfter w j) =
            (∑ j ∈ Finset.range (y + 1), eastAfter w j) +
            ∑ j ∈ Finset.Icc (y + 1) (northCount w), eastAfter w j := by
          rw [← Finset.sum_union]
          · congr 1; ext x; simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_union]; omega
          · rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2; omega
        have hpy := hpref y hy_lt
        omega
      · refine le_trans hle (Finset.sum_le_sum fun j hj => ?_)
        simp only [Finset.mem_Icc] at hj
        rw [valAt_of_le _ (by omega)]
        simp only [dyckToCount]
        by_cases hjlt : j < northCount w <;> simp [hjlt]
    have hprev_sum_lt : y + 1 < y' →
        (∑ j ∈ Finset.Icc (y + 1) (y' - 1), eastAfter (List.ofFn p.1) j) <
          ∑ j ∈ Finset.Icc (y + 1) (y' - 1), δ j := by
      intro hlt
      have hm := hmin (y' - 1) (by omega) (by omega)
      have heq : (∑ j ∈ Finset.Icc (y + 1) (y' - 1), valAt (dyckToCount w p).1 j) =
          ∑ j ∈ Finset.Icc (y + 1) (y' - 1), eastAfter (List.ofFn p.1) j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_Icc] at hj
        rw [valAt_of_le _ (by omega)]
        simp [dyckToCount, show j < northCount w by omega]
      omega
    have hprev_sum_le : (∑ j ∈ Finset.Icc (y + 1) (y' - 1), eastAfter (List.ofFn p.1) j) ≤
        ∑ j ∈ Finset.Icc (y + 1) y', δ j := by
      by_cases h1 : y + 1 < y'
      · have := hprev_sum_lt h1
        have hsub : Finset.Icc (y + 1) (y' - 1) ⊆ Finset.Icc (y + 1) y' :=
          Finset.Icc_subset_Icc_right (by omega)
        have := Finset.sum_le_sum_of_subset (f := δ) hsub
        omega
      · rw [Finset.Icc_eq_empty (by omega)]
        simp
    set k := (∑ j ∈ Finset.Icc (y + 1) y', δ j) -
             ∑ j ∈ Finset.Icc (y + 1) (y' - 1), eastAfter (List.ofFn p.1) j
    have hk_le : k ≤ eastAfter (List.ofFn p.1) y' := by
      have hsplit : (∑ j ∈ Finset.Icc (y + 1) y', eastAfter (List.ofFn p.1) j) =
          (∑ j ∈ Finset.Icc (y + 1) (y' - 1), eastAfter (List.ofFn p.1) j) +
            eastAfter (List.ofFn p.1) y' := by
        rw [show Finset.Icc (y + 1) y' = insert y' (Finset.Icc (y + 1) (y' - 1)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        ring
      omega
    set end_pos := y' + (∑ i ∈ Finset.range y', eastAfter (List.ofFn p.1) i) + k
    have hpos_lt_end : pos_y < end_pos := by
      have hsub : Finset.range (y + 1) ⊆ Finset.range y' := Finset.range_mono (by omega)
      have := Finset.sum_le_sum_of_subset (f := eastAfter (List.ofFn p.1)) hsub
      omega
    have hend_le_len : end_pos ≤ (List.ofFn p.1).length := by
      have h1 := count_east_add_northCount (List.ofFn p.1)
      rw [hpnc, ← hsum_p] at h1
      have hsplit : (∑ i ∈ Finset.range (northCount w + 1), eastAfter (List.ofFn p.1) i) ≥
          (∑ i ∈ Finset.range y', eastAfter (List.ofFn p.1) i) + eastAfter (List.ofFn p.1) y' := by
        have hsub : insert y' (Finset.range y') ⊆ Finset.range (northCount w + 1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_range] at hx ⊢; omega
        have := Finset.sum_le_sum_of_subset (f := eastAfter (List.ofFn p.1)) hsub
        rw [Finset.sum_insert (by simp)] at this
        omega
      omega
    set seg := ((List.ofFn p.1).drop pos_y).take (end_pos - pos_y)
    set c := (List.ofFn p.1).drop end_pos
    have hp_split : List.ofFn p.1 = start ++ seg ++ c := by
      rw [hstart_eq]
      have h1 : (List.ofFn p.1).take pos_y ++ ((List.ofFn p.1).drop pos_y).take (end_pos - pos_y) =
          (List.ofFn p.1).take end_pos := by
        rw [← List.take_append_drop pos_y ((List.ofFn p.1).take end_pos)]
        rw [List.take_take, Nat.min_eq_left hpos_lt_end.le, List.drop_take]
      rw [h1, List.take_append_drop]
    have hseg_head : seg ≠ [] ∧ seg[0]? = some Step.north := by
      have hlen : seg.length = end_pos - pos_y := by
        simp only [seg, List.length_take, List.length_drop]
        omega
      refine ⟨by intro h; rw [h] at hlen; simp at hlen; omega, ?_⟩
      simp only [seg]
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, add_zero]
      exact hget_y
    obtain ⟨b, hb⟩ : ∃ b, seg = Step.north :: b := by
      cases hseg : seg with
      | nil => exact (hseg_head.1 hseg).elim
      | cons s t =>
        have h0 := hseg_head.2
        rw [hseg] at h0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
        exact ⟨t, by rw [h0]⟩
    have hnc_prefix : ∀ j, pos_y < j → j ≤ end_pos →
        y < northCount ((List.ofFn p.1).take j) ∧ northCount ((List.ofFn p.1).take j) ≤ y' := by
      intro j hj1 hj2
      constructor
      · have hchar := pathOfCounts_take_northCount (northCount (List.ofFn p.1))
            (fun i => eastAfter (List.ofFn p.1) i.1) j y (by omega)
        rw [← eq_pathOfCounts (List.ofFn p.1)] at hchar
        exact hchar.mpr hj1
      · by_cases hy'n : y' = northCount w
        · have : northCount ((List.ofFn p.1).take j) ≤ northCount (List.ofFn p.1) := by
            have := List.take_append_drop j (List.ofFn p.1)
            conv_rhs => rw [← this]
            rw [northCount_append]; omega
          omega
        · by_contra hgt
          push Not at hgt
          have hchar := pathOfCounts_take_northCount (northCount (List.ofFn p.1))
              (fun i => eastAfter (List.ofFn p.1) i.1) j y' (by omega)
          rw [← eq_pathOfCounts (List.ofFn p.1)] at hchar
          have hlt := hchar.mp hgt
          rw [Finset.sum_range_succ] at hlt
          omega
    have hnc_end : northCount ((List.ofFn p.1).take end_pos) = y' := by
      have hle := (hnc_prefix end_pos hpos_lt_end le_rfl).2
      have hge : y' ≤ northCount ((List.ofFn p.1).take end_pos) := by
        have hchar := pathOfCounts_take_northCount (northCount (List.ofFn p.1))
            (fun i => eastAfter (List.ofFn p.1) i.1) end_pos (y' - 1) (by omega)
        rw [← eq_pathOfCounts (List.ofFn p.1)] at hchar
        have hlt : y' - 1 + ∑ i ∈ Finset.range (y' - 1 + 1), eastAfter (List.ofFn p.1) i < end_pos := by
          rw [show y' - 1 + 1 = y' from by omega]
          omega
        have := hchar.mpr hlt
        omega
      omega
    have hstart_seg_eq : start ++ seg = (List.ofFn p.1).take end_pos := by
      rw [hstart_eq, ← List.take_append_drop pos_y ((List.ofFn p.1).take end_pos),
        List.take_take, Nat.min_eq_left hpos_lt_end.le, List.drop_take]
    have hseg_nc : northCount seg = y' - y := by
      have := hnc_end
      rw [← hstart_seg_eq, northCount_append, hstart_nc] at this
      omega
    have hseg_ce : seg.count Step.east = ∑ j ∈ Finset.Icc (y + 1) y', δ j := by
      have hlen_seg : seg.length = end_pos - pos_y := by
        simp only [seg, List.length_take, List.length_drop]; omega
      have hce_add := count_east_add_northCount seg
      have hsplit : (∑ i ∈ Finset.range y', eastAfter (List.ofFn p.1) i) =
          (∑ i ∈ Finset.range (y + 1), eastAfter (List.ofFn p.1) i) +
          ∑ j ∈ Finset.Icc (y + 1) (y' - 1), eastAfter (List.ofFn p.1) j := by
        rw [← Finset.sum_union]
        · congr 1; ext x; simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_union]; omega
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2; omega
      omega
    have hq_eq : List.ofFn q.1 = a ++ seg ++ (Step.east :: c) := by
      set q' := a ++ seg ++ (Step.east :: c)
      have hq'nc : northCount q' = northCount w := by
        have h1 : northCount (List.ofFn p.1) = northCount a + northCount seg + northCount c := by
          rw [hp_split, northCount_append, northCount_append, hstart_nc, ha_nc]
        simp only [q', northCount_append, northCount_cons_east]
        omega
      have hea_pl' : ∀ i, eastAfter (List.ofFn p.1) i =
          eastAfter a i + (if y = i then 1 else 0) +
          (if y ≤ i then eastAfter seg (i - y) else 0) +
          (if y' ≤ i then eastAfter c (i - y') else 0) := by
        intro i
        rw [hp_split, eastAfter_append, eastAfter_append, eastAfter_append,
          eastAfter_singleton_east, hstart_nc, northCount_append, hstart_nc, ha_nc,
          show y + northCount seg = y' from by omega]
        have h1 : (if y ≤ i then if i - y = 0 then 1 else 0 else 0) = if y = i then 1 else 0 := by
          by_cases h : y = i
          · simp [h]
          · by_cases hle : y ≤ i
            · simp [h, hle]; omega
            · simp [h, hle]
        rw [h1]
      have hea_q' : ∀ i, eastAfter q' i =
          eastAfter a i + (if y ≤ i then eastAfter seg (i - y) else 0) +
          (if y' = i then 1 else 0) +
          (if y' ≤ i then eastAfter c (i - y') else 0) := by
        intro i
        simp only [q']
        rw [show Step.east :: c = [Step.east] ++ c from rfl,
          eastAfter_append, eastAfter_append, eastAfter_append,
          eastAfter_singleton_east, northCount_append, ha_nc,
          show y + northCount seg = y' from by omega,
          show northCount [Step.east] = 0 from rfl]
        by_cases hle : y' ≤ i
        · by_cases heq : y' = i
          · simp [heq]; ring
          · have : i - y' ≠ 0 := by omega
            simp [hle, heq, this]
        · have hne : y' ≠ i := by omega
          simp [hle, hne]
      have hea_eq : ∀ i, eastAfter (List.ofFn q.1) i = eastAfter q' i := by
        intro i
        by_cases hle : i ≤ northCount w
        · have hqi := hq_cnt ⟨i, by omega⟩
          simp only [dyckToCount] at hqi
          have hdiff : eastAfter q' i =
              if i = y then eastAfter (List.ofFn p.1) i - 1
              else if i = y' then eastAfter (List.ofFn p.1) i + 1
              else eastAfter (List.ofFn p.1) i := by
            rw [hea_pl' i, hea_q' i]
            by_cases h1 : i = y
            · have h3 : y' ≠ y := by omega
              simp [h1, h3]
              omega
            · by_cases h2 : i = y'
              · have h3 : y ≠ y' := by omega
                have h4 : y' ≠ y := by omega
                simp [h2, h3, h4]
                omega
              · have h1' : y ≠ i := Ne.symm h1
                have h2' : y' ≠ i := Ne.symm h2
                simp [h1, h2, h1', h2']
          rw [hdiff]
          by_cases hilt : i < northCount w
          · simp only [hilt, ↓reduceIte] at hqi
            exact hqi
          · have hieq : i = northCount w := by omega
            have hney : i ≠ y := by omega
            simp only [hilt, ↓reduceIte, hney] at hqi ⊢
            subst hieq
            by_cases hy'eq : northCount w = y'
            · simp only [hy'eq, ↓reduceIte] at hqi ⊢
              have hlp : eastAfter w y' ≤ eastAfter (List.ofFn p.1) y' := by
                simpa only [hy'eq] using hlast_le_p
              have hlq : eastAfter w y' ≤ eastAfter (List.ofFn q.1) y' := by
                simpa only [hy'eq] using hlast_le_q
              omega
            · simp only [hy'eq, ↓reduceIte] at hqi ⊢
              omega
        · rw [eastAfter_eq_zero_of_gt (by omega), eastAfter_eq_zero_of_gt (by omega)]
      rw [eq_pathOfCounts (List.ofFn q.1), eq_pathOfCounts q']
      exact pathOfCounts_eq_of_eq (by omega) _ _ fun i _ _ => hea_eq i
    refine ⟨a, b, c, ?_, ?_, ?_, ?_⟩
    · simpa [start, hb] using hp_split
    · simpa [hb] using hq_eq
    · rw [← hb]
      have hsub := altitude_append_sub δ start seg
      rw [hstart_nc, hseg_nc, show y + (y' - y) = y' from by omega, hseg_ce] at hsub
      have hcast : (∑ i ∈ Finset.Icc (y + 1) y', (δ i : ℤ)) =
          ((∑ i ∈ Finset.Icc (y + 1) y', δ i : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast] at hsub
      change altitude δ (start ++ seg) = altitude δ start
      omega
    · intro i hi hlt
      rw [← hb] at hlt ⊢
      have hlen_seg : seg.length = end_pos - pos_y := by
        simp only [seg, List.length_take, List.length_drop]; omega
      have htake_eq : start ++ seg.take i = (List.ofFn p.1).take (pos_y + i) := by
        rw [hstart_eq, show seg.take i = ((List.ofFn p.1).drop pos_y).take i by
          simp only [seg, List.take_take, Nat.min_eq_left (by omega : i ≤ end_pos - pos_y)]]
        rw [← List.take_append_drop pos_y ((List.ofFn p.1).take (pos_y + i)),
          List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take]
        simp
      have hr_bounds := hnc_prefix (pos_y + i) (by omega) (by omega)
      set r := northCount ((List.ofFn p.1).take (pos_y + i))
      have hsub := altitude_append_sub δ start (seg.take i)
      have htake_nc : northCount (seg.take i) = r - y := by
        have : northCount (start ++ seg.take i) = r := by rw [htake_eq]
        rw [northCount_append, hstart_nc] at this
        omega
      rw [hstart_nc, htake_nc, show y + (r - y) = r from by omega] at hsub
      have hce_lt : (seg.take i).count Step.east < ∑ j ∈ Finset.Icc (y + 1) r, δ j := by
        have hlen_ti : (seg.take i).length = i := List.length_take_of_le hlt.le
        have hce_ti : (seg.take i).count Step.east + (r - y) = i := by
          have := count_east_add_northCount (seg.take i)
          omega
        by_cases hry' : r < y'
        · have hpos_r : pos_y + i ≤ r + ∑ j ∈ Finset.range (r + 1), eastAfter (List.ofFn p.1) j := by
            by_contra hgt
            push Not at hgt
            have hchar := pathOfCounts_take_northCount (northCount (List.ofFn p.1))
                (fun j => eastAfter (List.ofFn p.1) j.1) (pos_y + i) r (by omega)
            rw [← eq_pathOfCounts (List.ofFn p.1)] at hchar
            have := hchar.mpr hgt
            omega
          have hsplit : (∑ j ∈ Finset.range (r + 1), eastAfter (List.ofFn p.1) j) =
              (∑ j ∈ Finset.range (y + 1), eastAfter (List.ofFn p.1) j) +
              ∑ j ∈ Finset.Icc (y + 1) r, eastAfter (List.ofFn p.1) j := by
            rw [← Finset.sum_union]
            · congr 1; ext x; simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_union]; omega
            · rw [Finset.disjoint_left]; intro x hx1 hx2
              simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2; omega
          have hmin_r := hmin r hr_bounds.1 hry'
          have hmin_pl : (∑ j ∈ Finset.Icc (y + 1) r, eastAfter (List.ofFn p.1) j) <
              ∑ j ∈ Finset.Icc (y + 1) r, δ j := by
            have heq : (∑ j ∈ Finset.Icc (y + 1) r, valAt (dyckToCount w p).1 j) =
                ∑ j ∈ Finset.Icc (y + 1) r, eastAfter (List.ofFn p.1) j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              simp only [Finset.mem_Icc] at hj
              rw [valAt_of_le _ (by omega)]
              simp [dyckToCount, show j < northCount w by omega]
            omega
          omega
        · obtain rfl : r = y' := by omega
          have hsplit : (∑ j ∈ Finset.range r, eastAfter (List.ofFn p.1) j) =
              (∑ j ∈ Finset.range (y + 1), eastAfter (List.ofFn p.1) j) +
              ∑ j ∈ Finset.Icc (y + 1) (r - 1), eastAfter (List.ofFn p.1) j := by
            rw [← Finset.sum_union]
            · congr 1; ext x; simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_union]; omega
            · rw [Finset.disjoint_left]; intro x hx1 hx2
              simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2; omega
          omega
      have hcast : (∑ j ∈ Finset.Icc (y + 1) r, (δ j : ℤ)) =
          ((∑ j ∈ Finset.Icc (y + 1) r, δ j : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast] at hsub
      change altitude δ (start ++ seg.take i) ≠ altitude δ start
      omega

end TamariRowmotion

namespace TamariSec34

/-! ### Section 3: Column bounds, `ValidH`, `rightFlushH`, order isomorphism, `Covers`, `Label` -/

def IsInc (n : ℕ) (ν δ : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i < n → δ i ≤ ν i

def colCount (n : ℕ) (ν : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ν i

def Lrow (n : ℕ) (ν δ : ℕ → ℕ) (y : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico (y + 1) n, (ν i - δ i)

def Rrow (n : ℕ) (ν δ : ℕ → ℕ) (y : ℕ) : ℕ :=
  colCount n ν - ∑ i ∈ Finset.Ico (y + 1) n, δ i

lemma sum_delta_le_sum_nu {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ) (y : ℕ) :
    (∑ i ∈ Finset.Ico (y + 1) n, δ i) ≤ ∑ i ∈ Finset.Ico (y + 1) n, ν i := by
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [Finset.mem_Ico] at hi
  exact hδ i (by omega) hi.2

lemma sum_nu_Ico_le_colCount (n : ℕ) (ν : ℕ → ℕ) (y : ℕ) :
    (∑ i ∈ Finset.Ico (y + 1) n, ν i) ≤ colCount n ν := by
  refine Finset.sum_le_sum_of_subset fun i hi => ?_
  simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
  exact hi.2

lemma sum_delta_le_colCount {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ) (y : ℕ) :
    (∑ i ∈ Finset.Ico (y + 1) n, δ i) ≤ colCount n ν :=
  le_trans (sum_delta_le_sum_nu hδ y) (sum_nu_Ico_le_colCount n ν y)

lemma Lrow_add_sum_delta {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ) (y : ℕ) :
    Lrow n ν δ y + ∑ i ∈ Finset.Ico (y + 1) n, δ i = ∑ i ∈ Finset.Ico (y + 1) n, ν i := by
  unfold Lrow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_Ico] at hi
  have := hδ i (by omega) hi.2
  omega

lemma Lrow_le_Rrow {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ) (y : ℕ) :
    Lrow n ν δ y ≤ Rrow n ν δ y := by
  unfold Rrow
  have h1 := Lrow_add_sum_delta hδ y
  have h2 := sum_nu_Ico_le_colCount n ν y
  omega

lemma Rrow_le_colCount (n : ℕ) (ν δ : ℕ → ℕ) (y : ℕ) :
    Rrow n ν δ y ≤ colCount n ν := Nat.sub_le _ _

lemma Lrow_antitone {n : ℕ} {ν δ : ℕ → ℕ} {y₁ y₂ : ℕ} (h : y₁ ≤ y₂) :
    Lrow n ν δ y₂ ≤ Lrow n ν δ y₁ := by
  refine Finset.sum_le_sum_of_subset fun i hi => ?_
  simp only [Finset.mem_Ico] at hi ⊢
  omega

lemma Rrow_monotone {n : ℕ} {ν δ : ℕ → ℕ} {y₁ y₂ : ℕ} (h : y₁ ≤ y₂) :
    Rrow n ν δ y₁ ≤ Rrow n ν δ y₂ := by
  unfold Rrow
  refine Nat.sub_le_sub_left ?_ _
  refine Finset.sum_le_sum_of_subset fun i hi => ?_
  simp only [Finset.mem_Ico] at hi ⊢
  omega

lemma Lrow_eq_zero_of_ge {n : ℕ} {ν δ : ℕ → ℕ} {y : ℕ} (hy : n ≤ y + 1) :
    Lrow n ν δ y = 0 := by
  unfold Lrow
  rw [Finset.Ico_eq_empty (by omega)]
  simp

lemma Rrow_eq_colCount_of_ge {n : ℕ} {ν δ : ℕ → ℕ} {y : ℕ} (hy : n ≤ y + 1) :
    Rrow n ν δ y = colCount n ν := by
  unfold Rrow
  rw [Finset.Ico_eq_empty (by omega)]
  simp

lemma Rrow_sub_Lrow {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ) {y : ℕ} (hy : y < n) :
    Rrow n ν δ y - Lrow n ν δ y = ∑ i ∈ Finset.range (y + 1), ν i := by
  unfold Rrow
  have h1 := Lrow_add_sum_delta hδ y
  have hsplit : colCount n ν =
      (∑ i ∈ Finset.range (y + 1), ν i) + ∑ i ∈ Finset.Ico (y + 1) n, ν i := by
    unfold colCount
    rw [← Finset.sum_union]
    · congr 1; ext x; simp only [Finset.mem_range, Finset.mem_Ico, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  omega

lemma Rrow_sub_Rrow {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ) {y r : ℕ}
    (hyr : y ≤ r) (hr : r < n) :
    Rrow n ν δ r - Rrow n ν δ y = ∑ i ∈ Finset.Icc (y + 1) r, δ i := by
  unfold Rrow
  have h1 := sum_delta_le_colCount hδ y
  have h2 := sum_delta_le_colCount hδ r
  have hsplit : (∑ i ∈ Finset.Ico (y + 1) n, δ i) =
      (∑ i ∈ Finset.Icc (y + 1) r, δ i) + ∑ i ∈ Finset.Ico (r + 1) n, δ i := by
    rw [← Finset.sum_union]
    · congr 1; ext x; simp only [Finset.mem_Ico, Finset.mem_Icc, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hx1 hx2; omega
  omega

/-- Bottom row of column `idx` in the stack polyomino `F_{δ, ν}`. -/
noncomputable def bot (n : ℕ) (ν δ : ℕ → ℕ) (idx : ℕ) : ℕ := by
  classical
  exact if h : ∃ y, Lrow n ν δ y ≤ idx ∧ idx < Rrow n ν δ y then Nat.find h else n

/-- Right-boundary bottom row of column `idx`: least `y` with `idx < Rrow y`. -/
noncomputable def rbot (n : ℕ) (ν δ : ℕ → ℕ) (idx : ℕ) : ℕ := by
  classical
  exact if h : ∃ y, idx < Rrow n ν δ y then Nat.find h else n

lemma exists_row_of_lt_colCount {n : ℕ} {ν δ : ℕ → ℕ} {idx : ℕ} (hidx : idx < colCount n ν) :
    ∃ y < n, Lrow n ν δ y ≤ idx ∧ idx < Rrow n ν δ y := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp [colCount] at hidx
  refine ⟨n - 1, by omega, ?_, ?_⟩
  · rw [Lrow_eq_zero_of_ge (by omega)]; exact Nat.zero_le _
  · rw [Rrow_eq_colCount_of_ge (by omega)]; exact hidx

lemma bot_lt_n {n : ℕ} {ν δ : ℕ → ℕ} {idx : ℕ} (hidx : idx < colCount n ν) :
    bot n ν δ idx < n := by
  classical
  obtain ⟨y, hy, hL, hR⟩ := exists_row_of_lt_colCount (δ := δ) hidx
  have hex : ∃ y, Lrow n ν δ y ≤ idx ∧ idx < Rrow n ν δ y := ⟨y, hL, hR⟩
  simp only [bot, dif_pos hex]
  exact lt_of_le_of_lt (Nat.find_min' hex ⟨hL, hR⟩) hy

lemma bot_le_iff {n : ℕ} {ν δ : ℕ → ℕ} {idx : ℕ} (hidx : idx < colCount n ν) (y : ℕ) :
    bot n ν δ idx ≤ y ↔ Lrow n ν δ y ≤ idx ∧ idx < Rrow n ν δ y := by
  classical
  obtain ⟨y₀, _, hL₀, hR₀⟩ := exists_row_of_lt_colCount (δ := δ) hidx
  have hex : ∃ y, Lrow n ν δ y ≤ idx ∧ idx < Rrow n ν δ y := ⟨y₀, hL₀, hR₀⟩
  simp only [bot, dif_pos hex]
  constructor
  · intro hle
    have hsp := Nat.find_spec hex
    exact ⟨le_trans (Lrow_antitone hle) hsp.1, lt_of_lt_of_le hsp.2 (Rrow_monotone hle)⟩
  · exact Nat.find_min' hex

lemma rbot_le_iff {n : ℕ} {ν δ : ℕ → ℕ} {idx : ℕ} (hidx : idx < colCount n ν) (y : ℕ) :
    rbot n ν δ idx ≤ y ↔ idx < Rrow n ν δ y := by
  classical
  obtain ⟨y₀, _, _, hR₀⟩ := exists_row_of_lt_colCount (δ := δ) hidx
  have hex : ∃ y, idx < Rrow n ν δ y := ⟨y₀, hR₀⟩
  simp only [rbot, dif_pos hex]
  constructor
  · intro hle
    exact lt_of_lt_of_le (Nat.find_spec hex) (Rrow_monotone hle)
  · exact Nat.find_min' hex

lemma rbot_le_bot {n : ℕ} {ν δ : ℕ → ℕ} {idx : ℕ} (hidx : idx < colCount n ν) :
    rbot n ν δ idx ≤ bot n ν δ idx := by
  rw [rbot_le_iff hidx]
  exact ((bot_le_iff hidx (bot n ν δ idx)).mp le_rfl).2

lemma rbot_eq_zero_or_eq_bot {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ)
    {idx : ℕ} (hidx : idx < colCount n ν) :
    rbot n ν δ idx = 0 ∨ rbot n ν δ idx = bot n ν δ idx := by
  by_cases h0 : rbot n ν δ idx = 0
  · exact Or.inl h0
  · right
    apply le_antisymm (rbot_le_bot hidx)
    rw [bot_le_iff hidx]
    have hnot : ¬ (idx < Rrow n ν δ 0) := by
      intro hlt
      have := (rbot_le_iff hidx 0).mpr hlt
      omega
    have hLR : Lrow n ν δ 0 ≤ Rrow n ν δ 0 := Lrow_le_Rrow hδ 0
    have hL : Lrow n ν δ (rbot n ν δ idx) ≤ Lrow n ν δ 0 := Lrow_antitone (Nat.zero_le _)
    have hR : idx < Rrow n ν δ (rbot n ν δ idx) := (rbot_le_iff hidx _).mp le_rfl
    exact ⟨by omega, hR⟩

lemma bot_antitone_of_rbot_zero {n : ℕ} {ν δ : ℕ → ℕ}
    {i j : ℕ} (hi : i < colCount n ν) (hj : j < colCount n ν)
    (hlt : i < j) (hr0 : rbot n ν δ j = 0) :
    bot n ν δ j ≤ bot n ν δ i := by
  rw [bot_le_iff hj]
  have hbi := (bot_le_iff hi (bot n ν δ i)).mp le_rfl
  have hrj : j < Rrow n ν δ 0 := (rbot_le_iff hj 0).mp (by omega)
  exact ⟨by omega, lt_of_lt_of_le hrj (Rrow_monotone (Nat.zero_le _))⟩

lemma card_filter_bot_le {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ) {y : ℕ} (hy : y < n) :
    ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => bot n ν δ i.1 ≤ y)).card =
      ∑ i ∈ Finset.range (y + 1), ν i := by
  rw [← Rrow_sub_Lrow hδ hy]
  have hLR := Lrow_le_Rrow hδ y
  have hRM := Rrow_le_colCount n ν δ y
  have hbij : ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => bot n ν δ i.1 ≤ y)).card =
      (Finset.Ico (Lrow n ν δ y) (Rrow n ν δ y)).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢
      exact (bot_le_iff i.2 y).mp hi
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      refine ⟨⟨x, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (bot_le_iff (by omega) y).mpr hx
  rw [hbij, Nat.card_Ico]

/-! ### `ValidH` definition and componentwise `min` -/

def IsValidH (n : ℕ) (ν δ : ℕ → ℕ) (h : Fin (colCount n ν) → ℕ) : Prop :=
  (∀ i : Fin (colCount n ν), bot n ν δ i.1 ≤ h i ∧ h i ≤ n) ∧
  (∀ i j : Fin (colCount n ν), i < j → rbot n ν δ j.1 ≤ h i → h j ≤ h i)

abbrev ValidH (n : ℕ) (ν δ : ℕ → ℕ) :=
  {h : Fin (colCount n ν) → ℕ // IsValidH n ν δ h}

lemma isValidH_min {n : ℕ} {ν δ : ℕ → ℕ} {h₁ h₂ : Fin (colCount n ν) → ℕ}
    (hv₁ : IsValidH n ν δ h₁) (hv₂ : IsValidH n ν δ h₂) :
    IsValidH n ν δ (fun i => min (h₁ i) (h₂ i)) := by
  refine ⟨fun i => ⟨le_min (hv₁.1 i).1 (hv₂.1 i).1, le_trans (min_le_left _ _) (hv₁.1 i).2⟩, ?_⟩
  intro i j hij hr
  have hr₁ : rbot n ν δ j.1 ≤ h₁ i := le_trans hr (min_le_left _ _)
  have hr₂ : rbot n ν δ j.1 ≤ h₂ i := le_trans hr (min_le_right _ _)
  exact le_min (le_trans (min_le_left _ _) (hv₁.2 i j hij hr₁))
    (le_trans (min_le_right _ _) (hv₂.2 i j hij hr₂))

lemma isValidH_const_n (n : ℕ) (ν δ : ℕ → ℕ) :
    IsValidH n ν δ (fun _ => n) := by
  refine ⟨fun i => ⟨(bot_lt_n i.2).le, le_rfl⟩, fun _ _ _ _ => le_rfl⟩

noncomputable instance instFintypeValidH (n : ℕ) (ν δ : ℕ → ℕ) : Fintype (ValidH n ν δ) := by
  classical
  refine Fintype.ofInjective
    (fun (h : ValidH n ν δ) (i : Fin (colCount n ν)) =>
      (⟨h.1 i, Nat.lt_succ_of_le (h.2.1 i).2⟩ : Fin (n + 1))) ?_
  intro h₁ h₂ heq
  apply Subtype.ext
  funext i
  have := congrFun heq i
  exact congrArg Fin.val this

/-! ### `topK` helper and `rightFlushH` / `hist` bijection -/

def topK {M : ℕ} (S : Finset (Fin M)) : ℕ → Finset (Fin M)
  | 0 => ∅
  | k + 1 =>
    if h : S.Nonempty then
      let m := S.max' h
      insert m (topK (S.erase m) k)
    else ∅

lemma topK_subset {M : ℕ} (S : Finset (Fin M)) (k : ℕ) : topK S k ⊆ S := by
  induction k generalizing S with
  | zero => simp [topK]
  | succ k ih =>
    simp only [topK]
    split_ifs with h
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.max'_mem S h
      · exact Finset.erase_subset _ _ (ih _ hx')
    · exact Finset.empty_subset _

lemma topK_card {M : ℕ} (S : Finset (Fin M)) (k : ℕ) (hk : k ≤ S.card) :
    (topK S k).card = k := by
  induction k generalizing S with
  | zero => simp [topK]
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    simp only [topK, dif_pos hne]
    set m := S.max' hne
    have hnot : m ∉ topK (S.erase m) k := fun hm =>
      (Finset.notMem_erase m S) (topK_subset _ _ hm)
    rw [Finset.card_insert_of_notMem hnot, ih (S.erase m)]
    rw [Finset.card_erase_of_mem (Finset.max'_mem S hne)]
    omega

lemma topK_upward {M : ℕ} (S : Finset (Fin M)) (k : ℕ) {i j : Fin M}
    (hi : i ∈ topK S k) (hj : j ∈ S) (hlt : i < j) : j ∈ topK S k := by
  induction k generalizing S with
  | zero => simp [topK] at hi
  | succ k ih =>
    simp only [topK] at hi ⊢
    by_cases h : S.Nonempty
    · simp only [dif_pos h] at hi ⊢
      set m := S.max' h
      have hjm : j ≤ m := Finset.le_max' S j hj
      by_cases hjeq : j = m
      · subst hjeq; exact Finset.mem_insert_self _ _
      · have hjmem : j ∈ S.erase m := Finset.mem_erase.mpr ⟨hjeq, hj⟩
        have hine : i ≠ m := fun him => by subst him; exact not_lt_of_ge hjm hlt
        have himem : i ∈ topK (S.erase m) k := (Finset.mem_insert.mp hi).resolve_left hine
        exact Finset.mem_insert_of_mem (ih (S.erase m) himem hjmem)
    · simp only [dif_neg h] at hi
      simp at hi

lemma topK_unique {M : ℕ} {S T : Finset (Fin M)} {k : ℕ}
    (hsub : T ⊆ S) (hcard : T.card = k) (hup : ∀ i ∈ T, ∀ j ∈ S, i < j → j ∈ T) :
    T = topK S k := by
  have hk : k ≤ S.card := hcard ▸ Finset.card_le_card hsub
  have hcard' : (topK S k).card = k := topK_card S k hk
  by_contra hne
  have h1 : (T \ topK S k).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.eq_of_subset_of_card_le hemp (by omega))
  have h2 : (topK S k \ T).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.eq_of_subset_of_card_le hemp (by omega)).symm
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  rw [Finset.mem_sdiff] at ha hb
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hb.2 (hup a ha.1 b (topK_subset S k hb.1) hab)
  · exact ha.2 hb.1
  · exact ha.2 (topK_upward S k hb.1 (hsub ha.1) hba)

/-- Histogram of `h : ValidH n ν δ`. -/
def histH {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ) : Fin (n + 1) → ℕ :=
  fun y => ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => h.1 i = y.1)).card

lemma sum_histH {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ) :
    (∑ y : Fin (n + 1), histH h y) = colCount n ν := by
  unfold histH
  have h1 := Finset.card_eq_sum_card_fiberwise
    (f := fun i : Fin (colCount n ν) => (⟨h.1 i, Nat.lt_succ_of_le (h.2.1 i).2⟩ : Fin (n + 1)))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine Eq.trans ?_ h1.symm
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1; ext i; simp [Fin.ext_iff]

lemma prefix_sum_histH {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ) (h : ValidH n ν δ)
    {r : ℕ} (hr : r < n) :
    (∑ i ∈ Finset.range (r + 1),
      if hi : i ≤ n then histH h ⟨i, Nat.lt_succ_of_le hi⟩ else 0) ≤
      ∑ i ∈ Finset.range (r + 1), ν i := by
  have h1 : (∑ i ∈ Finset.range (r + 1),
      if hi : i ≤ n then histH h ⟨i, Nat.lt_succ_of_le hi⟩ else 0) =
      ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun j => h.1 j ≤ r)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun j : Fin (colCount n ν) => h.1 j)
      (t := Finset.range (r + 1)) (fun j hj => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at hj ⊢; omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [dif_pos (by omega)]
    unfold histH
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h'; exact ⟨by omega, h'⟩
    · intro h'; exact h'.2
  rw [h1, ← card_filter_bot_le hδ hr]
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact le_trans (h.2.1 j).1 hj

/-- Row-by-row right-flushing state: `(assigned, h)` after processing rows `0, ..., y`. -/
noncomputable def rightFlushStep (n : ℕ) (ν δ : ℕ → ℕ) (e : Fin (n + 1) → ℕ) :
    (y : ℕ) → Finset (Fin (colCount n ν)) × (Fin (colCount n ν) → ℕ)
  | 0 =>
    let avail := (Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => bot n ν δ i.1 ≤ 0)
    let chosen := topK avail (e ⟨0, Nat.zero_lt_succ n⟩)
    (chosen, fun _ => 0)
  | y + 1 =>
    let prev := rightFlushStep n ν δ e y
    let avail := (Finset.univ : Finset (Fin (colCount n ν))).filter
      (fun i => bot n ν δ i.1 ≤ y + 1 ∧ i ∉ prev.1)
    let k := if h : y + 1 ≤ n then e ⟨y + 1, Nat.lt_succ_of_le h⟩ else 0
    let chosen := topK avail k
    (prev.1 ∪ chosen, fun i => if i ∈ chosen then y + 1 else prev.2 i)

lemma rightFlushStep_spec {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ)
    (e : Fin (n + 1) → ℕ)
    (hsum : (∑ i : Fin (n + 1), e i) = colCount n ν)
    (hpref : ∀ r < n, (∑ i ∈ Finset.range (r + 1),
      if hi : i ≤ n then e ⟨i, Nat.lt_succ_of_le hi⟩ else 0) ≤ ∑ i ∈ Finset.range (r + 1), ν i)
    (y : ℕ) (hy : y ≤ n) :
    let st := rightFlushStep n ν δ e y
    st.1.card = (∑ i ∈ Finset.range (y + 1),
      if hi : i ≤ n then e ⟨i, Nat.lt_succ_of_le hi⟩ else 0) ∧
    (∀ i ∈ st.1, bot n ν δ i.1 ≤ st.2 i ∧ st.2 i ≤ y) ∧
    (∀ r (hr : r ≤ y),
      (st.1.filter (fun i => st.2 i = r)).card = e ⟨r, Nat.lt_succ_of_le (le_trans hr hy)⟩) ∧
    (∀ i ∈ st.1, ∀ j : Fin (colCount n ν), i < j → rbot n ν δ j.1 ≤ st.2 i →
      j ∈ st.1 ∧ st.2 j ≤ st.2 i) := by
  induction y with
  | zero =>
    dsimp only [rightFlushStep]
    set avail := (Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => bot n ν δ i.1 ≤ 0)
    set chosen := topK avail (e ⟨0, Nat.zero_lt_succ n⟩)
    have he0_le : e ⟨0, Nat.zero_lt_succ n⟩ ≤ avail.card := by
      by_cases hn0 : n = 0
      · subst hn0
        have : avail = Finset.univ := by
          ext i; simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := bot_lt_n (δ := δ) i.2; omega
        rw [this, Finset.card_univ, Fintype.card_fin]
        have h0 : e ⟨0, Nat.zero_lt_succ 0⟩ = colCount 0 ν := by
          simpa [Fin.sum_univ_one] using hsum
        omega
      · have h0 := hpref 0 (by omega)
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton] at h0
        have hcard := card_filter_bot_le hδ (y := 0) (by omega)
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton] at hcard
        exact hcard ▸ h0
    have hcard_c : chosen.card = e ⟨0, Nat.zero_lt_succ n⟩ := topK_card avail _ he0_le
    refine ⟨by simp [hcard_c], ?_, ?_, ?_⟩
    · intro i hi
      have := topK_subset avail _ hi
      simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨this, le_rfl⟩
    · intro r hr
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
      simpa using hcard_c
    · intro i hi j hij hrj
      have hiav := topK_subset avail _ hi
      simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hiav
      have hbi : Lrow n ν δ 0 ≤ i.1 ∧ i.1 < Rrow n ν δ 0 := (bot_le_iff i.2 0).mp hiav
      have hrj' : j.1 < Rrow n ν δ 0 := (rbot_le_iff j.2 0).mp hrj
      have hjav : j ∈ avail := by
        simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (bot_le_iff j.2 0).mpr ⟨by omega, hrj'⟩
      exact ⟨topK_upward avail _ hi hjav hij, le_rfl⟩
  | succ y ih =>
    obtain ⟨hcard_prev, hbd_prev, hfib_prev, hcomp_prev⟩ := ih (by omega)
    dsimp only [rightFlushStep]
    set prev := rightFlushStep n ν δ e y
    set avail := (Finset.univ : Finset (Fin (colCount n ν))).filter
      (fun i => bot n ν δ i.1 ≤ y + 1 ∧ i ∉ prev.1)
    set chosen := topK avail (if h : y + 1 ≤ n then e ⟨y + 1, Nat.lt_succ_of_le h⟩ else 0)
    have hprev_sub : prev.1 ⊆ (Finset.univ : Finset (Fin (colCount n ν))).filter
        (fun i => bot n ν δ i.1 ≤ y + 1) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hbd_prev i hi
      omega
    have havail_card : avail.card =
        ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => bot n ν δ i.1 ≤ y + 1)).card -
          prev.1.card := by
      have : avail = ((Finset.univ : Finset (Fin (colCount n ν))).filter
          (fun i => bot n ν δ i.1 ≤ y + 1)) \ prev.1 := by
        ext i; simp [avail, Finset.mem_sdiff]
      rw [this, Finset.card_sdiff, Finset.inter_eq_left.mpr hprev_sub]
    have he_le : e ⟨y + 1, Nat.lt_succ_of_le hy⟩ ≤ avail.card := by
      rw [havail_card, hcard_prev]
      by_cases hlt : y + 1 < n
      · rw [card_filter_bot_le hδ hlt]
        have hp := hpref (y + 1) hlt
        rw [Finset.sum_range_succ, dif_pos hy] at hp
        omega
      · have heqn : y + 1 = n := by omega
        have hall : (Finset.univ : Finset (Fin (colCount n ν))).filter
            (fun i => bot n ν δ i.1 ≤ y + 1) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := bot_lt_n (δ := δ) i.2; omega
        rw [hall, Finset.card_univ, Fintype.card_fin]
        have hsum_range : (∑ i ∈ Finset.range (y + 1 + 1),
            if hi : i ≤ n then e ⟨i, Nat.lt_succ_of_le hi⟩ else 0) = colCount n ν := by
          rw [← hsum, ← Fin.sum_univ_eq_sum_range (fun i =>
            if hi : i ≤ n then e ⟨i, Nat.lt_succ_of_le hi⟩ else 0)]
          have : y + 1 + 1 = n + 1 := by omega
          rw [heqn]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dif_pos (Nat.le_of_lt_succ i.isLt)]
        rw [Finset.sum_range_succ, dif_pos hy] at hsum_range
        omega
    have hcard_c : chosen.card = e ⟨y + 1, Nat.lt_succ_of_le hy⟩ := by
      simp only [chosen, dif_pos hy]
      exact topK_card avail _ he_le
    have hdisj : Disjoint prev.1 chosen := by
      rw [Finset.disjoint_right]
      intro i hi
      have := topK_subset avail _ hi
      simp only [avail, Finset.mem_filter] at this
      exact this.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hcard_prev, hcard_c,
        Finset.sum_range_succ (n := y + 1), dif_pos hy]
    · intro i hi
      rcases Finset.mem_union.mp hi with hp | hc
      · have hnot : i ∉ chosen := Finset.disjoint_left.mp hdisj hp
        simp only [hnot, ↓reduceIte]
        have := hbd_prev i hp
        exact ⟨this.1, by omega⟩
      · simp only [hc, ↓reduceIte]
        have := topK_subset avail _ hc
        simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact ⟨this.1, le_rfl⟩
    · intro r hr
      by_cases hreq : r = y + 1
      · subst hreq
        have hfilt : (prev.1 ∪ chosen).filter (fun i => (if i ∈ chosen then y + 1 else prev.2 i) = y + 1) =
            chosen := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hp | hc, heq⟩
            · have hnot : i ∉ chosen := Finset.disjoint_left.mp hdisj hp
              simp only [hnot, ↓reduceIte] at heq
              have := (hbd_prev i hp).2; omega
            · exact hc
          · intro hc
            exact ⟨Or.inr hc, by simp [hc]⟩
        rw [hfilt, hcard_c]
      · have hrle : r ≤ y := by omega
        have hfilt : (prev.1 ∪ chosen).filter (fun i => (if i ∈ chosen then y + 1 else prev.2 i) = r) =
            prev.1.filter (fun i => prev.2 i = r) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hp | hc, heq⟩
            · have hnot : i ∉ chosen := Finset.disjoint_left.mp hdisj hp
              simp only [hnot, ↓reduceIte] at heq
              exact ⟨hp, heq⟩
            · simp only [hc, ↓reduceIte] at heq; omega
          · rintro ⟨hp, heq⟩
            have hnot : i ∉ chosen := Finset.disjoint_left.mp hdisj hp
            exact ⟨Or.inl hp, by simp [hnot, heq]⟩
        rw [hfilt]
        exact hfib_prev r hrle
    · intro i hi j hij hrj
      rcases Finset.mem_union.mp hi with hp | hc
      · have hnoti : i ∉ chosen := Finset.disjoint_left.mp hdisj hp
        simp only [hnoti, ↓reduceIte] at hrj ⊢
        obtain ⟨hj_prev, hj_le⟩ := hcomp_prev i hp j hij hrj
        have hnotj : j ∉ chosen := Finset.disjoint_left.mp hdisj hj_prev
        exact ⟨Finset.mem_union_left _ hj_prev, by simp [hnotj, hj_le]⟩
      · simp only [hc, ↓reduceIte] at hrj ⊢
        by_cases hj_prev : j ∈ prev.1
        · have hnotj : j ∉ chosen := Finset.disjoint_left.mp hdisj hj_prev
          exact ⟨Finset.mem_union_left _ hj_prev, by
            simp only [hnotj, ↓reduceIte]
            exact le_trans (hbd_prev j hj_prev).2 (Nat.le_succ y)⟩
        · have hiav := topK_subset avail _ hc
          simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hiav
          have hbi := (bot_le_iff i.2 (y + 1)).mp hiav.1
          have hrj' := (rbot_le_iff j.2 (y + 1)).mp hrj
          have hjav : j ∈ avail := by
            simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(bot_le_iff j.2 (y + 1)).mpr ⟨by omega, hrj'⟩, hj_prev⟩
          have hjc : j ∈ chosen := topK_upward avail _ hc hjav hij
          exact ⟨Finset.mem_union_right _ hjc, by simp [hjc]⟩

noncomputable def rightFlushH {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ)
    (e : Fin (n + 1) → ℕ)
    (hsum : (∑ i : Fin (n + 1), e i) = colCount n ν)
    (hpref : ∀ r < n, (∑ i ∈ Finset.range (r + 1),
      if hi : i ≤ n then e ⟨i, Nat.lt_succ_of_le hi⟩ else 0) ≤ ∑ i ∈ Finset.range (r + 1), ν i) :
    ValidH n ν δ :=
  let st := rightFlushStep n ν δ e n
  have hspec := rightFlushStep_spec hδ e hsum hpref n le_rfl
  have hall : st.1 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin, hspec.1, ← hsum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => by rw [dif_pos (Nat.le_of_lt_succ i.isLt)]
  ⟨st.2, ⟨fun i => hspec.2.1 i (hall ▸ Finset.mem_univ i),
    fun i j hij hrj => (hspec.2.2.2 i (hall ▸ Finset.mem_univ i) j hij hrj).2⟩⟩

lemma histH_rightFlushH {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ)
    (e : Fin (n + 1) → ℕ)
    (hsum : (∑ i : Fin (n + 1), e i) = colCount n ν)
    (hpref : ∀ r < n, (∑ i ∈ Finset.range (r + 1),
      if hi : i ≤ n then e ⟨i, Nat.lt_succ_of_le hi⟩ else 0) ≤ ∑ i ∈ Finset.range (r + 1), ν i) :
    histH (rightFlushH hδ e hsum hpref) = e := by
  have hspec := rightFlushStep_spec hδ e hsum hpref n le_rfl
  have hall : (rightFlushStep n ν δ e n).1 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin, hspec.1, ← hsum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => by rw [dif_pos (Nat.le_of_lt_succ i.isLt)]
  funext y
  have hfib := hspec.2.2.1 y.1 (Nat.le_of_lt_succ y.isLt)
  unfold histH rightFlushH
  simpa [hall] using hfib

lemma histH_injective {n : ℕ} {ν δ : ℕ → ℕ} (h₁ h₂ : ValidH n ν δ)
    (heq : histH h₁ = histH h₂) : h₁ = h₂ := by
  have hrow : ∀ y : ℕ, (∀ i : Fin (colCount n ν), h₁.1 i < y ↔ h₂.1 i < y) ∧
      (∀ i : Fin (colCount n ν), h₁.1 i = y ↔ h₂.1 i = y) := by
    intro y
    induction y with
    | zero =>
      refine ⟨fun i => by simp, ?_⟩
      set S := (Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => bot n ν δ i.1 ≤ 0)
      set T₁ := (Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => h₁.1 i = 0)
      set T₂ := (Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => h₂.1 i = 0)
      have hcard : T₁.card = T₂.card := congrFun heq ⟨0, Nat.zero_lt_succ n⟩
      have hT1 : T₁ = topK S T₁.card := by
        refine topK_unique (fun i hi => ?_) rfl (fun i hi j hj hij => ?_)
        · simp only [T₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi ▸ (h₁.2.1 i).1
        · simp only [T₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
          have hrj : rbot n ν δ j.1 ≤ 0 := le_trans (rbot_le_bot j.2) hj
          have hle := h₁.2.2 i j hij (hi ▸ hrj)
          omega
      have hT2 : T₂ = topK S T₂.card := by
        refine topK_unique (fun i hi => ?_) rfl (fun i hi j hj hij => ?_)
        · simp only [T₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi ▸ (h₂.2.1 i).1
        · simp only [T₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
          have hrj : rbot n ν δ j.1 ≤ 0 := le_trans (rbot_le_bot j.2) hj
          have hle := h₂.2.2 i j hij (hi ▸ hrj)
          omega
      have hTeq : T₁ = T₂ := by rw [hT1, hT2, hcard]
      intro i
      have := Finset.ext_iff.mp hTeq i
      simpa [T₁, T₂] using this
    | succ y ih =>
      have hlt_eq : ∀ i, h₁.1 i < y + 1 ↔ h₂.1 i < y + 1 := fun i => by
        have h1 := ih.1 i
        have h2 := ih.2 i
        omega
      refine ⟨hlt_eq, ?_⟩
      by_cases hy : y + 1 ≤ n
      · set S := (Finset.univ : Finset (Fin (colCount n ν))).filter
          (fun i => bot n ν δ i.1 ≤ y + 1 ∧ ¬ h₁.1 i < y + 1)
        set T₁ := (Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => h₁.1 i = y + 1)
        set T₂ := (Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => h₂.1 i = y + 1)
        have hcard : T₁.card = T₂.card := congrFun heq ⟨y + 1, Nat.lt_succ_of_le hy⟩
        have hT1 : T₁ = topK S T₁.card := by
          refine topK_unique (fun i hi => ?_) rfl (fun i hi j hj hij => ?_)
          · simp only [T₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact ⟨hi ▸ (h₁.2.1 i).1, by omega⟩
          · simp only [T₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
            have hrj : rbot n ν δ j.1 ≤ y + 1 := le_trans (rbot_le_bot j.2) hj.1
            have hle := h₁.2.2 i j hij (hi ▸ hrj)
            omega
        have hT2 : T₂ = topK S T₂.card := by
          refine topK_unique (fun i hi => ?_) rfl (fun i hi j hj hij => ?_)
          · simp only [T₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact ⟨hi ▸ (h₂.2.1 i).1, by rw [hlt_eq]; omega⟩
          · simp only [T₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
            have hrj : rbot n ν δ j.1 ≤ y + 1 := le_trans (rbot_le_bot j.2) hj.1
            have hle := h₂.2.2 i j hij (hi ▸ hrj)
            have hnot2 : ¬ h₂.1 j < y + 1 := (hlt_eq j).not.mp hj.2
            omega
        have hTeq : T₁ = T₂ := by rw [hT1, hT2, hcard]
        intro i
        have := Finset.ext_iff.mp hTeq i
        simpa [T₁, T₂] using this
      · intro i
        have hb1 := (h₁.2.1 i).2
        have hb2 := (h₂.2.1 i).2
        omega
  apply Subtype.ext
  funext i
  exact ((hrow (h₁.1 i)).2 i).mp rfl |>.symm

/-! ### `validSlice`, `isAsc`, `isDesc`, `toggle` on `ValidH` -/

open Classical in
noncomputable def validSlice (n : ℕ) (ν δ : ℕ → ℕ) (h : Fin (colCount n ν) → ℕ)
    (idx : Fin (colCount n ν)) : Finset ℕ :=
  (Finset.Icc (bot n ν δ idx.1) n).filter
    (fun y => IsValidH n ν δ (Function.update h idx y))

open Classical in
lemma mem_validSlice_iff {n : ℕ} {ν δ : ℕ → ℕ} {h : ValidH n ν δ}
    {idx : Fin (colCount n ν)} {y : ℕ} :
    y ∈ validSlice n ν δ h.1 idx ↔
      bot n ν δ idx.1 ≤ y ∧ y ≤ n ∧
      (∀ i < idx, rbot n ν δ idx.1 ≤ h.1 i → y ≤ h.1 i) ∧
      (∀ j, idx < j → rbot n ν δ j.1 ≤ y → h.1 j ≤ y) := by
  rw [validSlice, Finset.mem_filter, Finset.mem_Icc]
  unfold IsValidH
  constructor
  · rintro ⟨⟨hb, hn⟩, _, hcomp⟩
    refine ⟨hb, hn, ?_, ?_⟩
    · intro i hi hr
      have := hcomp i idx hi (by simpa [ne_of_lt hi] using hr)
      simpa [ne_of_lt hi] using this
    · intro j hj hr
      have := hcomp idx j hj (by simpa using hr)
      simpa [ne_of_gt hj] using this
  · rintro ⟨hb, hn, hL, hR⟩
    refine ⟨⟨hb, hn⟩, ?_, ?_⟩
    · intro i
      by_cases hi : i = idx
      · subst hi; simp [hb, hn]
      · simp [hi, h.2.1 i]
    · intro i j hij hr
      by_cases hi : i = idx
      · subst hi
        have hne : j ≠ i := ne_of_gt hij
        simp only [Function.update_self, Function.update_of_ne hne] at hr ⊢
        exact hR j hij hr
      · by_cases hj : j = idx
        · subst hj
          simp only [Function.update_of_ne hi, Function.update_self] at hr ⊢
          exact hL i hij hr
        · simp only [Function.update_of_ne hi, Function.update_of_ne hj] at hr ⊢
          exact h.2.2 i j hij hr

lemma self_mem_validSlice {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ) (idx : Fin (colCount n ν)) :
    h.1 idx ∈ validSlice n ν δ h.1 idx := by
  classical
  simp only [validSlice, Finset.mem_filter, Finset.mem_Icc, Function.update_eq_self]
  exact ⟨h.2.1 idx, h.2⟩

lemma validSlice_update {n : ℕ} {ν δ : ℕ → ℕ} (h : Fin (colCount n ν) → ℕ)
    (idx : Fin (colCount n ν)) (v : ℕ) :
    validSlice n ν δ (Function.update h idx v) idx = validSlice n ν δ h idx := by
  classical
  ext y
  simp [validSlice, Function.update_idem]

/-- Closure of `u` upward to satisfy the right-hand `ValidH` constraint at `idx`. -/
noncomputable def rightClosure {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    (idx : Fin (colCount n ν)) (u : ℕ) (hu : u ≤ n) : ℕ := by
  classical
  have hex : ∃ z, u ≤ z ∧ z ≤ n ∧ ∀ j, idx < j → rbot n ν δ j.1 ≤ z → h.1 j ≤ z :=
    ⟨n, hu, le_rfl, fun j _ _ => (h.2.1 j).2⟩
  exact Nat.find hex

lemma rightClosure_spec {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    (idx : Fin (colCount n ν)) (u : ℕ) (hu : u ≤ n) :
    let z := rightClosure h idx u hu
    u ≤ z ∧ z ≤ n ∧ (∀ j, idx < j → rbot n ν δ j.1 ≤ z → h.1 j ≤ z) ∧
    (∀ z', u ≤ z' → z' ≤ n → (∀ j, idx < j → rbot n ν δ j.1 ≤ z' → h.1 j ≤ z') → z ≤ z') := by
  classical
  have hex : ∃ z, u ≤ z ∧ z ≤ n ∧ ∀ j, idx < j → rbot n ν δ j.1 ≤ z → h.1 j ≤ z :=
    ⟨n, hu, le_rfl, fun j _ _ => (h.2.1 j).2⟩
  have hsp := Nat.find_spec hex
  exact ⟨hsp.1, hsp.2.1, hsp.2.2, fun z' h1 h2 h3 => Nat.find_min' hex ⟨h1, h2, h3⟩⟩

lemma rightClosure_le_left {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    (idx : Fin (colCount n ν)) (u : ℕ) (hu : u ≤ n)
    {i : Fin (colCount n ν)} (hi : i < idx) (hui : u ≤ h.1 i) :
    rightClosure h idx u hu ≤ h.1 i := by
  have hsp := rightClosure_spec h idx u hu
  refine hsp.2.2.2 (h.1 i) hui (h.2.1 i).2 fun j hj hrj => ?_
  exact h.2.2 i j (lt_trans hi hj) hrj

def isAsc {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ) (idx : Fin (colCount n ν)) (y : ℕ) : Prop :=
  h.1 idx = y ∧ y < n ∧ ((validSlice n ν δ h.1 idx).filter (fun v => y < v)).Nonempty

lemma isAsc_iff {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ) (idx : Fin (colCount n ν)) (y : ℕ) :
    isAsc h idx y ↔ h.1 idx = y ∧ y < n ∧ ∀ i < idx, h.1 i ≠ y := by
  constructor
  · rintro ⟨hidx, hyn, ⟨v, hv⟩⟩
    rw [Finset.mem_filter, mem_validSlice_iff] at hv
    refine ⟨hidx, hyn, fun i hi heq => ?_⟩
    have hr : rbot n ν δ idx.1 ≤ h.1 i := by
      rw [heq, ← hidx]
      exact le_trans (rbot_le_bot idx.2) (h.2.1 idx).1
    have := hv.1.2.2.1 i hi hr
    omega
  · rintro ⟨hidx, hyn, hfirst⟩
    refine ⟨hidx, hyn, ?_⟩
    set z := rightClosure h idx (y + 1) (by omega)
    have hsp := rightClosure_spec h idx (y + 1) (by omega)
    refine ⟨z, Finset.mem_filter.mpr ⟨mem_validSlice_iff.mpr ⟨?_, hsp.2.1, ?_, hsp.2.2.1⟩, by omega⟩⟩
    · have := (h.2.1 idx).1; omega
    · intro i hi hr
      have hle : y ≤ h.1 i := by rw [← hidx]; exact h.2.2 i idx hi hr
      have hne : h.1 i ≠ y := hfirst i hi
      exact rightClosure_le_left h idx (y + 1) (by omega) hi (by omega)

lemma nextVal_eq_rightClosure {n : ℕ} {ν δ : ℕ → ℕ} {h : ValidH n ν δ}
    {idx : Fin (colCount n ν)} {y : ℕ} (ha : isAsc h idx y) :
    ((validSlice n ν δ h.1 idx).filter (fun v => y < v)).min' ha.2.2 =
      rightClosure h idx (y + 1) (Nat.succ_le_of_lt ha.2.1) := by
  have hyn : y < n := ha.2.1
  have hfirst := ((isAsc_iff h idx y).mp ha).2.2
  have hsp := rightClosure_spec h idx (y + 1) (Nat.succ_le_of_lt hyn)
  set z := rightClosure h idx (y + 1) (Nat.succ_le_of_lt hyn)
  have hz_mem : z ∈ (validSlice n ν δ h.1 idx).filter (fun v => y < v) := by
    rw [Finset.mem_filter, mem_validSlice_iff]
    refine ⟨⟨by have := (h.2.1 idx).1; have := ha.1; omega, hsp.2.1, fun i hi hr => ?_, hsp.2.2.1⟩, by omega⟩
    have hle : y ≤ h.1 i := by rw [← ha.1]; exact h.2.2 i idx hi hr
    have hne : h.1 i ≠ y := hfirst i hi
    exact rightClosure_le_left h idx (y + 1) (Nat.succ_le_of_lt hyn) hi (by omega)
  apply le_antisymm
  · exact Finset.min'_le _ z hz_mem
  · have hm := Finset.min'_mem _ ha.2.2
    rw [Finset.mem_filter, mem_validSlice_iff] at hm
    exact hsp.2.2.2 _ (by omega) hm.1.2.1 hm.1.2.2.2

def isDesc {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ) (idx : Fin (colCount n ν)) (y : ℕ) : Prop :=
  y < h.1 idx ∧ y ∈ validSlice n ν δ h.1 idx ∧
    ∀ v ∈ validSlice n ν δ h.1 idx, y < v → h.1 idx ≤ v

lemma not_isAsc_and_isDesc {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    (idx : Fin (colCount n ν)) (y : ℕ) : ¬ (isAsc h idx y ∧ isDesc h idx y) := by
  rintro ⟨ha, hd⟩
  have := ha.1; have := hd.1; omega

noncomputable def toggle {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    (idx : Fin (colCount n ν)) (y : ℕ) : ValidH n ν δ := by
  classical
  exact if ha : isAsc h idx y then
    let z := ((validSlice n ν δ h.1 idx).filter (fun v => y < v)).min' ha.2.2
    have hz : z ∈ validSlice n ν δ h.1 idx := (Finset.mem_filter.mp (Finset.min'_mem _ ha.2.2)).1
    ⟨Function.update h.1 idx z, (Finset.mem_filter.mp hz).2⟩
  else if hd : isDesc h idx y then
    ⟨Function.update h.1 idx y, (Finset.mem_filter.mp hd.2.1).2⟩
  else h

lemma toggle_of_isAsc {n : ℕ} {ν δ : ℕ → ℕ} {h : ValidH n ν δ}
    {idx : Fin (colCount n ν)} {y : ℕ} (ha : isAsc h idx y) :
    (toggle h idx y).1 =
      Function.update h.1 idx (((validSlice n ν δ h.1 idx).filter (fun v => y < v)).min' ha.2.2) := by
  classical
  simp [toggle, ha]

lemma toggle_of_isDesc {n : ℕ} {ν δ : ℕ → ℕ} {h : ValidH n ν δ}
    {idx : Fin (colCount n ν)} {y : ℕ} (hd : isDesc h idx y) :
    (toggle h idx y).1 = Function.update h.1 idx y := by
  classical
  have hna : ¬ isAsc h idx y := fun ha => not_isAsc_and_isDesc h idx y ⟨ha, hd⟩
  simp [toggle, hna, hd]

lemma toggle_of_neither {n : ℕ} {ν δ : ℕ → ℕ} {h : ValidH n ν δ}
    {idx : Fin (colCount n ν)} {y : ℕ} (hna : ¬ isAsc h idx y) (hnd : ¬ isDesc h idx y) :
    toggle h idx y = h := by
  classical
  simp [toggle, hna, hnd]

lemma isDesc_toggle_of_isAsc {n : ℕ} {ν δ : ℕ → ℕ} {h : ValidH n ν δ}
    {idx : Fin (colCount n ν)} {y : ℕ} (ha : isAsc h idx y) :
    isDesc (toggle h idx y) idx y := by
  set z := ((validSlice n ν δ h.1 idx).filter (fun v => y < v)).min' ha.2.2
  have hteq : (toggle h idx y).1 = Function.update h.1 idx z := toggle_of_isAsc ha
  have hz_mem := Finset.min'_mem _ ha.2.2
  rw [Finset.mem_filter] at hz_mem
  refine ⟨by rw [hteq, Function.update_self]; exact hz_mem.2, ?_, ?_⟩
  · rw [hteq, validSlice_update, ← ha.1]
    exact self_mem_validSlice h idx
  · intro v hv hyv
    rw [hteq, validSlice_update] at hv
    rw [hteq, Function.update_self]
    exact Finset.min'_le _ v (Finset.mem_filter.mpr ⟨hv, hyv⟩)

lemma isAsc_toggle_of_isDesc {n : ℕ} {ν δ : ℕ → ℕ} {h : ValidH n ν δ}
    {idx : Fin (colCount n ν)} {y : ℕ} (hd : isDesc h idx y) :
    isAsc (toggle h idx y) idx y := by
  have hteq : (toggle h idx y).1 = Function.update h.1 idx y := toggle_of_isDesc hd
  refine ⟨by rw [hteq, Function.update_self], lt_of_lt_of_le hd.1 (h.2.1 idx).2, ?_⟩
  refine ⟨h.1 idx, Finset.mem_filter.mpr ⟨?_, hd.1⟩⟩
  rw [hteq, validSlice_update]
  exact self_mem_validSlice h idx

lemma toggle_gt_of_isAsc {n : ℕ} {ν δ : ℕ → ℕ} {h : ValidH n ν δ}
    {idx : Fin (colCount n ν)} {y : ℕ} (ha : isAsc h idx y) :
    h.1 idx < (toggle h idx y).1 idx := by
  rw [toggle_of_isAsc ha, Function.update_self]
  have hm := (Finset.mem_filter.mp (Finset.min'_mem _ ha.2.2)).2
  have := ha.1; omega

lemma le_toggle_of_isAsc {n : ℕ} {ν δ : ℕ → ℕ} {h : ValidH n ν δ}
    {idx : Fin (colCount n ν)} {y : ℕ} (ha : isAsc h idx y) :
    h ≤ toggle h idx y := by
  intro i
  by_cases hi : i = idx
  · subst hi; exact (toggle_gt_of_isAsc ha).le
  · rw [toggle_of_isAsc ha, Function.update_of_ne hi]

lemma lt_toggle_of_isAsc {n : ℕ} {ν δ : ℕ → ℕ} {h : ValidH n ν δ}
    {idx : Fin (colCount n ν)} {y : ℕ} (ha : isAsc h idx y) :
    h < toggle h idx y := by
  refine lt_of_le_of_ne (le_toggle_of_isAsc ha) fun heq => ?_
  have := toggle_gt_of_isAsc ha
  have hEq := congrArg (fun x : ValidH n ν δ => x.1 idx) heq
  omega

lemma toggle_involutive {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    (idx : Fin (colCount n ν)) (y : ℕ) :
    toggle (toggle h idx y) idx y = h := by
  by_cases ha : isAsc h idx y
  · have hd := isDesc_toggle_of_isAsc ha
    apply Subtype.ext
    rw [toggle_of_isDesc hd, toggle_of_isAsc ha, Function.update_idem, ← ha.1,
      Function.update_eq_self]
  · by_cases hd : isDesc h idx y
    · have ha' := isAsc_toggle_of_isDesc hd
      have hmin : ((validSlice n ν δ (toggle h idx y).1 idx).filter (fun v => y < v)).min' ha'.2.2 =
          h.1 idx := by
        apply le_antisymm
        · refine Finset.min'_le _ (h.1 idx) (Finset.mem_filter.mpr ⟨?_, hd.1⟩)
          rw [toggle_of_isDesc hd, validSlice_update]
          exact self_mem_validSlice h idx
        · have hm := Finset.min'_mem _ ha'.2.2
          rw [Finset.mem_filter] at hm
          have hm1 : ((validSlice n ν δ (toggle h idx y).1 idx).filter (fun v => y < v)).min' ha'.2.2 ∈
              validSlice n ν δ h.1 idx := by
            have hs : validSlice n ν δ (toggle h idx y).1 idx = validSlice n ν δ h.1 idx := by
              rw [toggle_of_isDesc hd, validSlice_update]
            exact (Finset.ext_iff.mp hs _).mp hm.1
          exact hd.2.2 _ hm1 hm.2
      apply Subtype.ext
      rw [toggle_of_isAsc ha', hmin, toggle_of_isDesc hd, Function.update_idem,
        Function.update_eq_self]
    · rw [toggle_of_neither ha hd, toggle_of_neither ha hd]

lemma isDesc_toggle_self {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    (idx : Fin (colCount n ν)) (y : ℕ) :
    isDesc (toggle h idx y) idx y ↔ isAsc h idx y := by
  constructor
  · intro hd
    have ha := isAsc_toggle_of_isDesc hd
    rwa [toggle_involutive] at ha
  · exact isDesc_toggle_of_isAsc

/-! ### Rotation correspondence, `AltLE ↔ ≤`, `Covers`, and `Label` -/

lemma rotationCount_of_isAsc {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ)
    {h : ValidH n ν δ} {idx : Fin (colCount n ν)} {y : ℕ} (ha : isAsc h idx y) :
    let h' := toggle h idx y
    let z := h'.1 idx
    y < z ∧ z ≤ n ∧
    (z = n ∨ (∑ j ∈ Finset.Icc (y + 1) z, δ j) ≤
      ∑ j ∈ Finset.Icc (y + 1) z, if hj : j ≤ n then histH h ⟨j, Nat.lt_succ_of_le hj⟩ else 0) ∧
    (∀ r, y < r → r < z →
      (∑ j ∈ Finset.Icc (y + 1) r, if hj : j ≤ n then histH h ⟨j, Nat.lt_succ_of_le hj⟩ else 0) <
        ∑ j ∈ Finset.Icc (y + 1) r, δ j) ∧
    (∀ i : Fin (n + 1), histH h' i =
      if i.1 = y then histH h i - 1
      else if i.1 = z then histH h i + 1
      else histH h i) := by
  dsimp only
  set h' := toggle h idx y
  set z := h'.1 idx
  have hteq : h'.1 = Function.update h.1 idx z := by
    have h1 := toggle_of_isAsc ha
    have hz : z = ((validSlice n ν δ h.1 idx).filter (fun v => y < v)).min' ha.2.2 := by
      simp [z, h', h1]
    rw [hz]; exact h1
  have hyn : y < n := ha.2.1
  have hz_rc : z = rightClosure h idx (y + 1) (Nat.succ_le_of_lt hyn) := by
    have h1 := toggle_of_isAsc ha
    have hz : z = ((validSlice n ν δ h.1 idx).filter (fun v => y < v)).min' ha.2.2 := by
      simp [z, h', h1]
    rw [hz, nextVal_eq_rightClosure ha]
  have hrc := rightClosure_spec h idx (y + 1) (Nat.succ_le_of_lt hyn)
  have hy_lt_z : y < z := by rw [hz_rc]; exact hrc.1
  have hz_le_n : z ≤ n := by rw [hz_rc]; exact hrc.2.1
  have hfirst := ((isAsc_iff h idx y).mp ha).2.2
  -- Key helper: for any r with y < r < n, card {j | Rrow y ≤ j < Rrow r} = ∑_{j=y+1}^r δ j
  have hAr_card : ∀ r, y < r → r < n →
      ((Finset.univ : Finset (Fin (colCount n ν))).filter
        (fun j => Rrow n ν δ y ≤ j.1 ∧ j.1 < Rrow n ν δ r)).card =
        ∑ j ∈ Finset.Icc (y + 1) r, δ j := by
    intro r hyr hrn
    rw [← Rrow_sub_Rrow hδ hyr.le hrn]
    have hRm := Rrow_monotone (n := n) (ν := ν) (δ := δ) hyr.le
    have hRM := Rrow_le_colCount n ν δ r
    have hbij : ((Finset.univ : Finset (Fin (colCount n ν))).filter
        (fun j => Rrow n ν δ y ≤ j.1 ∧ j.1 < Rrow n ν δ r)).card =
        (Finset.Ico (Rrow n ν δ y) (Rrow n ν δ r)).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj; simpa [Finset.mem_Ico] using hj
      · intro j₁ _ j₂ _ heq; exact Fin.ext heq
      · intro x hx
        simp only [Finset.mem_Ico] at hx
        exact ⟨⟨x, by omega⟩, by simp [hx], rfl⟩
    rw [hbij, Nat.card_Ico]
  -- Key helper: ∑_{j=y+1}^r histH h j = card {j | y < h j ≤ r}
  have hBr_card : ∀ r ≤ n,
      (∑ j ∈ Finset.Icc (y + 1) r, if hj : j ≤ n then histH h ⟨j, Nat.lt_succ_of_le hj⟩ else 0) =
      ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun j => y < h.1 j ∧ h.1 j ≤ r)).card := by
    intro r hrn
    rw [Finset.card_eq_sum_card_fiberwise (f := fun j : Fin (colCount n ν) => h.1 j)
      (t := Finset.Icc (y + 1) r) (fun j hj => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Icc] at hj ⊢; omega)]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    rw [dif_pos (by omega)]
    unfold histH
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h'; exact ⟨by omega, h'⟩
    · intro h'; exact h'.2
  have hidx_lt_Ry : idx.1 < Rrow n ν δ y := by
    rw [← rbot_le_iff idx.2 y]
    exact le_trans (rbot_le_bot idx.2) (ha.1 ▸ (h.2.1 idx).1)
  refine ⟨hy_lt_z, hz_le_n, ?_, ?_, ?_⟩
  · by_cases hzn : z = n
    · exact Or.inl hzn
    · right
      rw [← hAr_card z hy_lt_z (by omega), hBr_card z hz_le_n]
      refine Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hidx_lt_j : idx < j := Fin.mk_lt_mk.mpr (by omega)
      have hrj_gt_y : y < rbot n ν δ j.1 := by
        by_contra hle; push Not at hle
        have := (rbot_le_iff j.2 y).mp hle; omega
      have hrj_le_z : rbot n ν δ j.1 ≤ z := (rbot_le_iff j.2 z).mpr hj.2
      exact ⟨lt_of_lt_of_le hrj_gt_y (le_trans (rbot_le_bot j.2) (h.2.1 j).1),
        by rw [hz_rc] at hrj_le_z ⊢; exact hrc.2.2.1 j hidx_lt_j hrj_le_z⟩
  · intro r hyr hrz
    rw [← hAr_card r hyr (by omega), hBr_card r (by omega)]
    refine Finset.card_lt_card ⟨fun j hj => ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      -- j cannot be ≤ idx!
      have hidx_lt_j : idx < j := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hj_lt
        · have := ha.1; omega
        · have hle_z : z ≤ h.1 j := by
            rw [hz_rc]
            exact rightClosure_le_left h idx (y + 1) (by omega) hj_lt (by omega)
          omega
      have hrj_gt_y : Rrow n ν δ y ≤ j.1 := by
        by_contra hlt; push Not at hlt
        have hrj := (rbot_le_iff j.2 y).mpr hlt
        have hle := h.2.2 idx j hidx_lt_j (ha.1 ▸ hrj)
        have hiy := ha.1
        omega
      have hj_lt_Rr : j.1 < Rrow n ν δ r := by
        rw [← rbot_le_iff j.2 r]
        exact le_trans (le_trans (rbot_le_bot j.2) (h.2.1 j).1) hj.2
      exact ⟨hrj_gt_y, hj_lt_Rr⟩
    · -- Proper subset: if A_r ⊆ B_r then ∀ j > idx, rbot j ≤ r → h j ≤ r, contradicting minimality of z!
      intro hsub
      have hcontr : z ≤ r := by
        rw [hz_rc]
        refine hrc.2.2.2 r (by omega) (by omega) fun j hidx_lt_j hrj => ?_
        by_cases hjy : h.1 j ≤ y
        · omega
        · push Not at hjy
          have hR_le : Rrow n ν δ y ≤ j.1 := by
            by_contra hlt; push Not at hlt
            have hle := h.2.2 idx j hidx_lt_j (ha.1 ▸ (rbot_le_iff j.2 y).mpr hlt)
            have hiy := ha.1
            omega
          have hR_lt : j.1 < Rrow n ν δ r := (rbot_le_iff j.2 r).mp hrj
          have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hR_le, hR_lt⟩)
          exact (Finset.mem_filter.mp hmem).2.2
      omega
  · intro i
    unfold histH
    rw [hteq]
    by_cases h1 : i.1 = y
    · have h2 : i.1 ≠ z := by omega
      have heq_f : (Finset.univ.filter fun j : Fin (colCount n ν) => Function.update h.1 idx z j = i.1) =
          (Finset.univ.filter fun j : Fin (colCount n ν) => h.1 j = i.1).erase idx := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hj : j = idx
        · subst hj; simp [h2.symm]
        · simp [hj]
      rw [if_pos h1, heq_f, Finset.card_erase_of_mem (by simp [ha.1, h1])]
    · by_cases h2 : i.1 = z
      · have heq_f : (Finset.univ.filter fun j : Fin (colCount n ν) => Function.update h.1 idx z j = i.1) =
            insert idx (Finset.univ.filter fun j : Fin (colCount n ν) => h.1 j = i.1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hj : j = idx
          · subst hj; simp [h2]
          · simp [hj]
        have hnot : idx ∉ Finset.univ.filter (fun j : Fin (colCount n ν) => h.1 j = i.1) := by
          simp [ha.1]; omega
        rw [if_neg h1, if_pos h2, heq_f, Finset.card_insert_of_notMem hnot]
      · rw [if_neg h1, if_neg h2]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hj : j = idx
        · subst hj; simp [ha.1, Ne.symm h1, Ne.symm h2]
        · simp [hj]

lemma exists_ascent_le_of_lt {n : ℕ} {ν δ : ℕ → ℕ} {h₁ h₂ : ValidH n ν δ} (hlt : h₁ < h₂) :
    ∃ idx y, isAsc h₁ idx y ∧ toggle h₁ idx y ≤ h₂ := by
  classical
  have hne_set : ((Finset.univ : Finset (Fin (colCount n ν))).filter
      (fun i => h₁.1 i < h₂.1 i)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have heq : h₁ = h₂ := by
      apply Subtype.ext; funext i
      have hle : h₁.1 i ≤ h₂.1 i := hlt.le i
      have hnot : ¬ h₁.1 i < h₂.1 i := hemp (Finset.mem_univ i)
      omega
    exact hlt.ne heq
  set D := (Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => h₁.1 i < h₂.1 i)
  set y := (D.image h₁.1).min' (hne_set.image h₁.1)
  have hy_mem : y ∈ D.image h₁.1 := Finset.min'_mem _ _
  have hDy_ne : (D.filter (fun i => h₁.1 i = y)).Nonempty := by
    rcases Finset.mem_image.mp hy_mem with ⟨i, hi, heq⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq⟩⟩
  set idx := (D.filter (fun i => h₁.1 i = y)).min' hDy_ne
  have hidx_mem := Finset.min'_mem _ hDy_ne
  rw [Finset.mem_filter] at hidx_mem
  have hidx_D : idx ∈ D := hidx_mem.1
  have hidx_y : h₁.1 idx = y := hidx_mem.2
  have hidx_lt : h₁.1 idx < h₂.1 idx := (Finset.mem_filter.mp hidx_D).2
  have ha : isAsc h₁ idx y := by
    rw [isAsc_iff]
    refine ⟨hidx_y, lt_of_lt_of_le (hidx_y ▸ hidx_lt) (h₂.2.1 idx).2, fun i hi heq => ?_⟩
    have hi_not_D : i ∉ D := fun hiD => by
      have hle : idx ≤ i := Finset.min'_le _ i (Finset.mem_filter.mpr ⟨hiD, heq⟩)
      exact not_lt_of_ge hle hi
    have hi_eq : h₂.1 i = y := by
      have hle : h₁.1 i ≤ h₂.1 i := hlt.le i
      have hnot : ¬ h₁.1 i < h₂.1 i := by simpa [D] using hi_not_D
      omega
    have hr : rbot n ν δ idx.1 ≤ h₂.1 i := by
      rw [hi_eq, ← hidx_y]; exact le_trans (rbot_le_bot idx.2) (h₁.2.1 idx).1
    have := h₂.2.2 i idx hi hr
    omega
  refine ⟨idx, y, ha, fun i => ?_⟩
  rw [toggle_of_isAsc ha]
  by_cases hi : i = idx
  · subst hi
    rw [Function.update_self, nextVal_eq_rightClosure ha]
    have hyn : y < n := ha.2.1
    have hrc := rightClosure_spec h₁ idx (y + 1) (Nat.succ_le_of_lt hyn)
    refine hrc.2.2.2 (h₂.1 idx) (by omega) (h₂.2.1 idx).2 fun j hj hrj => ?_
    exact le_trans (hlt.le j) (h₂.2.2 idx j hj hrj)
  · rw [Function.update_of_ne hi]
    exact hlt.le i

lemma le_iff_reflTransGen_ascent {n : ℕ} {ν δ : ℕ → ℕ} (h₁ h₂ : ValidH n ν δ) :
    h₁ ≤ h₂ ↔ Relation.ReflTransGen (fun a b : ValidH n ν δ => ∃ idx y, isAsc a idx y ∧ b = toggle a idx y) h₁ h₂ := by
  constructor
  · intro hle
    have hdiff : ∀ d : ℕ, ∀ a : ValidH n ν δ, a ≤ h₂ →
        (∑ i : Fin (colCount n ν), (h₂.1 i - a.1 i)) = d →
        Relation.ReflTransGen (fun x y : ValidH n ν δ => ∃ idx r, isAsc x idx r ∧ y = toggle x idx r) a h₂ := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro a ha hd
        by_cases heq : a = h₂
        · subst heq; exact .refl
        · have hlt : a < h₂ := lt_of_le_of_ne ha heq
          obtain ⟨idx, y, hasc, htle⟩ := exists_ascent_le_of_lt hlt
          set a' := toggle a idx y
          have ha'_gt : a.1 idx < a'.1 idx := toggle_gt_of_isAsc hasc
          have ha'_le : a ≤ a' := le_toggle_of_isAsc hasc
          have ha'_sum_lt : (∑ i : Fin (colCount n ν), (h₂.1 i - a'.1 i)) < d := by
            rw [← hd]
            refine Finset.sum_lt_sum (fun i _ => ?_) ⟨idx, Finset.mem_univ idx, ?_⟩
            · have h1 : a.1 i ≤ a'.1 i := ha'_le i
              omega
            · have h2 : a'.1 idx ≤ h₂.1 idx := htle idx
              omega
          exact .head ⟨idx, y, hasc, rfl⟩ (ih _ ha'_sum_lt a' htle rfl)
    exact hdiff _ h₁ hle rfl
  · intro hrt
    induction hrt with
    | refl => exact le_rfl
    | tail _ hstep ih =>
      rcases hstep with ⟨idx, y, hasc, rfl⟩
      exact le_trans ih (le_toggle_of_isAsc hasc)

lemma covers_validH_iff {n : ℕ} {ν δ : ℕ → ℕ} (h₁ h₂ : ValidH n ν δ) :
    (h₁ < h₂ ∧ ∀ z : ValidH n ν δ, h₁ < z → ¬ z < h₂) ↔
      ∃ idx y, isAsc h₁ idx y ∧ h₂ = toggle h₁ idx y := by
  constructor
  · rintro ⟨hlt, hcov⟩
    obtain ⟨idx, y, ha, htle⟩ := exists_ascent_le_of_lt hlt
    have hlt' : h₁ < toggle h₁ idx y := lt_toggle_of_isAsc ha
    rcases lt_or_eq_of_le htle with hlt2 | heq
    · exact (hcov _ hlt' hlt2).elim
    · exact ⟨idx, y, ha, heq.symm⟩
  · rintro ⟨idx, y, ha, rfl⟩
    refine ⟨lt_toggle_of_isAsc ha, fun z h1z hz2 => ?_⟩
    have hz_other : ∀ i ≠ idx, z.1 i = h₁.1 i := by
      intro i hi
      have hle1 : h₁.1 i ≤ z.1 i := h1z.le i
      have hle2 : z.1 i ≤ (toggle h₁ idx y).1 i := hz2.le i
      rw [toggle_of_isAsc ha, Function.update_of_ne hi] at hle2
      omega
    have hz_eq : z.1 = Function.update h₁.1 idx (z.1 idx) := by
      funext i
      by_cases hi : i = idx
      · subst hi; simp
      · simp [hi, hz_other i hi]
    have hz_mem : z.1 idx ∈ validSlice n ν δ h₁.1 idx := by
      classical
      rw [validSlice, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨(z.2.1 idx).1, (z.2.1 idx).2⟩, hz_eq ▸ z.2⟩
    have hz_gt : y < z.1 idx := by
      by_contra hle; push Not at hle
      have hzeq : z = h₁ := by
        apply Subtype.ext; funext i
        by_cases hi : i = idx
        · subst hi
          have h1 : h₁.1 i ≤ z.1 i := h1z.le i
          have h2 : h₁.1 i = y := ha.1
          omega
        · exact hz_other i hi
      exact h1z.ne hzeq.symm
    have hz_lt : z.1 idx < (toggle h₁ idx y).1 idx := by
      by_contra hge; push Not at hge
      have hzeq : z = toggle h₁ idx y := by
        apply Subtype.ext; funext i
        by_cases hi : i = idx
        · subst hi
          have h2 : z.1 i ≤ (toggle h₁ i y).1 i := hz2.le i
          omega
        · rw [toggle_of_isAsc ha, Function.update_of_ne hi]; exact hz_other i hi
      exact hz2.ne hzeq
    rw [toggle_of_isAsc ha, Function.update_self] at hz_lt
    have hle_min : ((validSlice n ν δ h₁.1 idx).filter (fun v => y < v)).min' ha.2.2 ≤ z.1 idx :=
      Finset.min'_le _ (z.1 idx) (Finset.mem_filter.mpr ⟨hz_mem, hz_gt⟩)
    omega

/-- Join-irreducible element `J(idx, y)` = componentwise minimum of `{h : ValidH | h idx > y}`. -/
noncomputable def joinIrred {n : ℕ} {ν δ : ℕ → ℕ}
    (idx : Fin (colCount n ν)) (y : ℕ) (hy : y < n) : ValidH n ν δ := by
  classical
  set S : Finset (ValidH n ν δ) := Finset.univ.filter (fun h => y < h.1 idx)
  have hS : S.Nonempty := ⟨⟨fun _ => n, isValidH_const_n n ν δ⟩, by simp [S, hy]⟩
  exact ⟨fun i => (S.image (fun h : ValidH n ν δ => h.1 i)).min' (hS.image _), by
    refine ⟨fun i => ?_, fun i j hij hr => ?_⟩
    · dsimp only
      have hm := Finset.min'_mem (S.image (fun h : ValidH n ν δ => h.1 i)) (hS.image _)
      rcases Finset.mem_image.mp hm with ⟨h, _, heq⟩
      rw [← heq]
      exact h.2.1 i
    · dsimp only at hr ⊢
      have hmi := Finset.min'_mem (S.image (fun h : ValidH n ν δ => h.1 i)) (hS.image _)
      rcases Finset.mem_image.mp hmi with ⟨h, hmem, heq⟩
      rw [← heq] at hr ⊢
      exact le_trans (Finset.min'_le (S.image (fun g => g.1 j)) (h.1 j)
          (Finset.mem_image_of_mem (fun g => g.1 j) hmem))
        (h.2.2 i j hij hr)⟩

lemma joinIrred_le_iff {n : ℕ} {ν δ : ℕ → ℕ}
    {idx : Fin (colCount n ν)} {y : ℕ} (hy : y < n) (h : ValidH n ν δ) :
    joinIrred (δ := δ) idx y hy ≤ h ↔ y < h.1 idx := by
  classical
  constructor
  · intro hle
    have hidx : (joinIrred (δ := δ) idx y hy).1 idx ≤ h.1 idx := hle idx
    set S : Finset (ValidH n ν δ) := Finset.univ.filter (fun g => y < g.1 idx)
    have hS : S.Nonempty := ⟨⟨fun _ => n, isValidH_const_n n ν δ⟩, by simp [S, hy]⟩
    have hm := Finset.min'_mem (S.image (fun g : ValidH n ν δ => g.1 idx)) (hS.image _)
    rcases Finset.mem_image.mp hm with ⟨g, hg, heq⟩
    have hgy : y < g.1 idx := (Finset.mem_filter.mp hg).2
    have hmin_eq : (joinIrred (δ := δ) idx y hy).1 idx = g.1 idx := heq.symm
    omega
  · intro hlt i
    unfold joinIrred
    dsimp only
    exact Finset.min'_le _ (h.1 i)
      (Finset.mem_image_of_mem (fun g : ValidH n ν δ => g.1 i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hlt⟩))

lemma joinIrred_witness {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ)
    (idx : Fin (colCount n ν)) (y : ℕ) (hbot : bot n ν δ idx.1 ≤ y) (hy : y < n) :
    IsValidH n ν δ (fun j => if j < idx then n else if j = idx then y + 1 else bot n ν δ j.1) := by
  refine ⟨fun j => ?_, fun i j hij hr => ?_⟩
  · by_cases h1 : j < idx
    · simp [h1, (bot_lt_n j.2).le]
    · by_cases h2 : j = idx
      · subst h2; simp; omega
      · simp [h1, h2, (bot_lt_n j.2).le]
  · by_cases hi1 : i < idx
    · simp only [hi1, ↓reduceIte]
      by_cases hj1 : j < idx
      · simp [hj1]
      · by_cases hj2 : j = idx
        · simp [hj2]; omega
        · simp [hj1, hj2, (bot_lt_n j.2).le]
    · by_cases hi2 : i = idx
      · subst hi2
        have hj1 : ¬ j < i := not_lt_of_ge hij.le
        have hj2 : j ≠ i := ne_of_gt hij
        simp only [lt_irrefl, ↓reduceIte, hj1, hj2] at hr ⊢
        rcases rbot_eq_zero_or_eq_bot hδ j.2 with hr0 | hreq
        · have hba := bot_antitone_of_rbot_zero i.2 j.2 hij hr0
          omega
        · omega
      · have hj1 : ¬ j < idx := fun h => hi1 (lt_trans hij h)
        have hj2 : j ≠ idx := fun h => by subst h; exact hi1 hij
        simp only [hi1, hi2, ↓reduceIte, hj1, hj2] at hr ⊢
        rcases rbot_eq_zero_or_eq_bot hδ j.2 with hr0 | hreq
        · exact bot_antitone_of_rbot_zero i.2 j.2 hij hr0
        · omega

lemma joinIrred_injective {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ)
    {idx₁ idx₂ : Fin (colCount n ν)} {y₁ y₂ : ℕ}
    (hb₁ : bot n ν δ idx₁.1 ≤ y₁) (hy₁ : y₁ < n)
    (hb₂ : bot n ν δ idx₂.1 ≤ y₂) (hy₂ : y₂ < n)
    (heq : joinIrred (δ := δ) idx₁ y₁ hy₁ = joinIrred (δ := δ) idx₂ y₂ hy₂) :
    idx₁ = idx₂ ∧ y₁ = y₂ := by
  let w₁ : ValidH n ν δ := ⟨_, joinIrred_witness hδ idx₁ y₁ hb₁ hy₁⟩
  let w₂ : ValidH n ν δ := ⟨_, joinIrred_witness hδ idx₂ y₂ hb₂ hy₂⟩
  have h1le : joinIrred (δ := δ) idx₁ y₁ hy₁ ≤ w₁ :=
    (joinIrred_le_iff hy₁ w₁).mpr (by simp [w₁])
  have h2le : joinIrred (δ := δ) idx₂ y₂ hy₂ ≤ w₂ :=
    (joinIrred_le_iff hy₂ w₂).mpr (by simp [w₂])
  have h1gt : y₁ < (joinIrred (δ := δ) idx₁ y₁ hy₁).1 idx₁ :=
    (joinIrred_le_iff hy₁ _).mp le_rfl
  have h2gt : y₂ < (joinIrred (δ := δ) idx₂ y₂ hy₂).1 idx₂ :=
    (joinIrred_le_iff hy₂ _).mp le_rfl
  have hidx_eq : idx₁ = idx₂ := by
    rcases lt_trichotomy idx₁ idx₂ with hlt | heqi | hgt
    · have hle := h1le idx₂
      rw [heq] at hle
      have hnot1 : ¬ idx₂ < idx₁ := not_lt_of_ge hlt.le
      have hnot2 : idx₂ ≠ idx₁ := ne_of_gt hlt
      simp only [w₁, hnot1, hnot2, ↓reduceIte] at hle
      omega
    · exact heqi
    · have hle := h2le idx₁
      rw [← heq] at hle
      have hnot1 : ¬ idx₁ < idx₂ := not_lt_of_ge hgt.le
      have hnot2 : idx₁ ≠ idx₂ := ne_of_gt hgt
      simp only [w₂, hnot1, hnot2, ↓reduceIte] at hle
      omega
  subst hidx_eq
  have hle1 := h1le idx₁
  have hle2 := h2le idx₁
  simp only [w₁, w₂, lt_irrefl, ↓reduceIte] at hle1 hle2
  have hval : (joinIrred (δ := δ) idx₁ y₁ hy₁).1 idx₁ =
      (joinIrred (δ := δ) idx₁ y₂ hy₂).1 idx₁ := by rw [heq]
  exact ⟨rfl, by omega⟩

lemma label_validH {n : ℕ} {ν δ : ℕ → ℕ}
    {h₁ h₂ : ValidH n ν δ} {idx : Fin (colCount n ν)} {y : ℕ}
    (ha : isAsc h₁ idx y) (heq : h₂ = toggle h₁ idx y) :
    let j := joinIrred (δ := δ) idx y ha.2.1
    j ≤ h₂ ∧ ¬ j ≤ h₁ ∧ ∀ z : ValidH n ν δ, z ≤ h₂ → ¬ z ≤ h₁ → j ≤ z := by
  subst heq
  dsimp only
  have hgt : y < (toggle h₁ idx y).1 idx := by
    rw [toggle_of_isAsc ha, Function.update_self]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ ha.2.2)).2
  refine ⟨(joinIrred_le_iff ha.2.1 _).mpr hgt, ?_, ?_⟩
  · rw [joinIrred_le_iff ha.2.1, ha.1]; exact lt_irrefl _
  · intro z hz2 hz1
    rw [joinIrred_le_iff ha.2.1]
    by_contra hle; push Not at hle
    apply hz1
    intro i
    by_cases hi : i = idx
    · subst hi; rw [ha.1]; exact hle
    · have := hz2 i
      rwa [toggle_of_isAsc ha, Function.update_of_ne hi] at this

/-! ### Section 4: Slow-motion Rowmotion on `ValidH` -/

/-- Box order: `(idx₁, y₁)` comes strictly BEFORE `(idx₂, y₂)` in top-to-bottom, right-to-left order
iff `y₂ < y₁ ∨ (y₂ = y₁ ∧ idx₂ < idx₁)`. -/
def boxBefore {M : ℕ} (b₁ b₂ : Fin M × ℕ) : Prop :=
  b₂.2 < b₁.2 ∨ (b₂.2 = b₁.2 ∧ b₂.1 < b₁.1)

lemma isAsc_toggle_of_boxBefore {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    {b₁ b₂ : Fin (colCount n ν) × ℕ} (hord : boxBefore b₁ b₂) :
    isAsc (toggle h b₁.1 b₁.2) b₂.1 b₂.2 ↔ isAsc h b₂.1 b₂.2 := by
  suffices hfwd : ∀ (g : ValidH n ν δ), isAsc g b₁.1 b₁.2 →
      (isAsc (toggle g b₁.1 b₁.2) b₂.1 b₂.2 ↔ isAsc g b₂.1 b₂.2) by
    by_cases ha : isAsc h b₁.1 b₁.2
    · exact hfwd h ha
    · by_cases hd : isDesc h b₁.1 b₁.2
      · have ha' := isAsc_toggle_of_isDesc hd
        have := hfwd (toggle h b₁.1 b₁.2) ha'
        rw [toggle_involutive] at this
        exact this.symm
      · rw [toggle_of_neither ha hd]
  intro g ha
  set z := ((validSlice n ν δ g.1 b₁.1).filter (fun v => b₁.2 < v)).min' ha.2.2
  have hz_gt : b₁.2 < z := (Finset.mem_filter.mp (Finset.min'_mem _ ha.2.2)).2
  have hteq : (toggle g b₁.1 b₁.2).1 = Function.update g.1 b₁.1 z := toggle_of_isAsc ha
  rw [isAsc_iff, isAsc_iff, hteq]
  rcases hord with hy | ⟨hy, hx⟩
  · -- b₂.2 < b₁.2: neither g b₁.1 = b₁.2 nor z > b₁.2 equals b₂.2!
    have hne_idx : b₂.1 ≠ b₁.1 ∨ (g.1 b₁.1 ≠ b₂.2 ∧ z ≠ b₂.2) := by
      right; exact ⟨by rw [ha.1]; omega, by omega⟩
    have hval_iff : ∀ i, Function.update g.1 b₁.1 z i = b₂.2 ↔ g.1 i = b₂.2 := by
      intro i
      by_cases hi : i = b₁.1
      · subst hi; rw [Function.update_self, ha.1]; omega
      · rw [Function.update_of_ne hi]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(hval_iff _).mp h1, h2, fun i hi heq => h3 i hi ((hval_iff i).mpr heq)⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(hval_iff _).mpr h1, h2, fun i hi heq => h3 i hi ((hval_iff i).mp heq)⟩
  · -- b₂.2 = b₁.2 and b₂.1 < b₁.1: for all i ≤ b₂.1, i ≠ b₁.1!
    have hne : b₂.1 ≠ b₁.1 := ne_of_lt hx
    rw [Function.update_of_ne hne]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun i hi => ?_⟩
      have hine : i ≠ b₁.1 := ne_of_lt (lt_trans hi hx)
      simpa [Function.update_of_ne hine] using h3 i hi
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun i hi => ?_⟩
      have hine : i ≠ b₁.1 := ne_of_lt (lt_trans hi hx)
      rw [Function.update_of_ne hine]
      exact h3 i hi

lemma isDesc_toggle_of_boxBefore {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    {b₁ b₂ : Fin (colCount n ν) × ℕ} (hord : boxBefore b₂ b₁) :
    isDesc (toggle h b₁.1 b₁.2) b₂.1 b₂.2 ↔ isDesc h b₂.1 b₂.2 := by
  suffices hfwd : ∀ (g : ValidH n ν δ), isAsc g b₁.1 b₁.2 →
      (isDesc (toggle g b₁.1 b₁.2) b₂.1 b₂.2 ↔ isDesc g b₂.1 b₂.2) by
    by_cases ha : isAsc h b₁.1 b₁.2
    · exact hfwd h ha
    · by_cases hd : isDesc h b₁.1 b₁.2
      · have ha' := isAsc_toggle_of_isDesc hd
        have := hfwd (toggle h b₁.1 b₁.2) ha'
        rw [toggle_involutive] at this
        exact this.symm
      · rw [toggle_of_neither ha hd]
  intro g ha
  set g' := toggle g b₁.1 b₁.2
  set z := ((validSlice n ν δ g.1 b₁.1).filter (fun v => b₁.2 < v)).min' ha.2.2
  have hz_gt : b₁.2 < z := (Finset.mem_filter.mp (Finset.min'_mem _ ha.2.2)).2
  have hyn : b₁.2 < n := ha.2.1
  have hz_rc : z = rightClosure g b₁.1 (b₁.2 + 1) (Nat.succ_le_of_lt hyn) := nextVal_eq_rightClosure ha
  have hrc := rightClosure_spec g b₁.1 (b₁.2 + 1) (Nat.succ_le_of_lt hyn)
  have hteq : g'.1 = Function.update g.1 b₁.1 z := toggle_of_isAsc ha
  -- Case 1: b₂.1 = b₁.1 (then b₁.2 < b₂.2!)
  by_cases hcol : b₂.1 = b₁.1
  · have hy_lt : b₁.2 < b₂.2 := by
      rcases hord with h1 | ⟨_, h2⟩
      · exact h1
      · rw [hcol] at h2; exact (lt_irrefl _ h2).elim
    have hnot_g : ¬ isDesc g b₂.1 b₂.2 := by
      intro hd; have := hd.1; rw [hcol, ha.1] at this; omega
    have hnot_g' : ¬ isDesc g' b₂.1 b₂.2 := by
      intro hd
      have hd1 := isDesc_toggle_of_isAsc ha
      rw [hcol] at hd
      have hle1 : (toggle g b₁.1 b₁.2).1 b₁.1 ≤ b₂.2 := hd1.2.2 b₂.2 hd.2.1 hy_lt
      have hlt2 : b₂.2 < (toggle g b₁.1 b₁.2).1 b₁.1 := hd.1
      omega
    exact iff_of_false hnot_g' hnot_g
  · -- Case 2: b₂.1 ≠ b₁.1, so g'.1 b₂.1 = g.1 b₂.1!
    have hval_eq : g'.1 b₂.1 = g.1 b₂.1 := by rw [hteq, Function.update_of_ne hcol]
    have hslice_eq : b₂.2 < g.1 b₂.1 → ∀ v, b₂.2 ≤ v → v ≤ g.1 b₂.1 →
        (v ∈ validSlice n ν δ g'.1 b₂.1 ↔ v ∈ validSlice n ν δ g.1 b₂.1) := by
      intro hlt_v v hv1 hv2
      rw [mem_validSlice_iff, mem_validSlice_iff]
      rcases lt_or_gt_of_ne hcol with h2lt1 | h1lt2
      · -- Subcase A: b₂.1 < b₁.1 (so b₁.2 < b₂.2 ≤ v!)
        have hy_lt : b₁.2 < b₂.2 := by
          rcases hord with h1 | ⟨_, h2⟩
          · exact h1
          · exact (not_lt_of_ge h2lt1.le h2).elim
        constructor
        · rintro ⟨hb, hn, hL, hR⟩
          refine ⟨hb, hn, fun i hi hr => ?_, fun j hj hr => ?_⟩
          · have hine : i ≠ b₁.1 := ne_of_lt (lt_trans hi h2lt1)
            exact hL i hi (by rwa [hteq, Function.update_of_ne hine]) |> fun h => by
              rwa [hteq, Function.update_of_ne hine] at h
          · by_cases hjeq : j = b₁.1
            · subst hjeq; rw [ha.1]; omega
            · have := hR j hj hr
              rwa [hteq, Function.update_of_ne hjeq] at this
        · rintro ⟨hb, hn, hL, hR⟩
          refine ⟨hb, hn, fun i hi hr => ?_, fun j hj hr => ?_⟩
          · have hine : i ≠ b₁.1 := ne_of_lt (lt_trans hi h2lt1)
            rw [hteq, Function.update_of_ne hine] at hr ⊢
            exact hL i hi hr
          · by_cases hjeq : j = b₁.1
            · subst hjeq
              rw [hteq, Function.update_self, hz_rc]
              refine hrc.2.2.2 v (by omega) hn fun k hk hrk => ?_
              exact hR k (lt_trans h2lt1 hk) hrk
            · rw [hteq, Function.update_of_ne hjeq]
              exact hR j hj hr
      · -- Subcase B: b₁.1 < b₂.1 (and b₁.2 ≤ b₂.2 < g.1 b₂.1!)
        have hy_le : b₁.2 ≤ b₂.2 := by
          rcases hord with h1 | ⟨h1, _⟩ <;> omega
        have hr2_gt_y : b₁.2 < rbot n ν δ b₂.1.1 := by
          by_contra hle; push Not at hle
          have hle2 := g.2.2 b₁.1 b₂.1 h1lt2 (ha.1 ▸ hle)
          have h1eq := ha.1
          omega
        constructor
        · rintro ⟨hb, hn, hL, hR⟩
          refine ⟨hb, hn, fun i hi hr => ?_, fun j hj hr => ?_⟩
          · by_cases hieq : i = b₁.1
            · subst hieq; rw [ha.1] at hr; omega
            · have := hL i hi (by rwa [hteq, Function.update_of_ne hieq])
              rwa [hteq, Function.update_of_ne hieq] at this
          · have hjne : j ≠ b₁.1 := ne_of_gt (lt_trans h1lt2 hj)
            have := hR j hj hr
            rwa [hteq, Function.update_of_ne hjne] at this
        · rintro ⟨hb, hn, hL, hR⟩
          refine ⟨hb, hn, fun i hi hr => ?_, fun j hj hr => ?_⟩
          · by_cases hieq : i = b₁.1
            · subst hieq
              rw [hteq, Function.update_self] at hr ⊢
              have hg'le : g.1 b₂.1 ≤ z := by
                have := g'.2.2 b₁.1 b₂.1 h1lt2 (by rwa [hteq, Function.update_self])
                rwa [hval_eq, hteq, Function.update_self] at this
              omega
            · rw [hteq, Function.update_of_ne hieq] at hr ⊢
              exact hL i hi hr
          · have hjne : j ≠ b₁.1 := ne_of_gt (lt_trans h1lt2 hj)
            rw [hteq, Function.update_of_ne hjne]
            exact hR j hj hr
    unfold isDesc
    rw [hval_eq]
    constructor
    · rintro ⟨hlt, hmem, hmax⟩
      refine ⟨hlt, (hslice_eq hlt b₂.2 le_rfl hlt.le).mp hmem, fun v hv hyv => ?_⟩
      by_cases hle : v ≤ g.1 b₂.1
      · exact hmax v ((hslice_eq hlt v hyv.le hle).mpr hv) hyv
      · omega
    · rintro ⟨hlt, hmem, hmax⟩
      refine ⟨hlt, (hslice_eq hlt b₂.2 le_rfl hlt.le).mpr hmem, fun v hv hyv => ?_⟩
      by_cases hle : v ≤ g.1 b₂.1
      · exact hmax v ((hslice_eq hlt v hyv.le hle).mp hv) hyv
      · omega

/-- List of all boxes of `F_{δ, ν}` in top-to-bottom (`y = n-1, ..., 0`),
right-to-left (`idx = M-1, ..., 0`) order. -/
noncomputable def allBoxes (n : ℕ) (ν δ : ℕ → ℕ) : List (Fin (colCount n ν) × ℕ) :=
  ((List.range n).reverse.flatMap fun y =>
    ((List.finRange (colCount n ν)).reverse.filter fun idx =>
      decide (bot n ν δ idx.1 ≤ y)).map fun idx => (idx, y))

lemma mem_allBoxes_iff {n : ℕ} {ν δ : ℕ → ℕ} (b : Fin (colCount n ν) × ℕ) :
    b ∈ allBoxes n ν δ ↔ bot n ν δ b.1.1 ≤ b.2 ∧ b.2 < n := by
  simp only [allBoxes, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hyn, idx, hbot, rfl⟩
    exact ⟨hbot, hyn⟩
  · rintro ⟨hbot, hyn⟩
    exact ⟨b.2, hyn, b.1, hbot, rfl⟩

lemma pairwise_boxBefore_allBoxes (n : ℕ) (ν δ : ℕ → ℕ) :
    (allBoxes n ν δ).Pairwise boxBefore := by
  unfold allBoxes
  rw [List.pairwise_flatMap]
  refine ⟨fun y _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_reverse]
    have hfin : (List.finRange (colCount n ν)).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp [hij]
    exact hfin.imp fun {a b} hab => Or.inr ⟨rfl, hab⟩
  · have hrev : (List.range n).reverse.Pairwise (· > ·) := by
      rw [List.pairwise_reverse]
      exact List.pairwise_lt_range
    refine hrev.imp fun {y₁ y₂} hy b₁ hb₁ b₂ hb₂ => ?_
    simp only [List.mem_map, List.mem_filter] at hb₁ hb₂
    rcases hb₁ with ⟨_, _, rfl⟩
    rcases hb₂ with ⟨_, _, rfl⟩
    exact Or.inl hy

/-- Apply a list of box toggles in sequence. -/
noncomputable def applyToggles {n : ℕ} {ν δ : ℕ → ℕ}
    (bs : List (Fin (colCount n ν) × ℕ)) (h : ValidH n ν δ) : ValidH n ν δ :=
  bs.foldl (fun cur b => toggle cur b.1 b.2) h

lemma applyToggles_append {n : ℕ} {ν δ : ℕ → ℕ}
    (bs₁ bs₂ : List (Fin (colCount n ν) × ℕ)) (h : ValidH n ν δ) :
    applyToggles (bs₁ ++ bs₂) h = applyToggles bs₂ (applyToggles bs₁ h) :=
  List.foldl_append

lemma applyToggles_reverse_cancel {n : ℕ} {ν δ : ℕ → ℕ}
    (bs : List (Fin (colCount n ν) × ℕ)) (h : ValidH n ν δ) :
    applyToggles bs.reverse (applyToggles bs h) = h := by
  induction bs generalizing h with
  | nil => rfl
  | cons b tl ih =>
    have h1 : applyToggles (b :: tl) h = applyToggles tl (toggle h b.1 b.2) := rfl
    rw [h1, List.reverse_cons, applyToggles_append, ih]
    exact toggle_involutive h b.1 b.2

noncomputable def applyTogglesPerm {n : ℕ} {ν δ : ℕ → ℕ}
    (bs : List (Fin (colCount n ν) × ℕ)) : Equiv.Perm (ValidH n ν δ) where
  toFun := applyToggles bs
  invFun := applyToggles bs.reverse
  left_inv h := applyToggles_reverse_cancel bs h
  right_inv h := by
    have := applyToggles_reverse_cancel bs.reverse h
    simpa using this

/-- Slow-motion rowmotion permutation on `ValidH n ν δ`. -/
noncomputable def rowPerm (n : ℕ) (ν δ : ℕ → ℕ) : Equiv.Perm (ValidH n ν δ) :=
  applyTogglesPerm (allBoxes n ν δ)

lemma slow_motion_invariant {n : ℕ} {ν δ : ℕ → ℕ}
    (bs : List (Fin (colCount n ν) × ℕ)) (hpw : bs.Pairwise boxBefore) (h : ValidH n ν δ) :
    (∀ b ∈ bs, (isDesc (applyToggles bs h) b.1 b.2 ↔ isAsc h b.1 b.2)) ∧
    (∀ b, (∀ b' ∈ bs, boxBefore b' b) → (isAsc (applyToggles bs h) b.1 b.2 ↔ isAsc h b.1 b.2)) ∧
    (∀ b, (∀ b' ∈ bs, boxBefore b b') → (isDesc (applyToggles bs h) b.1 b.2 ↔ isDesc h b.1 b.2)) := by
  induction bs generalizing h with
  | nil => simp [applyToggles]
  | cons b₀ tl ih =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨h1, h2, h3⟩ := ih hpw.2 (toggle h b₀.1 b₀.2)
    have heq : applyToggles (b₀ :: tl) h = applyToggles tl (toggle h b₀.1 b₀.2) := rfl
    rw [heq]
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with heqb | hbtl
      · rw [heqb, h3 b₀ hpw.1, isDesc_toggle_self]
      · rw [h1 b hbtl, isAsc_toggle_of_boxBefore h (hpw.1 b hbtl)]
    · intro b hb
      rw [h2 b (fun b' hb' => hb b' (List.mem_cons_of_mem _ hb')),
        isAsc_toggle_of_boxBefore h (hb b₀ List.mem_cons_self)]
    · intro b hb
      rw [h3 b (fun b' hb' => hb b' (List.mem_cons_of_mem _ hb')),
        isDesc_toggle_of_boxBefore h (hb b₀ List.mem_cons_self)]

lemma isDesc_rowPerm_iff_isAsc {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    (idx : Fin (colCount n ν)) (y : ℕ) :
    isDesc (rowPerm n ν δ h) idx y ↔ isAsc h idx y := by
  by_cases hmem : (idx, y) ∈ allBoxes n ν δ
  · exact (slow_motion_invariant _ (pairwise_boxBefore_allBoxes n ν δ) h).1 (idx, y) hmem
  · rw [mem_allBoxes_iff] at hmem
    have hna : ¬ isAsc h idx y := by
      intro ha
      have hb : bot n ν δ idx.1 ≤ y := ha.1 ▸ (h.2.1 idx).1
      exact hmem ⟨hb, ha.2.1⟩
    have hnd : ¬ isDesc (rowPerm n ν δ h) idx y := by
      intro hd
      have hvm := mem_validSlice_iff.mp hd.2.1
      have hyn : y < n := lt_of_lt_of_le hd.1 ((rowPerm n ν δ h).2.1 idx).2
      exact hmem ⟨hvm.1, hyn⟩
    exact iff_of_false hnd hna

end TamariSec34

namespace TamariDistRow

/-! ### Section 5A: Distributive rowmotion `distRow` and the Duplicate-Insertion Lemma -/

def IsDistValid (n k : ℕ) (bs v : List ℕ) : Prop :=
  bs.length = v.length ∧
  (∀ c, c < bs.length → k ≤ bs.getD c k ∧ bs.getD c k ≤ n) ∧
  (∀ c, c + 1 < bs.length → bs.getD (c + 1) k ≤ bs.getD c k) ∧
  (∀ c, c < v.length → bs.getD c k ≤ v.getD c k ∧ v.getD c k ≤ n) ∧
  (∀ c, c + 1 < v.length → v.getD (c + 1) k ≤ v.getD c k)

def distHi (n : ℕ) (v : List ℕ) (col : ℕ) : ℕ :=
  if col = 0 then n else v.getD (col - 1) n

def distToggle (n k : ℕ) (bs v : List ℕ) (col y : ℕ) : List ℕ :=
  let lo := max (bs.getD col k) (v.getD (col + 1) k)
  let hi := distHi n v col
  let cur := v.getD col k
  if cur = y ∧ y + 1 ≤ hi then v.set col (y + 1)
  else if cur = y + 1 ∧ lo ≤ y then v.set col y
  else v

def distSweepFrom (n k : ℕ) (bs : List ℕ) (y : ℕ) : ℕ → List ℕ → List ℕ
  | 0, v => v
  | m + 1, v => distSweepFrom n k bs y m (distToggle n k bs v m y)

def distRowSweep (n k : ℕ) (bs v : List ℕ) (y : ℕ) : List ℕ :=
  distSweepFrom n k bs y v.length v

def distRowFrom (n k : ℕ) (bs : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, v => v
  | m + 1, v =>
    if k ≤ m then distRowFrom n k bs m (distRowSweep n k bs v m)
    else v

def distRow (n k : ℕ) (bs v : List ℕ) : List ℕ :=
  distRowFrom n k bs n v

lemma list_ext_getD {u v : List ℕ} (d : ℕ) (hlen : u.length = v.length)
    (h : ∀ c < u.length, u.getD c d = v.getD c d) : u = v := by
  apply List.ext_getElem hlen
  intro c hc1 hc2
  have := h c hc1
  simpa only [List.getD, List.getElem?_eq_getElem hc1, List.getElem?_eq_getElem hc2,
    Option.getD_some] using this

lemma getD_set_eq (v : List ℕ) (col x d : ℕ) (h : col < v.length) :
    (v.set col x).getD col d = x := by
  simp [List.getD, h]

lemma getD_set_ne (v : List ℕ) (col c x d : ℕ) (hne : c ≠ col) :
    (v.set col x).getD c d = v.getD c d := by
  simp only [List.getD, List.getElem?_set, if_neg hne.symm]

lemma distToggle_length (n k : ℕ) (bs v : List ℕ) (col y : ℕ) :
    (distToggle n k bs v col y).length = v.length := by
  unfold distToggle
  dsimp only
  split_ifs <;> simp

lemma distSweepFrom_length (n k : ℕ) (bs : List ℕ) (y m : ℕ) (v : List ℕ) :
    (distSweepFrom n k bs y m v).length = v.length := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih => simp only [distSweepFrom, ih, distToggle_length]

lemma distRowSweep_length (n k : ℕ) (bs v : List ℕ) (y : ℕ) :
    (distRowSweep n k bs v y).length = v.length :=
  distSweepFrom_length n k bs y v.length v

lemma distRowFrom_length (n k : ℕ) (bs : List ℕ) (m : ℕ) (v : List ℕ) :
    (distRowFrom n k bs m v).length = v.length := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    simp only [distRowFrom]
    split_ifs
    · rw [ih, distRowSweep_length]
    · rfl

lemma distValid_antitone {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v)
    {i j : ℕ} (hij : i ≤ j) (hj : j < v.length) :
    v.getD j k ≤ v.getD i k := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_trans (hv.2.2.2.2 j hj) (ih (by omega) (by omega))

lemma distValid_bs_antitone {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v)
    {i j : ℕ} (hij : i ≤ j) (hj : j < bs.length) :
    bs.getD j k ≤ bs.getD i k := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_trans (hv.2.2.1 j hj) (ih (by omega) (by omega))

lemma distValid_getD_ge_k {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v) (c : ℕ) :
    k ≤ v.getD c k := by
  by_cases hc : c < v.length
  · have h1 := (hv.2.1 c (hv.1.symm ▸ hc)).1
    have h2 := (hv.2.2.2.1 c hc).1
    omega
  · simp [List.getD, List.getElem?_eq_none (by omega : v.length ≤ c)]

lemma distValid_getD_eq_n_of_lt {n k : ℕ} {v : List ℕ} {c : ℕ} (hc : c < v.length) :
    v.getD c n = v.getD c k := by
  simp [List.getD, hc]

lemma distToggle_valid {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v)
    {m y : ℕ} (hm : m < v.length) (hy2 : y < n) :
    IsDistValid n k bs (distToggle n k bs v m y) := by
  set v1 := distToggle n k bs v m y
  have hv1_len : v1.length = v.length := distToggle_length n k bs v m y
  have hv1_val : ∀ c ≠ m, v1.getD c k = v.getD c k := by
    intro c hc
    show (distToggle n k bs v m y).getD c k = v.getD c k
    unfold distToggle
    dsimp only
    split_ifs
    · exact getD_set_ne v m c _ k hc
    · exact getD_set_ne v m c _ k hc
    · rfl
  have hhi_eq : distHi n v m = if m = 0 then n else v.getD (m - 1) k := by
    unfold distHi
    by_cases hm0 : m = 0
    · simp [hm0]
    · simp only [hm0, ↓reduceIte]
      exact distValid_getD_eq_n_of_lt (by omega)
  refine ⟨hv.1.trans hv1_len.symm, hv.2.1, hv.2.2.1, fun c hc => ?_, fun c hc => ?_⟩
  · by_cases hcm : c = m
    · subst hcm
      change bs.getD c k ≤ (distToggle n k bs v c y).getD c k ∧
        (distToggle n k bs v c y).getD c k ≤ n
      unfold distToggle
      dsimp only
      split_ifs with h1 h2
      · rw [getD_set_eq v c (y + 1) k hm]
        have hb := (hv.2.2.2.1 c hm).1
        omega
      · rw [getD_set_eq v c y k hm]
        have hlo : max (bs.getD c k) (v.getD (c + 1) k) ≤ y := h2.2
        have := le_trans (le_max_left _ _) hlo
        omega
      · exact hv.2.2.2.1 c hm
    · rw [hv1_val c hcm]; exact hv.2.2.2.1 c (hv1_len ▸ hc)
  · rw [hv1_len] at hc
    by_cases h1 : c = m
    · subst h1
      rw [hv1_val (c + 1) (by omega)]
      change v.getD (c + 1) k ≤ (distToggle n k bs v c y).getD c k
      unfold distToggle
      dsimp only
      split_ifs with ha hd
      · rw [getD_set_eq v c (y + 1) k hm]
        have := hv.2.2.2.2 c hc; omega
      · rw [getD_set_eq v c y k hm]
        exact le_trans (le_max_right _ _) hd.2
      · exact hv.2.2.2.2 c hc
    · by_cases h2 : c + 1 = m
      · rw [hv1_val c h1, h2]
        change (distToggle n k bs v m y).getD m k ≤ v.getD c k
        have hm0 : m ≠ 0 := by omega
        have hhi_m : distHi n v m = v.getD c k := by
          rw [hhi_eq, if_neg hm0, show m - 1 = c from by omega]
        unfold distToggle
        dsimp only
        rw [hhi_m]
        split_ifs with ha hd
        · rw [getD_set_eq v m (y + 1) k hm]
          exact ha.2
        · rw [getD_set_eq v m y k hm]
          have := hv.2.2.2.2 c hc; rw [h2] at this; omega
        · rw [← h2]; exact hv.2.2.2.2 c hc
      · rw [hv1_val c h1, hv1_val (c + 1) h2]
        exact hv.2.2.2.2 c hc

lemma distSweepFrom_valid {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v)
    {y m : ℕ} (hy2 : y < n) (hm : m ≤ v.length) :
    IsDistValid n k bs (distSweepFrom n k bs y m v) := by
  induction m generalizing v with
  | zero => exact hv
  | succ m ih =>
    have hv1 := distToggle_valid hv (m := m) (by omega) hy2
    exact ih hv1 (by rw [distToggle_length]; omega)

lemma distRowSweep_valid {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v)
    {y : ℕ} (hy2 : y < n) :
    IsDistValid n k bs (distRowSweep n k bs v y) :=
  distSweepFrom_valid hv hy2 le_rfl

lemma distSweepFrom_closed {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v)
    {y : ℕ} (hy1 : k ≤ y) (hy2 : y < n)
    (m : ℕ) (hm : m ≤ v.length) :
    (∀ c, m ≤ c → (distSweepFrom n k bs y m v).getD c k = v.getD c k) ∧
    (∀ c < m, (distSweepFrom n k bs y m v).getD c k =
      if ∃ j < m, v.getD j k = y then
        if v.getD c k = y ∧ (c = 0 ∨ y < v.getD (c - 1) k) then y + 1 else v.getD c k
      else if v.getD m k ≤ y then
        if v.getD c k = y + 1 ∧ bs.getD c k ≤ y then y else v.getD c k
      else
        v.getD c k) := by
  induction m generalizing v with
  | zero =>
    refine ⟨fun c _ => rfl, fun c hc => by omega⟩
  | succ m ih =>
    set v1 := distToggle n k bs v m y
    have hm_lt : m < v.length := by omega
    have hv1_len : v1.length = v.length := distToggle_length n k bs v m y
    have hv1_val : ∀ c ≠ m, v1.getD c k = v.getD c k := by
      intro c hc
      show (distToggle n k bs v m y).getD c k = v.getD c k
      unfold distToggle
      dsimp only
      split_ifs
      · exact getD_set_ne v m c _ k hc
      · exact getD_set_ne v m c _ k hc
      · rfl
    have hhi_eq : distHi n v m = if m = 0 then n else v.getD (m - 1) k := by
      unfold distHi
      by_cases hm0 : m = 0
      · simp [hm0]
      · simp only [hm0, ↓reduceIte]
        exact distValid_getD_eq_n_of_lt (by omega)
    have hv1_m : v1.getD m k =
        if v.getD m k = y ∧ (m = 0 ∨ y < v.getD (m - 1) k) then y + 1
        else if v.getD m k = y + 1 ∧ bs.getD m k ≤ y ∧ v.getD (m + 1) k ≤ y then y
        else v.getD m k := by
      show (distToggle n k bs v m y).getD m k = _
      unfold distToggle
      dsimp only
      rw [hhi_eq]
      have hcond1 : (v.getD m k = y ∧ y + 1 ≤ if m = 0 then n else v.getD (m - 1) k) ↔
          (v.getD m k = y ∧ (m = 0 ∨ y < v.getD (m - 1) k)) := by
        by_cases hm0 : m = 0
        · simp [hm0, Nat.succ_le_of_lt hy2]
        · simp [hm0]
      have hcond2 : (v.getD m k = y + 1 ∧ max (bs.getD m k) (v.getD (m + 1) k) ≤ y) ↔
          (v.getD m k = y + 1 ∧ bs.getD m k ≤ y ∧ v.getD (m + 1) k ≤ y) := by
        simp
      by_cases c1 : v.getD m k = y ∧ (m = 0 ∨ y < v.getD (m - 1) k)
      · rw [if_pos (hcond1.mpr c1), if_pos c1, getD_set_eq v m (y + 1) k hm_lt]
      · rw [if_neg (mt hcond1.mp c1), if_neg c1]
        by_cases c2 : v.getD m k = y + 1 ∧ bs.getD m k ≤ y ∧ v.getD (m + 1) k ≤ y
        · rw [if_pos (hcond2.mpr c2), if_pos c2, getD_set_eq v m y k hm_lt]
        · rw [if_neg (mt hcond2.mp c2), if_neg c2]
    have hv1_valid := distToggle_valid hv hm_lt hy2
    obtain ⟨ih_ge, ih_lt⟩ := ih hv1_valid (by rw [hv1_len]; omega)
    have hstep_eq : distSweepFrom n k bs y (m + 1) v = distSweepFrom n k bs y m v1 := rfl
    rw [hstep_eq]
    have hex1_iff : (∃ j < m, v1.getD j k = y) ↔ (∃ j < m, v.getD j k = y) := by
      constructor <;> rintro ⟨j, hj, heq⟩ <;> refine ⟨j, hj, ?_⟩
      · rwa [hv1_val j (by omega)] at heq
      · rwa [hv1_val j (by omega)]
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rw [ih_ge c (by omega), hv1_val c (by omega)]
    · by_cases hcm : c = m
      · subst hcm
        rw [ih_ge c le_rfl, hv1_m]
        by_cases hvy : v.getD c k = y
        · have hex : ∃ j < c + 1, v.getD j k = y := ⟨c, Nat.lt_succ_self c, hvy⟩
          rw [if_pos hex]
          by_cases hf : c = 0 ∨ y < v.getD (c - 1) k
          · rw [if_pos ⟨hvy, hf⟩, if_pos ⟨hvy, hf⟩]
          · rw [if_neg (fun h => hf h.2), if_neg (by omega : ¬ (v.getD c k = y + 1 ∧ bs.getD c k ≤ y ∧ v.getD (c + 1) k ≤ y)),
              if_neg (fun h => hf h.2)]
        · by_cases hvy1 : v.getD c k = y + 1
          · have hno : ¬ ∃ j < c + 1, v.getD j k = y := by
              rintro ⟨j, hj, hjeq⟩
              have := distValid_antitone hv (by omega : j ≤ c) hm_lt
              omega
            rw [if_neg hno, if_neg (fun h => hvy h.1)]
            by_cases hnext : v.getD (c + 1) k ≤ y
            · rw [if_pos hnext]
              by_cases hbs : bs.getD c k ≤ y
              · rw [if_pos ⟨hvy1, hbs, hnext⟩, if_pos ⟨hvy1, hbs⟩]
              · rw [if_neg (fun h => hbs h.2.1), if_neg (fun h => hbs h.2)]
            · rw [if_neg hnext, if_neg (fun h => hnext h.2.2)]
          · have hneq1 : ¬ (v.getD c k = y ∧ (c = 0 ∨ y < v.getD (c - 1) k)) := fun h => hvy h.1
            have hneq2 : ¬ (v.getD c k = y + 1 ∧ bs.getD c k ≤ y ∧ v.getD (c + 1) k ≤ y) :=
              fun h => hvy1 h.1
            rw [if_neg hneq1, if_neg hneq2]
            split_ifs with h1 h2 h3
            · rfl
            · exact (hvy1 h3.1).elim
            · rfl
            · rfl
      · -- c < m
        have hclt : c < m := by omega
        rw [ih_lt c hclt, hv1_val c hcm]
        have hprev_eq : (c = 0 ∨ y < (distToggle n k bs v m y).getD (c - 1) k) ↔
            (c = 0 ∨ y < v.getD (c - 1) k) := by
          by_cases hc0 : c = 0
          · simp [hc0]
          · simp only [hc0, false_or]
            exact by rw [show (distToggle n k bs v m y).getD (c - 1) k = v.getD (c - 1) k from
              hv1_val (c - 1) (by omega)]
        simp only [hprev_eq]
        -- Case split on whether ∃ j < m, v j = y!
        by_cases hex_m : ∃ j < m, v.getD j k = y
        · have hex_m1 : ∃ j < m + 1, v.getD j k = y := by
            rcases hex_m with ⟨j, hj, heq⟩; exact ⟨j, by omega, heq⟩
          rw [if_pos (hex1_iff.mpr hex_m), if_pos hex_m1]
        · rw [if_neg (mt hex1_iff.mp hex_m)]
          -- Now NO j < m has v j = y. Split on v m = y vs v m = y + 1 vs other!
          by_cases hvm_y : v.getD m k = y
          · have hex_m1 : ∃ j < m + 1, v.getD j k = y := ⟨m, Nat.lt_succ_self m, hvm_y⟩
            rw [if_pos hex_m1]
            have hvc_ne : v.getD c k ≠ y := fun h => hex_m ⟨c, hclt, h⟩
            have hf : m = 0 ∨ y < v.getD (m - 1) k := by
              by_cases hm0 : m = 0
              · exact Or.inl hm0
              · right
                have hge := distValid_antitone hv (by omega : m - 1 ≤ m) hm_lt
                have hne : v.getD (m - 1) k ≠ y := fun h => hex_m ⟨m - 1, by omega, h⟩
                omega
            have hv1m_gt : ¬ v1.getD m k ≤ y := by rw [hv1_m, if_pos ⟨hvm_y, hf⟩]; omega
            rw [if_neg hv1m_gt, if_neg (fun h => hvc_ne h.1)]
          · have hno_m1 : ¬ ∃ j < m + 1, v.getD j k = y := by
              rintro ⟨j, hj, hjeq⟩
              rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hjlt
              · exact hvm_y hjeq
              · exact hex_m ⟨j, hjlt, hjeq⟩
            rw [if_neg hno_m1]
            by_cases hvm_y1 : v.getD m k = y + 1
            · by_cases hnext : v.getD (m + 1) k ≤ y
              · rw [if_pos hnext]
                by_cases hbsm : bs.getD m k ≤ y
                · have hv1m_le : v1.getD m k ≤ y := by
                    rw [hv1_m, if_neg (fun h => hvm_y h.1), if_pos ⟨hvm_y1, hbsm, hnext⟩]
                  rw [if_pos hv1m_le]
                · have hv1m_gt : ¬ v1.getD m k ≤ y := by
                    rw [hv1_m, if_neg (fun h => hvm_y h.1), if_neg (fun h => hbsm h.2.1), hvm_y1]
                    omega
                  have hbsc : ¬ bs.getD c k ≤ y := by
                    have hba := distValid_bs_antitone hv hclt.le (hv.1.symm ▸ hm_lt)
                    omega
                  rw [if_neg hv1m_gt, if_neg (fun h => hbsc h.2)]
              · rw [if_neg hnext]
                have hv1m_gt : ¬ v1.getD m k ≤ y := by
                  rw [hv1_m, if_neg (fun h => hvm_y h.1), if_neg (fun h => hnext h.2.2), hvm_y1]
                  omega
                rw [if_neg hv1m_gt]
            · -- v m ≠ y and v m ≠ y + 1, so v1 m = v m!
              have hv1m_eq : v1.getD m k = v.getD m k := by
                rw [hv1_m, if_neg (fun h => hvm_y h.1), if_neg (fun h => hvm_y1 h.1)]
              rw [hv1m_eq]
              by_cases hvm_lt : v.getD m k < y
              · have hnext : v.getD (m + 1) k ≤ y := by
                  by_cases hm1 : m + 1 < v.length
                  · have := hv.2.2.2.2 m hm1; omega
                  · simp only [List.getD, List.getElem?_eq_none (by omega : v.length ≤ m + 1),
                      Option.getD_none]; exact hy1
                rw [if_pos hvm_lt.le, if_pos hnext]
              · have hvm_gt : y + 1 < v.getD m k := by omega
                have hvc_gt : y + 1 < v.getD c k :=
                  lt_of_lt_of_le hvm_gt (distValid_antitone hv hclt.le hm_lt)
                have hv1_not : ¬ v.getD m k ≤ y := by omega
                rw [if_neg hv1_not]
                split_ifs with h1 h2
                · exfalso; omega
                · rfl
                · rfl

lemma distRowSweep_closed {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v)
    {y : ℕ} (hy1 : k ≤ y) (hy2 : y < n) (c : ℕ) :
    (distRowSweep n k bs v y).getD c k =
      if c < v.length then
        if ∃ j < v.length, v.getD j k = y then
          if v.getD c k = y ∧ (c = 0 ∨ y < v.getD (c - 1) k) then y + 1 else v.getD c k
        else
          if v.getD c k = y + 1 ∧ bs.getD c k ≤ y then y else v.getD c k
      else k := by
  have hcl := distSweepFrom_closed hv hy1 hy2 v.length le_rfl
  by_cases hc : c < v.length
  · rw [if_pos hc]
    have h1 := hcl.2 c hc
    have hlen_val : v.getD v.length k ≤ y := by
      simp [List.getD, hy1]
    simp only [distRowSweep, h1, hlen_val, ↓reduceIte]
  · rw [if_neg hc]
    have h1 := hcl.1 c (by omega)
    rw [distRowSweep, h1]
    simp [List.getD, List.getElem?_eq_none (by omega : v.length ≤ c)]

/-- Insert `x` at index `m` in a list `v` (via `take` and `drop`). -/
def insAt (v : List ℕ) (m x : ℕ) : List ℕ :=
  v.take m ++ [x] ++ v.drop m

lemma insAt_length (v : List ℕ) (m x : ℕ) (hm : m ≤ v.length) :
    (insAt v m x).length = v.length + 1 := by
  simp [insAt, List.length_take, List.length_drop]; omega

lemma insAt_getD {v : List ℕ} {m x k : ℕ} (hm : m ≤ v.length) (c : ℕ) :
    (insAt v m x).getD c k =
      if c < m then v.getD c k
      else if c = m then x
      else v.getD (c - 1) k := by
  unfold insAt
  have htlen : (v.take m).length = m := List.length_take_of_le hm
  simp only [List.getD, List.append_assoc]
  by_cases h1 : c < m
  · rw [if_pos h1, List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1]
  · by_cases h2 : c = m
    · subst h2
      rw [if_neg (lt_irrefl _), if_pos rfl, List.getElem?_append_right (by omega), htlen,
        Nat.sub_self]
      simp
    · rw [if_neg h1, if_neg h2, List.getElem?_append_right (by omega), htlen]
      have hpos : 0 < c - m := by omega
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c - m ≠ 0)
      rw [ht, show [x] ++ v.drop m = x :: v.drop m from rfl, List.getElem?_cons_succ,
        List.getElem?_drop]
      congr 2; omega

/-- Helper: inserting a value `w` at position `m + 1` in `u` (when `u[m] ≥ w ≥ u[m+1]`). -/
def dupState (k y m : ℕ) (u : List ℕ) : List ℕ :=
  insAt u (m + 1) (if y < u.getD m k then max y (u.getD (m + 1) k) else u.getD m k)

lemma dupState_valid {n k y m : ℕ} {bs u : List ℕ}
    (hu : IsDistValid n k bs u) (hkn : k ≤ n) (hy1 : k ≤ y)
    (hm : m < u.length) (hbs : bs.getD m k = k) :
    IsDistValid n k (insAt bs m k) (dupState k y m u) := by
  have hblen : bs.length = u.length := hu.1
  have hlen1 : (insAt bs m k).length = u.length + 1 := by
    rw [insAt_length bs m k (by omega), hblen]
  have hlen2 : (dupState k y m u).length = u.length + 1 :=
    insAt_length u (m + 1) _ (by omega)
  set val := if y < u.getD m k then max y (u.getD (m + 1) k) else u.getD m k
  have hval_ge_k : k ≤ val := by
    dsimp only [val]; split_ifs
    · exact le_trans hy1 (le_max_left _ _)
    · exact distValid_getD_ge_k hu m
  have hval_le_um : val ≤ u.getD m k := by
    dsimp only [val]; split_ifs with hlt
    · refine max_le hlt.le ?_
      by_cases hm1 : m + 1 < u.length
      · exact hu.2.2.2.2 m hm1
      · simp only [List.getD, List.getElem?_eq_none (by omega : u.length ≤ m + 1),
          Option.getD_none]; exact distValid_getD_ge_k hu m
    · exact le_rfl
  have hval_ge_um1 : u.getD (m + 1) k ≤ val := by
    dsimp only [val]; split_ifs with hlt
    · exact le_max_right _ _
    · by_cases hm1 : m + 1 < u.length
      · exact hu.2.2.2.2 m hm1
      · simp only [List.getD, List.getElem?_eq_none (by omega : u.length ≤ m + 1),
          Option.getD_none]; exact distValid_getD_ge_k hu m
  have hbs_ge : ∀ c ≥ m, bs.getD c k = k := by
    intro c hc
    by_cases hcl : c < bs.length
    · have h1 := distValid_bs_antitone hu hc hcl
      have h2 := (hu.2.1 c hcl).1
      omega
    · simp [List.getD, List.getElem?_eq_none (by omega : bs.length ≤ c)]
  refine ⟨by omega, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · rw [insAt_getD (by omega : m ≤ bs.length)]
    split_ifs with h1 h2
    · exact hu.2.1 c (by omega)
    · exact ⟨le_rfl, hkn⟩
    · exact hu.2.1 (c - 1) (by omega)
  · rw [insAt_getD (by omega : m ≤ bs.length), insAt_getD (by omega : m ≤ bs.length)]
    by_cases h1 : c + 1 < m
    · have hc' : c < m := by omega
      simp only [h1, hc', ↓reduceIte]
      exact hu.2.2.1 c (by omega)
    · by_cases h2 : c + 1 = m
      · have hc' : c < m := by omega
        rw [if_neg h1, if_pos h2, if_pos hc']
        exact (hu.2.1 c (by omega)).1
      · by_cases h3 : c = m
        · subst h3
          rw [if_neg (by omega), if_neg (by omega), if_neg (lt_irrefl _), if_pos rfl,
            Nat.add_sub_cancel, hbs]
        · have hc1 : ¬ c < m := by omega
          rw [if_neg h1, if_neg h2, if_neg hc1, if_neg h3, Nat.add_sub_cancel]
          simpa only [show c - 1 + 1 = c from by omega] using hu.2.2.1 (c - 1) (by omega)
  · rw [insAt_getD (by omega : m ≤ bs.length), dupState, insAt_getD (by omega : m + 1 ≤ u.length)]
    by_cases h1 : c < m
    · have h1' : c < m + 1 := by omega
      rw [if_pos h1, if_pos h1']
      exact hu.2.2.2.1 c (by omega)
    · by_cases h2 : c = m
      · subst h2
        rw [if_neg h1, if_pos rfl, if_pos (Nat.lt_succ_self c)]
        exact ⟨distValid_getD_ge_k hu c, (hu.2.2.2.1 c hm).2⟩
      · by_cases h3 : c = m + 1
        · subst h3
          rw [if_neg h1, if_neg h2, if_neg (lt_irrefl _), if_pos rfl, Nat.add_sub_cancel, hbs]
          exact ⟨hval_ge_k, le_trans hval_le_um (hu.2.2.2.1 m hm).2⟩
        · have h4 : ¬ c < m + 1 := by omega
          rw [if_neg h1, if_neg h2, if_neg h4, if_neg h3, hbs_ge (c - 1) (by omega)]
          exact ⟨distValid_getD_ge_k hu (c - 1), (hu.2.2.2.1 (c - 1) (by omega)).2⟩
  · rw [dupState, insAt_getD (by omega : m + 1 ≤ u.length),
      insAt_getD (by omega : m + 1 ≤ u.length)]
    by_cases h1 : c + 1 < m + 1
    · have hc' : c < m + 1 := by omega
      rw [if_pos h1, if_pos hc']
      exact hu.2.2.2.2 c (by omega)
    · by_cases h2 : c + 1 = m + 1
      · have hcm : c = m := by omega
        subst hcm
        rw [if_neg (lt_irrefl _), if_pos rfl, if_pos (Nat.lt_succ_self c)]
        exact hval_le_um
      · by_cases h3 : c = m + 1
        · subst h3
          rw [if_neg (by omega), if_neg (by omega), if_neg (lt_irrefl _), if_pos rfl,
            Nat.add_sub_cancel]
          exact hval_ge_um1
        · have hc1 : ¬ c < m + 1 := by omega
          rw [if_neg h1, if_neg h2, if_neg hc1, if_neg h3, Nat.add_sub_cancel]
          simpa only [show c - 1 + 1 = c from by omega] using hu.2.2.2.2 (c - 1) (by omega)

/-- Single row-sweep step of the Duplicate-Insertion Invariant! -/
lemma distRowSweep_dupState {n k y m : ℕ} {bs u : List ℕ}
    (hu : IsDistValid n k bs u) (hy1 : k ≤ y) (hy2 : y < n)
    (hm : m < u.length) (hbs : bs.getD m k = k) :
    distRowSweep n k (insAt bs m k) (dupState k (y + 1) m u) y =
      dupState k y m (distRowSweep n k bs u y) := by
  have hkn : k ≤ n := by omega
  have hvalid2 := dupState_valid hu hkn (by omega : k ≤ y + 1) hm hbs
  have hblen : bs.length = u.length := hu.1
  have hbs_ge : ∀ c ≥ m, bs.getD c k = k := by
    intro c hc
    by_cases hcl : c < bs.length
    · have h1 := distValid_bs_antitone hu hc hcl
      have h2 := (hu.2.1 c hcl).1
      omega
    · simp [List.getD, List.getElem?_eq_none (by omega : bs.length ≤ c)]
  set u' := distRowSweep n k bs u y
  set w := dupState k (y + 1) m u
  set w' := distRowSweep n k (insAt bs m k) w y
  set t := dupState k y m u'
  have hw_def : w = dupState k (y + 1) m u := rfl
  have ht_def : t = dupState k y m u' := rfl
  have hu'_len : u'.length = u.length := distRowSweep_length n k bs u y
  have hw_len : w.length = u.length + 1 := insAt_length u (m + 1) _ (by omega)
  have hw'_len : w'.length = u.length + 1 := by rw [distRowSweep_length, hw_len]
  have ht_len : t.length = u.length + 1 := by
    rw [ht_def, dupState, insAt_length u' (m + 1) _ (by omega), hu'_len]
  have hw_at : ∀ i, w.getD i k =
      if i < m + 1 then u.getD i k
      else if i = m + 1 then
        (if y + 1 < u.getD m k then max (y + 1) (u.getD (m + 1) k) else u.getD m k)
      else u.getD (i - 1) k := fun i => by
    rw [hw_def, dupState, insAt_getD (by omega : m + 1 ≤ u.length)]
  -- Check that ∃ j < u.length + 1, w j = y  ↔  ∃ j < u.length, u j = y!
  have hex_iff : (∃ j < u.length + 1, w.getD j k = y) ↔ (∃ j < u.length, u.getD j k = y) := by
    constructor
    · rintro ⟨j, hj, hjeq⟩
      rw [hw_at j] at hjeq
      by_cases h1 : j < m + 1
      · rw [if_pos h1] at hjeq; exact ⟨j, by omega, hjeq⟩
      · by_cases h2 : j = m + 1
        · rw [if_neg h1, if_pos h2] at hjeq
          split_ifs at hjeq with hlt
          · omega
          · exact ⟨m, hm, hjeq⟩
        · rw [if_neg h1, if_neg h2] at hjeq; exact ⟨j - 1, by omega, hjeq⟩
    · rintro ⟨j, hj, hjeq⟩
      by_cases h1 : j < m + 1
      · refine ⟨j, by omega, ?_⟩
        rw [hw_at j, if_pos h1]; exact hjeq
      · refine ⟨j + 1, by omega, ?_⟩
        rw [hw_at (j + 1), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]; exact hjeq
  -- Prove list equality elementwise via getD!
  apply list_ext_getD k (by omega)
  intro c hc1
  have hc_lt : c < u.length + 1 := by omega
  suffices w'.getD c k = t.getD c k from this
  · rw [show w' = distRowSweep n k (insAt bs m k) w y from rfl]
    rw [distRowSweep_closed hvalid2 hy1 hy2 c, hw_len, if_pos hc_lt]
    simp only [hex_iff]
    rw [ht_def, dupState, insAt_getD (by omega : m + 1 ≤ u'.length)]
    -- Unfold u' at any index via distRowSweep_closed!
    have hu'_at : ∀ i < u.length, u'.getD i k =
        if ∃ j < u.length, u.getD j k = y then
          if u.getD i k = y ∧ (i = 0 ∨ y < u.getD (i - 1) k) then y + 1 else u.getD i k
        else
          if u.getD i k = y + 1 ∧ bs.getD i k ≤ y then y else u.getD i k := fun i hi => by
      rw [show u' = distRowSweep n k bs u y from rfl, distRowSweep_closed hu hy1 hy2 i, if_pos hi]
    have hu'_out : ∀ i ≥ u.length, u'.getD i k = k := fun i hi => by
      rw [show u' = distRowSweep n k bs u y from rfl, distRowSweep_closed hu hy1 hy2 i,
        if_neg (by omega)]
    have hbs_at : ∀ i, (insAt bs m k).getD i k =
        if i < m then bs.getD i k else if i = m then k else bs.getD (i - 1) k := fun i =>
      insAt_getD (by omega : m ≤ bs.length) i
    by_cases hc_lt_m1 : c < m + 1
    · -- c ≤ m: both sides equal u'.getD c k!
      rw [if_pos hc_lt_m1, hu'_at c (by omega), hw_at c]
      rw [if_pos hc_lt_m1]
      have hprev : (c = 0 ∨ y < w.getD (c - 1) k) ↔ (c = 0 ∨ y < u.getD (c - 1) k) := by
        by_cases hc0 : c = 0
        · simp [hc0]
        · rw [hw_at (c - 1), if_pos (by omega)]
      have hbs_c : (insAt bs m k).getD c k = bs.getD c k := by
        rw [hbs_at c]
        by_cases hcm : c < m
        · rw [if_pos hcm]
        · have hceq : c = m := by omega
          rw [if_neg hcm, if_pos hceq, hceq, hbs]
      simp only [hprev, hbs_c]
    · by_cases hc_eq_m1 : c = m + 1
      · -- THE KEY POSITION c = m + 1!
        subst hc_eq_m1
        rw [if_neg (lt_irrefl _), if_pos rfl]
        rw [hw_at (m + 1), if_neg (lt_irrefl _), if_pos rfl, Nat.add_sub_cancel]
        rw [hw_at m, if_pos (Nat.lt_succ_self m)]
        have hbs_m1' : (insAt bs m k).getD (m + 1) k = k := by
          rw [hbs_at (m + 1), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel, hbs]
        rw [hbs_m1']
        rw [hu'_at m hm]
        have hu'_m1 : u'.getD (m + 1) k =
            if m + 1 < u.length then
              if ∃ j < u.length, u.getD j k = y then
                if u.getD (m + 1) k = y ∧ (m + 1 = 0 ∨ y < u.getD m k) then y + 1 else u.getD (m + 1) k
              else
                if u.getD (m + 1) k = y + 1 ∧ bs.getD (m + 1) k ≤ y then y else u.getD (m + 1) k
            else k := by
          by_cases hm1 : m + 1 < u.length
          · rw [if_pos hm1, hu'_at (m + 1) hm1]; simp
          · rw [if_neg hm1, hu'_out (m + 1) (by omega)]
        rw [hu'_m1]
        have hum1_le : u.getD (m + 1) k ≤ u.getD m k := by
          by_cases hm1 : m + 1 < u.length
          · exact hu.2.2.2.2 m hm1
          · simp only [List.getD, List.getElem?_eq_none (by omega : u.length ≤ m + 1),
              Option.getD_none]; exact distValid_getD_ge_k hu m
        have hum1_ge_k : k ≤ u.getD (m + 1) k := distValid_getD_ge_k hu (m + 1)
        have hum_ge_k : k ≤ u.getD m k := distValid_getD_ge_k hu m
        have hbs_m1 : bs.getD (m + 1) k = k := hbs_ge (m + 1) (by omega)
        -- Pure finite case split on (∃ j, u j = y), (u m vs y, y+1), (u (m+1) vs y, y+1)!
        by_cases hex : ∃ j < u.length, u.getD j k = y
        · rw [if_pos hex, if_pos hex]
          by_cases hgt : y + 1 < u.getD m k
          · simp only [hgt, ↓reduceIte, show u.getD m k ≠ y by omega, false_and,
              show y < u.getD m k by omega]
            by_cases hm1 : m + 1 < u.length
            · simp only [hm1, ↓reduceIte, hex, or_true, and_true]
              have hum1_ge_y : y ≤ u.getD (m + 1) k := by
                rcases hex with ⟨j, hj, hjeq⟩
                have hjm : m < j := by
                  by_contra hle; push Not at hle
                  have := distValid_antitone hu hle hm; omega
                have := distValid_antitone hu (by omega : m + 1 ≤ j) hj; omega
              by_cases hum1_y : u.getD (m + 1) k = y
              · simp only [hum1_y, ↓reduceIte]; split_ifs <;> omega
              · simp only [hum1_y, ↓reduceIte]; split_ifs <;> omega
            · exfalso
              rcases hex with ⟨j, hj, hjeq⟩
              have := distValid_antitone hu (by omega : j ≤ m) hm
              omega
          · by_cases heq1 : u.getD m k = y + 1
            · simp only [heq1, ↓reduceIte, show y + 1 ≠ y by omega, false_and, Nat.lt_succ_self]
              by_cases hm1 : m + 1 < u.length
              · simp only [hm1, ↓reduceIte, hex, or_true, and_true]
                have hum1_ge_y : y ≤ u.getD (m + 1) k := by
                  rcases hex with ⟨j, hj, hjeq⟩
                  have hjm : m < j := by
                    by_contra hle; push Not at hle
                    have := distValid_antitone hu hle hm; omega
                  have := distValid_antitone hu (by omega : m + 1 ≤ j) hj; omega
                by_cases hum1_y : u.getD (m + 1) k = y
                · simp only [hum1_y, ↓reduceIte]; split_ifs <;> omega
                · simp only [hum1_y, ↓reduceIte]; split_ifs <;> omega
              · exfalso
                rcases hex with ⟨j, hj, hjeq⟩
                have := distValid_antitone hu (by omega : j ≤ m) hm
                omega
            · by_cases heq0 : u.getD m k = y
              · simp only [heq0, lt_irrefl, or_false, true_and, Nat.succ_ne_zero, and_false,
                  show ¬ y + 1 < y by omega, ↓reduceIte]
                by_cases hf : m = 0 ∨ y < u.getD (m - 1) k
                · simp only [hf, ↓reduceIte, Nat.lt_succ_self]
                  by_cases hm1 : m + 1 < u.length
                  · simp only [hm1, ↓reduceIte, hex]; omega
                  · simp only [hm1, ↓reduceIte]; omega
                · simp only [hf, ↓reduceIte, lt_irrefl]
              · simp only [hgt, ↓reduceIte, show u.getD m k ≠ y by omega, false_and,
                  show ¬ y < u.getD m k by omega]
        · rw [if_neg hex, if_neg hex]
          by_cases hgt : y + 1 < u.getD m k
          · simp only [hgt, ↓reduceIte, show u.getD m k ≠ y + 1 by omega, false_and,
              show y < u.getD m k by omega, hy1, and_true]
            by_cases hm1 : m + 1 < u.length
            · simp only [hm1, ↓reduceIte, hex, hbs_m1, hy1, and_true]
              by_cases hum1_y1 : u.getD (m + 1) k = y + 1
              · simp only [hum1_y1, ↓reduceIte]; split_ifs <;> omega
              · simp only [hum1_y1, ↓reduceIte]
                have hum1_ne_y : u.getD (m + 1) k ≠ y := fun h => hex ⟨m + 1, hm1, h⟩
                split_ifs <;> omega
            · simp only [hm1, ↓reduceIte]
              have : u.getD (m + 1) k = k := by
                simp [List.getD, List.getElem?_eq_none (by omega : u.length ≤ m + 1)]
              rw [this]; split_ifs <;> omega
          · by_cases heq1 : u.getD m k = y + 1
            · simp only [heq1, hbs, hy1, ↓reduceIte, and_self, lt_irrefl]
            · have hum_lt_y : u.getD m k < y := by
                have hne : u.getD m k ≠ y := fun h => hex ⟨m, hm, h⟩
                omega
              simp only [hgt, ↓reduceIte, show u.getD m k ≠ y + 1 by omega, false_and,
                show ¬ y < u.getD m k by omega]
      · -- c > m + 1: both sides equal u'.getD (c - 1) k!
        have hcgt : m + 1 < c := by omega
        rw [if_neg hc_lt_m1, if_neg hc_eq_m1, hu'_at (c - 1) (by omega),
          hw_at c, if_neg hc_lt_m1, if_neg hc_eq_m1]
        have hbs_c : (insAt bs m k).getD c k = bs.getD (c - 1) k := by
          rw [hbs_at c, if_neg (by omega), if_neg (by omega)]
        rw [hbs_c]
        have hprev : (c = 0 ∨ y < w.getD (c - 1) k) ↔ (c - 1 = 0 ∨ y < u.getD (c - 1 - 1) k) := by
          have hc0 : c ≠ 0 := by omega
          have hc10 : c - 1 ≠ 0 := by omega
          simp only [hc0, hc10, false_or]
          by_cases hcm2 : c = m + 2
          · subst hcm2
            rw [show m + 2 - 1 = m + 1 from by omega, show m + 1 - 1 = m from by omega]
            rw [hw_at (m + 1), if_neg (lt_irrefl _), if_pos rfl]
            split_ifs with hgt
            · constructor <;> intro _ <;> omega
            · rfl
          · rw [hw_at (c - 1), if_neg (by omega), if_neg (by omega)]
        simp only [hprev]

/-- Full Duplicate-Insertion Lemma for `distRowFrom` (and hence `distRow`)! -/
lemma distRowFrom_dupState {n k m : ℕ} {bs u : List ℕ}
    (hu : IsDistValid n k bs u) (hkn : k ≤ n) (hm : m < u.length) (hbs : bs.getD m k = k)
    (y : ℕ) (hy1 : k ≤ y) (hy2 : y ≤ n) :
    distRowFrom n k (insAt bs m k) y (dupState k y m u) =
      insAt (distRowFrom n k bs y u) (m + 1) ((distRowFrom n k bs y u).getD (m + 1) k) := by
  induction y generalizing u with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hy1
    simp only [distRowFrom, dupState]
    congr 1
    by_cases hgt : 0 < u.getD m 0
    · rw [if_pos hgt, Nat.zero_max]
    · have hum0 : u.getD m 0 = 0 := by omega
      have hum10 : u.getD (m + 1) 0 = 0 := by
        by_cases hm1 : m + 1 < u.length
        · have := hu.2.2.2.2 m hm1; omega
        · simp [List.getD, List.getElem?_eq_none (by omega : u.length ≤ m + 1)]
      rw [if_neg hgt, hum0, hum10]
  | succ y ih =>
    by_cases hky : k ≤ y
    · simp only [distRowFrom, if_pos hky]
      rw [distRowSweep_dupState hu hky (by omega) hm hbs]
      exact ih (distRowSweep_valid hu (by omega)) (by rw [distRowSweep_length]; exact hm) hky (by omega)
    · have hyeq : y + 1 = k := by omega
      simp only [distRowFrom, if_neg hky, dupState, hyeq]
      congr 1
      have hum1_ge : k ≤ u.getD (m + 1) k := distValid_getD_ge_k hu (m + 1)
      have hum_ge : k ≤ u.getD m k := distValid_getD_ge_k hu m
      by_cases hgt : k < u.getD m k
      · rw [if_pos hgt, Nat.max_eq_right hum1_ge]
      · have humeq : u.getD m k = k := by omega
        have hum1eq : u.getD (m + 1) k = k := by
          by_cases hm1 : m + 1 < u.length
          · have := hu.2.2.2.2 m hm1; omega
          · simp [List.getD, List.getElem?_eq_none (by omega : u.length ≤ m + 1)]
        rw [if_neg hgt, humeq, hum1eq]

/-- Corollary: the Duplicate-Insertion Lemma for `distRow`! -/
theorem distRow_insert_dup {n k m : ℕ} {bs v : List ℕ}
    (hv : IsDistValid n k bs v) (hkn : k ≤ n) (hm : m < v.length) (hbs : bs.getD m k = k) :
    distRow n k (insAt bs m k) (insAt v m (v.getD m k)) =
      insAt (distRow n k bs v) (m + 1) ((distRow n k bs v).getD (m + 1) k) := by
  have hdup : dupState k n m v = insAt v m (v.getD m k) := by
    unfold dupState
    have hle : v.getD m k ≤ n := (hv.2.2.2.1 m hm).2
    rw [if_neg (by omega : ¬ n < v.getD m k)]
    apply list_ext_getD k (by rw [insAt_length _ _ _ (by omega), insAt_length _ _ _ (by omega)])
    intro c _
    have h1 := insAt_getD (v := v) (m := m + 1) (x := v.getD m k) (k := k) (by omega) c
    have h2 := insAt_getD (v := v) (m := m) (x := v.getD m k) (k := k) (by omega) c
    rw [h1, h2]
    by_cases hlt : c < m
    · rw [if_pos (by omega : c < m + 1), if_pos hlt]
    · by_cases heqm : c = m
      · subst heqm; rw [if_pos (Nat.lt_succ_self c), if_neg (lt_irrefl _), if_pos rfl]
      · by_cases heqm1 : c = m + 1
        · subst heqm1
          rw [if_neg (lt_irrefl _), if_pos rfl, if_neg hlt, if_neg heqm, Nat.add_sub_cancel]
        · rw [if_neg (by omega : ¬ c < m + 1), if_neg heqm1, if_neg hlt, if_neg heqm]
  unfold distRow
  rw [← hdup]
  exact distRowFrom_dupState hv hkn hm hbs n hkn le_rfl

lemma distRowFrom_valid {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v)
    (m : ℕ) (hm : m ≤ n) :
    IsDistValid n k bs (distRowFrom n k bs m v) := by
  induction m generalizing v with
  | zero => exact hv
  | succ m ih =>
    simp only [distRowFrom]
    split_ifs
    · exact ih (distRowSweep_valid hv (by omega)) (by omega)
    · exact hv

lemma distRow_valid {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v) :
    IsDistValid n k bs (distRow n k bs v) :=
  distRowFrom_valid hv n le_rfl

lemma distRow_length (n k : ℕ) (bs v : List ℕ) :
    (distRow n k bs v).length = v.length :=
  distRowFrom_length n k bs n v

lemma distToggle_involutive {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v)
    {col y : ℕ} (hcol : col < v.length) :
    distToggle n k bs (distToggle n k bs v col y) col y = v := by
  have hlo_le : max (bs.getD col k) (v.getD (col + 1) k) ≤ v.getD col k := by
    refine max_le (hv.2.2.2.1 col hcol).1 ?_
    by_cases h1 : col + 1 < v.length
    · exact hv.2.2.2.2 col h1
    · simp only [List.getD, List.getElem?_eq_none (by omega : v.length ≤ col + 1),
        Option.getD_none]
      exact distValid_getD_ge_k hv col
  have hle_hi : v.getD col k ≤ distHi n v col := by
    unfold distHi
    by_cases h0 : col = 0
    · rw [if_pos h0]; exact (hv.2.2.2.1 col hcol).2
    · rw [if_neg h0, distValid_getD_eq_n_of_lt (k := k) (c := col - 1) (by omega)]
      exact distValid_antitone hv (by omega : col - 1 ≤ col) hcol
  have hhi_set : ∀ x, distHi n (v.set col x) col = distHi n v col := fun x => by
    unfold distHi
    by_cases h0 : col = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact getD_set_ne v col (col - 1) x n (by omega)
  have hset_self : ∀ x, (v.set col x).set col (v.getD col k) = v := fun x => by
    apply list_ext_getD k (by simp)
    intro c _
    by_cases hceq : c = col
    · subst hceq; rw [getD_set_eq _ c _ k (by simp [hcol])]
    · rw [getD_set_ne _ col c _ k hceq, getD_set_ne _ col c _ k hceq]
  by_cases h1 : v.getD col k = y ∧ y + 1 ≤ distHi n v col
  · have hstep : distToggle n k bs v col y = v.set col (y + 1) := by
      unfold distToggle; dsimp only; rw [if_pos h1]
    rw [hstep]
    unfold distToggle; dsimp only
    have hcur_s : (v.set col (y + 1)).getD col k = y + 1 := getD_set_eq v col (y + 1) k hcol
    have hlo_s : max (bs.getD col k) ((v.set col (y + 1)).getD (col + 1) k) ≤ y := by
      rw [getD_set_ne v col (col + 1) (y + 1) k (by omega)]
      omega
    rw [if_neg (by omega), if_pos ⟨hcur_s, hlo_s⟩, ← h1.1]
    exact hset_self _
  · by_cases h2 : v.getD col k = y + 1 ∧ max (bs.getD col k) (v.getD (col + 1) k) ≤ y
    · have hstep : distToggle n k bs v col y = v.set col y := by
        unfold distToggle; dsimp only; rw [if_neg h1, if_pos h2]
      rw [hstep]
      unfold distToggle; dsimp only
      have hcur_s : (v.set col y).getD col k = y := getD_set_eq v col y k hcol
      rw [hhi_set y, if_pos ⟨hcur_s, by omega⟩, ← h2.1]
      exact hset_self _
    · have hstep : distToggle n k bs v col y = v := by
        unfold distToggle; dsimp only; rw [if_neg h1, if_neg h2]
      rw [hstep, hstep]

def distSweepInv (n k : ℕ) (bs : List ℕ) (y : ℕ) : ℕ → List ℕ → List ℕ
  | 0, v => v
  | m + 1, v => distToggle n k bs (distSweepInv n k bs y m v) m y

lemma distSweepInv_length (n k : ℕ) (bs : List ℕ) (y m : ℕ) (v : List ℕ) :
    (distSweepInv n k bs y m v).length = v.length := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [distSweepInv, distToggle_length, ih]

lemma distSweepInv_valid {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v)
    {y m : ℕ} (hy2 : y < n) (hm : m ≤ v.length) :
    IsDistValid n k bs (distSweepInv n k bs y m v) := by
  induction m with
  | zero => exact hv
  | succ m ih =>
    have hv1 := ih (by omega)
    exact distToggle_valid hv1 (m := m) (by rw [distSweepInv_length]; omega) hy2

lemma distSweepInv_leftInv {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v)
    {y m : ℕ} (hy2 : y < n) (hm : m ≤ v.length) :
    distSweepInv n k bs y m (distSweepFrom n k bs y m v) = v := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    simp only [distSweepInv, distSweepFrom]
    have hv1 := distToggle_valid hv (m := m) (by omega) hy2
    rw [ih hv1 (by rw [distToggle_length]; omega)]
    exact distToggle_involutive hv (col := m) (by omega)

lemma distSweepInv_rightInv {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v)
    {y m : ℕ} (hy2 : y < n) (hm : m ≤ v.length) :
    distSweepFrom n k bs y m (distSweepInv n k bs y m v) = v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [distSweepInv, distSweepFrom]
    have hv1 := distSweepInv_valid hv hy2 (m := m) (by omega)
    rw [distToggle_involutive hv1 (col := m) (by rw [distSweepInv_length]; omega)]
    exact ih (by omega)

def distRowInvFrom (n k : ℕ) (bs : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, v => v
  | m + 1, v =>
    if k ≤ m then
      distSweepInv n k bs m (distRowInvFrom n k bs m v).length (distRowInvFrom n k bs m v)
    else v

lemma distRowInvFrom_length (n k : ℕ) (bs : List ℕ) (m : ℕ) (v : List ℕ) :
    (distRowInvFrom n k bs m v).length = v.length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [distRowInvFrom]
    split_ifs
    · rw [distSweepInv_length, ih]
    · rfl

lemma distRowInvFrom_valid {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v)
    (m : ℕ) (hm : m ≤ n) :
    IsDistValid n k bs (distRowInvFrom n k bs m v) := by
  induction m with
  | zero => exact hv
  | succ m ih =>
    simp only [distRowInvFrom]
    split_ifs
    · exact distSweepInv_valid (ih (by omega)) (by omega) le_rfl
    · exact hv

lemma distRowInvFrom_leftInv {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v)
    (m : ℕ) (hm : m ≤ n) :
    distRowInvFrom n k bs m (distRowFrom n k bs m v) = v := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    simp only [distRowInvFrom, distRowFrom]
    split_ifs
    · have hv1 := distRowSweep_valid hv (y := m) (by omega)
      rw [ih hv1 (by omega), distRowSweep_length, distRowSweep]
      exact distSweepInv_leftInv hv (y := m) (by omega) le_rfl
    · rfl

lemma distRowInvFrom_rightInv {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v)
    (m : ℕ) (hm : m ≤ n) :
    distRowFrom n k bs m (distRowInvFrom n k bs m v) = v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [distRowInvFrom, distRowFrom]
    split_ifs
    · have hv1 := distRowInvFrom_valid hv m (by omega)
      rw [distRowSweep, distSweepInv_length, distSweepInv_rightInv hv1 (y := m) (by omega) le_rfl]
      exact ih (by omega)
    · rfl

def distRowInv (n k : ℕ) (bs v : List ℕ) : List ℕ :=
  distRowInvFrom n k bs n v

lemma distRowInv_valid {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v) :
    IsDistValid n k bs (distRowInv n k bs v) :=
  distRowInvFrom_valid hv n le_rfl

lemma distRowInv_length (n k : ℕ) (bs v : List ℕ) :
    (distRowInv n k bs v).length = v.length :=
  distRowInvFrom_length n k bs n v

lemma distRow_leftInv {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v) :
    distRowInv n k bs (distRow n k bs v) = v :=
  distRowInvFrom_leftInv hv n le_rfl

lemma distRow_rightInv {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v) :
    distRow n k bs (distRowInv n k bs v) = v :=
  distRowInvFrom_rightInv hv n le_rfl

lemma distRow_injective {n k : ℕ} {bs v₁ v₂ : List ℕ}
    (hv₁ : IsDistValid n k bs v₁) (hv₂ : IsDistValid n k bs v₂)
    (heq : distRow n k bs v₁ = distRow n k bs v₂) : v₁ = v₂ := by
  have := congrArg (distRowInv n k bs) heq
  rwa [distRow_leftInv hv₁, distRow_leftInv hv₂] at this

end TamariDistRow

namespace TamariSec5B

open OMA.S_arxiv_2609_12983
open TamariSec34
open TamariDistRow

/-! ### Section 5B.1: High-value extraction, `replaceHigh`, and `tauUp = distRow` -/

structure HighCompat (n : ℕ) (ν δ : ℕ → ℕ) (k p : ℕ) : Prop where
  hk : k < n
  hp_le : p ≤ colCount n ν
  rbot_le : ∀ i < colCount n ν, rbot n ν δ i ≤ k
  bot_lt_p : ∀ i < p, k ≤ bot n ν δ i ∧ rbot n ν δ i = 0
  bot_ge_p : ∀ i, p ≤ i → i < colCount n ν → bot n ν δ i ≤ k

def highIdxs (k : ℕ) {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ) : List (Fin (colCount n ν)) :=
  (List.finRange (colCount n ν)).filter (fun i => decide (k ≤ h.1 i))

def highVals (k : ℕ) {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ) : List ℕ :=
  (highIdxs k h).map h.1

def rankHigh (k : ℕ) {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ) (i : Fin (colCount n ν)) : ℕ :=
  ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun j => j < i ∧ k ≤ h.1 j)).card

noncomputable def highBots (n : ℕ) (ν δ : ℕ → ℕ) (k p r : ℕ) : List ℕ :=
  (List.range r).map (fun c => if c < p then bot n ν δ c else k)

lemma highBots_length (n : ℕ) (ν δ : ℕ → ℕ) (k p r : ℕ) :
    (highBots n ν δ k p r).length = r := by
  simp [highBots]

lemma highBots_getD (n : ℕ) (ν δ : ℕ → ℕ) (k p r c : ℕ) :
    (highBots n ν δ k p r).getD c k = if c < r then (if c < p then bot n ν δ c else k) else k := by
  unfold highBots
  by_cases hc : c < r
  · simp [List.getD, hc]
  · simp [List.getD, hc]

lemma highBots_getD_of_ge_p (n : ℕ) (ν δ : ℕ → ℕ) (k p r c : ℕ) (hcp : p ≤ c) :
    (highBots n ν δ k p r).getD c k = k := by
  rw [highBots_getD, if_neg (by omega : ¬ c < p), ite_self]

lemma insAt_highBots (n : ℕ) (ν δ : ℕ → ℕ) (k p r m : ℕ) (hpm : p ≤ m) (hmr : m ≤ r) :
    insAt (highBots n ν δ k p r) m k = highBots n ν δ k p (r + 1) := by
  apply list_ext_getD k
  · rw [insAt_length _ _ _ (by rw [highBots_length]; exact hmr), highBots_length, highBots_length]
  · intro c hc
    rw [insAt_getD (by rw [highBots_length]; exact hmr), highBots_getD, highBots_getD,
      highBots_getD]
    rw [insAt_length _ _ _ (by rw [highBots_length]; exact hmr), highBots_length] at hc
    by_cases h1 : c < m
    · rw [if_pos h1, if_pos (by omega : c < r), if_pos hc]
    · by_cases h2 : c = m
      · subst h2
        rw [if_neg (lt_irrefl _), if_pos rfl, if_pos hc, if_neg (by omega : ¬ c < p)]
      · rw [if_neg h1, if_neg h2, if_pos hc, if_neg (by omega : ¬ c < p),
          if_pos (by omega : c - 1 < r), if_neg (by omega : ¬ c - 1 < p)]

lemma highIdxs_pairwise (k : ℕ) {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ) :
    (highIdxs k h).Pairwise (· < ·) := by
  unfold highIdxs
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [hij]

lemma highIdxs_nodup (k : ℕ) {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ) :
    (highIdxs k h).Nodup :=
  (highIdxs_pairwise k h).imp ne_of_lt

lemma mem_highIdxs_iff {k n : ℕ} {ν δ : ℕ → ℕ} {h : ValidH n ν δ} {i : Fin (colCount n ν)} :
    i ∈ highIdxs k h ↔ k ≤ h.1 i := by
  simp [highIdxs]

lemma highVals_length (k : ℕ) {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ) :
    (highVals k h).length = (highIdxs k h).length :=
  List.length_map _

lemma highIdxs_getElem_ge_k {k n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    {c : ℕ} (hc : c < (highIdxs k h).length) :
    k ≤ h.1 ((highIdxs k h)[c]'hc) :=
  mem_highIdxs_iff.mp (List.getElem_mem hc)

lemma highIdxs_strictMono {k n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    {c₁ c₂ : ℕ} (hc₁ : c₁ < (highIdxs k h).length) (hc₂ : c₂ < (highIdxs k h).length)
    (hlt : c₁ < c₂) :
    (highIdxs k h)[c₁]'hc₁ < (highIdxs k h)[c₂]'hc₂ :=
  (List.pairwise_iff_getElem.mp (highIdxs_pairwise k h)) c₁ c₂ hc₁ hc₂ hlt

lemma highIdxs_le_iff {k n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    {c₁ c₂ : ℕ} (hc₁ : c₁ < (highIdxs k h).length) (hc₂ : c₂ < (highIdxs k h).length) :
    (highIdxs k h)[c₁]'hc₁ < (highIdxs k h)[c₂]'hc₂ ↔ c₁ < c₂ := by
  constructor
  · intro hlt
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (highIdxs_strictMono h hc₂ hc₁ hgt)
  · exact highIdxs_strictMono h hc₁ hc₂

lemma rankHigh_getElem {k n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    {c : ℕ} (hc : c < (highIdxs k h).length) :
    rankHigh k h ((highIdxs k h)[c]'hc) = c := by
  unfold rankHigh
  conv_rhs => rw [← Finset.card_range c]
  symm
  refine Finset.card_bij
    (fun t ht => (highIdxs k h)[t]'(by simp only [Finset.mem_range] at ht; omega)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_range] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨highIdxs_strictMono h (by omega) hc ht, highIdxs_getElem_ge_k h (by omega)⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_range] at ht₁ ht₂
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact (ne_of_lt (highIdxs_strictMono h (by omega) (by omega) hlt) heq).elim
    · rfl
    · exact (ne_of_gt (highIdxs_strictMono h (by omega) (by omega) hgt) heq).elim
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hmem : j ∈ highIdxs k h := mem_highIdxs_iff.mpr hj.2
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hmem
    have htc : t < c := (highIdxs_le_iff h ht hc).mp hj.1
    exact ⟨t, Finset.mem_range.mpr htc, rfl⟩

lemma rankHigh_lt_length {k n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    {i : Fin (colCount n ν)} (hge : k ≤ h.1 i) :
    rankHigh k h i < (highIdxs k h).length := by
  obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp (mem_highIdxs_iff.mpr hge)
  rwa [rankHigh_getElem]

lemma getElem_highIdxs_rankHigh {k n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    {i : Fin (colCount n ν)} (hge : k ≤ h.1 i) :
    (highIdxs k h)[rankHigh k h i]'(rankHigh_lt_length h hge) = i := by
  obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp (mem_highIdxs_iff.mpr hge)
  simp only [rankHigh_getElem]

lemma highVals_getD_eq {k n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    {c : ℕ} (hc : c < (highIdxs k h).length) :
    (highVals k h).getD c k = h.1 ((highIdxs k h)[c]'hc) := by
  unfold highVals
  simp [List.getD, hc]

lemma highVals_getD_rankHigh {k n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    {i : Fin (colCount n ν)} (hge : k ≤ h.1 i) :
    (highVals k h).getD (rankHigh k h i) k = h.1 i := by
  rw [highVals_getD_eq h (rankHigh_lt_length h hge), getElem_highIdxs_rankHigh h hge]

lemma rankHigh_le_length (k : ℕ) {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    (i : Fin (colCount n ν)) :
    rankHigh k h i ≤ (highIdxs k h).length := by
  have hcard : ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun j => k ≤ h.1 j)).card =
      (highIdxs k h).length := by
    rw [← List.toFinset_card_of_nodup (highIdxs_nodup k h)]
    congr 1
    ext j
    simp [mem_highIdxs_iff]
  rw [← hcard]
  exact Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2

lemma rankHigh_mono {k n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    {i j : Fin (colCount n ν)} (hij : i ≤ j) :
    rankHigh k h i ≤ rankHigh k h j :=
  Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨lt_of_lt_of_le hx.1 hij, hx.2⟩

lemma rankHigh_strictMono {k n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    {i j : Fin (colCount n ν)} (hij : i < j) (hge : k ≤ h.1 i) :
    rankHigh k h i < rankHigh k h j := by
  refine Finset.card_lt_card ⟨fun x hx => ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨lt_trans hx.1 hij, hx.2⟩
  · intro hsub
    have hmem : i ∈ (Finset.univ : Finset (Fin (colCount n ν))).filter (fun x => x < j ∧ k ≤ h.1 x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij, hge⟩
    have := hsub hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact lt_irrefl _ this.1

lemma rankHigh_of_lt_p {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) {c : ℕ} (hcp : c < p) :
    rankHigh k h ⟨c, by have := hc.hp_le; omega⟩ = c := by
  unfold rankHigh
  conv_rhs => rw [← Finset.card_range c]
  symm
  refine Finset.card_bij (fun t ht => ⟨t, by
      simp only [Finset.mem_range] at ht; have := hc.hp_le; omega⟩) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_range] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.mk_lt_mk]
    exact ⟨ht, le_trans (hc.bot_lt_p t (by omega)).1 (h.2.1 ⟨t, by have := hc.hp_le; omega⟩).1⟩
  · intro t₁ _ t₂ _ heq
    exact congrArg Fin.val heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
    exact ⟨j.1, Finset.mem_range.mpr hj.1, Fin.ext rfl⟩

lemma highIdxs_getElem_of_lt_p {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) {c : ℕ} (hcp : c < p) :
    ∃ hlt : c < (highIdxs k h).length,
      (highIdxs k h)[c]'hlt = ⟨c, by have := hc.hp_le; omega⟩ := by
  let i : Fin (colCount n ν) := ⟨c, by have := hc.hp_le; omega⟩
  have hge : k ≤ h.1 i := le_trans (hc.bot_lt_p c hcp).1 (h.2.1 i).1
  have hr : rankHigh k h i = c := rankHigh_of_lt_p hc h hcp
  have hlt : c < (highIdxs k h).length := hr ▸ rankHigh_lt_length h hge
  have hget := getElem_highIdxs_rankHigh h hge
  refine ⟨hlt, ?_⟩
  have h1 : (highIdxs k h)[c]'hlt = (highIdxs k h)[rankHigh k h i]'(rankHigh_lt_length h hge) := by
    congr 1; exact hr.symm
  exact h1.trans hget

lemma rankHigh_ge_p {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) {i : Fin (colCount n ν)} (hip : p ≤ i.1) :
    p ≤ rankHigh k h i := by
  unfold rankHigh
  rw [← Finset.card_range p]
  refine Finset.card_le_card_of_injOn (fun t => if ht : t < colCount n ν then ⟨t, ht⟩ else i) ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_range] at ht
    have htM : t < colCount n ν := by have := hc.hp_le; omega
    simp only [dif_pos htM, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    exact ⟨by omega, le_trans (hc.bot_lt_p t ht).1 (h.2.1 ⟨t, htM⟩).1⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    have h1 : t₁ < colCount n ν := by have := hc.hp_le; omega
    have h2 : t₂ < colCount n ν := by have := hc.hp_le; omega
    simp only [dif_pos h1, dif_pos h2] at heq
    exact congrArg Fin.val heq

lemma highVals_distValid {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) :
    IsDistValid n k (highBots n ν δ k p (highVals k h).length) (highVals k h) := by
  set r := (highVals k h).length
  have hr : r = (highIdxs k h).length := highVals_length k h
  refine ⟨highBots_length n ν δ k p r, fun c hcl => ?_, fun c hcl => ?_, fun c hcl => ?_,
    fun c hcl => ?_⟩
  · rw [highBots_length] at hcl
    rw [highBots_getD, if_pos hcl]
    by_cases hcp : c < p
    · rw [if_pos hcp]
      exact ⟨(hc.bot_lt_p c hcp).1, (bot_lt_n (by have := hc.hp_le; omega)).le⟩
    · rw [if_neg hcp]
      exact ⟨le_rfl, hc.hk.le⟩
  · rw [highBots_length] at hcl
    rw [highBots_getD, highBots_getD, if_pos hcl, if_pos (by omega : c < r)]
    by_cases h1 : c + 1 < p
    · rw [if_pos h1, if_pos (by omega : c < p)]
      have hM := hc.hp_le
      exact bot_antitone_of_rbot_zero (by omega) (by omega) (Nat.lt_succ_self c)
        (hc.bot_lt_p (c + 1) h1).2
    · rw [if_neg h1]
      by_cases h2 : c < p
      · rw [if_pos h2]; exact (hc.bot_lt_p c h2).1
      · rw [if_neg h2]
  · have hcl' : c < (highIdxs k h).length := hr ▸ hcl
    rw [highBots_getD, if_pos hcl, highVals_getD_eq h hcl']
    by_cases hcp : c < p
    · rw [if_pos hcp]
      obtain ⟨hlt, heq⟩ := highIdxs_getElem_of_lt_p hc h hcp
      have hidx_eq : (highIdxs k h)[c]'hcl' = ⟨c, by have := hc.hp_le; omega⟩ := heq
      rw [hidx_eq]
      exact h.2.1 ⟨c, by have := hc.hp_le; omega⟩
    · rw [if_neg hcp]
      exact ⟨highIdxs_getElem_ge_k h hcl', (h.2.1 _).2⟩
  · have hcl1 : c < (highIdxs k h).length := by omega
    have hcl2 : c + 1 < (highIdxs k h).length := by omega
    rw [highVals_getD_eq h hcl1, highVals_getD_eq h hcl2]
    let i₁ := (highIdxs k h)[c]'hcl1
    let i₂ := (highIdxs k h)[c + 1]'hcl2
    have hlt : i₁ < i₂ := highIdxs_strictMono h hcl1 hcl2 (Nat.lt_succ_self c)
    have hr2 : rbot n ν δ i₂.1 ≤ h.1 i₁ :=
      le_trans (hc.rbot_le i₂.1 i₂.2) (highIdxs_getElem_ge_k h hcl1)
    exact h.2.2 i₁ i₂ hlt hr2

/-- Replace the entries `≥ k` of `h` by a valid antitone list `v` of the same length. -/
noncomputable def replaceHigh {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) (v : List ℕ)
    (hv : IsDistValid n k (highBots n ν δ k p (highVals k h).length) v) : ValidH n ν δ :=
  ⟨fun i => if k ≤ h.1 i then v.getD (rankHigh k h i) k else h.1 i, by
    have hvlen : v.length = (highIdxs k h).length := by
      have := hv.1; rw [highBots_length, highVals_length] at this; exact this.symm
    refine ⟨fun i => ?_, fun i j hij hr => ?_⟩
    · dsimp only
      by_cases hi : k ≤ h.1 i
      · rw [if_pos hi]
        have hrlt : rankHigh k h i < v.length := hvlen.symm ▸ rankHigh_lt_length h hi
        have hbd := hv.2.2.2.1 (rankHigh k h i) hrlt
        refine ⟨?_, hbd.2⟩
        by_cases hip : i.1 < p
        · have hreq : rankHigh k h i = i.1 := by
            have := rankHigh_of_lt_p hc h hip
            simpa only [Fin.eta] using this
          rw [highBots_getD, if_pos (by rw [highVals_length]; omega), hreq, if_pos hip] at hbd
          rw [hreq]; exact hbd.1
        · have hge : p ≤ rankHigh k h i := rankHigh_ge_p hc h (by omega)
          have hvk : k ≤ v.getD (rankHigh k h i) k := distValid_getD_ge_k hv _
          exact le_trans (hc.bot_ge_p i.1 (by omega) i.2) hvk
      · rw [if_neg hi]; exact h.2.1 i
    · dsimp only at hr ⊢
      by_cases hi : k ≤ h.1 i
      · rw [if_pos hi] at hr ⊢
        by_cases hj : k ≤ h.1 j
        · rw [if_pos hj]
          have hlt := rankHigh_strictMono h hij hi
          have hrj : rankHigh k h j < v.length := hvlen.symm ▸ rankHigh_lt_length h hj
          exact distValid_antitone hv hlt.le hrj
        · rw [if_neg hj]
          have hvk : k ≤ v.getD (rankHigh k h i) k := distValid_getD_ge_k hv _
          omega
      · rw [if_neg hi] at hr ⊢
        have hle := h.2.2 i j hij hr
        have hj : ¬ k ≤ h.1 j := by omega
        rw [if_neg hj]
        exact hle⟩

lemma replaceHigh_ge_k_iff {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) (v : List ℕ)
    (hv : IsDistValid n k (highBots n ν δ k p (highVals k h).length) v)
    (i : Fin (colCount n ν)) :
    k ≤ (replaceHigh hc h v hv).1 i ↔ k ≤ h.1 i := by
  simp only [replaceHigh]
  by_cases hi : k ≤ h.1 i
  · rw [if_pos hi]; exact iff_of_true (distValid_getD_ge_k hv _) hi
  · rw [if_neg hi]

lemma replaceHigh_lt_k_iff {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) (v : List ℕ)
    (hv : IsDistValid n k (highBots n ν δ k p (highVals k h).length) v)
    (i : Fin (colCount n ν)) :
    (replaceHigh hc h v hv).1 i < k ↔ h.1 i < k := by
  have := replaceHigh_ge_k_iff hc h v hv i; omega

lemma highIdxs_replaceHigh {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) (v : List ℕ)
    (hv : IsDistValid n k (highBots n ν δ k p (highVals k h).length) v) :
    highIdxs k (replaceHigh hc h v hv) = highIdxs k h := by
  unfold highIdxs
  congr 1; funext i
  simp [replaceHigh_ge_k_iff]

lemma rankHigh_replaceHigh {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) (v : List ℕ)
    (hv : IsDistValid n k (highBots n ν δ k p (highVals k h).length) v)
    (i : Fin (colCount n ν)) :
    rankHigh k (replaceHigh hc h v hv) i = rankHigh k h i := by
  unfold rankHigh
  congr 1; ext j
  simp [replaceHigh_ge_k_iff]

lemma highVals_replaceHigh {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) (v : List ℕ)
    (hv : IsDistValid n k (highBots n ν δ k p (highVals k h).length) v) :
    highVals k (replaceHigh hc h v hv) = v := by
  have hvlen : v.length = (highIdxs k h).length := by
    have := hv.1; rw [highBots_length, highVals_length] at this; exact this.symm
  apply list_ext_getD k
  · rw [highVals_length, highIdxs_replaceHigh, hvlen]
  · intro c hc1
    rw [highVals_length, highIdxs_replaceHigh] at hc1
    have hc2 : c < (highIdxs k (replaceHigh hc h v hv)).length := by
      rw [highIdxs_replaceHigh]; exact hc1
    rw [highVals_getD_eq _ hc2]
    have hidx : (highIdxs k (replaceHigh hc h v hv))[c]'hc2 = (highIdxs k h)[c]'hc1 := by
      simp only [highIdxs_replaceHigh]
    rw [hidx]
    simp only [replaceHigh, if_pos (highIdxs_getElem_ge_k h hc1), rankHigh_getElem]

lemma replaceHigh_highVals {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) :
    replaceHigh hc h (highVals k h) (highVals_distValid hc h) = h := by
  apply Subtype.ext; funext i
  simp only [replaceHigh]
  by_cases hi : k ≤ h.1 i
  · rw [if_pos hi, highVals_getD_rankHigh h hi]
  · rw [if_neg hi]

lemma validH_ext_low_highVals {n k : ℕ} {ν δ : ℕ → ℕ} {h₁ h₂ : ValidH n ν δ}
    (hlow_iff : ∀ i, h₁.1 i < k ↔ h₂.1 i < k)
    (hlow_eq : ∀ i, h₁.1 i < k → h₁.1 i = h₂.1 i)
    (hhigh : highVals k h₁ = highVals k h₂) :
    h₁ = h₂ := by
  have hge_iff : ∀ i, k ≤ h₁.1 i ↔ k ≤ h₂.1 i := fun i => by
    have := hlow_iff i; omega
  have hrank : ∀ i, rankHigh k h₁ i = rankHigh k h₂ i := fun i => by
    unfold rankHigh; congr 1; ext j; simp [hge_iff]
  apply Subtype.ext; funext i
  by_cases hi : k ≤ h₁.1 i
  · have hi2 : k ≤ h₂.1 i := (hge_iff i).mp hi
    rw [← highVals_getD_rankHigh h₁ hi, ← highVals_getD_rankHigh h₂ hi2, hrank i, hhigh]
  · exact hlow_eq i (by omega)

/-! ### Single upper toggle and `tauUp` via `distRow` -/

lemma validSlice_ge_k_iff {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) {idx : Fin (colCount n ν)} (hge : k ≤ h.1 idx) {u : ℕ}
    (hu1 : k ≤ u) (hu2 : u ≤ n) :
    let v := highVals k h
    let bs := highBots n ν δ k p v.length
    let c := rankHigh k h idx
    u ∈ validSlice n ν δ h.1 idx ↔
      max (bs.getD c k) (v.getD (c + 1) k) ≤ u ∧ u ≤ distHi n v c := by
  dsimp only
  set v := highVals k h
  set bs := highBots n ν δ k p v.length
  set c := rankHigh k h idx
  have hv : IsDistValid n k bs v := highVals_distValid hc h
  have hc_lt : c < (highIdxs k h).length := rankHigh_lt_length h hge
  have hidx_eq : (highIdxs k h)[c]'hc_lt = idx := getElem_highIdxs_rankHigh h hge
  rw [mem_validSlice_iff]
  constructor
  · rintro ⟨hbot, _, hleft, hright⟩
    refine ⟨max_le ?_ ?_, ?_⟩
    · rw [highBots_getD, if_pos (by rw [highVals_length]; exact hc_lt)]
      by_cases hcp : c < p
      · rw [if_pos hcp]
        obtain ⟨_, heq⟩ := highIdxs_getElem_of_lt_p hc h hcp
        have : idx.1 = c := by
          have h1 : (highIdxs k h)[c]'hc_lt = ⟨c, by have := hc.hp_le; omega⟩ := heq
          rw [hidx_eq] at h1
          exact congrArg Fin.val h1
        rwa [← this]
      · rw [if_neg hcp]; exact hu1
    · by_cases hc1 : c + 1 < (highIdxs k h).length
      · rw [highVals_getD_eq h hc1]
        let j := (highIdxs k h)[c + 1]'hc1
        have hlt : idx < j := by
          rw [← hidx_eq]; exact highIdxs_strictMono h hc_lt hc1 (Nat.lt_succ_self c)
        exact hright j hlt (le_trans (hc.rbot_le j.1 j.2) hu1)
      · simp only [List.getD, List.getElem?_eq_none (by rw [highVals_length]; omega : v.length ≤ c + 1),
          Option.getD_none]
        exact hu1
    · unfold distHi
      by_cases hc0 : c = 0
      · rw [if_pos hc0]; exact hu2
      · rw [if_neg hc0, distValid_getD_eq_n_of_lt (k := k) (by rw [highVals_length]; omega)]
        rw [highVals_getD_eq h (by omega : c - 1 < (highIdxs k h).length)]
        let i := (highIdxs k h)[c - 1]'(by omega)
        have hlt : i < idx := by
          rw [← hidx_eq]; exact highIdxs_strictMono h (by omega) hc_lt (by omega)
        have hri : rbot n ν δ idx.1 ≤ h.1 i :=
          le_trans (hc.rbot_le idx.1 idx.2) (highIdxs_getElem_ge_k h (by omega))
        exact hleft i hlt hri
  · rintro ⟨hlo, hhi⟩
    have hlo1 : bs.getD c k ≤ u := le_trans (le_max_left _ _) hlo
    have hlo2 : v.getD (c + 1) k ≤ u := le_trans (le_max_right _ _) hlo
    refine ⟨?_, hu2, ?_, ?_⟩
    · by_cases hip : idx.1 < p
      · have hceq : c = idx.1 := by
          have := rankHigh_of_lt_p hc h hip
          simpa only [Fin.eta] using this
        rw [highBots_getD, if_pos (by rw [highVals_length]; exact hc_lt), hceq, if_pos hip] at hlo1
        exact hlo1
      · exact le_trans (hc.bot_ge_p idx.1 (by omega) idx.2) hu1
    · intro i hilt hri
      have hige : k ≤ h.1 i := by
        by_contra hlt; push Not at hlt
        have := h.2.2 i idx hilt hri
        omega
      have hci_lt : rankHigh k h i < c := rankHigh_strictMono h hilt hige
      have hc0 : c ≠ 0 := by omega
      unfold distHi at hhi
      rw [if_neg hc0, distValid_getD_eq_n_of_lt (k := k) (by rw [highVals_length]; omega)] at hhi
      have hant := distValid_antitone hv (by omega : rankHigh k h i ≤ c - 1)
        (by rw [highVals_length]; omega)
      rw [highVals_getD_rankHigh h hige] at hant
      exact le_trans hhi hant
    · intro j hjgt _
      by_cases hjge : k ≤ h.1 j
      · have hcj_gt : c < rankHigh k h j := rankHigh_strictMono h hjgt hge
        have hcj_lt : rankHigh k h j < v.length := by
          rw [highVals_length]; exact rankHigh_lt_length h hjge
        have hant := distValid_antitone hv (by omega : c + 1 ≤ rankHigh k h j) hcj_lt
        rw [highVals_getD_rankHigh h hjge] at hant
        exact le_trans hant hlo2
      · omega

lemma toggle_of_ge_k_low {n k : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    {idx : Fin (colCount n ν)} {y : ℕ} (hlow : h.1 idx < k) (hy : k ≤ y) :
    toggle h idx y = h := by
  have hna : ¬ isAsc h idx y := fun ha => by have := ha.1; omega
  have hnd : ¬ isDesc h idx y := fun hd => by have := hd.1; omega
  exact toggle_of_neither hna hnd

lemma toggle_of_ge_k_high {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) {idx : Fin (colCount n ν)} {y : ℕ}
    (hge : k ≤ h.1 idx) (hy1 : k ≤ y) (hy2 : y < n) :
    toggle h idx y =
      replaceHigh hc h
        (distToggle n k (highBots n ν δ k p (highVals k h).length) (highVals k h)
          (rankHigh k h idx) y)
        (distToggle_valid (highVals_distValid hc h)
          (by rw [highVals_length]; exact rankHigh_lt_length h hge) hy2) := by
  set v := highVals k h
  set bs := highBots n ν δ k p v.length
  set c := rankHigh k h idx
  have hv := highVals_distValid hc h
  have hc_lt : c < v.length := by rw [highVals_length]; exact rankHigh_lt_length h hge
  have hcur : v.getD c k = h.1 idx := highVals_getD_rankHigh h hge
  have hself : max (bs.getD c k) (v.getD (c + 1) k) ≤ h.1 idx ∧ h.1 idx ≤ distHi n v c :=
    (validSlice_ge_k_iff hc h hge hge (h.2.1 idx).2).mp (self_mem_validSlice h idx)
  have hself1 : max (bs.getD c k) (v.getD (c + 1) k) ≤ h.1 idx := hself.1
  have hself2 : h.1 idx ≤ distHi n v c := hself.2
  have hasc_iff : isAsc h idx y ↔ h.1 idx = y ∧ y + 1 ≤ distHi n v c := by
    constructor
    · intro ha
      refine ⟨ha.1, ?_⟩
      obtain ⟨u, hu⟩ := ha.2.2
      rw [Finset.mem_filter] at hu
      have hu_n : u ≤ n := (mem_validSlice_iff.mp hu.1).2.1
      have hle : u ≤ distHi n v c := ((validSlice_ge_k_iff hc h hge (by omega) hu_n).mp hu.1).2
      have huy : y < u := hu.2
      omega
    · rintro ⟨heq, hle⟩
      have hmem : y + 1 ∈ validSlice n ν δ h.1 idx :=
        (validSlice_ge_k_iff hc h hge (by omega) (by omega)).mpr
          ⟨by show max (bs.getD c k) (v.getD (c + 1) k) ≤ y + 1; omega, hle⟩
      exact ⟨heq, hy2, ⟨y + 1, Finset.mem_filter.mpr ⟨hmem, Nat.lt_succ_self y⟩⟩⟩
  have hdesc_iff : isDesc h idx y ↔ h.1 idx = y + 1 ∧ max (bs.getD c k) (v.getD (c + 1) k) ≤ y := by
    constructor
    · intro hd
      have hyl := (validSlice_ge_k_iff hc h hge hy1 hy2.le).mp hd.2.1
      have hyl1 : max (bs.getD c k) (v.getD (c + 1) k) ≤ y := hyl.1
      have hmem1 : y + 1 ∈ validSlice n ν δ h.1 idx :=
        (validSlice_ge_k_iff hc h hge (by omega) (by omega)).mpr
          ⟨by show max (bs.getD c k) (v.getD (c + 1) k) ≤ y + 1; omega,
           by show y + 1 ≤ distHi n v c; have := hd.1; omega⟩
      have hle1 := hd.2.2 (y + 1) hmem1 (Nat.lt_succ_self y)
      have hlt1 := hd.1
      exact ⟨by omega, hyl1⟩
    · rintro ⟨heq, hlo⟩
      have hmem : y ∈ validSlice n ν δ h.1 idx :=
        (validSlice_ge_k_iff hc h hge hy1 hy2.le).mpr
          ⟨hlo, by show y ≤ distHi n v c; omega⟩
      exact ⟨by omega, hmem, fun u _ hu => by omega⟩
  have hdist_eq : ∀ i : Fin (colCount n ν),
      (replaceHigh hc h (distToggle n k bs v c y)
        (distToggle_valid hv hc_lt hy2)).1 i =
      if i = idx then
        if h.1 idx = y ∧ y + 1 ≤ distHi n v c then y + 1
        else if h.1 idx = y + 1 ∧ max (bs.getD c k) (v.getD (c + 1) k) ≤ y then y
        else h.1 idx
      else h.1 i := by
    intro i
    simp only [replaceHigh]
    by_cases hi : i = idx
    · subst hi
      rw [if_pos rfl, if_pos hge]
      unfold distToggle; dsimp only
      rw [hcur]
      split_ifs
      · exact getD_set_eq v c (y + 1) k hc_lt
      · exact getD_set_eq v c y k hc_lt
      · exact hcur
    · rw [if_neg hi]
      by_cases hige : k ≤ h.1 i
      · rw [if_pos hige]
        have hne : rankHigh k h i ≠ c := by
          intro heq
          have h1 := getElem_highIdxs_rankHigh h hige
          have h2 := getElem_highIdxs_rankHigh h hge
          apply hi
          rw [← h1, ← h2]
          congr 1
        unfold distToggle; dsimp only
        split_ifs
        · rw [getD_set_ne v c _ (y + 1) k hne, highVals_getD_rankHigh h hige]
        · rw [getD_set_ne v c _ y k hne, highVals_getD_rankHigh h hige]
        · exact highVals_getD_rankHigh h hige
      · rw [if_neg hige]
  apply Subtype.ext; funext i
  rw [hdist_eq i]
  by_cases ha : isAsc h idx y
  · have h1 := hasc_iff.mp ha
    have hmin : ((validSlice n ν δ h.1 idx).filter (fun u => y < u)).min' ha.2.2 = y + 1 := by
      apply le_antisymm
      · refine Finset.min'_le _ (y + 1) (Finset.mem_filter.mpr ⟨?_, Nat.lt_succ_self y⟩)
        exact (validSlice_ge_k_iff hc h hge (by omega) (by omega)).mpr
          ⟨by show max (bs.getD c k) (v.getD (c + 1) k) ≤ y + 1; have := h1.1; omega, h1.2⟩
      · have hm := Finset.mem_filter.mp (Finset.min'_mem _ ha.2.2)
        omega
    rw [toggle_of_isAsc ha, hmin]
    by_cases hi : i = idx
    · subst hi; rw [Function.update_self, if_pos rfl, if_pos h1]
    · rw [Function.update_of_ne hi, if_neg hi]
  · by_cases hd : isDesc h idx y
    · have h1 : ¬ (h.1 idx = y ∧ y + 1 ≤ distHi n v c) := mt hasc_iff.mpr ha
      have h2 := hdesc_iff.mp hd
      rw [toggle_of_isDesc hd]
      by_cases hi : i = idx
      · subst hi; rw [Function.update_self, if_pos rfl, if_neg h1, if_pos h2]
      · rw [Function.update_of_ne hi, if_neg hi]
    · have h1 : ¬ (h.1 idx = y ∧ y + 1 ≤ distHi n v c) := mt hasc_iff.mpr ha
      have h2 : ¬ (h.1 idx = y + 1 ∧ max (bs.getD c k) (v.getD (c + 1) k) ≤ y) := mt hdesc_iff.mpr hd
      rw [toggle_of_neither ha hd]
      by_cases hi : i = idx
      · subst hi; rw [if_pos rfl, if_neg h1, if_neg h2]
      · rw [if_neg hi]

noncomputable def rowBoxes (n : ℕ) (ν δ : ℕ → ℕ) (y : ℕ) : List (Fin (colCount n ν) × ℕ) :=
  (((List.finRange (colCount n ν)).reverse).filter (fun i => decide (bot n ν δ i.1 ≤ y))).map
    (fun i => (i, y))

noncomputable def boxesUp (n : ℕ) (ν δ : ℕ → ℕ) (k : ℕ) : List (Fin (colCount n ν) × ℕ) :=
  ((List.range n).reverse.filter (fun y => decide (k ≤ y))).flatMap (rowBoxes n ν δ)

noncomputable def boxesDown (n : ℕ) (ν δ : ℕ → ℕ) (k : ℕ) : List (Fin (colCount n ν) × ℕ) :=
  ((List.range n).reverse.filter (fun y => decide (y < k))).flatMap (rowBoxes n ν δ)

lemma range_reverse_split (n k : ℕ) :
    (List.range n).reverse =
      (List.range n).reverse.filter (fun y => decide (k ≤ y)) ++
      (List.range n).reverse.filter (fun y => decide (y < k)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.filter_cons, List.filter_cons]
    by_cases hkn : k ≤ n
    · have hnot : ¬ n < k := by omega
      simp only [hkn, hnot, decide_true, decide_false, ↓reduceIte, List.cons_append]
      congr 1
    · have hlt : n < k := by omega
      simp only [hkn, hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hempty : (List.range n).reverse.filter (fun y => decide (k ≤ y)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        rw [List.mem_reverse, List.mem_range] at hy
        simp [show ¬ k ≤ y by omega]
      rw [hempty, List.nil_append]
      simpa [hempty] using congrArg (n :: ·) ih

lemma allBoxes_eq_boxesUp_append_boxesDown (n : ℕ) (ν δ : ℕ → ℕ) (k : ℕ) :
    allBoxes n ν δ = boxesUp n ν δ k ++ boxesDown n ν δ k := by
  unfold allBoxes boxesUp boxesDown rowBoxes
  rw [← List.flatMap_append, ← range_reverse_split n k]

noncomputable def tauUp (n : ℕ) (ν δ : ℕ → ℕ) (k : ℕ) : ValidH n ν δ → ValidH n ν δ :=
  applyToggles (boxesUp n ν δ k)

noncomputable def tauDown (n : ℕ) (ν δ : ℕ → ℕ) (k : ℕ) : ValidH n ν δ → ValidH n ν δ :=
  applyToggles (boxesDown n ν δ k)

lemma rowPerm_eq_tauDown_tauUp (n : ℕ) (ν δ : ℕ → ℕ) (k : ℕ) (h : ValidH n ν δ) :
    rowPerm n ν δ h = tauDown n ν δ k (tauUp n ν δ k h) := by
  change applyToggles (allBoxes n ν δ) h = _
  rw [allBoxes_eq_boxesUp_append_boxesDown n ν δ k, applyToggles_append]
  rfl

lemma applyToggles_filter_bot_eq {n : ℕ} {ν δ : ℕ → ℕ}
    (l : List (Fin (colCount n ν))) (y : ℕ) (h : ValidH n ν δ) :
    applyToggles ((l.filter (fun i => decide (bot n ν δ i.1 ≤ y))).map (fun i => (i, y))) h =
      applyToggles (l.map (fun i => (i, y))) h := by
  induction l generalizing h with
  | nil => rfl
  | cons i tl ih =>
    rw [List.filter_cons]
    by_cases hbi : bot n ν δ i.1 ≤ y
    · simp only [hbi, decide_true, List.map_cons]
      exact ih (toggle h i y)
    · simp only [hbi, decide_false, List.map_cons]
      have hnoop : toggle h i y = h := by
        have hna : ¬ isAsc h i y := fun ha => by have := (h.2.1 i).1; have := ha.1; omega
        have hnd : ¬ isDesc h i y := fun hd => by
          have := (mem_validSlice_iff.mp hd.2.1).1; omega
        exact toggle_of_neither hna hnd
      have h1 : applyToggles ((i, y) :: tl.map (fun j => (j, y))) h =
          applyToggles (tl.map (fun j => (j, y))) (toggle h i y) := rfl
      rw [h1, hnoop]
      exact ih h

lemma countHigh_take_eq {k n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ)
    (m : ℕ) (hm : m ≤ colCount n ν) :
    (((List.finRange (colCount n ν)).take m).filter (fun i => decide (k ≤ h.1 i))).length =
      if hlt : m < colCount n ν then rankHigh k h ⟨m, hlt⟩ else (highIdxs k h).length := by
  by_cases hlt : m < colCount n ν
  · rw [dif_pos hlt]
    set L := ((List.finRange (colCount n ν)).take m).filter (fun i => decide (k ≤ h.1 i))
    have hnodup : L.Nodup :=
      ((List.nodup_finRange _).sublist (List.take_sublist m _)).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    unfold rankHigh
    congr 1; ext j
    simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.lt_def]
    constructor
    · rintro ⟨hmem, hge⟩
      obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hmem
      simp only [List.length_take, List.length_finRange, Nat.min_eq_left hm] at ht
      simp only [List.getElem_take, List.getElem_finRange] at hget
      exact ⟨by rw [← hget]; exact ht, hge⟩
    · rintro ⟨hjlt, hge⟩
      refine ⟨?_, hge⟩
      rw [List.mem_iff_getElem]
      refine ⟨j.1, by simp [Nat.min_eq_left hm, hjlt], by simp⟩
  · rw [dif_neg hlt]
    have hmeq : m = colCount n ν := by omega
    subst hmeq
    rw [show (List.finRange (colCount n ν)).take (colCount n ν) = List.finRange (colCount n ν) by
      rw [List.take_of_length_le (by simp)]]
    rfl

lemma applyToggles_take_reverse_ge_k {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) {y : ℕ} (hy1 : k ≤ y) (hy2 : y < n)
    (m : ℕ) (hm : m ≤ colCount n ν) :
    let cnt := (((List.finRange (colCount n ν)).take m).filter (fun i => decide (k ≤ h.1 i))).length
    let bs := highBots n ν δ k p (highVals k h).length
    applyToggles ((((List.finRange (colCount n ν)).take m).reverse).map (fun i => (i, y))) h =
      replaceHigh hc h (distSweepFrom n k bs y cnt (highVals k h))
        (distSweepFrom_valid (highVals_distValid hc h) hy2 (by
          rw [highVals_length]
          exact List.Sublist.length_le ((List.take_sublist m _).filter _))) := by
  induction m generalizing h with
  | zero =>
    simp only [List.take_zero, List.reverse_nil, List.map_nil, List.filter_nil, List.length_nil]
    exact (replaceHigh_highVals hc h).symm
  | succ m ih =>
    let idx : Fin (colCount n ν) := ⟨m, by omega⟩
    have htake : (List.finRange (colCount n ν)).take (m + 1) =
        (List.finRange (colCount n ν)).take m ++ [idx] := by
      have h1 := List.take_succ_eq_append_getElem (l := List.finRange (colCount n ν)) (i := m)
        (by simp; omega)
      simpa [idx] using h1
    dsimp only
    conv_lhs => rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons]
    have hstep : applyToggles ((idx, y) :: (((List.finRange (colCount n ν)).take m).reverse).map
        (fun i => (i, y))) h =
        applyToggles ((((List.finRange (colCount n ν)).take m).reverse).map (fun i => (i, y)))
          (toggle h idx y) := rfl
    rw [hstep]
    by_cases hge : k ≤ h.1 idx
    · have htog := toggle_of_ge_k_high hc h hge hy1 hy2
      have hih := ih (toggle h idx y) (by omega)
      rw [hih]
      have hcnt_m : (((List.finRange (colCount n ν)).take m).filter
          (fun i => decide (k ≤ (toggle h idx y).1 i))).length = rankHigh k h idx := by
        rw [countHigh_take_eq _ m (by omega), dif_pos (by omega : m < colCount n ν)]
        rw [htog, rankHigh_replaceHigh]
      have hcnt_m1 : (((List.finRange (colCount n ν)).take (m + 1)).filter
          (fun i => decide (k ≤ h.1 i))).length = rankHigh k h idx + 1 := by
        rw [htake, List.filter_append, List.length_append, List.filter_cons,
          if_pos (by simp [hge]), List.filter_nil, List.length_singleton]
        rw [countHigh_take_eq h m (by omega), dif_pos (by omega : m < colCount n ν)]
      have hhv : highVals k (toggle h idx y) =
          distToggle n k (highBots n ν δ k p (highVals k h).length) (highVals k h)
            (rankHigh k h idx) y := by
        rw [htog, highVals_replaceHigh]
      have hlen_hv : (highVals k (toggle h idx y)).length = (highVals k h).length := by
        rw [hhv, distToggle_length]
      apply validH_ext_low_highVals (k := k)
      · intro i
        rw [replaceHigh_lt_k_iff, replaceHigh_lt_k_iff, htog, replaceHigh_lt_k_iff]
      · intro i hilt
        have hnot1 : ¬ k ≤ (toggle h idx y).1 i := by
          rw [replaceHigh_lt_k_iff] at hilt; omega
        have hnot2 : ¬ k ≤ h.1 i := by
          rw [htog, replaceHigh_ge_k_iff] at hnot1; exact hnot1
        simp only [replaceHigh, if_neg hnot1, if_neg hnot2]
        rw [htog]; simp [replaceHigh, hnot2]
      · rw [highVals_replaceHigh, highVals_replaceHigh, hcnt_m, hcnt_m1, hlen_hv, hhv]
        rfl
    · have htog : toggle h idx y = h := toggle_of_ge_k_low h (by omega) hy1
      have hcnt_m1 : (((List.finRange (colCount n ν)).take (m + 1)).filter
          (fun i => decide (k ≤ h.1 i))).length =
          (((List.finRange (colCount n ν)).take m).filter (fun i => decide (k ≤ h.1 i))).length := by
        rw [htake, List.filter_append, List.filter_cons, if_neg (by simp [hge]), List.filter_nil,
          List.append_nil]
      rw [htog, ih h (by omega)]
      apply validH_ext_low_highVals (k := k)
      · intro i; simp only [replaceHigh_lt_k_iff]
      · intro i hilt
        have hnot : ¬ k ≤ h.1 i := by
          rw [replaceHigh_lt_k_iff] at hilt; omega
        simp only [replaceHigh, if_neg hnot]
      · rw [highVals_replaceHigh, highVals_replaceHigh, hcnt_m1]

lemma applyToggles_rowBoxes_ge_k {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) {y : ℕ} (hy1 : k ≤ y) (hy2 : y < n) :
    applyToggles (rowBoxes n ν δ y) h =
      replaceHigh hc h (distRowSweep n k (highBots n ν δ k p (highVals k h).length) (highVals k h) y)
        (distRowSweep_valid (highVals_distValid hc h) hy2) := by
  unfold rowBoxes
  rw [applyToggles_filter_bot_eq]
  have h1 := applyToggles_take_reverse_ge_k hc h hy1 hy2 (colCount n ν) le_rfl
  have htake : (List.finRange (colCount n ν)).take (colCount n ν) = List.finRange (colCount n ν) :=
    List.take_of_length_le (by simp)
  simp only [htake] at h1
  rw [h1]
  apply validH_ext_low_highVals (k := k)
  · intro i; simp only [replaceHigh_lt_k_iff]
  · intro i hilt
    have hnot : ¬ k ≤ h.1 i := by
      rw [replaceHigh_lt_k_iff] at hilt; omega
    simp only [replaceHigh, if_neg hnot]
  · rw [highVals_replaceHigh, highVals_replaceHigh]
    unfold distRowSweep
    rw [highVals_length]
    rfl

lemma applyToggles_range_ge_k {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) (m : ℕ) (hm : m ≤ n) :
    applyToggles (((List.range m).reverse.filter (fun y => decide (k ≤ y))).flatMap (rowBoxes n ν δ)) h =
      replaceHigh hc h (distRowFrom n k (highBots n ν δ k p (highVals k h).length) m (highVals k h))
        (distRowFrom_valid (highVals_distValid hc h) m hm) := by
  induction m generalizing h with
  | zero =>
    simp only [List.range_zero, List.reverse_nil, List.filter_nil, List.flatMap_nil, distRowFrom]
    exact (replaceHigh_highVals hc h).symm
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.filter_cons]
    by_cases hkm : k ≤ m
    · simp only [hkm, decide_true, ↓reduceIte, List.flatMap_cons, applyToggles_append, distRowFrom]
      rw [applyToggles_rowBoxes_ge_k hc h hkm (by omega)]
      rw [ih _ (by omega)]
      apply validH_ext_low_highVals (k := k)
      · intro i; simp only [replaceHigh_lt_k_iff]
      · intro i hilt
        have hnot : ¬ k ≤ h.1 i := by
          rw [replaceHigh_lt_k_iff, replaceHigh_lt_k_iff] at hilt; omega
        simp only [replaceHigh, if_neg hnot]
      · rw [highVals_replaceHigh, highVals_replaceHigh, highVals_replaceHigh,
          distRowSweep_length]
    · simp only [hkm, decide_false, Bool.false_eq_true, ↓reduceIte, distRowFrom]
      have hempty : (List.range m).reverse.filter (fun y => decide (k ≤ y)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy; rw [List.mem_reverse, List.mem_range] at hy
        simp [show ¬ k ≤ y by omega]
      rw [hempty, List.flatMap_nil]
      exact (replaceHigh_highVals hc h).symm

lemma tauUp_eq_replaceHigh {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) :
    tauUp n ν δ k h =
      replaceHigh hc h (distRow n k (highBots n ν δ k p (highVals k h).length) (highVals k h))
        (distRow_valid (highVals_distValid hc h)) :=
  applyToggles_range_ge_k hc h n le_rfl

lemma tauUp_low_iff {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) (i : Fin (colCount n ν)) :
    (tauUp n ν δ k h).1 i < k ↔ h.1 i < k := by
  rw [tauUp_eq_replaceHigh hc h]
  have := replaceHigh_ge_k_iff hc h
    (distRow n k (highBots n ν δ k p (highVals k h).length) (highVals k h))
    (distRow_valid (highVals_distValid hc h)) i
  omega

lemma tauUp_low_eq {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) {i : Fin (colCount n ν)} (hlow : h.1 i < k) :
    (tauUp n ν δ k h).1 i = h.1 i := by
  rw [tauUp_eq_replaceHigh hc h]
  simp [replaceHigh, show ¬ k ≤ h.1 i by omega]

lemma highVals_tauUp {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) :
    highVals k (tauUp n ν δ k h) =
      distRow n k (highBots n ν δ k p (highVals k h).length) (highVals k h) := by
  rw [tauUp_eq_replaceHigh hc h, highVals_replaceHigh]

/-! ### Section 5B.2: Single-step decrement setup, shift lemmas, and `flush` bijection -/

structure StepSetup (n : ℕ) (ν δ : ℕ → ℕ) (k : ℕ) : Prop where
  hδ : IsInc n ν δ
  hk1 : 1 ≤ k
  hkn : k < n
  hδk : 0 < δ k
  hδ_above : ∀ j, k < j → j < n → δ j = 0

def stepDelta (δ : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  Function.update δ k (δ k - 1)

lemma stepDelta_isInc {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) :
    IsInc n ν (stepDelta δ k) := by
  intro i hi1 hin
  unfold stepDelta
  by_cases hik : i = k
  · subst hik; rw [Function.update_self]; have := hs.hδ i hi1 hin; omega
  · rw [Function.update_of_ne hik]; exact hs.hδ i hi1 hin

lemma step_colCount_pos {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) :
    0 < colCount n ν := by
  have hle : ν k ≤ colCount n ν :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs.hkn)
  have hdk : δ k ≤ ν k := hs.hδ k hs.hk1 hs.hkn
  have := hs.hδk
  omega

lemma step_sum_delta_ge_k {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    {y : ℕ} (hy : k ≤ y) :
    (∑ i ∈ Finset.Ico (y + 1) n, δ i) = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  simp only [Finset.mem_Ico] at hi
  exact hs.hδ_above i (by omega) hi.2

lemma step_sum_delta_k {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) :
    (∑ i ∈ Finset.Ico k n, δ i) = δ k := by
  rw [Finset.sum_eq_single k]
  · intro i hi hne
    simp only [Finset.mem_Ico] at hi
    exact hs.hδ_above i (by omega) hi.2
  · intro hk; simp only [Finset.mem_Ico] at hk; have := hs.hkn; omega

lemma step_Lrow_ge_k {n k : ℕ} {ν δ : ℕ → ℕ}
    {y : ℕ} (hy : k ≤ y) :
    Lrow n ν (stepDelta δ k) y = Lrow n ν δ y := by
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_Ico] at hi
  unfold stepDelta; rw [Function.update_of_ne (by omega)]

lemma step_Rrow_ge_k {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    {y : ℕ} (hy : k ≤ y) :
    Rrow n ν δ y = colCount n ν := by
  unfold Rrow; rw [step_sum_delta_ge_k hs hy, Nat.sub_zero]

lemma step_Rrow'_ge_k {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    {y : ℕ} (hy : k ≤ y) :
    Rrow n ν (stepDelta δ k) y = colCount n ν := by
  unfold Rrow
  have h0 : (∑ i ∈ Finset.Ico (y + 1) n, stepDelta δ k i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_Ico] at hi
    unfold stepDelta; rw [Function.update_of_ne (by omega)]
    exact hs.hδ_above i (by omega) hi.2
  rw [h0, Nat.sub_zero]

lemma step_Lrow_lt_k {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    {y : ℕ} (hy : y < k) :
    Lrow n ν (stepDelta δ k) y = Lrow n ν δ y + 1 := by
  have hmem : k ∈ Finset.Ico (y + 1) n := Finset.mem_Ico.mpr ⟨by omega, hs.hkn⟩
  unfold Lrow
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hrest : (∑ i ∈ (Finset.Ico (y + 1) n).erase k, (ν i - stepDelta δ k i)) =
      ∑ i ∈ (Finset.Ico (y + 1) n).erase k, (ν i - δ i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ k := (Finset.mem_erase.mp hi).1
    unfold stepDelta; rw [Function.update_of_ne hne]
  rw [hrest]
  unfold stepDelta; rw [Function.update_self]
  have h1 := hs.hδ k hs.hk1 hs.hkn
  have h2 := hs.hδk
  omega

lemma step_Rrow_lt_k {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    {y : ℕ} (hy : y < k) :
    Rrow n ν (stepDelta δ k) y = Rrow n ν δ y + 1 := by
  have hmem : k ∈ Finset.Ico (y + 1) n := Finset.mem_Ico.mpr ⟨by omega, hs.hkn⟩
  have hsum : (∑ i ∈ Finset.Ico (y + 1) n, stepDelta δ k i) + 1 =
      ∑ i ∈ Finset.Ico (y + 1) n, δ i := by
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have hrest : (∑ i ∈ (Finset.Ico (y + 1) n).erase k, stepDelta δ k i) =
        ∑ i ∈ (Finset.Ico (y + 1) n).erase k, δ i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      unfold stepDelta; rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hrest]
    unfold stepDelta; rw [Function.update_self]
    have := hs.hδk; omega
  have hle := sum_delta_le_colCount hs.hδ y
  unfold Rrow
  omega

lemma step_Rrow_pred_k {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) :
    Rrow n ν δ (k - 1) = colCount n ν - δ k := by
  unfold Rrow
  rw [show k - 1 + 1 = k from by have := hs.hk1; omega, step_sum_delta_k hs]

lemma step_p_le_Rrow0 {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) :
    Lrow n ν δ (k - 1) ≤ Rrow n ν δ 0 :=
  le_trans (Lrow_antitone (Nat.zero_le _)) (Lrow_le_Rrow hs.hδ 0)

lemma step_p_le_Rrow_pred_k {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) :
    Lrow n ν δ (k - 1) ≤ colCount n ν - δ k := by
  rw [← step_Rrow_pred_k hs]
  exact Lrow_le_Rrow hs.hδ (k - 1)

lemma step_p_lt_colCount {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) :
    Lrow n ν δ (k - 1) < colCount n ν := by
  have h1 := step_p_le_Rrow_pred_k hs
  have h2 := step_colCount_pos hs
  have h3 := hs.hδk
  omega

lemma step_highCompat {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) :
    HighCompat n ν δ k (Lrow n ν δ (k - 1)) where
  hk := hs.hkn
  hp_le := (step_p_lt_colCount hs).le
  rbot_le := fun i hi => by
    rw [rbot_le_iff hi, step_Rrow_ge_k hs le_rfl]; exact hi
  bot_lt_p := fun i hi => by
    have hiM : i < colCount n ν := lt_trans hi (step_p_lt_colCount hs)
    have hk1 := hs.hk1
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have h1 := ((bot_le_iff (δ := δ) hiM (k - 1)).mp (by omega)).1
      omega
    · have hr0 : i < Rrow n ν δ 0 := lt_of_lt_of_le hi (step_p_le_Rrow0 hs)
      exact Nat.eq_zero_of_le_zero ((rbot_le_iff hiM 0).mpr hr0)
  bot_ge_p := fun i hip hiM => by
    rw [bot_le_iff hiM, step_Rrow_ge_k hs le_rfl]
    exact ⟨le_trans (Lrow_antitone (by omega : k - 1 ≤ k)) hip, hiM⟩

lemma step_highCompat' {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) :
    HighCompat n ν (stepDelta δ k) k (Lrow n ν δ (k - 1)) where
  hk := hs.hkn
  hp_le := (step_p_lt_colCount hs).le
  rbot_le := fun i hi => by
    rw [rbot_le_iff hi, step_Rrow'_ge_k hs le_rfl]; exact hi
  bot_lt_p := fun i hi => by
    have hiM : i < colCount n ν := lt_trans hi (step_p_lt_colCount hs)
    have hk1 := hs.hk1
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have h1 := ((bot_le_iff (δ := stepDelta δ k) hiM (k - 1)).mp (by omega)).1
      rw [step_Lrow_lt_k hs (by omega)] at h1
      omega
    · have hr0 : i < Rrow n ν (stepDelta δ k) 0 := by
        rw [step_Rrow_lt_k hs (by omega)]
        have := step_p_le_Rrow0 hs; omega
      exact Nat.eq_zero_of_le_zero ((rbot_le_iff hiM 0).mpr hr0)
  bot_ge_p := fun i hip hiM => by
    rw [bot_le_iff hiM, step_Lrow_ge_k le_rfl, step_Rrow'_ge_k hs le_rfl]
    exact ⟨le_trans (Lrow_antitone (by omega : k - 1 ≤ k)) hip, hiM⟩

lemma step_bot'_lt_p {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    {i : ℕ} (hi : i < Lrow n ν δ (k - 1)) :
    bot n ν (stepDelta δ k) i = bot n ν δ i := by
  have hiM : i < colCount n ν := lt_trans hi (step_p_lt_colCount hs)
  have h1 := ((step_highCompat hs).bot_lt_p i hi).1
  have h2 := ((step_highCompat' hs).bot_lt_p i hi).1
  apply le_antisymm
  · rw [bot_le_iff hiM, step_Lrow_ge_k h1, step_Rrow'_ge_k hs h1]
    exact ⟨((bot_le_iff hiM _).mp le_rfl).1, hiM⟩
  · rw [bot_le_iff hiM, step_Rrow_ge_k hs h2]
    have := ((bot_le_iff hiM (bot n ν (stepDelta δ k) i)).mp le_rfl).1
    rw [step_Lrow_ge_k h2] at this
    exact ⟨this, hiM⟩

lemma step_bot'_at_p {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) :
    bot n ν (stepDelta δ k) (Lrow n ν δ (k - 1)) = k := by
  have hpM := step_p_lt_colCount hs
  have hk1 := hs.hk1
  apply le_antisymm
  · exact (step_highCompat' hs).bot_ge_p _ le_rfl hpM
  · by_contra hlt; push Not at hlt
    have h1 := ((bot_le_iff (δ := stepDelta δ k) hpM (k - 1)).mp (by omega)).1
    rw [step_Lrow_lt_k hs (by omega)] at h1
    omega

lemma step_rbot'_at_p {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) :
    rbot n ν (stepDelta δ k) (Lrow n ν δ (k - 1)) = 0 := by
  have hpM := step_p_lt_colCount hs
  refine Nat.eq_zero_of_le_zero ((rbot_le_iff hpM 0).mpr ?_)
  rw [step_Rrow_lt_k hs (by have := hs.hk1; omega)]
  have := step_p_le_Rrow0 hs
  omega

lemma step_bot'_shift {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    {j : ℕ} (hj1 : Lrow n ν δ (k - 1) ≤ j) (hj2 : j + 1 < colCount n ν) :
    bot n ν (stepDelta δ k) (j + 1) = bot n ν δ j := by
  have hjM : j < colCount n ν := by omega
  have hb1 : bot n ν δ j ≤ k := (step_highCompat hs).bot_ge_p j hj1 hjM
  have hb2 : bot n ν (stepDelta δ k) (j + 1) ≤ k :=
    (step_highCompat' hs).bot_ge_p (j + 1) (by omega) hj2
  apply le_antisymm
  · by_cases hlt : bot n ν δ j < k
    · rw [bot_le_iff hj2, step_Lrow_lt_k hs hlt, step_Rrow_lt_k hs hlt]
      have hspec := (bot_le_iff hjM (bot n ν δ j)).mp le_rfl
      omega
    · omega
  · by_cases hlt : bot n ν (stepDelta δ k) (j + 1) < k
    · rw [bot_le_iff hjM]
      have hspec := (bot_le_iff hj2 (bot n ν (stepDelta δ k) (j + 1))).mp le_rfl
      rw [step_Lrow_lt_k hs hlt, step_Rrow_lt_k hs hlt] at hspec
      omega
    · omega

lemma step_rbot'_shift {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    {j : ℕ} (_hj1 : Lrow n ν δ (k - 1) ≤ j) (hj2 : j + 1 < colCount n ν) :
    rbot n ν (stepDelta δ k) (j + 1) = rbot n ν δ j := by
  have hjM : j < colCount n ν := by omega
  have hr1 : rbot n ν δ j ≤ k := (step_highCompat hs).rbot_le j hjM
  have hr2 : rbot n ν (stepDelta δ k) (j + 1) ≤ k := (step_highCompat' hs).rbot_le (j + 1) hj2
  apply le_antisymm
  · by_cases hlt : rbot n ν δ j < k
    · rw [rbot_le_iff hj2, step_Rrow_lt_k hs hlt]
      have hspec := (rbot_le_iff hjM (rbot n ν δ j)).mp le_rfl
      omega
    · omega
  · by_cases hlt : rbot n ν (stepDelta δ k) (j + 1) < k
    · rw [rbot_le_iff hjM]
      have hspec := (rbot_le_iff hj2 (rbot n ν (stepDelta δ k) (j + 1))).mp le_rfl
      rw [step_Rrow_lt_k hs hlt] at hspec
      omega
    · omega

lemma step_bot_last {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) :
    bot n ν δ (colCount n ν - 1) = k ∧ rbot n ν δ (colCount n ν - 1) = k := by
  have hM := step_colCount_pos hs
  have hlast : colCount n ν - 1 < colCount n ν := by omega
  have hrk : rbot n ν δ (colCount n ν - 1) = k := by
    have hk1 := hs.hk1
    apply le_antisymm ((step_highCompat hs).rbot_le _ hlast)
    by_contra hlt; push Not at hlt
    have h1 := (rbot_le_iff (δ := δ) hlast (k - 1)).mp (by omega)
    rw [step_Rrow_pred_k hs] at h1
    have := hs.hδk; omega
  have hbk : bot n ν δ (colCount n ν - 1) = k := by
    apply le_antisymm
    · exact (step_highCompat hs).bot_ge_p _ (by have := step_p_lt_colCount hs; omega) hlast
    · rw [← hrk]; exact rbot_le_bot hlast
  exact ⟨hbk, hrk⟩

lemma step_highBots_eq {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) (r : ℕ) :
    highBots n ν (stepDelta δ k) k (Lrow n ν δ (k - 1)) r =
      highBots n ν δ k (Lrow n ν δ (k - 1)) r := by
  unfold highBots
  congr 1; funext c
  by_cases hcp : c < Lrow n ν δ (k - 1)
  · rw [if_pos hcp, if_pos hcp, step_bot'_lt_p hs hcp]
  · rw [if_neg hcp, if_neg hcp]

lemma step_low_bounds {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) {i : Fin (colCount n ν)} (hlow : h.1 i < k) :
    Lrow n ν δ (k - 1) ≤ i.1 ∧ i.1 + 1 < colCount n ν := by
  have hge_p : Lrow n ν δ (k - 1) ≤ i.1 := by
    by_contra hlt; push Not at hlt
    have := ((step_highCompat hs).bot_lt_p i.1 hlt).1
    have := (h.2.1 i).1
    omega
  have hlt_last : i.1 + 1 < colCount n ν := by
    by_contra hge; push Not at hge
    have heq : i.1 = colCount n ν - 1 := by omega
    have hbk := (step_bot_last hs).1
    have := (h.2.1 i).1
    rw [heq, hbk] at this
    omega
  exact ⟨hge_p, hlt_last⟩

lemma step_highIdxs_len_gt_p {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) :
    Lrow n ν δ (k - 1) < (highIdxs k h).length := by
  have hM := step_colCount_pos hs
  let last : Fin (colCount n ν) := ⟨colCount n ν - 1, by omega⟩
  have hge : k ≤ h.1 last := by
    have := (h.2.1 last).1; rw [(step_bot_last hs).1] at this; exact this
  have h1 := rankHigh_ge_p (step_highCompat hs) h (i := last) (by
    have := step_p_lt_colCount hs; simp only [last]; omega)
  have h2 := rankHigh_lt_length h hge
  omega

lemma step_highIdxs_len_gt_p' {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h' : ValidH n ν (stepDelta δ k)) :
    Lrow n ν δ (k - 1) < (highIdxs k h').length := by
  have hpM := step_p_lt_colCount hs
  let pfin : Fin (colCount n ν) := ⟨Lrow n ν δ (k - 1), hpM⟩
  have hge : k ≤ h'.1 pfin := by
    have := (h'.2.1 pfin).1; rw [step_bot'_at_p hs] at this; exact this
  have h1 := rankHigh_ge_p (step_highCompat' hs) h' (i := pfin) le_rfl
  have h2 := rankHigh_lt_length h' hge
  omega

/-- Direct explicit `flush` map `ValidH n ν δ → ValidH n ν δ'`. -/
noncomputable def flushFun {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) : ValidH n ν (stepDelta δ k) :=
  let p := Lrow n ν δ (k - 1)
  let v := highVals k h
  ⟨fun i =>
    if i.1 < p then h.1 i
    else if i.1 = p then v.getD p k
    else
      let prev : Fin (colCount n ν) := ⟨i.1 - 1, by omega⟩
      if k ≤ h.1 prev then v.getD (rankHigh k h prev + 1) k
      else h.1 prev, by
    have hv := highVals_distValid (step_highCompat hs) h
    have hvlen : v.length = (highIdxs k h).length := highVals_length k h
    have hp_lt_v : p < v.length := hvlen.symm ▸ step_highIdxs_len_gt_p hs h
    have hM := step_colCount_pos hs
    have hlast_ge : k ≤ h.1 ⟨colCount n ν - 1, by omega⟩ := by
      have := (h.2.1 ⟨colCount n ν - 1, by omega⟩).1
      rw [(step_bot_last hs).1] at this; exact this
    have hrank_succ_lt : ∀ (j : Fin (colCount n ν)), j.1 + 1 < colCount n ν → k ≤ h.1 j →
        rankHigh k h j + 1 < v.length := fun j hj hge => by
      have hlt : j < ⟨colCount n ν - 1, by omega⟩ := by simp [Fin.lt_def]; omega
      have h1 := rankHigh_strictMono h hlt hge
      have h2 := rankHigh_lt_length h hlast_ge
      omega
    have hval_ge_k : ∀ (i : Fin (colCount n ν)), (i.1 ≤ p ∨ k ≤ h.1 ⟨i.1 - 1, by omega⟩) →
        k ≤ (if i.1 < p then h.1 i
          else if i.1 = p then v.getD p k
          else if k ≤ h.1 ⟨i.1 - 1, by omega⟩ then v.getD (rankHigh k h ⟨i.1 - 1, by omega⟩ + 1) k
          else h.1 ⟨i.1 - 1, by omega⟩) := by
      intro i hcase
      by_cases h1 : i.1 < p
      · rw [if_pos h1]; exact le_trans ((step_highCompat hs).bot_lt_p i.1 h1).1 (h.2.1 i).1
      · by_cases h2 : i.1 = p
        · rw [if_neg h1, if_pos h2]; exact distValid_getD_ge_k hv p
        · rw [if_neg h1, if_neg h2]
          have hge : k ≤ h.1 ⟨i.1 - 1, by omega⟩ := hcase.resolve_left (by omega)
          rw [if_pos hge]; exact distValid_getD_ge_k hv _
    have hval_as_v : ∀ (i : Fin (colCount n ν)), (i.1 ≤ p ∨ k ≤ h.1 ⟨i.1 - 1, by omega⟩) →
        ∃ c < v.length,
          (if i.1 < p then h.1 i
            else if i.1 = p then v.getD p k
            else if k ≤ h.1 ⟨i.1 - 1, by omega⟩ then v.getD (rankHigh k h ⟨i.1 - 1, by omega⟩ + 1) k
            else h.1 ⟨i.1 - 1, by omega⟩) = v.getD c k ∧
          c = (if i.1 < p then i.1 else if i.1 = p then p else rankHigh k h ⟨i.1 - 1, by omega⟩ + 1) := by
      intro i hcase
      by_cases h1 : i.1 < p
      · refine ⟨i.1, by omega, ?_, by simp [h1]⟩
        rw [if_pos h1]
        have hge : k ≤ h.1 i := le_trans ((step_highCompat hs).bot_lt_p i.1 h1).1 (h.2.1 i).1
        have hr : rankHigh k h i = i.1 := by
          have := rankHigh_of_lt_p (step_highCompat hs) h h1
          simpa only [Fin.eta] using this
        rw [← highVals_getD_rankHigh h hge, hr]
      · by_cases h2 : i.1 = p
        · exact ⟨p, hp_lt_v, by rw [if_neg h1, if_pos h2], by simp [h2]⟩
        · have hge : k ≤ h.1 ⟨i.1 - 1, by omega⟩ := hcase.resolve_left (by omega)
          refine ⟨rankHigh k h ⟨i.1 - 1, by omega⟩ + 1,
            hrank_succ_lt ⟨i.1 - 1, by omega⟩ (by dsimp only; omega) hge, ?_, by simp [h1, h2]⟩
          rw [if_neg h1, if_neg h2, if_pos hge]
    refine ⟨fun i => ?_, fun i j hij hr => ?_⟩
    · dsimp only
      by_cases h1 : i.1 < p
      · rw [if_pos h1, step_bot'_lt_p hs h1]; exact h.2.1 i
      · by_cases h2 : i.1 = p
        · rw [if_neg h1, if_pos h2, h2, step_bot'_at_p hs]
          exact ⟨distValid_getD_ge_k hv p, (hv.2.2.2.1 p hp_lt_v).2⟩
        · rw [if_neg h1, if_neg h2]
          let prev : Fin (colCount n ν) := ⟨i.1 - 1, by omega⟩
          have hbot_eq : bot n ν (stepDelta δ k) i.1 = bot n ν δ prev.1 := by
            have := step_bot'_shift hs (j := prev.1) (by dsimp only [prev]; omega)
              (by dsimp only [prev]; omega)
            simpa only [prev, show i.1 - 1 + 1 = i.1 from by omega] using this
          rw [hbot_eq]
          by_cases hge : k ≤ h.1 prev
          · rw [if_pos hge]
            have hlt := hrank_succ_lt prev (by dsimp only [prev]; omega) hge
            exact ⟨le_trans ((step_highCompat hs).bot_ge_p prev.1 (by dsimp only [prev]; omega) prev.2)
              (distValid_getD_ge_k hv _), (hv.2.2.2.1 _ hlt).2⟩
          · rw [if_neg hge]; exact h.2.1 prev
    · dsimp only at hr ⊢
      by_cases hi_high : i.1 ≤ p ∨ k ≤ h.1 ⟨i.1 - 1, by omega⟩
      · obtain ⟨ci, hci, hfi, hci_eq⟩ := hval_as_v i hi_high
        rw [hfi]
        by_cases hj_high : j.1 ≤ p ∨ k ≤ h.1 ⟨j.1 - 1, by omega⟩
        · obtain ⟨cj, hcj, hfj, hcj_eq⟩ := hval_as_v j hj_high
          rw [hfj]
          have hci_le_cj : ci ≤ cj := by
            rw [hci_eq, hcj_eq]
            by_cases hi1 : i.1 < p
            · by_cases hj1 : j.1 < p
              · rw [if_pos hi1, if_pos hj1]; exact hij.le
              · by_cases hj2 : j.1 = p
                · rw [if_pos hi1, if_neg hj1, if_pos hj2]; omega
                · rw [if_pos hi1, if_neg hj1, if_neg hj2]
                  have := rankHigh_ge_p (step_highCompat hs) h (i := ⟨j.1 - 1, by omega⟩)
                    (by dsimp only; omega)
                  omega
            · by_cases hi2 : i.1 = p
              · have hj1 : ¬ j.1 < p := by omega
                have hj2 : j.1 ≠ p := by omega
                rw [if_neg hi1, if_pos hi2, if_neg hj1, if_neg hj2]
                have := rankHigh_ge_p (step_highCompat hs) h (i := ⟨j.1 - 1, by omega⟩)
                  (by dsimp only; omega)
                omega
              · have hj1 : ¬ j.1 < p := by omega
                have hj2 : j.1 ≠ p := by omega
                rw [if_neg hi1, if_neg hi2, if_neg hj1, if_neg hj2]
                have hige : k ≤ h.1 ⟨i.1 - 1, by omega⟩ := hi_high.resolve_left (by omega)
                have hlt : (⟨i.1 - 1, by omega⟩ : Fin (colCount n ν)) < ⟨j.1 - 1, by omega⟩ :=
                  Fin.lt_def.mpr (by dsimp only; omega)
                have := rankHigh_strictMono h hlt hige
                omega
          exact distValid_antitone hv hci_le_cj hcj
        · have hj1 : ¬ j.1 < p := by omega
          have hj2 : j.1 ≠ p := by omega
          have hjlow : ¬ k ≤ h.1 ⟨j.1 - 1, by omega⟩ := fun hc => hj_high (Or.inr hc)
          rw [if_neg hj1, if_neg hj2, if_neg hjlow]
          have hvk : k ≤ v.getD ci k := distValid_getD_ge_k hv ci
          omega
      · have hi1 : ¬ i.1 < p := by omega
        have hi2 : i.1 ≠ p := by omega
        have hilow : ¬ k ≤ h.1 ⟨i.1 - 1, by omega⟩ := fun hc => hi_high (Or.inr hc)
        have hj1 : ¬ j.1 < p := by omega
        have hj2 : j.1 ≠ p := by omega
        rw [if_neg hi1, if_neg hi2, if_neg hilow] at hr ⊢
        rw [if_neg hj1, if_neg hj2]
        let pi : Fin (colCount n ν) := ⟨i.1 - 1, by omega⟩
        let pj : Fin (colCount n ν) := ⟨j.1 - 1, by omega⟩
        have hr_shift : rbot n ν (stepDelta δ k) j.1 = rbot n ν δ pj.1 := by
          have := step_rbot'_shift hs (j := pj.1) (by dsimp only [pj]; omega)
            (by dsimp only [pj]; omega)
          simpa only [pj, show j.1 - 1 + 1 = j.1 from by omega] using this
        rw [hr_shift] at hr
        have hlt_p : pi < pj := Fin.lt_def.mpr (by dsimp only [pi, pj]; omega)
        have hle : h.1 pj ≤ h.1 pi := h.2.2 pi pj hlt_p hr
        have hilow' : ¬ k ≤ h.1 pi := hilow
        have hjlow : ¬ k ≤ h.1 pj := by omega
        rw [if_neg hjlow]
        exact hle⟩

/-- Explicit inverse `flushInvFun : ValidH n ν δ' → ValidH n ν δ`. -/
noncomputable def flushInvFun {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h' : ValidH n ν (stepDelta δ k)) : ValidH n ν δ :=
  let p := Lrow n ν δ (k - 1)
  let v := highVals k h'
  ⟨fun j =>
    if j.1 < p then h'.1 j
    else if hj : j.1 + 1 < colCount n ν then
      let nxt : Fin (colCount n ν) := ⟨j.1 + 1, hj⟩
      if k ≤ h'.1 nxt then v.getD (rankHigh k h' nxt - 1) k
      else h'.1 nxt
    else v.getD (v.length - 1) k, by
    have hv := highVals_distValid (step_highCompat' hs) h'
    have hvlen : v.length = (highIdxs k h').length := highVals_length k h'
    have hp_lt_v : p < v.length := hvlen.symm ▸ step_highIdxs_len_gt_p' hs h'
    have hM := step_colCount_pos hs
    have hp_ge : k ≤ h'.1 ⟨p, step_p_lt_colCount hs⟩ := by
      have := (h'.2.1 ⟨p, step_p_lt_colCount hs⟩).1
      rw [step_bot'_at_p hs] at this; exact this
    have hrank_gt_p : ∀ (j : Fin (colCount n ν)), p ≤ j.1 → ∀ (hj : j.1 + 1 < colCount n ν),
        p < rankHigh k h' ⟨j.1 + 1, hj⟩ := fun j hj1 hj2 => by
      have h1 := rankHigh_ge_p (step_highCompat' hs) h' (i := ⟨p, step_p_lt_colCount hs⟩) le_rfl
      have h2 := rankHigh_strictMono h' (i := ⟨p, step_p_lt_colCount hs⟩) (j := ⟨j.1 + 1, hj2⟩)
        (by simp [Fin.lt_def]; omega) hp_ge
      omega
    have hval_as_v : ∀ (j : Fin (colCount n ν)),
        (j.1 < p ∨ (∃ hj : j.1 + 1 < colCount n ν, k ≤ h'.1 ⟨j.1 + 1, hj⟩) ∨ ¬ j.1 + 1 < colCount n ν) →
        ∃ c < v.length,
          (if j.1 < p then h'.1 j
            else if hj : j.1 + 1 < colCount n ν then
              if k ≤ h'.1 ⟨j.1 + 1, hj⟩ then v.getD (rankHigh k h' ⟨j.1 + 1, hj⟩ - 1) k
              else h'.1 ⟨j.1 + 1, hj⟩
            else v.getD (v.length - 1) k) = v.getD c k ∧
          c = (if j.1 < p then j.1
            else if hj : j.1 + 1 < colCount n ν then rankHigh k h' ⟨j.1 + 1, hj⟩ - 1
            else v.length - 1) := by
      intro j hcase
      by_cases h1 : j.1 < p
      · refine ⟨j.1, by omega, ?_, by simp [h1]⟩
        rw [if_pos h1]
        have hge : k ≤ h'.1 j := le_trans ((step_highCompat' hs).bot_lt_p j.1 h1).1 (h'.2.1 j).1
        have hr : rankHigh k h' j = j.1 := by
          have := rankHigh_of_lt_p (step_highCompat' hs) h' h1
          simpa only [Fin.eta] using this
        rw [← highVals_getD_rankHigh h' hge, hr]
      · by_cases hj : j.1 + 1 < colCount n ν
        · have hge : k ≤ h'.1 ⟨j.1 + 1, hj⟩ := by
            rcases hcase with hlt | ⟨_, hge⟩ | hnot
            · exact (h1 hlt).elim
            · exact hge
            · exact (hnot hj).elim
          have hlt := rankHigh_lt_length h' hge
          refine ⟨rankHigh k h' ⟨j.1 + 1, hj⟩ - 1, by omega, ?_, by simp [h1, hj]⟩
          rw [if_neg h1, dif_pos hj, if_pos hge]
        · refine ⟨v.length - 1, by omega, ?_, by simp [h1, hj]⟩
          rw [if_neg h1, dif_neg hj]
    refine ⟨fun j => ?_, fun i j hij hr => ?_⟩
    · dsimp only
      by_cases h1 : j.1 < p
      · rw [if_pos h1, ← step_bot'_lt_p hs h1]; exact h'.2.1 j
      · by_cases hj : j.1 + 1 < colCount n ν
        · rw [if_neg h1, dif_pos hj]
          let nxt : Fin (colCount n ν) := ⟨j.1 + 1, hj⟩
          have hbot_eq : bot n ν δ j.1 = bot n ν (stepDelta δ k) nxt.1 :=
            (step_bot'_shift hs (by omega) hj).symm
          rw [hbot_eq]
          by_cases hge : k ≤ h'.1 nxt
          · rw [if_pos hge]
            have hlt : rankHigh k h' nxt - 1 < v.length := by
              have := rankHigh_lt_length h' hge; omega
            exact ⟨le_trans ((step_highCompat' hs).bot_ge_p nxt.1 (by simp only [nxt]; omega) nxt.2)
              (distValid_getD_ge_k hv _), (hv.2.2.2.1 _ hlt).2⟩
          · rw [if_neg hge]; exact h'.2.1 nxt
        · rw [if_neg h1, dif_neg hj]
          have hjlast : j.1 = colCount n ν - 1 := by omega
          rw [hjlast, (step_bot_last hs).1]
          have hvlen' : 0 < v.length := by omega
          exact ⟨distValid_getD_ge_k hv _, (hv.2.2.2.1 (v.length - 1) (Nat.sub_lt hvlen' Nat.one_pos)).2⟩
    · dsimp only at hr ⊢
      by_cases hi_high : i.1 < p ∨ (∃ hi : i.1 + 1 < colCount n ν, k ≤ h'.1 ⟨i.1 + 1, hi⟩) ∨
          ¬ i.1 + 1 < colCount n ν
      · obtain ⟨ci, hci, hfi, hci_eq⟩ := hval_as_v i hi_high
        rw [hfi]
        by_cases hj_high : j.1 < p ∨ (∃ hj : j.1 + 1 < colCount n ν, k ≤ h'.1 ⟨j.1 + 1, hj⟩) ∨
            ¬ j.1 + 1 < colCount n ν
        · obtain ⟨cj, hcj, hfj, hcj_eq⟩ := hval_as_v j hj_high
          rw [hfj]
          have hci_le_cj : ci ≤ cj := by
            rw [hci_eq, hcj_eq]
            by_cases hi1 : i.1 < p
            · by_cases hj1 : j.1 < p
              · rw [if_pos hi1, if_pos hj1]; exact hij.le
              · by_cases hj2 : j.1 + 1 < colCount n ν
                · rw [if_pos hi1, if_neg hj1, dif_pos hj2]
                  have := hrank_gt_p j (by omega) hj2; omega
                · rw [if_pos hi1, if_neg hj1, dif_neg hj2]; omega
            · have hi2 : i.1 + 1 < colCount n ν := by omega
              rw [if_neg hi1, dif_pos hi2]
              have hj1 : ¬ j.1 < p := by omega
              rw [if_neg hj1]
              by_cases hj2 : j.1 + 1 < colCount n ν
              · rw [dif_pos hj2]
                have hige : k ≤ h'.1 ⟨i.1 + 1, hi2⟩ := by
                  rcases hi_high with hlt | ⟨_, hge⟩ | hnot
                  · exact (hi1 hlt).elim
                  · exact hge
                  · exact (hnot hi2).elim
                have hlt : (⟨i.1 + 1, hi2⟩ : Fin (colCount n ν)) < ⟨j.1 + 1, hj2⟩ :=
                  Fin.lt_def.mpr (by dsimp only; omega)
                have := rankHigh_strictMono h' hlt hige
                omega
              · rw [dif_neg hj2]
                have hige : k ≤ h'.1 ⟨i.1 + 1, hi2⟩ := by
                  rcases hi_high with hlt | ⟨_, hge⟩ | hnot
                  · exact (hi1 hlt).elim
                  · exact hge
                  · exact (hnot hi2).elim
                have := rankHigh_lt_length h' hige
                omega
          exact distValid_antitone hv hci_le_cj hcj
        · push Not at hj_high
          rcases hj_high with ⟨hj1, hj2, hj3⟩
          have hj1' : ¬ j.1 < p := by omega
          have hjlow : ¬ k ≤ h'.1 ⟨j.1 + 1, hj3⟩ := by have := hj2 hj3; omega
          rw [if_neg hj1', dif_pos hj3, if_neg hjlow]
          have hvk : k ≤ v.getD ci k := distValid_getD_ge_k hv ci
          omega
      · push Not at hi_high
        rcases hi_high with ⟨hi1, hi2, hi3⟩
        have hi1' : ¬ i.1 < p := by omega
        have hilow : ¬ k ≤ h'.1 ⟨i.1 + 1, hi3⟩ := by have := hi2 hi3; omega
        rw [if_neg hi1', dif_pos hi3, if_neg hilow] at hr ⊢
        have hj1 : ¬ j.1 < p := by omega
        by_cases hj3 : j.1 + 1 < colCount n ν
        · rw [if_neg hj1, dif_pos hj3]
          have hr_shift : rbot n ν δ j.1 = rbot n ν (stepDelta δ k) (j.1 + 1) :=
            (step_rbot'_shift hs (by omega) hj3).symm
          rw [hr_shift] at hr
          have hlt : (⟨i.1 + 1, hi3⟩ : Fin (colCount n ν)) < ⟨j.1 + 1, hj3⟩ :=
            Fin.lt_def.mpr (by dsimp only; omega)
          have hle := h'.2.2 ⟨i.1 + 1, hi3⟩ ⟨j.1 + 1, hj3⟩ hlt hr
          have hjlow : ¬ k ≤ h'.1 ⟨j.1 + 1, hj3⟩ := by omega
          rw [if_neg hjlow]
          exact hle
        · exfalso
          have hjlast : j.1 = colCount n ν - 1 := by omega
          rw [hjlast, (step_bot_last hs).2] at hr
          omega⟩

lemma flushInvFun_lt_p {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h' : ValidH n ν (stepDelta δ k)) {j : Fin (colCount n ν)} (hj : j.1 < Lrow n ν δ (k - 1)) :
    (flushInvFun hs h').1 j = h'.1 j := by
  simp [flushInvFun, hj]

lemma flushFun_lt_p {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) {i : Fin (colCount n ν)} (hi : i.1 < Lrow n ν δ (k - 1)) :
    (flushFun hs h).1 i = h.1 i := by
  simp [flushFun, hi]

lemma flushFun_at_p {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) :
    (flushFun hs h).1 ⟨Lrow n ν δ (k - 1), step_p_lt_colCount hs⟩ =
      (highVals k h).getD (Lrow n ν δ (k - 1)) k := by
  simp [flushFun]

lemma flushFun_shift_low_iff {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) {j : ℕ} (hj1 : Lrow n ν δ (k - 1) ≤ j) (hj2 : j + 1 < colCount n ν) :
    (flushFun hs h).1 ⟨j + 1, hj2⟩ < k ↔ h.1 ⟨j, by omega⟩ < k := by
  have h1 : ¬ j + 1 < Lrow n ν δ (k - 1) := by omega
  have h2 : j + 1 ≠ Lrow n ν δ (k - 1) := by omega
  simp only [flushFun, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
  by_cases hge : k ≤ h.1 ⟨j, by omega⟩
  · rw [if_pos hge]
    have hvk := distValid_getD_ge_k (highVals_distValid (step_highCompat hs) h)
      (rankHigh k h ⟨j, by omega⟩ + 1)
    omega
  · rw [if_neg hge]

lemma flushFun_shift_low_eq {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) {j : ℕ} (hj1 : Lrow n ν δ (k - 1) ≤ j) (hj2 : j + 1 < colCount n ν)
    (hlow : h.1 ⟨j, by omega⟩ < k) :
    (flushFun hs h).1 ⟨j + 1, hj2⟩ = h.1 ⟨j, by omega⟩ := by
  have h1 : ¬ j + 1 < Lrow n ν δ (k - 1) := by omega
  have h2 : j + 1 ≠ Lrow n ν δ (k - 1) := by omega
  simp only [flushFun, h1, h2, ↓reduceIte, Nat.add_sub_cancel, show ¬ k ≤ h.1 ⟨j, by omega⟩ by omega]

lemma rankHigh_flushFun_shift {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) {j : ℕ} (hj1 : Lrow n ν δ (k - 1) ≤ j) (hj2 : j + 1 < colCount n ν) :
    rankHigh k (flushFun hs h) ⟨j + 1, hj2⟩ = rankHigh k h ⟨j, by omega⟩ + 1 := by
  have hpM := step_p_lt_colCount hs
  let A := (Finset.univ : Finset (Fin (colCount n ν))).filter
    (fun x => x < ⟨j + 1, hj2⟩ ∧ k ≤ (flushFun hs h).1 x)
  let B := (Finset.univ : Finset (Fin (colCount n ν))).filter
    (fun x => x < ⟨j, by omega⟩ ∧ k ≤ h.1 x)
  have hcard : A.card = B.card + 1 := by
    have hp_mem : (⟨Lrow n ν δ (k - 1), hpM⟩ : Fin (colCount n ν)) ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      refine ⟨by omega, ?_⟩
      rw [flushFun_at_p hs h]
      exact distValid_getD_ge_k (highVals_distValid (step_highCompat hs) h) (Lrow n ν δ (k - 1))
    rw [← Finset.card_erase_add_one hp_mem]
    congr 1
    refine Finset.card_bij
      (fun x _ => if x.1 < Lrow n ν δ (k - 1) then x else ⟨x.1 - 1, by omega⟩) ?_ ?_ ?_
    · intro x hx
      simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.lt_def, ne_eq, Fin.ext_iff] at hx
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      by_cases hxp : x.1 < Lrow n ν δ (k - 1)
      · rw [if_pos hxp]
        refine ⟨by omega, ?_⟩
        rw [flushFun_lt_p hs h hxp] at hx; exact hx.2.2
      · rw [if_neg hxp]
        have hxgt : Lrow n ν δ (k - 1) < x.1 := by omega
        refine ⟨by dsimp only; omega, ?_⟩
        have hsh := flushFun_shift_low_iff hs h (j := x.1 - 1) (by omega) (by omega)
        have hx_eq : (⟨x.1 - 1 + 1, by omega⟩ : Fin (colCount n ν)) = x :=
          Fin.ext (Nat.sub_add_cancel (by omega))
        rw [hx_eq] at hsh
        omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        ne_eq, Fin.ext_iff] at hx₁ hx₂
      by_cases h1 : x₁.1 < Lrow n ν δ (k - 1) <;> by_cases h2 : x₂.1 < Lrow n ν δ (k - 1)
      · simp only [h1, h2, ↓reduceIte] at heq; exact heq
      · simp only [h1, h2, ↓reduceIte] at heq
        have := congrArg Fin.val heq; simp only at this; omega
      · simp only [h1, h2, ↓reduceIte] at heq
        have := congrArg Fin.val heq; simp only at this; omega
      · simp only [h1, h2, ↓reduceIte] at heq
        have := congrArg Fin.val heq; simp only at this; exact Fin.ext (by omega)
    · intro y hy
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hy
      by_cases hyp : y.1 < Lrow n ν δ (k - 1)
      · refine ⟨y, ?_, by simp [hyp]⟩
        simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.lt_def, ne_eq, Fin.ext_iff]
        refine ⟨by omega, by omega, ?_⟩
        rw [flushFun_lt_p hs h hyp]; exact hy.2
      · refine ⟨⟨y.1 + 1, by omega⟩, ?_, by simp [show ¬ y.1 + 1 < Lrow n ν δ (k - 1) by omega]⟩
        simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.lt_def, ne_eq, Fin.ext_iff]
        refine ⟨by omega, by omega, ?_⟩
        have hsh := flushFun_shift_low_iff hs h (j := y.1) (by omega) (by omega)
        have hy_eq : (⟨y.1, by omega⟩ : Fin (colCount n ν)) = y := Fin.ext rfl
        rw [hy_eq] at hsh
        omega
  exact hcard

lemma highVals_flushFun {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) :
    highVals k (flushFun hs h) = highVals k h := by
  have hM := step_colCount_pos hs
  have hpM := step_p_lt_colCount hs
  have hlast_ge : k ≤ h.1 ⟨colCount n ν - 1, by omega⟩ := by
    have := (h.2.1 ⟨colCount n ν - 1, by omega⟩).1
    rw [(step_bot_last hs).1] at this; exact this
  have hlen : (highIdxs k (flushFun hs h)).length = (highIdxs k h).length := by
    have hcard : ∀ (δ₀ : ℕ → ℕ) (g : ValidH n ν δ₀),
        (highIdxs k g).length = ((Finset.univ : Finset (Fin (colCount n ν))).filter
          (fun x => k ≤ g.1 x)).card := fun δ₀ g => by
      rw [← List.toFinset_card_of_nodup (highIdxs_nodup k g)]
      congr 1; ext x; simp [mem_highIdxs_iff]
    rw [hcard, hcard]
    let A := (Finset.univ : Finset (Fin (colCount n ν))).filter (fun x => k ≤ (flushFun hs h).1 x)
    let B := (Finset.univ : Finset (Fin (colCount n ν))).filter (fun x => k ≤ h.1 x)
    have hp_mem : (⟨Lrow n ν δ (k - 1), hpM⟩ : Fin (colCount n ν)) ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [flushFun_at_p hs h]
      exact distValid_getD_ge_k (highVals_distValid (step_highCompat hs) h) (Lrow n ν δ (k - 1))
    have hlast_mem : (⟨colCount n ν - 1, by omega⟩ : Fin (colCount n ν)) ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlast_ge
    rw [← Finset.card_erase_add_one hp_mem, ← Finset.card_erase_add_one hlast_mem]
    congr 1
    refine Finset.card_bij
      (fun x _ => if x.1 < Lrow n ν δ (k - 1) then x else ⟨x.1 - 1, by omega⟩) ?_ ?_ ?_
    · intro x hx
      simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        ne_eq, Fin.ext_iff] at hx
      simp only [B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        ne_eq, Fin.ext_iff]
      by_cases hxp : x.1 < Lrow n ν δ (k - 1)
      · rw [if_pos hxp]
        rw [flushFun_lt_p hs h hxp] at hx
        exact ⟨by omega, hx.2⟩
      · rw [if_neg hxp]
        have hxgt : Lrow n ν δ (k - 1) < x.1 := by omega
        have hsh := flushFun_shift_low_iff hs h (j := x.1 - 1) (by omega) (by omega)
        have hxeq : (⟨x.1 - 1 + 1, by omega⟩ : Fin (colCount n ν)) = x :=
          Fin.ext (Nat.sub_add_cancel (by omega))
        rw [hxeq] at hsh
        exact ⟨by dsimp only; omega, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        ne_eq, Fin.ext_iff] at hx₁ hx₂
      by_cases h1 : x₁.1 < Lrow n ν δ (k - 1) <;> by_cases h2 : x₂.1 < Lrow n ν δ (k - 1)
      · simp only [h1, h2, ↓reduceIte] at heq; exact heq
      · simp only [h1, h2, ↓reduceIte] at heq
        have := congrArg Fin.val heq; simp only at this; omega
      · simp only [h1, h2, ↓reduceIte] at heq
        have := congrArg Fin.val heq; simp only at this; omega
      · simp only [h1, h2, ↓reduceIte] at heq
        have := congrArg Fin.val heq; simp only at this; exact Fin.ext (by omega)
    · intro y hy
      simp only [B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        ne_eq, Fin.ext_iff] at hy
      by_cases hyp : y.1 < Lrow n ν δ (k - 1)
      · refine ⟨y, ?_, by simp [hyp]⟩
        simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          ne_eq, Fin.ext_iff]
        rw [flushFun_lt_p hs h hyp]; exact ⟨by omega, hy.2⟩
      · refine ⟨⟨y.1 + 1, by omega⟩, ?_, by simp [show ¬ y.1 + 1 < Lrow n ν δ (k - 1) by omega]⟩
        simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          ne_eq, Fin.ext_iff]
        have hsh := flushFun_shift_low_iff hs h (j := y.1) (by omega) (by omega)
        have hyeq : (⟨y.1, by omega⟩ : Fin (colCount n ν)) = y := Fin.ext rfl
        rw [hyeq] at hsh
        exact ⟨by omega, by omega⟩
  apply list_ext_getD k
  · rw [highVals_length, highVals_length, hlen]
  · intro c hc
    rw [highVals_length] at hc
    rw [highVals_getD_eq _ hc]
    let i := (highIdxs k (flushFun hs h))[c]'hc
    change (flushFun hs h).1 i = (highVals k h).getD c k
    have hrc : rankHigh k (flushFun hs h) i = c := rankHigh_getElem _ hc
    by_cases h1 : i.1 < Lrow n ν δ (k - 1)
    · rw [flushFun_lt_p hs h h1]
      have hge : k ≤ h.1 i := le_trans ((step_highCompat hs).bot_lt_p i.1 h1).1 (h.2.1 i).1
      have hri1 : rankHigh k (flushFun hs h) i = i.1 := by
        have := rankHigh_of_lt_p (step_highCompat' hs) (flushFun hs h) h1
        simpa only [Fin.eta] using this
      have hri2 : rankHigh k h i = i.1 := by
        have := rankHigh_of_lt_p (step_highCompat hs) h h1
        simpa only [Fin.eta] using this
      rw [← highVals_getD_rankHigh h hge, hri2, ← hri1, hrc]
    · by_cases h2 : i.1 = Lrow n ν δ (k - 1)
      · have hri1 : rankHigh k (flushFun hs h) i = Lrow n ν δ (k - 1) := by
          have hi_eq : i = ⟨Lrow n ν δ (k - 1), hpM⟩ := Fin.ext h2
          rw [hi_eq]
          unfold rankHigh
          conv_rhs => rw [← Finset.card_range (Lrow n ν δ (k - 1))]
          symm
          refine Finset.card_bij (fun t ht => ⟨t, by simp only [Finset.mem_range] at ht; omega⟩)
            ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_range] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
            exact ⟨ht, le_trans ((step_highCompat' hs).bot_lt_p t ht).1
              ((flushFun hs h).2.1 ⟨t, by omega⟩).1⟩
          · intro t₁ _ t₂ _ heq; exact congrArg Fin.val heq
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hx
            exact ⟨x.1, Finset.mem_range.mpr hx.1, Fin.ext rfl⟩
        have hcp : c = Lrow n ν δ (k - 1) := by omega
        have hi_eq : i = ⟨Lrow n ν δ (k - 1), hpM⟩ := Fin.ext h2
        rw [hi_eq, flushFun_at_p hs h, hcp]
      · have hige : k ≤ (flushFun hs h).1 i := highIdxs_getElem_ge_k _ hc
        have hsh := flushFun_shift_low_iff hs h (j := i.1 - 1) (by omega) (by omega)
        have hieq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (colCount n ν)) = i :=
          Fin.ext (Nat.sub_add_cancel (by omega))
        rw [hieq] at hsh
        have hprev_ge : k ≤ h.1 ⟨i.1 - 1, by omega⟩ := by omega
        have hrc_shift : rankHigh k (flushFun hs h) i = rankHigh k h ⟨i.1 - 1, by omega⟩ + 1 := by
          have := rankHigh_flushFun_shift hs h (j := i.1 - 1) (by omega) (by omega)
          rwa [hieq] at this
        have hc_eq : c = rankHigh k h ⟨i.1 - 1, by omega⟩ + 1 := by omega
        simp only [flushFun, h1, h2, ↓reduceIte, if_pos hprev_ge, hc_eq]

lemma flushFun_leftInv {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) :
    flushInvFun hs (flushFun hs h) = h := by
  have hhv := highVals_flushFun hs h
  have hM := step_colCount_pos hs
  have hlast_ge : k ≤ h.1 ⟨colCount n ν - 1, by omega⟩ := by
    have := (h.2.1 ⟨colCount n ν - 1, by omega⟩).1
    rw [(step_bot_last hs).1] at this; exact this
  apply Subtype.ext; funext j
  simp only [flushInvFun, hhv]
  by_cases h1 : j.1 < Lrow n ν δ (k - 1)
  · rw [if_pos h1, flushFun_lt_p hs h h1]
  · rw [if_neg h1]
    by_cases hj : j.1 + 1 < colCount n ν
    · rw [dif_pos hj]
      have hsh := flushFun_shift_low_iff hs h (j := j.1) (by omega) hj
      have hjeq : (⟨j.1, by omega⟩ : Fin (colCount n ν)) = j := Fin.ext rfl
      rw [hjeq] at hsh
      by_cases hge : k ≤ h.1 j
      · have hge' : k ≤ (flushFun hs h).1 ⟨j.1 + 1, hj⟩ := by omega
        rw [if_pos hge', rankHigh_flushFun_shift hs h (by omega) hj, hjeq, Nat.add_sub_cancel,
          highVals_getD_rankHigh h hge]
      · have hge' : ¬ k ≤ (flushFun hs h).1 ⟨j.1 + 1, hj⟩ := by omega
        have hlowj : h.1 ⟨j.1, by omega⟩ < k := hjeq.symm ▸ (by omega : h.1 j < k)
        rw [if_neg hge', flushFun_shift_low_eq hs h (by omega) hj hlowj, hjeq]
    · rw [dif_neg hj]
      have hjlast : j = ⟨colCount n ν - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.2; omega)
      have hrlast : rankHigh k h j = (highVals k h).length - 1 := by
        have h1 := rankHigh_lt_length h (hjlast ▸ hlast_ge)
        rw [highVals_length]
        apply le_antisymm (by omega)
        by_contra hlt; push Not at hlt
        let x := (highIdxs k h)[(highIdxs k h).length - 1]'(by omega)
        have hrx : rankHigh k h x = (highIdxs k h).length - 1 :=
          rankHigh_getElem (k := k) h (c := (highIdxs k h).length - 1) (by omega)
        have hxle : x ≤ j := by
          rw [hjlast]; simp only [Fin.le_def]; have := x.2; omega
        have := rankHigh_mono (k := k) h hxle
        omega
      rw [← hrlast, highVals_getD_rankHigh h (hjlast ▸ hlast_ge)]

lemma flushFun_rightInv {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h' : ValidH n ν (stepDelta δ k)) :
    flushFun hs (flushInvFun hs h') = h' := by
  have hM := step_colCount_pos hs
  have hpM := step_p_lt_colCount hs
  have hlast_ge : k ≤ (flushInvFun hs h').1 ⟨colCount n ν - 1, by omega⟩ := by
    have := ((flushInvFun hs h').2.1 ⟨colCount n ν - 1, by omega⟩).1
    rw [(step_bot_last hs).1] at this; exact this
  have hinv_low_iff : ∀ j (hj1 : Lrow n ν δ (k - 1) ≤ j) (hj2 : j + 1 < colCount n ν),
      (flushInvFun hs h').1 ⟨j, by omega⟩ < k ↔ h'.1 ⟨j + 1, hj2⟩ < k := fun j hj1 hj2 => by
    simp only [flushInvFun, show ¬ j < Lrow n ν δ (k - 1) by omega, ↓reduceIte, dif_pos hj2]
    by_cases hge : k ≤ h'.1 ⟨j + 1, hj2⟩
    · rw [if_pos hge]
      have hvk := distValid_getD_ge_k (highVals_distValid (step_highCompat' hs) h')
        (rankHigh k h' ⟨j + 1, hj2⟩ - 1)
      omega
    · rw [if_neg hge]
  have hinv_low_eq : ∀ j (hj1 : Lrow n ν δ (k - 1) ≤ j) (hj2 : j + 1 < colCount n ν),
      h'.1 ⟨j + 1, hj2⟩ < k → (flushInvFun hs h').1 ⟨j, by omega⟩ = h'.1 ⟨j + 1, hj2⟩ :=
    fun j hj1 hj2 hlow => by
      simp only [flushInvFun, show ¬ j < Lrow n ν δ (k - 1) by omega, ↓reduceIte, dif_pos hj2,
        show ¬ k ≤ h'.1 ⟨j + 1, hj2⟩ by omega]
  have hhv_inv : highVals k (flushInvFun hs h') = highVals k h' := by
    have hcard : ∀ (δ₀ : ℕ → ℕ) (g : ValidH n ν δ₀),
        (highIdxs k g).length = ((Finset.univ : Finset (Fin (colCount n ν))).filter
          (fun x => k ≤ g.1 x)).card := fun δ₀ g => by
      rw [← List.toFinset_card_of_nodup (highIdxs_nodup k g)]
      congr 1; ext x; simp [mem_highIdxs_iff]
    have hlen : (highIdxs k (flushInvFun hs h')).length = (highIdxs k h').length := by
      rw [hcard, hcard]
      let A := (Finset.univ : Finset (Fin (colCount n ν))).filter (fun x => k ≤ (flushInvFun hs h').1 x)
      let B := (Finset.univ : Finset (Fin (colCount n ν))).filter (fun x => k ≤ h'.1 x)
      have hlast_mem : (⟨colCount n ν - 1, by omega⟩ : Fin (colCount n ν)) ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlast_ge
      have hp_mem : (⟨Lrow n ν δ (k - 1), hpM⟩ : Fin (colCount n ν)) ∈ B := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        have := (h'.2.1 ⟨Lrow n ν δ (k - 1), hpM⟩).1; rw [step_bot'_at_p hs] at this; exact this
      rw [← Finset.card_erase_add_one hlast_mem, ← Finset.card_erase_add_one hp_mem]
      congr 1
      refine Finset.card_bij
        (fun x hx => if x.1 < Lrow n ν δ (k - 1) then x else ⟨x.1 + 1, by
          simp only [A, Finset.mem_erase, ne_eq, Fin.ext_iff] at hx; omega⟩) ?_ ?_ ?_
      · intro x hx
        simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          ne_eq, Fin.ext_iff] at hx
        simp only [B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          ne_eq, Fin.ext_iff]
        by_cases hxp : x.1 < Lrow n ν δ (k - 1)
        · rw [if_pos hxp]
          rw [flushInvFun_lt_p hs h' hxp] at hx
          exact ⟨by omega, hx.2⟩
        · rw [if_neg hxp]
          have hsh := hinv_low_iff x.1 (by omega) (by omega)
          have hxeq : (⟨x.1, by omega⟩ : Fin (colCount n ν)) = x := Fin.ext rfl
          rw [hxeq] at hsh
          exact ⟨by dsimp only; omega, by omega⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [A, Finset.mem_erase, ne_eq, Fin.ext_iff] at hx₁ hx₂
        by_cases h1 : x₁.1 < Lrow n ν δ (k - 1) <;> by_cases h2 : x₂.1 < Lrow n ν δ (k - 1)
        · simp only [h1, h2, ↓reduceIte] at heq; exact heq
        · simp only [h1, h2, ↓reduceIte] at heq
          have := congrArg Fin.val heq; simp only at this; omega
        · simp only [h1, h2, ↓reduceIte] at heq
          have := congrArg Fin.val heq; simp only at this; omega
        · simp only [h1, h2, ↓reduceIte] at heq
          have := congrArg Fin.val heq; simp only at this; exact Fin.ext (by omega)
      · intro y hy
        simp only [B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          ne_eq, Fin.ext_iff] at hy
        by_cases hyp : y.1 < Lrow n ν δ (k - 1)
        · refine ⟨y, ?_, by simp [hyp]⟩
          simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            ne_eq, Fin.ext_iff]
          rw [flushInvFun_lt_p hs h' hyp]
          exact ⟨by omega, hy.2⟩
        · refine ⟨⟨y.1 - 1, by omega⟩, ?_, ?_⟩
          · simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              ne_eq, Fin.ext_iff]
            have hsh := hinv_low_iff (y.1 - 1) (by omega) (by omega)
            have hyeq : (⟨y.1 - 1 + 1, by omega⟩ : Fin (colCount n ν)) = y :=
              Fin.ext (Nat.sub_add_cancel (by omega))
            rw [hyeq] at hsh
            exact ⟨by omega, by omega⟩
          · simp only [show ¬ y.1 - 1 < Lrow n ν δ (k - 1) by omega, ↓reduceIte]
            exact Fin.ext (Nat.sub_add_cancel (by omega))
    have hrank_inv : ∀ j (hj1 : Lrow n ν δ (k - 1) ≤ j) (hj2 : j + 1 < colCount n ν),
        rankHigh k (flushInvFun hs h') ⟨j, by omega⟩ + 1 = rankHigh k h' ⟨j + 1, hj2⟩ :=
      fun j hj1 hj2 => by
        let A := (Finset.univ : Finset (Fin (colCount n ν))).filter
          (fun x => x < ⟨j + 1, hj2⟩ ∧ k ≤ h'.1 x)
        let B := (Finset.univ : Finset (Fin (colCount n ν))).filter
          (fun x => x < ⟨j, by omega⟩ ∧ k ≤ (flushInvFun hs h').1 x)
        change B.card + 1 = A.card
        have hp_mem : (⟨Lrow n ν δ (k - 1), hpM⟩ : Fin (colCount n ν)) ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          refine ⟨by omega, ?_⟩
          have := (h'.2.1 ⟨Lrow n ν δ (k - 1), hpM⟩).1; rw [step_bot'_at_p hs] at this; exact this
        rw [← Finset.card_erase_add_one hp_mem]
        congr 1; symm
        refine Finset.card_bij
          (fun x _ => if x.1 < Lrow n ν δ (k - 1) then x else ⟨x.1 - 1, by omega⟩) ?_ ?_ ?_
        · intro x hx
          simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.lt_def, ne_eq, Fin.ext_iff] at hx
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          by_cases hxp : x.1 < Lrow n ν δ (k - 1)
          · rw [if_pos hxp, flushInvFun_lt_p hs h' hxp]; exact ⟨by omega, hx.2.2⟩
          · rw [if_neg hxp]
            have hsh := hinv_low_iff (x.1 - 1) (by omega) (by omega)
            have hxeq : (⟨x.1 - 1 + 1, by omega⟩ : Fin (colCount n ν)) = x :=
              Fin.ext (Nat.sub_add_cancel (by omega))
            rw [hxeq] at hsh
            exact ⟨by dsimp only; omega, by omega⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [A, Finset.mem_erase, ne_eq, Fin.ext_iff] at hx₁ hx₂
          by_cases h1 : x₁.1 < Lrow n ν δ (k - 1) <;> by_cases h2 : x₂.1 < Lrow n ν δ (k - 1)
          · simp only [h1, h2, ↓reduceIte] at heq; exact heq
          · simp only [h1, h2, ↓reduceIte] at heq
            have := congrArg Fin.val heq; simp only at this; omega
          · simp only [h1, h2, ↓reduceIte] at heq
            have := congrArg Fin.val heq; simp only at this; omega
          · simp only [h1, h2, ↓reduceIte] at heq
            have := congrArg Fin.val heq; simp only at this; exact Fin.ext (by omega)
        · intro y hy
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hy
          by_cases hyp : y.1 < Lrow n ν δ (k - 1)
          · refine ⟨y, ?_, by simp [hyp]⟩
            simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.lt_def, ne_eq, Fin.ext_iff]
            rw [flushInvFun_lt_p hs h' hyp] at hy
            exact ⟨by omega, by omega, hy.2⟩
          · refine ⟨⟨y.1 + 1, by omega⟩, ?_, by simp [show ¬ y.1 + 1 < Lrow n ν δ (k - 1) by omega]⟩
            simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.lt_def, ne_eq, Fin.ext_iff]
            have hsh := hinv_low_iff y.1 (by omega) (by omega)
            have hyeq : (⟨y.1, by omega⟩ : Fin (colCount n ν)) = y := Fin.ext rfl
            rw [hyeq] at hsh
            exact ⟨by omega, by omega, by omega⟩
    apply list_ext_getD k
    · rw [highVals_length, highVals_length, hlen]
    · intro c hc
      rw [highVals_length] at hc
      rw [highVals_getD_eq _ hc]
      let j := (highIdxs k (flushInvFun hs h'))[c]'hc
      change (flushInvFun hs h').1 j = (highVals k h').getD c k
      have hrc : rankHigh k (flushInvFun hs h') j = c := rankHigh_getElem _ hc
      by_cases h1 : j.1 < Lrow n ν δ (k - 1)
      · rw [flushInvFun_lt_p hs h' h1]
        have hge : k ≤ h'.1 j := le_trans ((step_highCompat' hs).bot_lt_p j.1 h1).1 (h'.2.1 j).1
        have hr1 : rankHigh k (flushInvFun hs h') j = j.1 := by
          have := rankHigh_of_lt_p (step_highCompat hs) (flushInvFun hs h') h1
          simpa only [Fin.eta] using this
        have hr2 : rankHigh k h' j = j.1 := by
          have := rankHigh_of_lt_p (step_highCompat' hs) h' h1
          simpa only [Fin.eta] using this
        rw [← highVals_getD_rankHigh h' hge, hr2, ← hr1, hrc]
      · by_cases hj : j.1 + 1 < colCount n ν
        · have hjge : k ≤ (flushInvFun hs h').1 j := highIdxs_getElem_ge_k _ hc
          have hsh := hinv_low_iff j.1 (by omega) hj
          have hjeq : (⟨j.1, by omega⟩ : Fin (colCount n ν)) = j := Fin.ext rfl
          rw [hjeq] at hsh
          have hnge : k ≤ h'.1 ⟨j.1 + 1, hj⟩ := by omega
          simp only [flushInvFun, h1, ↓reduceIte, dif_pos hj, if_pos hnge]
          have hri := hrank_inv j.1 (by omega) hj
          rw [hjeq, hrc] at hri
          rw [show rankHigh k h' ⟨j.1 + 1, hj⟩ - 1 = c from by omega]
        · simp only [flushInvFun, h1, ↓reduceIte, dif_neg hj]
          have hjlast : j = ⟨colCount n ν - 1, by omega⟩ :=
            Fin.ext (by dsimp only; have := j.2; omega)
          have hc_last : c = (highVals k h').length - 1 := by
            rw [highVals_length, ← hlen]
            apply le_antisymm (by omega)
            by_contra hlt; push Not at hlt
            let x := (highIdxs k (flushInvFun hs h'))[(highIdxs k (flushInvFun hs h')).length - 1]'(by omega)
            have hrx : rankHigh k (flushInvFun hs h') x =
                (highIdxs k (flushInvFun hs h')).length - 1 :=
              rankHigh_getElem (k := k) (flushInvFun hs h')
                (c := (highIdxs k (flushInvFun hs h')).length - 1) (by omega)
            have hxle : x ≤ j := by
              rw [hjlast]; simp only [Fin.le_def]; have := x.2; omega
            have := rankHigh_mono (k := k) (flushInvFun hs h') hxle
            omega
          rw [hc_last]
  apply validH_ext_low_highVals (k := k)
  · intro i
    by_cases h1 : i.1 < Lrow n ν δ (k - 1)
    · rw [flushFun_lt_p hs _ h1, flushInvFun_lt_p hs h' h1]
    · by_cases h2 : i.1 = Lrow n ν δ (k - 1)
      · have hi_eq : i = ⟨Lrow n ν δ (k - 1), hpM⟩ := Fin.ext h2
        rw [hi_eq, flushFun_at_p hs _, hhv_inv]
        have hvk := distValid_getD_ge_k (highVals_distValid (step_highCompat' hs) h')
          (Lrow n ν δ (k - 1))
        have hp_ge : k ≤ h'.1 ⟨Lrow n ν δ (k - 1), hpM⟩ := by
          have := (h'.2.1 ⟨Lrow n ν δ (k - 1), hpM⟩).1; rw [step_bot'_at_p hs] at this; exact this
        omega
      · have hsh1 := flushFun_shift_low_iff hs (flushInvFun hs h') (j := i.1 - 1) (by omega) (by omega)
        have hsh2 := hinv_low_iff (i.1 - 1) (by omega) (by omega)
        have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (colCount n ν)) = i :=
          Fin.ext (Nat.sub_add_cancel (by omega))
        rw [hi_eq] at hsh1 hsh2
        exact hsh1.trans hsh2
  · intro i hilt
    by_cases h1 : i.1 < Lrow n ν δ (k - 1)
    · rw [flushFun_lt_p hs _ h1, flushInvFun_lt_p hs h' h1]
    · by_cases h2 : i.1 = Lrow n ν δ (k - 1)
      · exfalso
        have hi_eq : i = ⟨Lrow n ν δ (k - 1), hpM⟩ := Fin.ext h2
        rw [hi_eq, flushFun_at_p hs _, hhv_inv] at hilt
        have hvk := distValid_getD_ge_k (highVals_distValid (step_highCompat' hs) h')
          (Lrow n ν δ (k - 1))
        omega
      · have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (colCount n ν)) = i :=
          Fin.ext (Nat.sub_add_cancel (by omega))
        have hsh1 := flushFun_shift_low_iff hs (flushInvFun hs h') (j := i.1 - 1) (by omega) (by omega)
        have hsh2 := hinv_low_iff (i.1 - 1) (by omega) (by omega)
        rw [hi_eq] at hsh1 hsh2
        have hlow1 : (flushInvFun hs h').1 ⟨i.1 - 1, by omega⟩ < k := hsh1.mp hilt
        have hlow2 : h'.1 i < k := hsh2.mp hlow1
        have heq1 := flushFun_shift_low_eq hs (flushInvFun hs h') (j := i.1 - 1) (by omega) (by omega) hlow1
        have heq2 := hinv_low_eq (i.1 - 1) (by omega) (by omega) (hi_eq.symm ▸ hlow2)
        rw [hi_eq] at heq1
        exact heq1.trans (by simpa [hi_eq] using heq2)
  · rw [highVals_flushFun hs _, hhv_inv]

/-- The `flush` bijection `ValidH n ν δ ≃ ValidH n ν δ'`. -/
noncomputable def flushEquiv {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) :
    ValidH n ν δ ≃ ValidH n ν (stepDelta δ k) where
  toFun := flushFun hs
  invFun := flushInvFun hs
  left_inv := flushFun_leftInv hs
  right_inv := flushFun_rightInv hs

/-- Lemma 4.4: `flush` commutes with `tauUp`! -/
lemma flush_tauUp {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) :
    flushFun hs (tauUp n ν δ k h) = tauUp n ν (stepDelta δ k) k (flushFun hs h) := by
  have hc := step_highCompat hs
  have hc' := step_highCompat' hs
  have hpM := step_p_lt_colCount hs
  apply validH_ext_low_highVals (k := k)
  · intro i
    rw [tauUp_low_iff hc']
    by_cases h1 : i.1 < Lrow n ν δ (k - 1)
    · rw [flushFun_lt_p hs _ h1, flushFun_lt_p hs _ h1, tauUp_low_iff hc]
    · by_cases h2 : i.1 = Lrow n ν δ (k - 1)
      · have hi_eq : i = ⟨Lrow n ν δ (k - 1), hpM⟩ := Fin.ext h2
        rw [hi_eq, flushFun_at_p hs _, flushFun_at_p hs _]
        have hvk1 := distValid_getD_ge_k (highVals_distValid hc (tauUp n ν δ k h))
          (Lrow n ν δ (k - 1))
        have hvk2 := distValid_getD_ge_k (highVals_distValid hc h) (Lrow n ν δ (k - 1))
        omega
      · have hsh1 := flushFun_shift_low_iff hs (tauUp n ν δ k h) (j := i.1 - 1) (by omega) (by omega)
        have hsh2 := flushFun_shift_low_iff hs h (j := i.1 - 1) (by omega) (by omega)
        have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (colCount n ν)) = i :=
          Fin.ext (Nat.sub_add_cancel (by omega))
        rw [hi_eq] at hsh1 hsh2
        rw [hsh1, hsh2, tauUp_low_iff hc]
  · intro i hilt
    have hlow_f : (flushFun hs h).1 i < k := by
      by_cases h1 : i.1 < Lrow n ν δ (k - 1)
      · rw [flushFun_lt_p hs _ h1] at hilt ⊢; exact (tauUp_low_iff hc h i).mp hilt
      · by_cases h2 : i.1 = Lrow n ν δ (k - 1)
        · exfalso
          have hi_eq : i = ⟨Lrow n ν δ (k - 1), hpM⟩ := Fin.ext h2
          rw [hi_eq, flushFun_at_p hs _] at hilt
          have hvk := distValid_getD_ge_k (highVals_distValid hc (tauUp n ν δ k h))
            (Lrow n ν δ (k - 1))
          omega
        · have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (colCount n ν)) = i :=
            Fin.ext (Nat.sub_add_cancel (by omega))
          have hsh1 := flushFun_shift_low_iff hs (tauUp n ν δ k h) (j := i.1 - 1) (by omega) (by omega)
          have hsh2 := flushFun_shift_low_iff hs h (j := i.1 - 1) (by omega) (by omega)
          rw [hi_eq] at hsh1 hsh2
          exact hsh2.mpr ((tauUp_low_iff hc h _).mp (hsh1.mp hilt))
    rw [tauUp_low_eq hc' (flushFun hs h) hlow_f]
    by_cases h1 : i.1 < Lrow n ν δ (k - 1)
    · rw [flushFun_lt_p hs _ h1, flushFun_lt_p hs _ h1]
      exact tauUp_low_eq hc h (by rwa [flushFun_lt_p hs _ h1] at hlow_f)
    · by_cases h2 : i.1 = Lrow n ν δ (k - 1)
      · exfalso
        have hi_eq : i = ⟨Lrow n ν δ (k - 1), hpM⟩ := Fin.ext h2
        rw [hi_eq, flushFun_at_p hs _] at hlow_f
        have hvk := distValid_getD_ge_k (highVals_distValid hc h) (Lrow n ν δ (k - 1))
        omega
      · have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (colCount n ν)) = i :=
          Fin.ext (Nat.sub_add_cancel (by omega))
        have hsh2 := flushFun_shift_low_iff hs h (j := i.1 - 1) (by omega) (by omega)
        rw [hi_eq] at hsh2
        have hlow_prev : h.1 ⟨i.1 - 1, by omega⟩ < k := hsh2.mp hlow_f
        have hlow_prev' : (tauUp n ν δ k h).1 ⟨i.1 - 1, by omega⟩ < k :=
          (tauUp_low_iff hc h _).mpr hlow_prev
        have heq1 := flushFun_shift_low_eq hs (tauUp n ν δ k h) (j := i.1 - 1) (by omega) (by omega) hlow_prev'
        have heq2 := flushFun_shift_low_eq hs h (j := i.1 - 1) (by omega) (by omega) hlow_prev
        rw [hi_eq] at heq1 heq2
        rw [heq1, heq2]
        exact tauUp_low_eq hc h hlow_prev
  · rw [highVals_flushFun hs _, highVals_tauUp hc, highVals_tauUp hc', highVals_flushFun hs _,
      step_highBots_eq hs]

end TamariSec5B

namespace TamariSec5B

open OMA.S_arxiv_2609_12983
open TamariSec34
open TamariDistRow

/-! ### Section 5B.3: `phiEquiv`, Single-Box Lower Commutation, Theorem 4.3, and `udeg` Invariance -/

noncomputable def phiEquiv {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) :
    ValidH n ν δ ≃ ValidH n ν (stepDelta δ k) :=
  (applyTogglesPerm (boxesUp n ν δ k)).trans (flushEquiv hs)

lemma phiEquiv_apply {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) (h : ValidH n ν δ) :
    phiEquiv hs h = flushFun hs (tauUp n ν δ k h) := rfl

lemma phiEquiv_low_shift_iff {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) {j : ℕ} (hj1 : Lrow n ν δ (k - 1) ≤ j) (hj2 : j + 1 < colCount n ν) :
    (phiEquiv hs h).1 ⟨j + 1, hj2⟩ < k ↔ h.1 ⟨j, by omega⟩ < k := by
  rw [phiEquiv_apply, flushFun_shift_low_iff hs _ hj1 hj2, tauUp_low_iff (step_highCompat hs)]

lemma phiEquiv_low_shift_eq {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) {j : ℕ} (hj1 : Lrow n ν δ (k - 1) ≤ j) (hj2 : j + 1 < colCount n ν)
    (hlow : h.1 ⟨j, by omega⟩ < k) :
    (phiEquiv hs h).1 ⟨j + 1, hj2⟩ = h.1 ⟨j, by omega⟩ := by
  rw [phiEquiv_apply]
  have hlow' : (tauUp n ν δ k h).1 ⟨j, by omega⟩ < k :=
    (tauUp_low_iff (step_highCompat hs) h _).mpr hlow
  rw [flushFun_shift_low_eq hs _ hj1 hj2 hlow', tauUp_low_eq (step_highCompat hs) h hlow]

lemma rankHigh_phiEquiv_shift {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) {j : ℕ} (hj1 : Lrow n ν δ (k - 1) ≤ j) (hj2 : j + 1 < colCount n ν) :
    rankHigh k (phiEquiv hs h) ⟨j + 1, hj2⟩ = rankHigh k h ⟨j, by omega⟩ + 1 := by
  rw [phiEquiv_apply, rankHigh_flushFun_shift hs _ hj1 hj2,
    tauUp_eq_replaceHigh (step_highCompat hs), rankHigh_replaceHigh]

lemma highVals_phiEquiv {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) :
    highVals k (phiEquiv hs h) =
      distRow n k (highBots n ν δ k (Lrow n ν δ (k - 1)) (highVals k h).length) (highVals k h) := by
  rw [phiEquiv_apply, highVals_flushFun hs _, highVals_tauUp (step_highCompat hs)]

/-- Updating a single coordinate `idx` from `< k` to `≥ k` inserts its new value at `rankHigh k h idx`! -/
lemma highVals_insert_at {n k : ℕ} {ν δ : ℕ → ℕ}
    {h h' : ValidH n ν δ} {idx : Fin (colCount n ν)}
    (hother : ∀ i ≠ idx, h'.1 i = h.1 i)
    (hlow : h.1 idx < k) (hhigh : k ≤ h'.1 idx) :
    highVals k h' = insAt (highVals k h) (rankHigh k h idx) (h'.1 idx) := by
  set m := rankHigh k h idx
  have hm_le : m ≤ (highVals k h).length := by
    rw [highVals_length]; exact rankHigh_le_length k h idx
  have hcard_eq : ∀ (g : ValidH n ν δ),
      (highIdxs k g).length =
        ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => k ≤ g.1 i)).card := fun g => by
    rw [← List.toFinset_card_of_nodup (highIdxs_nodup k g)]
    congr 1; ext i; simp [mem_highIdxs_iff]
  have hset_eq : ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => k ≤ h'.1 i)) =
      insert idx ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => k ≤ h.1 i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hi : i = idx
    · subst hi; simp [hhigh]
    · rw [hother i hi]; simp [hi]
  have hnot_mem : idx ∉ (Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => k ≤ h.1 i) := by
    simp [show ¬ k ≤ h.1 idx by omega]
  have hlen' : (highIdxs k h').length = (highIdxs k h).length + 1 := by
    rw [hcard_eq, hcard_eq, hset_eq, Finset.card_insert_of_notMem hnot_mem]
  have hrank_le : ∀ i ≤ idx, rankHigh k h' i = rankHigh k h i := fun i hi => by
    unfold rankHigh; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hji, hge⟩
    · have hjne : j ≠ idx := ne_of_lt (lt_of_lt_of_le hji hi)
      rw [hother j hjne] at hge; exact ⟨hji, hge⟩
    · have hjne : j ≠ idx := ne_of_lt (lt_of_lt_of_le hji hi)
      rw [hother j hjne]; exact ⟨hji, hge⟩
  have hrank_gt : ∀ i, idx < i → rankHigh k h' i = rankHigh k h i + 1 := fun i hi => by
    unfold rankHigh
    have hs : ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun j => j < i ∧ k ≤ h'.1 j)) =
        insert idx ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun j => j < i ∧ k ≤ h.1 j)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hj : j = idx
      · subst hj; simp [hi, hhigh]
      · rw [hother j hj]; simp [hj]
    have hnm : idx ∉ (Finset.univ : Finset (Fin (colCount n ν))).filter (fun j => j < i ∧ k ≤ h.1 j) := by
      simp [show ¬ k ≤ h.1 idx by omega]
    rw [hs, Finset.card_insert_of_notMem hnm]
  apply list_ext_getD k
  · rw [highVals_length, hlen', insAt_length _ _ _ hm_le, highVals_length]
  · intro c hc
    rw [highVals_length] at hc
    rw [insAt_getD hm_le]
    by_cases h1 : c < m
    · rw [if_pos h1]
      have hc_h : c < (highIdxs k h).length := by rw [← highVals_length]; omega
      let i := (highIdxs k h)[c]'hc_h
      have hri : rankHigh k h i = c := rankHigh_getElem h hc_h
      have hige : k ≤ h.1 i := highIdxs_getElem_ge_k h hc_h
      have hilt : i < idx := by
        by_contra hge; push Not at hge
        have := rankHigh_mono (k := k) h hge; omega
      have hige' : k ≤ h'.1 i := by rw [hother i (ne_of_lt hilt)]; exact hige
      have hri' : rankHigh k h' i = c := by rw [hrank_le i hilt.le, hri]
      have hget := getElem_highIdxs_rankHigh h' hige'
      rw [highVals_getD_eq h' hc, highVals_getD_eq h hc_h]
      have hieq : (highIdxs k h')[c]'hc = i := by simpa only [hri'] using hget
      rw [hieq, hother i (ne_of_lt hilt)]
    · by_cases h2 : c = m
      · subst h2
        rw [if_neg (lt_irrefl _), if_pos rfl]
        have hridx : rankHigh k h' idx = m := hrank_le idx le_rfl
        have hget := getElem_highIdxs_rankHigh h' hhigh
        rw [highVals_getD_eq h' hc]
        have hieq : (highIdxs k h')[m]'hc = idx := by simpa only [hridx] using hget
        rw [hieq]
      · rw [if_neg h1, if_neg h2]
        have hc_h : c - 1 < (highIdxs k h).length := by omega
        let i := (highIdxs k h)[c - 1]'hc_h
        have hri : rankHigh k h i = c - 1 := rankHigh_getElem h hc_h
        have hige : k ≤ h.1 i := highIdxs_getElem_ge_k h hc_h
        have higt : idx < i := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · omega
          · have := rankHigh_strictMono h hlt hige; omega
        have hige' : k ≤ h'.1 i := by rw [hother i (ne_of_gt higt)]; exact hige
        have hri' : rankHigh k h' i = c := by rw [hrank_gt i higt, hri]; omega
        have hget := getElem_highIdxs_rankHigh h' hige'
        rw [highVals_getD_eq h' hc, highVals_getD_eq h hc_h]
        have hieq : (highIdxs k h')[c]'hc = i := by simpa only [hri'] using hget
        rw [hieq, hother i (ne_of_gt higt)]

/-- Updating a single coordinate `idx` staying `< k` leaves `highVals` unchanged! -/
lemma highVals_update_low {n k : ℕ} {ν δ : ℕ → ℕ}
    {h h' : ValidH n ν δ} {idx : Fin (colCount n ν)}
    (hother : ∀ i ≠ idx, h'.1 i = h.1 i)
    (hlow1 : h.1 idx < k) (hlow2 : h'.1 idx < k) :
    highVals k h' = highVals k h := by
  have hge_iff : ∀ i, k ≤ h'.1 i ↔ k ≤ h.1 i := fun i => by
    by_cases hi : i = idx
    · subst hi; omega
    · rw [hother i hi]
  have hidxs : highIdxs k h' = highIdxs k h := by
    unfold highIdxs; congr 1; funext i; simp [hge_iff]
  unfold highVals
  rw [hidxs]
  refine List.map_congr_left fun i hi => ?_
  have hige : k ≤ h.1 i := mem_highIdxs_iff.mp hi
  exact hother i (fun heq => by subst heq; omega)

/-- Low slice equality: `validSlice h j ∩ [0, k) = validSlice (phi h) (j + 1) ∩ [0, k)`! -/
lemma validSlice_low_eq {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) {j : ℕ} (hj1 : Lrow n ν δ (k - 1) ≤ j) (hj2 : j + 1 < colCount n ν)
    {v : ℕ} (hv : v < k) :
    v ∈ validSlice n ν δ h.1 ⟨j, by omega⟩ ↔
      v ∈ validSlice n ν (stepDelta δ k) (phiEquiv hs h).1 ⟨j + 1, hj2⟩ := by
  set p := Lrow n ν δ (k - 1)
  set h' := phiEquiv hs h
  have hvn : v ≤ n := le_trans hv.le hs.hkn.le
  rw [mem_validSlice_iff, mem_validSlice_iff]
  rw [step_bot'_shift hs hj1 hj2, step_rbot'_shift hs hj1 hj2]
  refine ⟨fun ⟨hb, _, hleft, hright⟩ => ⟨hb, hvn, ?_, ?_⟩,
          fun ⟨hb, _, hleft, hright⟩ => ⟨hb, hvn, ?_, ?_⟩⟩
  · intro i' hi' hri'
    by_cases hilow : h'.1 i' < k
    · have hip : p < i'.1 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have : i' = ⟨p, step_p_lt_colCount hs⟩ := Fin.ext heq
          have hb' := (h'.2.1 i').1; rw [heq, step_bot'_at_p hs] at hb'; omega
        · have hb' := (h'.2.1 i').1
          have := ((step_highCompat' hs).bot_lt_p i'.1 hlt).1; omega
      let i : Fin (colCount n ν) := ⟨i'.1 - 1, by omega⟩
      have hi'_eq : (⟨i.1 + 1, by dsimp only [i]; omega⟩ : Fin (colCount n ν)) = i' :=
        Fin.ext (Nat.sub_add_cancel (by omega))
      have hilow0 : h.1 i < k := by
        have := phiEquiv_low_shift_iff hs h (j := i.1) (by dsimp only [i]; omega)
          (by dsimp only [i]; omega)
        rw [hi'_eq] at this; exact this.mp hilow
      have hieq : h'.1 i' = h.1 i := by
        have := phiEquiv_low_shift_eq hs h (j := i.1) (by dsimp only [i]; omega)
          (by dsimp only [i]; omega) hilow0
        simpa only [hi'_eq] using this
      rw [hieq] at hri' ⊢
      exact hleft i (Fin.lt_def.mpr (by simp only [Fin.lt_def] at hi'; dsimp only [i]; omega)) hri'
    · omega
  · intro j' hj' hrj'
    have hjp : p ≤ j'.1 - 1 := by simp only [Fin.lt_def] at hj'; omega
    have hj'_eq : (⟨(j'.1 - 1) + 1, by omega⟩ : Fin (colCount n ν)) = j' :=
      Fin.ext (Nat.sub_add_cancel (by omega))
    have hr_shift : rbot n ν δ (j'.1 - 1) = rbot n ν (stepDelta δ k) j'.1 := by
      have := step_rbot'_shift hs (j := j'.1 - 1) hjp (by omega)
      simpa only [show j'.1 - 1 + 1 = j'.1 from by omega] using this.symm
    rw [← hr_shift] at hrj'
    have hle := hright ⟨j'.1 - 1, by omega⟩ (by simp only [Fin.lt_def] at hj' ⊢; omega) hrj'
    have hjlow0 : h.1 ⟨j'.1 - 1, by omega⟩ < k := lt_of_le_of_lt hle hv
    have heq := phiEquiv_low_shift_eq hs h (j := j'.1 - 1) hjp (by omega) hjlow0
    rw [hj'_eq] at heq
    rw [heq]; exact hle
  · intro i hi hri
    by_cases hilow : h.1 i < k
    · obtain ⟨hip, hilt⟩ := step_low_bounds hs h hilow
      let i' : Fin (colCount n ν) := ⟨i.1 + 1, hilt⟩
      have hieq : h'.1 i' = h.1 i := phiEquiv_low_shift_eq hs h hip hilt hilow
      rw [← hieq] at hri ⊢
      exact hleft i' (by simp only [i', Fin.lt_def] at hi ⊢; omega) hri
    · omega
  · intro j0 hj0 hrj0
    have hj0_lt : j0.1 + 1 < colCount n ν := by
      by_contra hge; push Not at hge
      have hlast : j0.1 = colCount n ν - 1 := by omega
      rw [hlast, (step_bot_last hs).2] at hrj0
      omega
    have hj0p : p ≤ j0.1 := by simp only [Fin.lt_def] at hj0; omega
    have hr_shift : rbot n ν (stepDelta δ k) (j0.1 + 1) = rbot n ν δ j0.1 :=
      step_rbot'_shift hs hj0p hj0_lt
    have hle := hright ⟨j0.1 + 1, hj0_lt⟩ (by simp only [Fin.lt_def] at hj0 ⊢; omega) (hr_shift.symm ▸ hrj0)
    have hlow' : h'.1 ⟨j0.1 + 1, hj0_lt⟩ < k := lt_of_le_of_lt hle hv
    have hlow0 : h.1 j0 < k := (phiEquiv_low_shift_iff hs h hj0p hj0_lt).mp hlow'
    have heq := phiEquiv_low_shift_eq hs h hj0p hj0_lt hlow0
    rw [← heq]; exact hle

/-- Equivalence of `no_low_blocker` across `phiEquiv`! -/
lemma no_low_blocker_iff {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) {j : ℕ} (hj1 : Lrow n ν δ (k - 1) ≤ j) (hj2 : j + 1 < colCount n ν) :
    (∀ i : Fin (colCount n ν), i < ⟨j, by omega⟩ → rbot n ν δ j ≤ h.1 i → k ≤ h.1 i) ↔
      (∀ i' : Fin (colCount n ν), i' < ⟨j + 1, hj2⟩ →
        rbot n ν (stepDelta δ k) (j + 1) ≤ (phiEquiv hs h).1 i' → k ≤ (phiEquiv hs h).1 i') := by
  set p := Lrow n ν δ (k - 1)
  set h' := phiEquiv hs h
  rw [step_rbot'_shift hs hj1 hj2]
  constructor
  · intro H i' hi' hri'
    by_contra hlt; push Not at hlt
    have hip : p < i'.1 := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt'
      · have hb' := (h'.2.1 i').1; rw [heq, step_bot'_at_p hs] at hb'; omega
      · have hb' := (h'.2.1 i').1
        have := ((step_highCompat' hs).bot_lt_p i'.1 hlt').1; omega
    let i : Fin (colCount n ν) := ⟨i'.1 - 1, by omega⟩
    have hi'_eq : (⟨i.1 + 1, by dsimp only [i]; omega⟩ : Fin (colCount n ν)) = i' :=
      Fin.ext (Nat.sub_add_cancel (by omega))
    have hilow : h.1 i < k := by
      have := phiEquiv_low_shift_iff hs h (j := i.1) (by dsimp only [i]; omega)
        (by dsimp only [i]; omega)
      rw [hi'_eq] at this; exact this.mp hlt
    have hieq : h'.1 i' = h.1 i := by
      have := phiEquiv_low_shift_eq hs h (j := i.1) (by dsimp only [i]; omega)
        (by dsimp only [i]; omega) hilow
      simpa only [hi'_eq] using this
    rw [hieq] at hri'
    have := H i (Fin.lt_def.mpr (by simp only [Fin.lt_def] at hi'; dsimp only [i]; omega)) hri'
    omega
  · intro H i hi hri
    by_contra hlt; push Not at hlt
    obtain ⟨hip, hilt⟩ := step_low_bounds hs h hlt
    have hieq : h'.1 ⟨i.1 + 1, hilt⟩ = h.1 i := phiEquiv_low_shift_eq hs h hip hilt hlt
    have := H ⟨i.1 + 1, hilt⟩ (by simp only [Fin.lt_def] at hi ⊢; omega) (hieq.symm ▸ hri)
    omega

/-- Characterization of `validSlice h idx ∩ [k, n]` when `p ≤ idx` and `h idx < k`! -/
lemma validSlice_ge_k_of_low {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) {idx : Fin (colCount n ν)} (hidxp : p ≤ idx.1) (hlow : h.1 idx < k)
    {u : ℕ} (hu1 : k ≤ u) (hu2 : u ≤ n) :
    u ∈ validSlice n ν δ h.1 idx ↔
      (∀ i < idx, rbot n ν δ idx.1 ≤ h.1 i → k ≤ h.1 i) ∧
      (highVals k h).getD (rankHigh k h idx) k ≤ u ∧
      u ≤ distHi n (highVals k h) (rankHigh k h idx) := by
  set v := highVals k h
  set m := rankHigh k h idx
  have hv := highVals_distValid hc h
  rw [mem_validSlice_iff]
  constructor
  · rintro ⟨_, _, hleft, hright⟩
    refine ⟨fun i hi hri => le_trans hu1 (hleft i hi hri), ?_, ?_⟩
    · by_cases hm : m < (highIdxs k h).length
      · rw [highVals_getD_eq h hm]
        let j := (highIdxs k h)[m]'hm
        have hrj : rankHigh k h j = m := rankHigh_getElem h hm
        have hjge : k ≤ h.1 j := highIdxs_getElem_ge_k h hm
        have hlt : idx < j := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hjlt
          · rw [heq] at hjge; omega
          · have := rankHigh_strictMono h hjlt hjge; omega
        exact hright j hlt (le_trans (hc.rbot_le j.1 j.2) hu1)
      · simp only [List.getD, List.getElem?_eq_none (by rw [highVals_length]; omega : v.length ≤ m),
          Option.getD_none]; exact hu1
    · unfold distHi
      by_cases hm0 : m = 0
      · rw [if_pos hm0]; exact hu2
      · have hm1 : m - 1 < (highIdxs k h).length := by
          have := rankHigh_le_length k h idx; omega
        rw [if_neg hm0, distValid_getD_eq_n_of_lt (k := k) (by rw [highVals_length]; omega)]
        rw [highVals_getD_eq h hm1]
        let i := (highIdxs k h)[m - 1]'hm1
        have hri : rankHigh k h i = m - 1 := rankHigh_getElem h hm1
        have hige : k ≤ h.1 i := highIdxs_getElem_ge_k h hm1
        have hlt : i < idx := by
          by_contra hge; push Not at hge
          have := rankHigh_mono (k := k) h hge; omega
        exact hleft i hlt (le_trans (hc.rbot_le idx.1 idx.2) hige)
  · rintro ⟨hnoblk, hlo, hhi⟩
    refine ⟨le_trans (hc.bot_ge_p idx.1 hidxp idx.2) hu1, hu2, ?_, ?_⟩
    · intro i hilt hri
      have hige : k ≤ h.1 i := hnoblk i hilt hri
      have hci : rankHigh k h i < m := rankHigh_strictMono h hilt hige
      have hm0 : m ≠ 0 := by omega
      have hm1 : m - 1 < v.length := by
        rw [highVals_length]; have := rankHigh_le_length k h idx; omega
      unfold distHi at hhi
      rw [if_neg hm0, distValid_getD_eq_n_of_lt (k := k) hm1] at hhi
      have hant := distValid_antitone hv (by omega : rankHigh k h i ≤ m - 1) hm1
      rw [highVals_getD_rankHigh h hige] at hant
      exact le_trans hhi hant
    · intro j hjgt _
      by_cases hjge : k ≤ h.1 j
      · have hcj : m ≤ rankHigh k h j := rankHigh_mono h hjgt.le
        have hcj_lt : rankHigh k h j < v.length := by
          rw [highVals_length]; exact rankHigh_lt_length h hjge
        have hant := distValid_antitone hv hcj hcj_lt
        rw [highVals_getD_rankHigh h hjge] at hant
        exact le_trans hant hlo
      · omega

lemma getD_le_distHi {n k : ℕ} {bs v : List ℕ} (hv : IsDistValid n k bs v) (hkn : k ≤ n) (m : ℕ) :
    v.getD m k ≤ distHi n v m := by
  unfold distHi
  by_cases hm0 : m = 0
  · subst hm0
    rw [if_pos rfl]
    by_cases h0 : 0 < v.length
    · exact (hv.2.2.2.1 0 h0).2
    · simp [List.getD, List.getElem?_eq_none (by omega : v.length ≤ 0), hkn]
  · rw [if_neg hm0]
    by_cases hm : m < v.length
    · rw [distValid_getD_eq_n_of_lt (k := k) (c := m - 1) (by omega)]
      exact distValid_antitone hv (by omega : m - 1 ≤ m) hm
    · have hnone : v.getD m k = k := by
        simp [List.getD, List.getElem?_eq_none (by omega : v.length ≤ m)]
      rw [hnone]
      by_cases hm1 : m - 1 < v.length
      · rw [distValid_getD_eq_n_of_lt (k := k) (c := m - 1) hm1]
        exact distValid_getD_ge_k hv (m - 1)
      · simp [List.getD, List.getElem?_eq_none (by omega : v.length ≤ m - 1), hkn]

/-- Helper: Single-Box Lower Commutation (`phi (toggle h j y) = toggle (phi h) (j + 1) y`)! -/
lemma phi_toggle_down {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) {j y : ℕ} (hj1 : Lrow n ν δ (k - 1) ≤ j) (hj2 : j + 1 < colCount n ν)
    (hy : y < k) :
    phiEquiv hs (toggle h ⟨j, by omega⟩ y) =
      toggle (phiEquiv hs h) ⟨j + 1, hj2⟩ y := by
  set p := Lrow n ν δ (k - 1)
  set idx : Fin (colCount n ν) := ⟨j, by omega⟩
  set idx' : Fin (colCount n ν) := ⟨j + 1, hj2⟩
  set h' := phiEquiv hs h
  have hc := step_highCompat hs
  have hc' := step_highCompat' hs
  have hyn : y < n := lt_trans hy hs.hkn
  have hlow_iff : h'.1 idx' < k ↔ h.1 idx < k := phiEquiv_low_shift_iff hs h hj1 hj2
  have hrank' : rankHigh k h' idx' = rankHigh k h idx + 1 := rankHigh_phiEquiv_shift hs h hj1 hj2
  set m := rankHigh k h idx
  set v := highVals k h
  set w := highVals k h'
  have hw_eq : w = distRow n k (highBots n ν δ k p v.length) v := highVals_phiEquiv hs h
  have hv_valid := highVals_distValid hc h
  have hw_valid : IsDistValid n k (highBots n ν δ k p v.length) w := hw_eq ▸ distRow_valid hv_valid
  have hpm : p ≤ m := rankHigh_ge_p hc h hj1
  have hM := step_colCount_pos hs
  have hlast_ge : k ≤ h.1 ⟨colCount n ν - 1, by omega⟩ := by
    have := (h.2.1 ⟨colCount n ν - 1, by omega⟩).1
    rw [(step_bot_last hs).1] at this; exact this
  have hm_lt_v : m < v.length := by
    have hlt : idx < ⟨colCount n ν - 1, by omega⟩ := by simp only [idx, Fin.lt_def]; omega
    by_cases hge : k ≤ h.1 idx
    · rw [highVals_length]; exact rankHigh_lt_length h hge
    · have h1 := rankHigh_mono (k := k) h hlt.le
      have h2 := rankHigh_lt_length h hlast_ge
      rw [highVals_length]; omega
  -- Helper: check if `∃ u < k, y < u ∧ u ∈ validSlice`
  by_cases hlow : h.1 idx < k
  · -- `h idx < k` (so `h' idx' = h idx < k`)
    have hlow' : h'.1 idx' < k := hlow_iff.mpr hlow
    have hval_eq : h'.1 idx' = h.1 idx := phiEquiv_low_shift_eq hs h hj1 hj2 hlow
    by_cases hex_low : ∃ u < k, y < u ∧ u ∈ validSlice n ν δ h.1 idx
    · -- CASE 1: There is a valid low value `> y`! Both toggles stay `< k` and do the exact same thing!
      obtain ⟨u₀, hu₀k, hyu₀, hu₀mem⟩ := hex_low
      have hu₀mem' : u₀ ∈ validSlice n ν (stepDelta δ k) h'.1 idx' :=
        (validSlice_low_eq hs h hj1 hj2 hu₀k).mp hu₀mem
      have hmin_lt_k : ∀ (hne : ((validSlice n ν δ h.1 idx).filter (fun u => y < u)).Nonempty),
          ((validSlice n ν δ h.1 idx).filter (fun u => y < u)).min' hne < k := fun hne =>
        lt_of_le_of_lt (Finset.min'_le _ u₀ (Finset.mem_filter.mpr ⟨hu₀mem, hyu₀⟩)) hu₀k
      have hmin'_lt_k : ∀ (hne' : ((validSlice n ν (stepDelta δ k) h'.1 idx').filter (fun u => y < u)).Nonempty),
          ((validSlice n ν (stepDelta δ k) h'.1 idx').filter (fun u => y < u)).min' hne' < k := fun hne' =>
        lt_of_le_of_lt (Finset.min'_le _ u₀ (Finset.mem_filter.mpr ⟨hu₀mem', hyu₀⟩)) hu₀k
      have hasc_iff : isAsc h idx y ↔ isAsc h' idx' y := by
        constructor <;> intro ha
        · exact ⟨hval_eq.trans ha.1, hyn, ⟨u₀, Finset.mem_filter.mpr ⟨hu₀mem', hyu₀⟩⟩⟩
        · exact ⟨hval_eq.symm.trans ha.1, hyn, ⟨u₀, Finset.mem_filter.mpr ⟨hu₀mem, hyu₀⟩⟩⟩
      have hdesc_iff : isDesc h idx y ↔ isDesc h' idx' y := by
        constructor <;> rintro ⟨hlt, hmem, hmin⟩
        · refine ⟨hval_eq.symm ▸ hlt, (validSlice_low_eq hs h hj1 hj2 hy).mp hmem, fun u hu hyu => ?_⟩
          by_cases huk : u < k
          · rw [hval_eq]; exact hmin u ((validSlice_low_eq hs h hj1 hj2 huk).mpr hu) hyu
          · omega
        · refine ⟨hval_eq ▸ hlt, (validSlice_low_eq hs h hj1 hj2 hy).mpr hmem, fun u hu hyu => ?_⟩
          by_cases huk : u < k
          · rw [← hval_eq]; exact hmin u ((validSlice_low_eq hs h hj1 hj2 huk).mp hu) hyu
          · omega
      -- Compute the toggled value (same `< k` value on both sides!)
      have htog_low : (toggle h idx y).1 idx < k ∧ (toggle h' idx' y).1 idx' = (toggle h idx y).1 idx := by
        by_cases ha : isAsc h idx y
        · have ha' := hasc_iff.mp ha
          have h1 := toggle_of_isAsc ha
          have h2 := toggle_of_isAsc ha'
          have hmlt := hmin_lt_k ha.2.2
          have hmlt' := hmin'_lt_k ha'.2.2
          have hmeq : ((validSlice n ν (stepDelta δ k) h'.1 idx').filter (fun u => y < u)).min' ha'.2.2 =
              ((validSlice n ν δ h.1 idx).filter (fun u => y < u)).min' ha.2.2 := by
            apply le_antisymm
            · have hm1 := Finset.mem_filter.mp (Finset.min'_mem _ ha.2.2)
              exact Finset.min'_le _ _ (Finset.mem_filter.mpr
                ⟨(validSlice_low_eq hs h hj1 hj2 hmlt).mp hm1.1, hm1.2⟩)
            · have hm2 := Finset.mem_filter.mp (Finset.min'_mem _ ha'.2.2)
              exact Finset.min'_le _ _ (Finset.mem_filter.mpr
                ⟨(validSlice_low_eq hs h hj1 hj2 hmlt').mpr hm2.1, hm2.2⟩)
          rw [h1, h2, Function.update_self, Function.update_self, hmeq]
          exact ⟨hmlt, rfl⟩
        · by_cases hd : isDesc h idx y
          · have hd' := hdesc_iff.mp hd
            rw [toggle_of_isDesc hd, toggle_of_isDesc hd', Function.update_self, Function.update_self]
            exact ⟨hy, rfl⟩
          · have ha' : ¬ isAsc h' idx' y := mt hasc_iff.mpr ha
            have hd' : ¬ isDesc h' idx' y := mt hdesc_iff.mpr hd
            rw [toggle_of_neither ha hd, toggle_of_neither ha' hd']
            exact ⟨hlow, hval_eq⟩
      have hother1 : ∀ i ≠ idx, (toggle h idx y).1 i = h.1 i := fun i hi => by
        by_cases ha : isAsc h idx y
        · rw [toggle_of_isAsc ha, Function.update_of_ne hi]
        · by_cases hd : isDesc h idx y
          · rw [toggle_of_isDesc hd, Function.update_of_ne hi]
          · rw [toggle_of_neither ha hd]
      have hother2 : ∀ i ≠ idx', (toggle h' idx' y).1 i = h'.1 i := fun i hi => by
        by_cases ha : isAsc h' idx' y
        · rw [toggle_of_isAsc ha, Function.update_of_ne hi]
        · by_cases hd : isDesc h' idx' y
          · rw [toggle_of_isDesc hd, Function.update_of_ne hi]
          · rw [toggle_of_neither ha hd]
      have hhv1 : highVals k (toggle h idx y) = v := highVals_update_low hother1 hlow htog_low.1
      have hhv2 : highVals k (toggle h' idx' y) = w :=
        highVals_update_low hother2 hlow' (htog_low.2 ▸ htog_low.1)
      apply validH_ext_low_highVals (k := k)
      · intro i
        by_cases hi1 : i.1 < p
        · have hge1 : k ≤ (phiEquiv hs (toggle h idx y)).1 i :=
            le_trans (hc'.bot_lt_p i.1 hi1).1 ((phiEquiv hs (toggle h idx y)).2.1 i).1
          have hge2 : k ≤ (toggle h' idx' y).1 i :=
            le_trans (hc'.bot_lt_p i.1 hi1).1 ((toggle h' idx' y).2.1 i).1
          omega
        · by_cases hi2 : i.1 = p
          · have hge1 : k ≤ (phiEquiv hs (toggle h idx y)).1 i := by
              have := ((phiEquiv hs (toggle h idx y)).2.1 i).1; rw [hi2, step_bot'_at_p hs] at this; exact this
            have hge2 : k ≤ (toggle h' idx' y).1 i := by
              have := ((toggle h' idx' y).2.1 i).1; rw [hi2, step_bot'_at_p hs] at this; exact this
            omega
          · have hi_eq : (⟨(i.1 - 1) + 1, by omega⟩ : Fin (colCount n ν)) = i :=
              Fin.ext (Nat.sub_add_cancel (by omega))
            have hsh1 := phiEquiv_low_shift_iff hs (toggle h idx y) (j := i.1 - 1) (by omega) (by omega)
            have hsh2 := phiEquiv_low_shift_iff hs h (j := i.1 - 1) (by omega) (by omega)
            rw [hi_eq] at hsh1 hsh2
            rw [hsh1]
            by_cases hie : i = idx'
            · subst hie
              have hpre : (⟨idx'.1 - 1, by omega⟩ : Fin (colCount n ν)) = idx := by
                ext; simp [idx, idx']
              rw [hpre]
              exact iff_of_true htog_low.1 (htog_low.2 ▸ htog_low.1)
            · have hpre_ne : (⟨i.1 - 1, by omega⟩ : Fin (colCount n ν)) ≠ idx := fun heq =>
                hie (Fin.ext (by have := congrArg Fin.val heq; simp only [idx, idx'] at this ⊢; omega))
              rw [hother1 _ hpre_ne, hother2 i hie, ← hsh2]
      · intro i hilt
        have hip : p < i.1 := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · have := ((phiEquiv hs (toggle h idx y)).2.1 i).1; rw [heq, step_bot'_at_p hs] at this; omega
          · have := ((phiEquiv hs (toggle h idx y)).2.1 i).1
            have := (hc'.bot_lt_p i.1 hlt).1; omega
        have hi_eq : (⟨(i.1 - 1) + 1, by omega⟩ : Fin (colCount n ν)) = i :=
          Fin.ext (Nat.sub_add_cancel (by omega))
        have hsh1 := phiEquiv_low_shift_iff hs (toggle h idx y) (j := i.1 - 1) (by omega) (by omega)
        rw [hi_eq] at hsh1
        have hlow_t : (toggle h idx y).1 ⟨i.1 - 1, by omega⟩ < k := hsh1.mp hilt
        have heq1 := phiEquiv_low_shift_eq hs (toggle h idx y) (j := i.1 - 1) (by omega) (by omega) hlow_t
        rw [hi_eq] at heq1
        rw [heq1]
        by_cases hie : i = idx'
        · subst hie
          have hpre : (⟨idx'.1 - 1, by omega⟩ : Fin (colCount n ν)) = idx := by ext; simp [idx, idx']
          rw [hpre, htog_low.2]
        · have hpre_ne : (⟨i.1 - 1, by omega⟩ : Fin (colCount n ν)) ≠ idx := fun heq =>
            hie (Fin.ext (by have := congrArg Fin.val heq; simp only [idx, idx'] at this ⊢; omega))
          rw [hother1 _ hpre_ne, hother2 i hie]
          have hlow_h : h.1 ⟨i.1 - 1, by omega⟩ < k := by rwa [hother1 _ hpre_ne] at hlow_t
          have heq2 := phiEquiv_low_shift_eq hs h (j := i.1 - 1) (by omega) (by omega) hlow_h
          rw [hi_eq] at heq2
          exact heq2.symm
      · rw [highVals_phiEquiv hs _, hhv1, hhv2, hw_eq]
    · -- CASE 2: NO low value `> y` is in `validSlice`!
      push Not at hex_low
      have hno_low' : ∀ u < k, y < u → u ∉ validSlice n ν (stepDelta δ k) h'.1 idx' := fun u huk hyu hu =>
        hex_low u huk hyu ((validSlice_low_eq hs h hj1 hj2 huk).mpr hu)
      have hnd : ¬ isDesc h idx y := fun hd => hex_low (h.1 idx) hlow hd.1 (self_mem_validSlice h idx)
      have hnd' : ¬ isDesc h' idx' y := fun hd' =>
        hno_low' (h'.1 idx') hlow' hd'.1 (self_mem_validSlice h' idx')
      by_cases hval_y : h.1 idx = y
      · -- `h idx = y = h' idx'`: check whether `no_low_blocker` holds!
        by_cases hnoblk : ∀ i : Fin (colCount n ν), i < idx → rbot n ν δ j ≤ h.1 i → k ≤ h.1 i
        · -- BOTH ascend across the threshold `k`! Apply `distRow_insert_dup`!!
          have hnoblk' : ∀ i' : Fin (colCount n ν), i' < idx' →
              rbot n ν (stepDelta δ k) (j + 1) ≤ h'.1 i' → k ≤ h'.1 i' :=
            (no_low_blocker_iff hs h hj1 hj2).mp hnoblk
          have hvm_mem : v.getD m k ∈ validSlice n ν δ h.1 idx := by
            have hvk := distValid_getD_ge_k hv_valid m
            have hvn : v.getD m k ≤ n := (hv_valid.2.2.2.1 m hm_lt_v).2
            exact (validSlice_ge_k_of_low hc h hj1 hlow hvk hvn).mpr
              ⟨hnoblk, le_rfl, getD_le_distHi hv_valid hs.hkn.le m⟩
          have hwm1_mem : w.getD (m + 1) k ∈ validSlice n ν (stepDelta δ k) h'.1 idx' := by
            have hwk := distValid_getD_ge_k hw_valid (m + 1)
            have hwn : w.getD (m + 1) k ≤ n := by
              by_cases hm1 : m + 1 < w.length
              · exact (hw_valid.2.2.2.1 (m + 1) hm1).2
              · simp [List.getD, List.getElem?_eq_none (by omega : w.length ≤ m + 1), hs.hkn.le]
            have hw_valid' : IsDistValid n k (highBots n ν (stepDelta δ k) k p w.length) w := by
              rw [step_highBots_eq hs, show w.length = v.length by rw [hw_eq, distRow_length]]
              exact hw_valid
            exact (validSlice_ge_k_of_low hc' h' (by dsimp only [idx']; omega) hlow' hwk hwn).mpr
              ⟨hnoblk', by rw [hrank'], by rw [hrank']; exact getD_le_distHi hw_valid' hs.hkn.le (m + 1)⟩
          have ha : isAsc h idx y := ⟨hval_y, hyn, ⟨v.getD m k, Finset.mem_filter.mpr
            ⟨hvm_mem, lt_of_lt_of_le hy (distValid_getD_ge_k hv_valid m)⟩⟩⟩
          have ha' : isAsc h' idx' y := ⟨hval_eq.trans hval_y, hyn, ⟨w.getD (m + 1) k,
            Finset.mem_filter.mpr ⟨hwm1_mem, lt_of_lt_of_le hy (distValid_getD_ge_k hw_valid (m + 1))⟩⟩⟩
          have hmin1 : ((validSlice n ν δ h.1 idx).filter (fun u => y < u)).min' ha.2.2 = v.getD m k := by
            apply le_antisymm
            · exact Finset.min'_le _ _ (Finset.mem_filter.mpr
                ⟨hvm_mem, lt_of_lt_of_le hy (distValid_getD_ge_k hv_valid m)⟩)
            · have hm_mem := Finset.mem_filter.mp (Finset.min'_mem _ ha.2.2)
              have huk : k ≤ ((validSlice n ν δ h.1 idx).filter (fun u => y < u)).min' ha.2.2 := by
                by_contra hlt; push Not at hlt; exact hex_low _ hlt hm_mem.2 hm_mem.1
              have hun : ((validSlice n ν δ h.1 idx).filter (fun u => y < u)).min' ha.2.2 ≤ n :=
                (mem_validSlice_iff.mp hm_mem.1).2.1
              exact ((validSlice_ge_k_of_low hc h hj1 hlow huk hun).mp hm_mem.1).2.1
          have hmin2 : ((validSlice n ν (stepDelta δ k) h'.1 idx').filter (fun u => y < u)).min' ha'.2.2 =
              w.getD (m + 1) k := by
            apply le_antisymm
            · exact Finset.min'_le _ _ (Finset.mem_filter.mpr
                ⟨hwm1_mem, lt_of_lt_of_le hy (distValid_getD_ge_k hw_valid (m + 1))⟩)
            · have hm_mem := Finset.mem_filter.mp (Finset.min'_mem _ ha'.2.2)
              have huk : k ≤ ((validSlice n ν (stepDelta δ k) h'.1 idx').filter (fun u => y < u)).min' ha'.2.2 := by
                by_contra hlt; push Not at hlt; exact hno_low' _ hlt hm_mem.2 hm_mem.1
              have hun : ((validSlice n ν (stepDelta δ k) h'.1 idx').filter (fun u => y < u)).min' ha'.2.2 ≤ n :=
                (mem_validSlice_iff.mp hm_mem.1).2.1
              have hle := ((validSlice_ge_k_of_low hc' h' (by dsimp only [idx']; omega) hlow' huk hun).mp hm_mem.1).2.1
              rwa [hrank'] at hle
          have ht1 : (toggle h idx y).1 = Function.update h.1 idx (v.getD m k) := by
            rw [toggle_of_isAsc ha, hmin1]
          have ht2 : (toggle h' idx' y).1 = Function.update h'.1 idx' (w.getD (m + 1) k) := by
            rw [toggle_of_isAsc ha', hmin2]
          have hhv1 : highVals k (toggle h idx y) = insAt v m (v.getD m k) := by
            have := highVals_insert_at (h := h) (h' := toggle h idx y) (idx := idx)
              (fun i hi => by rw [ht1, Function.update_of_ne hi]) hlow
              (by rw [ht1, Function.update_self]; exact distValid_getD_ge_k hv_valid m)
            simpa only [ht1, Function.update_self] using this
          have hhv2 : highVals k (toggle h' idx' y) = insAt w (m + 1) (w.getD (m + 1) k) := by
            have := highVals_insert_at (h := h') (h' := toggle h' idx' y) (idx := idx')
              (fun i hi => by rw [ht2, Function.update_of_ne hi]) hlow'
              (by rw [ht2, Function.update_self]; exact distValid_getD_ge_k hw_valid (m + 1))
            simpa only [ht2, Function.update_self, hrank'] using this
          apply validH_ext_low_highVals (k := k)
          · intro i
            by_cases hi1 : i.1 < p
            · have hge1 := le_trans (hc'.bot_lt_p i.1 hi1).1 ((phiEquiv hs (toggle h idx y)).2.1 i).1
              have hge2 := le_trans (hc'.bot_lt_p i.1 hi1).1 ((toggle h' idx' y).2.1 i).1
              omega
            · by_cases hi2 : i.1 = p
              · have hge1 := ((phiEquiv hs (toggle h idx y)).2.1 i).1
                have hge2 := ((toggle h' idx' y).2.1 i).1
                rw [hi2, step_bot'_at_p hs] at hge1 hge2; omega
              · have hi_eq : (⟨(i.1 - 1) + 1, by omega⟩ : Fin (colCount n ν)) = i :=
                  Fin.ext (Nat.sub_add_cancel (by omega))
                have hsh1 := phiEquiv_low_shift_iff hs (toggle h idx y) (j := i.1 - 1) (by omega) (by omega)
                have hsh2 := phiEquiv_low_shift_iff hs h (j := i.1 - 1) (by omega) (by omega)
                rw [hi_eq] at hsh1 hsh2
                rw [hsh1]
                by_cases hie : i = idx'
                · subst hie
                  have hpre : (⟨idx'.1 - 1, by omega⟩ : Fin (colCount n ν)) = idx := by
                    ext; simp [idx, idx']
                  rw [hpre, ht1, ht2, Function.update_self, Function.update_self]
                  have hvk : k ≤ v.getD m k := distValid_getD_ge_k hv_valid m
                  have hwk : k ≤ w.getD (m + 1) k := distValid_getD_ge_k hw_valid (m + 1)
                  omega
                · have hpre_ne : (⟨i.1 - 1, by omega⟩ : Fin (colCount n ν)) ≠ idx := fun heq =>
                    hie (Fin.ext (by have := congrArg Fin.val heq; simp only [idx, idx'] at this ⊢; omega))
                  rw [ht1, ht2, Function.update_of_ne hpre_ne, Function.update_of_ne hie, ← hsh2]
          · intro i hilt
            have hip : p < i.1 := by
              by_contra hle; push Not at hle
              rcases eq_or_lt_of_le hle with heq | hlt
              · have := ((phiEquiv hs (toggle h idx y)).2.1 i).1; rw [heq, step_bot'_at_p hs] at this; omega
              · have := ((phiEquiv hs (toggle h idx y)).2.1 i).1
                have := (hc'.bot_lt_p i.1 hlt).1; omega
            have hi_eq : (⟨(i.1 - 1) + 1, by omega⟩ : Fin (colCount n ν)) = i :=
              Fin.ext (Nat.sub_add_cancel (by omega))
            have hsh1 := phiEquiv_low_shift_iff hs (toggle h idx y) (j := i.1 - 1) (by omega) (by omega)
            rw [hi_eq] at hsh1
            have hlow_t : (toggle h idx y).1 ⟨i.1 - 1, by omega⟩ < k := hsh1.mp hilt
            have heq1 := phiEquiv_low_shift_eq hs (toggle h idx y) (j := i.1 - 1) (by omega) (by omega) hlow_t
            rw [hi_eq] at heq1; rw [heq1]
            have hie : i ≠ idx' := by
              intro heq; subst heq
              have hpre : (⟨idx'.1 - 1, by omega⟩ : Fin (colCount n ν)) = idx := by ext; simp [idx, idx']
              rw [hpre, ht1, Function.update_self] at hlow_t
              have hvk : k ≤ v.getD m k := distValid_getD_ge_k hv_valid m
              omega
            have hpre_ne : (⟨i.1 - 1, by omega⟩ : Fin (colCount n ν)) ≠ idx := fun heq =>
              hie (Fin.ext (by have := congrArg Fin.val heq; simp only [idx, idx'] at this ⊢; omega))
            rw [ht1, ht2, Function.update_of_ne hpre_ne, Function.update_of_ne hie]
            have hlow_h : h.1 ⟨i.1 - 1, by omega⟩ < k := by
              rwa [ht1, Function.update_of_ne hpre_ne] at hlow_t
            have heq2 := phiEquiv_low_shift_eq hs h (j := i.1 - 1) (by omega) (by omega) hlow_h
            rw [hi_eq] at heq2; exact heq2.symm
          · rw [highVals_phiEquiv hs _, hhv1, hhv2, insAt_length _ _ _ hm_lt_v.le,
              ← insAt_highBots n ν δ k p v.length m hpm hm_lt_v.le]
            rw [distRow_insert_dup hv_valid hs.hkn.le hm_lt_v (highBots_getD_of_ge_p _ _ _ _ _ _ _ hpm)]
            rw [hw_eq]
        · -- `¬ no_low_blocker`: NEITHER can ascend, so BOTH are no-ops!
          have hnoblk' : ¬ (∀ i' : Fin (colCount n ν), i' < idx' →
              rbot n ν (stepDelta δ k) (j + 1) ≤ h'.1 i' → k ≤ h'.1 i') :=
            mt (no_low_blocker_iff hs h hj1 hj2).mpr hnoblk
          have hna : ¬ isAsc h idx y := by
            intro ha
            obtain ⟨u, hu⟩ := ha.2.2
            rw [Finset.mem_filter] at hu
            have huk : k ≤ u := by
              by_contra hlt; push Not at hlt; exact hex_low u hlt hu.2 hu.1
            have hun : u ≤ n := (mem_validSlice_iff.mp hu.1).2.1
            exact hnoblk ((validSlice_ge_k_of_low hc h hj1 hlow huk hun).mp hu.1).1
          have hna' : ¬ isAsc h' idx' y := by
            intro ha'
            obtain ⟨u, hu⟩ := ha'.2.2
            rw [Finset.mem_filter] at hu
            have huk : k ≤ u := by
              by_contra hlt; push Not at hlt; exact hno_low' u hlt hu.2 hu.1
            have hun : u ≤ n := (mem_validSlice_iff.mp hu.1).2.1
            exact hnoblk' ((validSlice_ge_k_of_low hc' h' (by dsimp only [idx']; omega) hlow' huk hun).mp hu.1).1
          rw [toggle_of_neither hna hnd, toggle_of_neither hna' hnd']
      · -- `h idx ≠ y` and `h' idx' ≠ y`: BOTH are no-ops!
        have hna : ¬ isAsc h idx y := fun ha => hval_y ha.1
        have hna' : ¬ isAsc h' idx' y := fun ha' => hval_y (hval_eq.symm.trans ha'.1)
        rw [toggle_of_neither hna hnd, toggle_of_neither hna' hnd']
  · -- `k ≤ h idx` (so `k ≤ h' idx'`!)
    have hge : k ≤ h.1 idx := by omega
    have hge' : k ≤ h'.1 idx' := by have := hlow_iff; omega
    have hna : ¬ isAsc h idx y := fun ha => by have := ha.1; omega
    have hna' : ¬ isAsc h' idx' y := fun ha' => by have := ha'.1; omega
    by_cases hex_low : ∃ u < k, y < u ∧ u ∈ validSlice n ν δ h.1 idx
    · -- CASE 3: There is a valid low value `u ∈ (y, k)`, blocking descent on BOTH sides!
      obtain ⟨u₀, hu₀k, hyu₀, hu₀mem⟩ := hex_low
      have hu₀mem' : u₀ ∈ validSlice n ν (stepDelta δ k) h'.1 idx' :=
        (validSlice_low_eq hs h hj1 hj2 hu₀k).mp hu₀mem
      have hnd : ¬ isDesc h idx y := fun hd => by have := hd.2.2 u₀ hu₀mem hyu₀; omega
      have hnd' : ¬ isDesc h' idx' y := fun hd' => by have := hd'.2.2 u₀ hu₀mem' hyu₀; omega
      rw [toggle_of_neither hna hnd, toggle_of_neither hna' hnd']
    · -- CASE 4: NO valid low value `> y`! High-to-low descent!
      push Not at hex_low
      have hno_low' : ∀ u < k, y < u → u ∉ validSlice n ν (stepDelta δ k) h'.1 idx' := fun u huk hyu hu =>
        hex_low u huk hyu ((validSlice_low_eq hs h hj1 hj2 huk).mpr hu)
      by_cases hy_mem : y ∈ validSlice n ν δ h.1 idx
      · have hy_mem' : y ∈ validSlice n ν (stepDelta δ k) h'.1 idx' :=
          (validSlice_low_eq hs h hj1 hj2 hy).mp hy_mem
        -- Characterize `isDesc h idx y ↔ v.getD m k = v.getD (m + 1) k`
        -- and `isDesc h' idx' y ↔ w.getD (m + 1) k = w.getD (m + 2) k`!
        have hdesc1_iff : isDesc h idx y ↔ v.getD m k = v.getD (m + 1) k := by
          have hself := (validSlice_ge_k_iff hc h hge hge (h.2.1 idx).2).mp (self_mem_validSlice h idx)
          have hvm : v.getD m k = h.1 idx := highVals_getD_rankHigh h hge
          have hbsm : (highBots n ν δ k p v.length).getD m k = k :=
            highBots_getD_of_ge_p _ _ _ _ _ _ _ hpm
          constructor
          · intro hd
            have hvm1_mem : v.getD (m + 1) k ∈ validSlice n ν δ h.1 idx := by
              have h1 := distValid_getD_ge_k hv_valid (m + 1)
              have h2 : v.getD (m + 1) k ≤ n := by
                by_cases hm1 : m + 1 < v.length
                · exact (hv_valid.2.2.2.1 (m + 1) hm1).2
                · simp [List.getD, List.getElem?_eq_none (by omega : v.length ≤ m + 1), hs.hkn.le]
              refine (validSlice_ge_k_iff hc h hge h1 h2).mpr ⟨?_, ?_⟩
              · rw [hbsm]; exact max_le h1 le_rfl
              · exact le_trans (le_trans (le_max_right _ _) hself.1) hself.2
            have hle := hd.2.2 _ hvm1_mem (lt_of_lt_of_le hy (distValid_getD_ge_k hv_valid (m + 1)))
            have hge1 : v.getD (m + 1) k ≤ h.1 idx := le_trans (le_max_right _ _) hself.1
            omega
          · intro heq
            refine ⟨lt_of_lt_of_le hy hge, hy_mem, fun u hum hyu => ?_⟩
            have huk : k ≤ u := by
              by_contra hlt; push Not at hlt; exact hex_low u hlt hyu hum
            have hun : u ≤ n := (mem_validSlice_iff.mp hum).2.1
            have hlo := ((validSlice_ge_k_iff hc h hge huk hun).mp hum).1
            have hle1 : v.getD (m + 1) k ≤ u := le_trans (le_max_right _ _) hlo
            omega
        have hdesc2_iff : isDesc h' idx' y ↔ w.getD (m + 1) k = w.getD (m + 2) k := by
          have hself := (validSlice_ge_k_iff hc' h' hge' hge' (h'.2.1 idx').2).mp (self_mem_validSlice h' idx')
          have hwm1 : w.getD (m + 1) k = h'.1 idx' := by
            rw [← hrank']; exact highVals_getD_rankHigh h' hge'
          have hpm1 : p ≤ m + 1 := by omega
          have hbsm1 : (highBots n ν (stepDelta δ k) k p w.length).getD (m + 1) k = k :=
            highBots_getD_of_ge_p _ _ _ _ _ _ _ hpm1
          rw [hrank'] at hself
          constructor
          · intro hd'
            have hwm2_mem : w.getD (m + 2) k ∈ validSlice n ν (stepDelta δ k) h'.1 idx' := by
              have h1 := distValid_getD_ge_k hw_valid (m + 2)
              have h2 : w.getD (m + 2) k ≤ n := by
                by_cases hm2 : m + 2 < w.length
                · exact (hw_valid.2.2.2.1 (m + 2) hm2).2
                · simp [List.getD, List.getElem?_eq_none (by omega : w.length ≤ m + 2), hs.hkn.le]
              refine (validSlice_ge_k_iff hc' h' hge' h1 h2).mpr ?_
              rw [hrank', hbsm1]
              exact ⟨max_le h1 le_rfl, le_trans (le_trans (le_max_right _ _) hself.1) hself.2⟩
            have hle := hd'.2.2 _ hwm2_mem (lt_of_lt_of_le hy (distValid_getD_ge_k hw_valid (m + 2)))
            have hge2 : w.getD (m + 2) k ≤ h'.1 idx' := le_trans (le_max_right _ _) hself.1
            omega
          · intro heq
            refine ⟨lt_of_lt_of_le hy hge', hy_mem', fun u hum hyu => ?_⟩
            have huk : k ≤ u := by
              by_contra hlt; push Not at hlt; exact hno_low' u hlt hyu hum
            have hun : u ≤ n := (mem_validSlice_iff.mp hum).2.1
            have hlo := ((validSlice_ge_k_iff hc' h' hge' huk hun).mp hum).1
            rw [hrank'] at hlo
            have hle2 : w.getD (m + 2) k ≤ u := le_trans (le_max_right _ _) hlo
            omega
        -- Helper for descending `h` to `h₀` (sets `idx` to `y < k`)
        have hm_lt_v_pred : m + 1 < v.length := by
          have hlt : idx < ⟨colCount n ν - 1, by omega⟩ := by simp only [idx, Fin.lt_def]; omega
          have h1 := rankHigh_strictMono h hlt hge
          have h2 := rankHigh_lt_length h hlast_ge
          rw [highVals_length]; omega
        by_cases hd : isDesc h idx y
        · -- SUBCASE 4a: `isDesc h idx y` holds! Prove `isDesc h' idx' y` AND equality!
          have hv_dup : v.getD m k = v.getD (m + 1) k := hdesc1_iff.mp hd
          set h₀ := toggle h idx y
          have ht1 : h₀.1 = Function.update h.1 idx y := toggle_of_isDesc hd
          have hlow₀ : h₀.1 idx < k := by rw [ht1, Function.update_self]; exact hy
          have hrank₀ : rankHigh k h₀ idx = m := by
            unfold rankHigh; congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨hi, hgi⟩
            · rw [ht1, Function.update_of_ne (ne_of_lt hi)] at hgi; exact ⟨hi, hgi⟩
            · rw [ht1, Function.update_of_ne (ne_of_lt hi)]; exact ⟨hi, hgi⟩
          set v₀ := highVals k h₀
          have hv_ins : v = insAt v₀ m (v.getD m k) := by
            have := highVals_insert_at (h := h₀) (h' := h) (idx := idx)
              (fun i hi => by rw [ht1, Function.update_of_ne hi]) hlow₀ hge
            rw [hrank₀, ← highVals_getD_rankHigh h hge] at this
            exact this
          have hv₀_len : v₀.length + 1 = v.length := by
            have hml : m ≤ v₀.length := by
              rw [highVals_length, ← hrank₀]; exact rankHigh_le_length k h₀ idx
            rw [hv_ins, insAt_length _ _ _ hml]
          have hm_lt_v₀ : m < v₀.length := by omega
          have hv₀_m : v₀.getD m k = v.getD m k := by
            have h1 := congrArg (fun l => l.getD (m + 1) k) hv_ins
            rw [insAt_getD hm_lt_v₀.le, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel] at h1
            omega
          have hv_ins' : v = insAt v₀ m (v₀.getD m k) := by rw [hv₀_m]; exact hv_ins
          have hv₀_valid := highVals_distValid hc h₀
          set w₀ := distRow n k (highBots n ν δ k p v₀.length) v₀
          have hw_ins : w = insAt w₀ (m + 1) (w₀.getD (m + 1) k) := by
            rw [hw_eq, ← hv₀_len, ← insAt_highBots n ν δ k p v₀.length m hpm hm_lt_v₀.le, hv_ins']
            exact distRow_insert_dup hv₀_valid hs.hkn.le hm_lt_v₀
              (highBots_getD_of_ge_p _ _ _ _ _ _ _ hpm)
          have hw₀_len : w₀.length = v₀.length := distRow_length n k _ v₀
          have hw_dup : w.getD (m + 1) k = w.getD (m + 2) k := by
            have h1 := congrArg (fun l => l.getD (m + 1) k) hw_ins
            have h2 := congrArg (fun l => l.getD (m + 2) k) hw_ins
            rw [insAt_getD (by omega : m + 1 ≤ w₀.length), if_neg (lt_irrefl _), if_pos rfl] at h1
            rw [insAt_getD (by omega : m + 1 ≤ w₀.length), if_neg (by omega), if_neg (by omega),
              show m + 2 - 1 = m + 1 from by omega] at h2
            rw [h1, h2]
          have hd' : isDesc h' idx' y := hdesc2_iff.mpr hw_dup
          set h'₀ := toggle h' idx' y
          have ht2 : h'₀.1 = Function.update h'.1 idx' y := toggle_of_isDesc hd'
          have hlow'₀ : h'₀.1 idx' < k := by rw [ht2, Function.update_self]; exact hy
          have hrank'₀ : rankHigh k h'₀ idx' = m + 1 := by
            rw [← hrank']; unfold rankHigh; congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨hi, hgi⟩
            · rw [ht2, Function.update_of_ne (ne_of_lt hi)] at hgi; exact ⟨hi, hgi⟩
            · rw [ht2, Function.update_of_ne (ne_of_lt hi)]; exact ⟨hi, hgi⟩
          have hw_ins2 : w = insAt (highVals k h'₀) (m + 1) (w.getD (m + 1) k) := by
            have := highVals_insert_at (h := h'₀) (h' := h') (idx := idx')
              (fun i hi => by rw [ht2, Function.update_of_ne hi]) hlow'₀ hge'
            rw [hrank'₀, ← hrank', ← highVals_getD_rankHigh h' hge', hrank'] at this
            exact this
          have hhv'₀ : highVals k h'₀ = w₀ := by
            have hlen_eq : (highVals k h'₀).length = w₀.length := by
              have hml2 : m + 1 ≤ (highVals k h'₀).length := by
                rw [highVals_length, ← hrank'₀]; exact rankHigh_le_length k h'₀ idx'
              have h1 := congrArg List.length hw_ins
              have h2 := congrArg List.length hw_ins2
              rw [insAt_length _ _ _ (by omega)] at h1
              rw [insAt_length _ _ _ hml2] at h2
              omega
            apply list_ext_getD k hlen_eq
            intro c hc1
            by_cases hcm : c < m + 1
            · have h1 := congrArg (fun l => l.getD c k) hw_ins
              have h2 := congrArg (fun l => l.getD c k) hw_ins2
              rw [insAt_getD (by omega : m + 1 ≤ w₀.length), if_pos hcm] at h1
              rw [insAt_getD (by omega : m + 1 ≤ (highVals k h'₀).length), if_pos hcm] at h2
              rw [← h2, h1]
            · have h1 := congrArg (fun l => l.getD (c + 1) k) hw_ins
              have h2 := congrArg (fun l => l.getD (c + 1) k) hw_ins2
              rw [insAt_getD (by omega : m + 1 ≤ w₀.length), if_neg (by omega), if_neg (by omega),
                Nat.add_sub_cancel] at h1
              rw [insAt_getD (by omega : m + 1 ≤ (highVals k h'₀).length), if_neg (by omega),
                if_neg (by omega), Nat.add_sub_cancel] at h2
              rw [← h2, h1]
          apply validH_ext_low_highVals (k := k)
          · intro i
            by_cases hi1 : i.1 < p
            · have hge1 := le_trans (hc'.bot_lt_p i.1 hi1).1 ((phiEquiv hs h₀).2.1 i).1
              have hge2 := le_trans (hc'.bot_lt_p i.1 hi1).1 (h'₀.2.1 i).1
              omega
            · by_cases hi2 : i.1 = p
              · have hge1 := ((phiEquiv hs h₀).2.1 i).1
                have hge2 := (h'₀.2.1 i).1
                rw [hi2, step_bot'_at_p hs] at hge1 hge2; omega
              · have hi_eq : (⟨(i.1 - 1) + 1, by omega⟩ : Fin (colCount n ν)) = i :=
                  Fin.ext (Nat.sub_add_cancel (by omega))
                have hsh1 := phiEquiv_low_shift_iff hs h₀ (j := i.1 - 1) (by omega) (by omega)
                have hsh2 := phiEquiv_low_shift_iff hs h (j := i.1 - 1) (by omega) (by omega)
                rw [hi_eq] at hsh1 hsh2; rw [hsh1]
                by_cases hie : i = idx'
                · subst hie
                  have hpre : (⟨idx'.1 - 1, by omega⟩ : Fin (colCount n ν)) = idx := by ext; simp [idx, idx']
                  rw [hpre]; exact iff_of_true hlow₀ hlow'₀
                · have hpre_ne : (⟨i.1 - 1, by omega⟩ : Fin (colCount n ν)) ≠ idx := fun heq =>
                    hie (Fin.ext (by have := congrArg Fin.val heq; simp only [idx, idx'] at this ⊢; omega))
                  rw [ht1, ht2, Function.update_of_ne hpre_ne, Function.update_of_ne hie, ← hsh2]
          · intro i hilt
            have hip : p < i.1 := by
              by_contra hle; push Not at hle
              rcases eq_or_lt_of_le hle with heq | hlt
              · have := ((phiEquiv hs h₀).2.1 i).1; rw [heq, step_bot'_at_p hs] at this; omega
              · have := ((phiEquiv hs h₀).2.1 i).1; have := (hc'.bot_lt_p i.1 hlt).1; omega
            have hi_eq : (⟨(i.1 - 1) + 1, by omega⟩ : Fin (colCount n ν)) = i :=
              Fin.ext (Nat.sub_add_cancel (by omega))
            have hsh1 := phiEquiv_low_shift_iff hs h₀ (j := i.1 - 1) (by omega) (by omega)
            rw [hi_eq] at hsh1
            have hlow_t : h₀.1 ⟨i.1 - 1, by omega⟩ < k := hsh1.mp hilt
            have heq1 := phiEquiv_low_shift_eq hs h₀ (j := i.1 - 1) (by omega) (by omega) hlow_t
            rw [hi_eq] at heq1; rw [heq1]
            by_cases hie : i = idx'
            · subst hie
              have hpre : (⟨idx'.1 - 1, by omega⟩ : Fin (colCount n ν)) = idx := by ext; simp [idx, idx']
              rw [hpre, ht1, ht2, Function.update_self, Function.update_self]
            · have hpre_ne : (⟨i.1 - 1, by omega⟩ : Fin (colCount n ν)) ≠ idx := fun heq =>
                hie (Fin.ext (by have := congrArg Fin.val heq; simp only [idx, idx'] at this ⊢; omega))
              rw [ht1, ht2, Function.update_of_ne hpre_ne, Function.update_of_ne hie]
              have hlow_h : h.1 ⟨i.1 - 1, by omega⟩ < k := by
                rwa [ht1, Function.update_of_ne hpre_ne] at hlow_t
              have heq2 := phiEquiv_low_shift_eq hs h (j := i.1 - 1) (by omega) (by omega) hlow_h
              rw [hi_eq] at heq2; exact heq2.symm
          · rw [highVals_phiEquiv hs h₀, hhv'₀]
        · -- SUBCASE 4b: `¬ isDesc h idx y`! Prove `¬ isDesc h' idx' y` via `distRow_insert_dup` + `distRow_injective`!
          have hnd' : ¬ isDesc h' idx' y := by
            intro hd'
            have hw_dup : w.getD (m + 1) k = w.getD (m + 2) k := hdesc2_iff.mp hd'
            set h'₀ := toggle h' idx' y
            have ht2 : h'₀.1 = Function.update h'.1 idx' y := toggle_of_isDesc hd'
            have hlow'₀ : h'₀.1 idx' < k := by rw [ht2, Function.update_self]; exact hy
            have hrank'₀ : rankHigh k h'₀ idx' = m + 1 := by
              rw [← hrank']; unfold rankHigh; congr 1; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor <;> rintro ⟨hi, hgi⟩
              · rw [ht2, Function.update_of_ne (ne_of_lt hi)] at hgi; exact ⟨hi, hgi⟩
              · rw [ht2, Function.update_of_ne (ne_of_lt hi)]; exact ⟨hi, hgi⟩
            set w₀ := highVals k h'₀
            have hw_ins2 : w = insAt w₀ (m + 1) (w.getD (m + 1) k) := by
              have := highVals_insert_at (h := h'₀) (h' := h') (idx := idx')
                (fun i hi => by rw [ht2, Function.update_of_ne hi]) hlow'₀ hge'
              rw [hrank'₀, ← hrank', ← highVals_getD_rankHigh h' hge', hrank'] at this
              exact this
            have hw₀_len : w₀.length + 1 = w.length := by
              have hml : m + 1 ≤ w₀.length := by
                rw [highVals_length, ← hrank'₀]; exact rankHigh_le_length k h'₀ idx'
              rw [hw_ins2, insAt_length _ _ _ hml]
            have hw_len_v : w.length = v.length := by rw [hw_eq, distRow_length]
            have hm_lt_w₀ : m < w₀.length := by omega
            have hw₀_m1 : w₀.getD (m + 1) k = w.getD (m + 1) k := by
              have h1 := congrArg (fun l => l.getD (m + 2) k) hw_ins2
              rw [insAt_getD (by omega : m + 1 ≤ w₀.length), if_neg (by omega), if_neg (by omega),
                show m + 2 - 1 = m + 1 from by omega] at h1
              omega
            have hw_ins' : w = insAt w₀ (m + 1) (w₀.getD (m + 1) k) := by rw [hw₀_m1]; exact hw_ins2
            have hw₀_valid : IsDistValid n k (highBots n ν δ k p w₀.length) w₀ := by
              rw [← step_highBots_eq hs]; exact highVals_distValid hc' h'₀
            set v₀ := distRowInv n k (highBots n ν δ k p w₀.length) w₀
            have hv₀_valid : IsDistValid n k (highBots n ν δ k p w₀.length) v₀ :=
              distRowInv_valid hw₀_valid
            have hv₀_len : v₀.length = w₀.length := distRowInv_length n k _ w₀
            have hdist_v₀ : distRow n k (highBots n ν δ k p w₀.length) v₀ = w₀ :=
              distRow_rightInv hw₀_valid
            have hdup_eq := distRow_insert_dup hv₀_valid hs.hkn.le (by omega : m < v₀.length)
              (highBots_getD_of_ge_p _ _ _ _ _ _ _ hpm)
            rw [hdist_v₀, ← hw_ins', insAt_highBots n ν δ k p w₀.length m hpm (by omega),
              hw₀_len, hw_len_v] at hdup_eq
            have hins_valid : IsDistValid n k (highBots n ν δ k p v.length)
                (insAt v₀ m (v₀.getD m k)) := by
              have h1 := dupState_valid hv₀_valid hs.hkn.le hs.hkn.le (by omega : m < v₀.length)
                (highBots_getD_of_ge_p _ _ _ _ _ _ _ hpm)
              have hdup_state : dupState k n m v₀ = insAt v₀ m (v₀.getD m k) := by
                unfold dupState
                have hle : v₀.getD m k ≤ n := (hv₀_valid.2.2.2.1 m (by omega)).2
                rw [if_neg (by omega : ¬ n < v₀.getD m k)]
                apply list_ext_getD k (by rw [insAt_length _ _ _ (by omega), insAt_length _ _ _ (by omega)])
                intro c _
                rw [insAt_getD (by omega : m + 1 ≤ v₀.length), insAt_getD (by omega : m ≤ v₀.length)]
                by_cases h1 : c < m
                · rw [if_pos (by omega : c < m + 1), if_pos h1]
                · by_cases h2 : c = m
                  · subst h2; rw [if_pos (Nat.lt_succ_self m), if_neg (lt_irrefl _), if_pos rfl]
                  · by_cases h3 : c = m + 1
                    · subst h3
                      rw [if_neg (lt_irrefl _), if_pos rfl, if_neg h1, if_neg h2, Nat.add_sub_cancel]
                    · rw [if_neg (by omega : ¬ c < m + 1), if_neg h3, if_neg h1, if_neg h2]
              rw [hdup_state, insAt_highBots n ν δ k p w₀.length m hpm (by omega),
                hw₀_len, hw_len_v] at h1
              exact h1
            have hv_eq : insAt v₀ m (v₀.getD m k) = v :=
              distRow_injective hins_valid hv_valid (hdup_eq.trans hw_eq)
            have hv_dup : v.getD m k = v.getD (m + 1) k := by
              have h1 := congrArg (fun l => l.getD m k) hv_eq
              have h2 := congrArg (fun l => l.getD (m + 1) k) hv_eq
              rw [insAt_getD (by omega : m ≤ v₀.length), if_neg (lt_irrefl _), if_pos rfl] at h1
              rw [insAt_getD (by omega : m ≤ v₀.length), if_neg (by omega), if_neg (by omega),
                Nat.add_sub_cancel] at h2
              rw [← h1, ← h2]
            exact hd (hdesc1_iff.mpr hv_dup)
          rw [toggle_of_neither hna hd, toggle_of_neither hna' hnd']
      · -- `y ∉ validSlice h idx`: neither descends, so BOTH are no-ops!
        have hnd : ¬ isDesc h idx y := fun hd => hy_mem hd.2.1
        have hnd' : ¬ isDesc h' idx' y := fun hd' =>
          hy_mem ((validSlice_low_eq hs h hj1 hj2 hy).mpr hd'.2.1)
        rw [toggle_of_neither hna hnd, toggle_of_neither hna' hnd']

def shiftIdx {M : ℕ} (i : Fin M) : Fin M :=
  if h : i.1 + 1 < M then ⟨i.1 + 1, h⟩ else i

lemma rowBoxes_down_shift {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    {y : ℕ} (hy : y < k) :
    rowBoxes n ν (stepDelta δ k) y =
      (rowBoxes n ν δ y).map (fun b => (shiftIdx b.1, b.2)) := by
  set p := Lrow n ν δ (k - 1)
  have hc := step_highCompat hs
  have hc' := step_highCompat' hs
  have hM := step_colCount_pos hs
  unfold rowBoxes
  rw [List.map_map]
  have hsub : ((List.finRange (colCount n ν)).reverse.filter
        (fun i => decide (bot n ν (stepDelta δ k) i.1 ≤ y))) =
      ((List.finRange (colCount n ν)).reverse.filter
        (fun i => decide (bot n ν δ i.1 ≤ y))).map shiftIdx := by
    -- Both lists are strictly decreasing (reverse of increasing) and have the exact same elements!
    have hpw1 : (((List.finRange (colCount n ν)).reverse.filter
        (fun i => decide (bot n ν (stepDelta δ k) i.1 ≤ y)))).Pairwise (· > ·) := by
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_reverse]
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij; simp [hij]
    have hpw2 : ((((List.finRange (colCount n ν)).reverse.filter
        (fun i => decide (bot n ν δ i.1 ≤ y))).map shiftIdx)).Pairwise (· > ·) := by
      rw [List.pairwise_map]
      have hpw0 : (((List.finRange (colCount n ν)).reverse.filter
          (fun i => decide (bot n ν δ i.1 ≤ y)))).Pairwise
          (fun a b => b < a ∧ a.1 + 1 < colCount n ν ∧ b.1 + 1 < colCount n ν) := by
        have hlt_last : ∀ i : Fin (colCount n ν), bot n ν δ i.1 ≤ y → i.1 + 1 < colCount n ν := by
          intro i hbi
          by_contra hge; push Not at hge
          have hlast : i.1 = colCount n ν - 1 := by omega
          rw [hlast, (step_bot_last hs).1] at hbi; omega
        have hpw_gt : (((List.finRange (colCount n ν)).reverse.filter
            (fun i => decide (bot n ν δ i.1 ≤ y)))).Pairwise (· > ·) := by
          refine List.Pairwise.filter _ ?_
          rw [List.pairwise_reverse, List.pairwise_iff_getElem]
          intro i j hi hj hij; simp [hij]
        exact List.Pairwise.imp_of_mem (fun {a b} ha hb hab => by
          simp only [List.mem_filter, decide_eq_true_eq] at ha hb
          exact ⟨hab, hlt_last a ha.2, hlt_last b hb.2⟩) hpw_gt
      exact hpw0.imp fun {a b} ⟨hab, ha, hb⟩ => by
        simp only [shiftIdx, dif_pos ha, dif_pos hb, Fin.lt_def] at hab ⊢; omega
    -- Two strictly decreasing lists with the same membership are equal!
    have hmem : ∀ x : Fin (colCount n ν),
        x ∈ (List.finRange (colCount n ν)).reverse.filter
          (fun i => decide (bot n ν (stepDelta δ k) i.1 ≤ y)) ↔
        x ∈ ((List.finRange (colCount n ν)).reverse.filter
          (fun i => decide (bot n ν δ i.1 ≤ y))).map shiftIdx := by
      intro x
      simp only [List.mem_filter, List.mem_reverse, List.mem_finRange, true_and,
        decide_eq_true_eq, List.mem_map]
      constructor
      · intro hbx
        have hxp : p < x.1 := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq, step_bot'_at_p hs] at hbx; omega
          · have := (hc'.bot_lt_p x.1 hlt).1; omega
        refine ⟨⟨x.1 - 1, by omega⟩, ?_, ?_⟩
        · have hsh := step_bot'_shift hs (j := x.1 - 1) (by omega) (by omega)
          rw [show x.1 - 1 + 1 = x.1 from by omega] at hsh
          rwa [← hsh]
        · simp only [shiftIdx, dif_pos (by omega : x.1 - 1 + 1 < colCount n ν)]
          exact Fin.ext (Nat.sub_add_cancel (by omega))
      · rintro ⟨a, hba, rfl⟩
        have hap : p ≤ a.1 := by
          by_contra hlt; push Not at hlt
          have := (hc.bot_lt_p a.1 hlt).1; omega
        have halt : a.1 + 1 < colCount n ν := by
          by_contra hge; push Not at hge
          have hlast : a.1 = colCount n ν - 1 := by omega
          rw [hlast, (step_bot_last hs).1] at hba; omega
        simp only [shiftIdx, dif_pos halt]
        rwa [step_bot'_shift hs hap halt]
    -- Helper: two `Pairwise (· > ·)` lists with the same elements are equal!
    have huniq : ∀ (l₁ l₂ : List (Fin (colCount n ν))),
        l₁.Pairwise (· > ·) → l₂.Pairwise (· > ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ _ _ hm
        cases l₂ with
        | nil => rfl
        | cons b tl => exact (List.not_mem_nil ((hm b).mpr List.mem_cons_self)).elim
      | cons a tl₁ ih =>
        intro l₂ hp1 hp2 hm
        cases l₂ with
        | nil => exact (List.not_mem_nil ((hm a).mp List.mem_cons_self)).elim
        | cons b tl₂ =>
          rw [List.pairwise_cons] at hp1 hp2
          have hab : a = b := by
            have ha2 : a ∈ b :: tl₂ := (hm a).mp List.mem_cons_self
            have hb1 : b ∈ a :: tl₁ := (hm b).mpr List.mem_cons_self
            rcases List.mem_cons.mp ha2 with rfl | hat
            · rfl
            · rcases List.mem_cons.mp hb1 with rfl | hbt
              · rfl
              · exact (lt_asymm (hp1.1 b hbt) (hp2.1 a hat)).elim
          subst hab
          congr 1
          refine ih tl₂ hp1.2 hp2.2 fun x => ?_
          have hmx := hm x
          simp only [List.mem_cons] at hmx
          constructor
          · intro hx
            have hne : x ≠ a := ne_of_lt (hp1.1 x hx)
            exact (hmx.mp (Or.inr hx)).resolve_left hne
          · intro hx
            have hne : x ≠ a := ne_of_lt (hp2.1 x hx)
            exact (hmx.mpr (Or.inr hx)).resolve_left hne
    exact huniq _ _ hpw1 hpw2 hmem
  rw [hsub, List.map_map]
  rfl

lemma boxesDown_shift {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k) :
    boxesDown n ν (stepDelta δ k) k =
      (boxesDown n ν δ k).map (fun b => (shiftIdx b.1, b.2)) := by
  unfold boxesDown
  rw [List.map_flatMap]
  refine List.flatMap_congr fun y hy => ?_
  simp only [List.mem_filter, decide_eq_true_eq] at hy
  exact rowBoxes_down_shift hs hy.2

lemma phi_tauDown {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) :
    phiEquiv hs (tauDown n ν δ k h) = tauDown n ν (stepDelta δ k) k (phiEquiv hs h) := by
  unfold tauDown
  rw [boxesDown_shift hs]
  have hfold : ∀ (bs : List (Fin (colCount n ν) × ℕ)),
      (∀ b ∈ bs, Lrow n ν δ (k - 1) ≤ b.1.1 ∧ b.1.1 + 1 < colCount n ν ∧ b.2 < k) →
      ∀ g : ValidH n ν δ,
        phiEquiv hs (applyToggles bs g) =
          applyToggles (bs.map (fun b => (shiftIdx b.1, b.2))) (phiEquiv hs g) := by
    intro bs
    induction bs with
    | nil => intro _ g; rfl
    | cons b tl ih =>
      intro hmem g
      have hb := hmem b List.mem_cons_self
      have hsh : shiftIdx b.1 = ⟨b.1.1 + 1, hb.2.1⟩ := dif_pos hb.2.1
      have hcomm := phi_toggle_down hs g hb.1 hb.2.1 hb.2.2
      have h1 : applyToggles (b :: tl) g = applyToggles tl (toggle g b.1 b.2) := rfl
      have h2 : applyToggles ((b :: tl).map (fun x => (shiftIdx x.1, x.2))) (phiEquiv hs g) =
          applyToggles (tl.map (fun x => (shiftIdx x.1, x.2)))
            (toggle (phiEquiv hs g) (shiftIdx b.1) b.2) := rfl
      rw [h1, h2, ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx)), hsh]
      exact congrArg (applyToggles (tl.map (fun x => (shiftIdx x.1, x.2)))) hcomm
  refine hfold (boxesDown n ν δ k) (fun b hb => ?_) h
  unfold boxesDown rowBoxes at hb
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_reverse, List.mem_range,
    List.mem_finRange, true_and, decide_eq_true_eq] at hb
  rcases hb with ⟨y, ⟨_, hyk⟩, i, hbi, rfl⟩
  have hip : Lrow n ν δ (k - 1) ≤ i.1 := by
    by_contra hlt; push Not at hlt
    have := ((step_highCompat hs).bot_lt_p i.1 hlt).1; omega
  have hilt : i.1 + 1 < colCount n ν := by
    by_contra hge; push Not at hge
    have hlast : i.1 = colCount n ν - 1 := by omega
    rw [hlast, (step_bot_last hs).1] at hbi; omega
  exact ⟨hip, hilt, hyk⟩

/-- Theorem 4.3: `phiEquiv hs` intertwines `rowPerm n ν δ` and `rowPerm n ν (stepDelta δ k)`! -/
theorem phi_rowPerm {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) :
    phiEquiv hs (rowPerm n ν δ h) = rowPerm n ν (stepDelta δ k) (phiEquiv hs h) := by
  rw [rowPerm_eq_tauDown_tauUp n ν δ k h, phi_tauDown hs,
    rowPerm_eq_tauDown_tauUp n ν (stepDelta δ k) k (phiEquiv hs h)]
  congr 1
  rw [phiEquiv_apply, phiEquiv_apply, flush_tauUp hs]

/-! ### Section 5B.4: `udeg` splitting, Lemma 4.14, orbit-sum preservation, and induction to `δ = 0` -/

def udeg (n : ℕ) {ν δ : ℕ → ℕ} (h : ValidH n ν δ) : ℕ :=
  ((Finset.range n).filter (fun y => ∃ i : Fin (colCount n ν), h.1 i = y)).card

def udegDown (k : ℕ) {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ) : ℕ :=
  ((Finset.range k).filter (fun y => ∃ i : Fin (colCount n ν), h.1 i = y)).card

def udegUp (n k : ℕ) {ν δ : ℕ → ℕ} (h : ValidH n ν δ) : ℕ :=
  ((Finset.Ico k n).filter (fun y => ∃ i : Fin (colCount n ν), h.1 i = y)).card

lemma udeg_eq_add {n k : ℕ} {ν δ : ℕ → ℕ} (hkn : k ≤ n) (h : ValidH n ν δ) :
    udeg n h = udegDown k h + udegUp n k h := by
  unfold udeg udegDown udegUp
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hy, hex⟩; by_cases hlt : y < k
      · exact Or.inl ⟨hlt, hex⟩
      · exact Or.inr ⟨⟨by omega, hy⟩, hex⟩
    · rintro (⟨hlt, hex⟩ | ⟨⟨_, hy⟩, hex⟩)
      · exact ⟨lt_of_lt_of_le hlt hkn, hex⟩
      · exact ⟨hy, hex⟩
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hy1 hy2
    omega

lemma udegDown_tauUp {n k p : ℕ} {ν δ : ℕ → ℕ} (hc : HighCompat n ν δ k p)
    (h : ValidH n ν δ) :
    udegDown k (tauUp n ν δ k h) = udegDown k h := by
  unfold udegDown
  congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hyk => ?_
  constructor <;> rintro ⟨i, hi⟩
  · have hlow : h.1 i < k := (tauUp_low_iff hc h i).mp (hi.symm ▸ hyk)
    exact ⟨i, (tauUp_low_eq hc h hlow).symm.trans hi⟩
  · exact ⟨i, (tauUp_low_eq hc h (hi.symm ▸ hyk)).trans hi⟩

lemma udegDown_flush {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) :
    udegDown k (flushFun hs h) = udegDown k h := by
  set p := Lrow n ν δ (k - 1)
  have hc' := step_highCompat' hs
  unfold udegDown
  congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hyk => ?_
  constructor
  · rintro ⟨i', hi'⟩
    have hip : p < i'.1 := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have := ((flushFun hs h).2.1 i').1; rw [heq, step_bot'_at_p hs] at this; omega
      · have := ((flushFun hs h).2.1 i').1; have := (hc'.bot_lt_p i'.1 hlt).1; omega
    have hi'_eq : (⟨(i'.1 - 1) + 1, by omega⟩ : Fin (colCount n ν)) = i' :=
      Fin.ext (Nat.sub_add_cancel (by omega))
    have hsh := flushFun_shift_low_iff hs h (j := i'.1 - 1) (by omega) (by omega)
    rw [hi'_eq] at hsh
    have hlow : h.1 ⟨i'.1 - 1, by omega⟩ < k := hsh.mp (hi'.symm ▸ hyk)
    have heq := flushFun_shift_low_eq hs h (j := i'.1 - 1) (by omega) (by omega) hlow
    rw [hi'_eq] at heq
    exact ⟨⟨i'.1 - 1, by omega⟩, heq.symm.trans hi'⟩
  · rintro ⟨i, hi⟩
    obtain ⟨hip, hilt⟩ := step_low_bounds hs h (hi.symm ▸ hyk)
    have heq := flushFun_shift_low_eq hs h hip hilt (hi.symm ▸ hyk)
    exact ⟨⟨i.1 + 1, hilt⟩, heq.trans hi⟩

lemma mem_highVals_iff {n k : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ) {y : ℕ} (hy : k ≤ y) :
    y ∈ highVals k h ↔ ∃ i : Fin (colCount n ν), h.1 i = y := by
  unfold highVals
  simp only [List.mem_map, mem_highIdxs_iff]
  constructor
  · rintro ⟨i, _, hi⟩; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨i, hi.symm ▸ hy, hi⟩

lemma udegUp_eq_of_mem_highVals {n k : ℕ} {ν δ₁ δ₂ : ℕ → ℕ}
    {h₁ : ValidH n ν δ₁} {h₂ : ValidH n ν δ₂}
    (hmem : ∀ y, k ≤ y → (y ∈ highVals k h₁ ↔ y ∈ highVals k h₂)) :
    udegUp n k h₁ = udegUp n k h₂ := by
  unfold udegUp
  congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_Ico]
  refine and_congr_right fun hy => ?_
  rw [← mem_highVals_iff h₁ hy.1, ← mem_highVals_iff h₂ hy.1]
  exact hmem y hy.1

lemma udegUp_flush {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) :
    udegUp n k (flushFun hs h) = udegUp n k h :=
  udegUp_eq_of_mem_highVals fun y _ => by rw [highVals_flushFun hs h]

lemma mem_insAt_dup_iff {v : List ℕ} {m k y : ℕ} (hm : m < v.length) :
    y ∈ insAt v m (v.getD m k) ↔ y ∈ v := by
  have hget : v.getD m k = v[m]'hm := by simp [List.getD, hm]
  rw [hget]
  unfold insAt
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ((h1 | rfl) | h2)
    · exact List.mem_of_mem_take h1
    · exact List.getElem_mem hm
    · exact List.mem_of_mem_drop h2
  · intro hy
    have hsp : v = v.take m ++ v.drop m := (List.take_append_drop m v).symm
    rw [hsp, List.mem_append] at hy
    rcases hy with h1 | h2
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h2

/-- Every single lower toggle preserves the set of distinct values `≥ k`, hence preserves `udegUp`! -/
lemma udegUp_toggle_down {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) {j y : ℕ} (hj1 : Lrow n ν δ (k - 1) ≤ j) (hj2 : j + 1 < colCount n ν)
    (hy : y < k) :
    udegUp n k (toggle h ⟨j, by omega⟩ y) = udegUp n k h := by
  set p := Lrow n ν δ (k - 1)
  set idx : Fin (colCount n ν) := ⟨j, by omega⟩
  have hc := step_highCompat hs
  have hM := step_colCount_pos hs
  have hlast_ge : k ≤ h.1 ⟨colCount n ν - 1, by omega⟩ := by
    have := (h.2.1 ⟨colCount n ν - 1, by omega⟩).1
    rw [(step_bot_last hs).1] at this; exact this
  have hother : ∀ i ≠ idx, (toggle h idx y).1 i = h.1 i := fun i hi => by
    by_cases ha : isAsc h idx y
    · rw [toggle_of_isAsc ha, Function.update_of_ne hi]
    · by_cases hd : isDesc h idx y
      · rw [toggle_of_isDesc hd, Function.update_of_ne hi]
      · rw [toggle_of_neither ha hd]
  set v := highVals k h
  set m := rankHigh k h idx
  have hv_valid := highVals_distValid hc h
  have hm_lt_v : m < v.length := by
    have hlt : idx < ⟨colCount n ν - 1, by omega⟩ := by simp only [idx, Fin.lt_def]; omega
    by_cases hge : k ≤ h.1 idx
    · rw [highVals_length]; exact rankHigh_lt_length h hge
    · have h1 := rankHigh_mono (k := k) h hlt.le
      have h2 := rankHigh_lt_length h hlast_ge
      rw [highVals_length]; omega
  by_cases ha : isAsc h idx y
  · have hlow : h.1 idx < k := ha.1.symm ▸ hy
    by_cases hnew : (toggle h idx y).1 idx < k
    · exact udegUp_eq_of_mem_highVals fun u _ => by rw [highVals_update_low hother hlow hnew]
    · have hge_new : k ≤ (toggle h idx y).1 idx := by omega
      -- Minimum element `> y` in `validSlice` is `≥ k`, hence equals `v.getD m k`!
      have hval_eq : (toggle h idx y).1 idx = v.getD m k := by
        rw [toggle_of_isAsc ha, Function.update_self]
        set z := ((validSlice n ν δ h.1 idx).filter (fun u => y < u)).min' ha.2.2
        have hz_mem := Finset.mem_filter.mp (Finset.min'_mem _ ha.2.2)
        have hzk : k ≤ z := by simpa only [toggle_of_isAsc ha, Function.update_self] using hge_new
        have hzn : z ≤ n := (mem_validSlice_iff.mp hz_mem.1).2.1
        have hspec := (validSlice_ge_k_of_low hc h hj1 hlow hzk hzn).mp hz_mem.1
        apply le_antisymm _ hspec.2.1
        have hvm_mem : v.getD m k ∈ validSlice n ν δ h.1 idx :=
          (validSlice_ge_k_of_low hc h hj1 hlow (distValid_getD_ge_k hv_valid m)
            (hv_valid.2.2.2.1 m hm_lt_v).2).mpr
            ⟨hspec.1, le_rfl, getD_le_distHi hv_valid hs.hkn.le m⟩
        exact Finset.min'_le _ _ (Finset.mem_filter.mpr
          ⟨hvm_mem, lt_of_lt_of_le hy (distValid_getD_ge_k hv_valid m)⟩)
      have hhv : highVals k (toggle h idx y) = insAt v m (v.getD m k) := by
        have := highVals_insert_at hother hlow hge_new
        rwa [hval_eq] at this
      exact udegUp_eq_of_mem_highVals fun u _ => by rw [hhv, mem_insAt_dup_iff hm_lt_v]
  · by_cases hd : isDesc h idx y
    · by_cases hlow : h.1 idx < k
      · have hnew : (toggle h idx y).1 idx < k := by
          rw [toggle_of_isDesc hd, Function.update_self]; exact hy
        exact udegUp_eq_of_mem_highVals fun u _ => by rw [highVals_update_low hother hlow hnew]
      · have hge : k ≤ h.1 idx := by omega
        have hnew : (toggle h idx y).1 idx < k := by
          rw [toggle_of_isDesc hd, Function.update_self]; exact hy
        have hrank₀ : rankHigh k (toggle h idx y) idx = m := by
          unfold rankHigh; congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> rintro ⟨hi, hgi⟩
          · rw [hother i (ne_of_lt hi)] at hgi; exact ⟨hi, hgi⟩
          · rw [hother i (ne_of_lt hi)]; exact ⟨hi, hgi⟩
        have hself := (validSlice_ge_k_iff hc h hge hge (h.2.1 idx).2).mp (self_mem_validSlice h idx)
        have hpm : p ≤ m := rankHigh_ge_p hc h hj1
        have hbsm : (highBots n ν δ k p v.length).getD m k = k :=
          highBots_getD_of_ge_p _ _ _ _ _ _ _ hpm
        have hvm : v.getD m k = h.1 idx := highVals_getD_rankHigh h hge
        have hm1_lt : m + 1 < v.length := by
          have hlt : idx < ⟨colCount n ν - 1, by omega⟩ := by simp only [idx, Fin.lt_def]; omega
          have h1 := rankHigh_strictMono h hlt hge
          have h2 := rankHigh_lt_length h hlast_ge
          rw [highVals_length]; omega
        have hvm1_mem : v.getD (m + 1) k ∈ validSlice n ν δ h.1 idx := by
          have h1 := distValid_getD_ge_k hv_valid (m + 1)
          have h2 := (hv_valid.2.2.2.1 (m + 1) hm1_lt).2
          refine (validSlice_ge_k_iff hc h hge h1 h2).mpr ⟨?_, ?_⟩
          · rw [hbsm]; exact max_le h1 le_rfl
          · exact le_trans (le_trans (le_max_right _ _) hself.1) hself.2
        have hle := hd.2.2 _ hvm1_mem (lt_of_lt_of_le hy (distValid_getD_ge_k hv_valid (m + 1)))
        have hge1 : v.getD (m + 1) k ≤ h.1 idx := le_trans (le_max_right _ _) hself.1
        have hv_dup : v.getD m k = v.getD (m + 1) k := by omega
        set v₀ := highVals k (toggle h idx y)
        have hv_ins : v = insAt v₀ m (v.getD m k) := by
          have := highVals_insert_at (h := toggle h idx y) (h' := h) (idx := idx)
            (fun i hi => (hother i hi).symm) hnew hge
          rw [hrank₀, ← hvm] at this
          exact this
        have hml : m ≤ v₀.length := by
          rw [highVals_length, ← hrank₀]; exact rankHigh_le_length k (toggle h idx y) idx
        have hv₀_len : v₀.length + 1 = v.length := by rw [hv_ins, insAt_length _ _ _ hml]
        have hm_lt_v₀ : m < v₀.length := by omega
        have hv₀_m : v₀.getD m k = v.getD m k := by
          have h1 := congrArg (fun l => l.getD (m + 1) k) hv_ins
          rw [insAt_getD hm_lt_v₀.le, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel] at h1
          omega
        have hv_ins' : v = insAt v₀ m (v₀.getD m k) := by rw [hv₀_m]; exact hv_ins
        exact udegUp_eq_of_mem_highVals fun u _ => (by rw [hv_ins', mem_insAt_dup_iff hm_lt_v₀] :
          u ∈ v ↔ u ∈ v₀).symm
    · rw [toggle_of_neither ha hd]

lemma udegUp_tauDown {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) :
    udegUp n k (tauDown n ν δ k h) = udegUp n k h := by
  unfold tauDown
  have hfold : ∀ (bs : List (Fin (colCount n ν) × ℕ)),
      (∀ b ∈ bs, Lrow n ν δ (k - 1) ≤ b.1.1 ∧ b.1.1 + 1 < colCount n ν ∧ b.2 < k) →
      ∀ g : ValidH n ν δ, udegUp n k (applyToggles bs g) = udegUp n k g := by
    intro bs
    induction bs with
    | nil => intro _ g; rfl
    | cons b tl ih =>
      intro hmem g
      have hb := hmem b List.mem_cons_self
      have h1 : applyToggles (b :: tl) g = applyToggles tl (toggle g b.1 b.2) := rfl
      rw [h1, ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))]
      have := udegUp_toggle_down hs g hb.1 hb.2.1 hb.2.2
      simpa only [Fin.eta] using this
  refine hfold (boxesDown n ν δ k) (fun b hb => ?_) h
  unfold boxesDown rowBoxes at hb
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_reverse, List.mem_range,
    List.mem_finRange, true_and, decide_eq_true_eq] at hb
  rcases hb with ⟨y, ⟨_, hyk⟩, i, hbi, rfl⟩
  have hip : Lrow n ν δ (k - 1) ≤ i.1 := by
    by_contra hlt; push Not at hlt
    have := ((step_highCompat hs).bot_lt_p i.1 hlt).1; omega
  have hilt : i.1 + 1 < colCount n ν := by
    by_contra hge; push Not at hge
    have hlast : i.1 = colCount n ν - 1 := by omega
    rw [hlast, (step_bot_last hs).1] at hbi; omega
  exact ⟨hip, hilt, hyk⟩

/-- Lemma 4.14: `udeg (phi h) = udegDown h + udegUp (rowPerm h)`! -/
lemma udeg_phiEquiv {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (h : ValidH n ν δ) :
    udeg n (phiEquiv hs h) = udegDown k h + udegUp n k (rowPerm n ν δ h) := by
  rw [udeg_eq_add hs.hkn.le, phiEquiv_apply, udegDown_flush hs, udegUp_flush hs,
    udegDown_tauUp (step_highCompat hs), ← udegUp_tauDown hs (tauUp n ν δ k h),
    ← rowPerm_eq_tauDown_tauUp n ν δ k h]

lemma orbit_sum_udeg_phiEquiv {n k : ℕ} {ν δ : ℕ → ℕ} (hs : StepSetup n ν δ k)
    (x : ValidH n ν δ) :
    (∑ h ∈ orbit (rowPerm n ν δ) x, udeg n h) =
      ∑ h ∈ orbit (rowPerm n ν δ) x, udeg n (phiEquiv hs h) := by
  have hcomp : (∑ h ∈ orbit (rowPerm n ν δ) x, udegUp n k (rowPerm n ν δ h)) =
      ∑ h ∈ orbit (rowPerm n ν δ) x, udegUp n k h := by
    classical
    have himg : (orbit (rowPerm n ν δ) x).image (rowPerm n ν δ) = orbit (rowPerm n ν δ) x := by
      have hsub : (orbit (rowPerm n ν δ) x).image (rowPerm n ν δ) ⊆ orbit (rowPerm n ν δ) x := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rcases hz with ⟨m, rfl⟩
        exact ⟨m + 1, Function.iterate_succ_apply' _ m x⟩
      have hcard : ((orbit (rowPerm n ν δ) x).image (rowPerm n ν δ)).card =
          (orbit (rowPerm n ν δ) x).card :=
        Finset.card_image_of_injective _ (rowPerm n ν δ).injective
      exact Finset.eq_of_subset_of_card_le hsub hcard.ge
    conv_rhs => rw [← himg]
    rw [Finset.sum_image (fun a _ b _ h => (rowPerm n ν δ).injective h)]
  calc
    (∑ h ∈ orbit (rowPerm n ν δ) x, udeg n h)
        = ∑ h ∈ orbit (rowPerm n ν δ) x, (udegDown k h + udegUp n k h) :=
          Finset.sum_congr rfl fun h _ => udeg_eq_add hs.hkn.le h
    _ = (∑ h ∈ orbit (rowPerm n ν δ) x, udegDown k h) +
          ∑ h ∈ orbit (rowPerm n ν δ) x, udegUp n k h := Finset.sum_add_distrib
    _ = (∑ h ∈ orbit (rowPerm n ν δ) x, udegDown k h) +
          ∑ h ∈ orbit (rowPerm n ν δ) x, udegUp n k (rowPerm n ν δ h) := by rw [hcomp]
    _ = ∑ h ∈ orbit (rowPerm n ν δ) x, (udegDown k h + udegUp n k (rowPerm n ν δ h)) :=
          Finset.sum_add_distrib.symm
    _ = ∑ h ∈ orbit (rowPerm n ν δ) x, udeg n (phiEquiv hs h) :=
          Finset.sum_congr rfl fun h _ => (udeg_phiEquiv hs h).symm

/-- Congruence when `δ₁` and `δ₂` agree on `[1, n)`: `ValidH`, `rowPerm`, and `udeg` are identical! -/
lemma validH_congr_delta {n : ℕ} {ν δ₁ δ₂ : ℕ → ℕ}
    (heq : ∀ i, 1 ≤ i → i < n → δ₁ i = δ₂ i) :
    ∃ f : ValidH n ν δ₁ ≃ ValidH n ν δ₂,
      (∀ h, f (rowPerm n ν δ₁ h) = rowPerm n ν δ₂ (f h)) ∧
      (∀ h, udeg n (f h) = udeg n h) := by
  have hL : ∀ y, Lrow n ν δ₁ y = Lrow n ν δ₂ y := fun y =>
    Finset.sum_congr rfl fun i hi => by
      simp only [Finset.mem_Ico] at hi; rw [heq i (by omega) hi.2]
  have hR : ∀ y, Rrow n ν δ₁ y = Rrow n ν δ₂ y := fun y => by
    unfold Rrow; congr 1
    exact Finset.sum_congr rfl fun i hi => by
      simp only [Finset.mem_Ico] at hi; rw [heq i (by omega) hi.2]
  have hbot : ∀ i, bot n ν δ₁ i = bot n ν δ₂ i := fun i => by
    unfold bot
    have hiff : (∃ y, Lrow n ν δ₁ y ≤ i ∧ i < Rrow n ν δ₁ y) ↔
        (∃ y, Lrow n ν δ₂ y ≤ i ∧ i < Rrow n ν δ₂ y) :=
      exists_congr fun y => by rw [hL y, hR y]
    by_cases h1 : ∃ y, Lrow n ν δ₁ y ≤ i ∧ i < Rrow n ν δ₁ y
    · have h2 := hiff.mp h1
      rw [dif_pos h1, dif_pos h2]
      exact le_antisymm
        (Nat.find_min' h1 (by simpa only [hL, hR] using Nat.find_spec h2))
        (Nat.find_min' h2 (by simpa only [← hL, ← hR] using Nat.find_spec h1))
    · rw [dif_neg h1, dif_neg (mt hiff.mpr h1)]
  have hrbot : ∀ i, rbot n ν δ₁ i = rbot n ν δ₂ i := fun i => by
    unfold rbot
    have hiff : (∃ y, i < Rrow n ν δ₁ y) ↔ (∃ y, i < Rrow n ν δ₂ y) :=
      exists_congr fun y => by rw [hR y]
    by_cases h1 : ∃ y, i < Rrow n ν δ₁ y
    · have h2 := hiff.mp h1
      rw [dif_pos h1, dif_pos h2]
      exact le_antisymm
        (Nat.find_min' h1 (by simpa only [hR] using Nat.find_spec h2))
        (Nat.find_min' h2 (by simpa only [← hR] using Nat.find_spec h1))
    · rw [dif_neg h1, dif_neg (mt hiff.mpr h1)]
  have hval_iff : ∀ g : Fin (colCount n ν) → ℕ, IsValidH n ν δ₁ g ↔ IsValidH n ν δ₂ g := fun g => by
    unfold IsValidH; simp only [hbot, hrbot]
  have hslice : ∀ g idx, validSlice n ν δ₁ g idx = validSlice n ν δ₂ g idx := fun g idx => by
    ext v; simp only [validSlice, Finset.mem_filter, Finset.mem_Icc, hbot, hval_iff]
  let f : ValidH n ν δ₁ ≃ ValidH n ν δ₂ :=
    { toFun := fun h => ⟨h.1, (hval_iff h.1).mp h.2⟩
      invFun := fun h => ⟨h.1, (hval_iff h.1).mpr h.2⟩
      left_inv := fun h => Subtype.ext rfl
      right_inv := fun h => Subtype.ext rfl }
  have hf_val : ∀ h : ValidH n ν δ₁, (f h).1 = h.1 := fun _ => rfl
  have htog : ∀ (h : ValidH n ν δ₁) idx y, f (toggle h idx y) = toggle (f h) idx y := by
    intro h idx y
    have hasc : isAsc h idx y ↔ isAsc (f h) idx y := by
      unfold isAsc; simp only [hf_val, hslice]
    have hdesc : isDesc h idx y ↔ isDesc (f h) idx y := by
      unfold isDesc; simp only [hf_val, hslice]
    apply Subtype.ext
    by_cases ha : isAsc h idx y
    · have ha' := hasc.mp ha
      change (toggle h idx y).1 = (toggle (f h) idx y).1
      rw [toggle_of_isAsc ha, toggle_of_isAsc ha']
      simp only [hf_val, hslice]
    · by_cases hd : isDesc h idx y
      · have hd' := hdesc.mp hd
        change (toggle h idx y).1 = (toggle (f h) idx y).1
        rw [toggle_of_isDesc hd, toggle_of_isDesc hd']; rfl
      · have ha' : ¬ isAsc (f h) idx y := mt hasc.mpr ha
        have hd' : ¬ isDesc (f h) idx y := mt hdesc.mpr hd
        change (toggle h idx y).1 = (toggle (f h) idx y).1
        rw [toggle_of_neither ha hd, toggle_of_neither ha' hd']; rfl
  have hall : allBoxes n ν δ₁ = allBoxes n ν δ₂ := by
    unfold allBoxes; simp only [hbot]
  refine ⟨f, fun h => ?_, fun h => rfl⟩
  change f (applyToggles (allBoxes n ν δ₁) h) = applyToggles (allBoxes n ν δ₂) (f h)
  rw [hall]
  have hfold : ∀ (bs : List (Fin (colCount n ν) × ℕ)) (g : ValidH n ν δ₁),
      f (applyToggles bs g) = applyToggles bs (f g) := by
    intro bs
    induction bs with
    | nil => intro g; rfl
    | cons b tl ih =>
      intro g
      change f (applyToggles tl (toggle g b.1 b.2)) = applyToggles tl (toggle (f g) b.1 b.2)
      rw [ih, htog]
  exact hfold _ h

/-- Strong induction on `∑ i ∈ Ico 1 n, δ i`: every `ValidH n ν δ` intertwines with `ValidH n ν 0`! -/
theorem validH_equiv_zero (n : ℕ) (ν δ : ℕ → ℕ) (hδ : IsInc n ν δ) :
    ∃ f : ValidH n ν δ ≃ ValidH n ν (fun _ => 0),
      (∀ h, f (rowPerm n ν δ h) = rowPerm n ν (fun _ => 0) (f h)) ∧
      (∀ x, (∑ h ∈ orbit (rowPerm n ν δ) x, udeg n h) =
        ∑ h ∈ orbit (rowPerm n ν δ) x, udeg n (f h)) := by
  have hind : ∀ s : ℕ, ∀ (δ₀ : ℕ → ℕ), IsInc n ν δ₀ →
      (∑ i ∈ Finset.Ico 1 n, δ₀ i) = s →
      ∃ f : ValidH n ν δ₀ ≃ ValidH n ν (fun _ => 0),
        (∀ h, f (rowPerm n ν δ₀ h) = rowPerm n ν (fun _ => 0) (f h)) ∧
        (∀ x, (∑ h ∈ orbit (rowPerm n ν δ₀) x, udeg n h) =
          ∑ h ∈ orbit (rowPerm n ν δ₀) x, udeg n (f h)) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro δ₀ hδ₀ hsum
      by_cases hs0 : s = 0
      · subst hs0
        have hall0 : ∀ i, 1 ≤ i → i < n → δ₀ i = 0 := fun i hi1 hin => by
          have := Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_Ico.mpr ⟨hi1, hin⟩)
          exact this
        obtain ⟨f, hrow, hud⟩ := validH_congr_delta (n := n) (ν := ν) hall0
        exact ⟨f, hrow, fun x => Finset.sum_congr rfl fun h _ => (hud h).symm⟩
      · set posSet := (Finset.Ico 1 n).filter (fun i => 0 < δ₀ i)
        have hne : posSet.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have h0 : (∑ i ∈ Finset.Ico 1 n, δ₀ i) = 0 := Finset.sum_eq_zero fun i hi => by
            by_contra hpos
            have : i ∈ posSet := Finset.mem_filter.mpr ⟨hi, by omega⟩
            rw [hempty] at this; exact Finset.notMem_empty i this
          omega
        let k := posSet.max' hne
        have hk_mem := Finset.mem_filter.mp (Finset.max'_mem posSet hne)
        have hk_ico := Finset.mem_Ico.mp hk_mem.1
        have hstep : StepSetup n ν δ₀ k :=
          { hδ := hδ₀
            hk1 := hk_ico.1
            hkn := hk_ico.2
            hδk := hk_mem.2
            hδ_above := fun j hkj hjn => by
              by_contra hpos
              have hj_mem : j ∈ posSet :=
                Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hjn⟩, by omega⟩
              have hle := Finset.le_max' posSet j hj_mem
              omega }
        have hsum' : (∑ i ∈ Finset.Ico 1 n, stepDelta δ₀ k i) = s - 1 := by
          have hk_in : k ∈ Finset.Ico 1 n := hk_mem.1
          rw [← Finset.add_sum_erase _ _ hk_in] at hsum ⊢
          have hrest : (∑ i ∈ (Finset.Ico 1 n).erase k, stepDelta δ₀ k i) =
              ∑ i ∈ (Finset.Ico 1 n).erase k, δ₀ i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            unfold stepDelta; rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rw [hrest]; unfold stepDelta; rw [Function.update_self]
          have := hstep.hδk; omega
        obtain ⟨g, hgrow, hgsum⟩ := ih (s - 1) (by omega) (stepDelta δ₀ k) (stepDelta_isInc hstep) hsum'
        refine ⟨(phiEquiv hstep).trans g, fun h => ?_, fun x => ?_⟩
        · simp only [Equiv.trans_apply, phi_rowPerm hstep, hgrow]
        · classical
          have himg : (orbit (rowPerm n ν δ₀) x).image (phiEquiv hstep) =
              orbit (rowPerm n ν (stepDelta δ₀ k)) (phiEquiv hstep x) := by
            have hiter : ∀ m : ℕ, phiEquiv hstep (((rowPerm n ν δ₀)^[m]) x) =
                ((rowPerm n ν (stepDelta δ₀ k))^[m]) (phiEquiv hstep x) := by
              intro m; induction m with
              | zero => rfl
              | succ m ihm =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply', phi_rowPerm hstep, ihm]
            ext z
            simp only [Finset.mem_image, orbit, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨y, ⟨m, rfl⟩, rfl⟩; exact ⟨m, (hiter m).symm⟩
            · rintro ⟨m, rfl⟩; exact ⟨((rowPerm n ν δ₀)^[m]) x, ⟨m, rfl⟩, hiter m⟩
          rw [orbit_sum_udeg_phiEquiv hstep x]
          have h1 : (∑ h ∈ orbit (rowPerm n ν δ₀) x, udeg n (phiEquiv hstep h)) =
              ∑ z ∈ orbit (rowPerm n ν (stepDelta δ₀ k)) (phiEquiv hstep x), udeg n z := by
            rw [← himg, Finset.sum_image (fun a _ b _ h => (phiEquiv hstep).injective h)]
          have h2 : (∑ h ∈ orbit (rowPerm n ν δ₀) x, udeg n (((phiEquiv hstep).trans g) h)) =
              ∑ z ∈ orbit (rowPerm n ν (stepDelta δ₀ k)) (phiEquiv hstep x), udeg n (g z) := by
            rw [← himg, Finset.sum_image (fun a _ b _ h => (phiEquiv hstep).injective h)]
            rfl
          rw [h1, h2, hgsum (phiEquiv hstep x)]
  exact hind _ δ hδ rfl

end TamariSec5B

namespace TamariGlue

open OMA.S_arxiv_2609_12983
open TamariRowmotion
open TamariSec34
open TamariSec5B

/-! ### Section 6: Connecting `Dyck`, `ValidH`, `IsRowmotion`, `upDegree`, and `OMA.solution` -/

lemma isInc_of_isIncrement {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ) :
    IsInc (northCount w) (eastAfter w) δ :=
  fun i hi1 hin => hδ i hi1 hin.le

lemma histH_sum {n : ℕ} {ν δ : ℕ → ℕ} (h : ValidH n ν δ) :
    (∑ i : Fin (n + 1), histH h i) = colCount n ν := by
  have hcard : ((Finset.univ : Finset (Fin (colCount n ν))).card) =
      ∑ i : Fin (n + 1),
        ((Finset.univ : Finset (Fin (colCount n ν))).filter
          (fun j => (⟨h.1 j, Nat.lt_succ_of_le (h.2.1 j).2⟩ : Fin (n + 1)) = i)).card := by
    exact Finset.card_eq_sum_card_fiberwise (f := fun j : Fin (colCount n ν) =>
      (⟨h.1 j, Nat.lt_succ_of_le (h.2.1 j).2⟩ : Fin (n + 1)))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold histH
  congr 1; ext j
  simp [Fin.ext_iff]

lemma histH_prefix {n : ℕ} {ν δ : ℕ → ℕ} (hδ : IsInc n ν δ) (h : ValidH n ν δ)
    (r : ℕ) (hr : r < n) :
    (∑ i ∈ Finset.range (r + 1), valAt (histH h) i) ≤ ∑ i ∈ Finset.range (r + 1), ν i := by
  rw [← card_filter_bot_le hδ hr]
  have hfib : ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun j => h.1 j ≤ r)).card =
      ∑ i ∈ Finset.range (r + 1), valAt (histH h) i := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun j : Fin (colCount n ν) => h.1 j)
      (t := Finset.range (r + 1)) (fun j hj => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at hj ⊢; omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [valAt_of_le _ (by omega)]
    unfold histH
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, heq⟩; exact heq
    · intro heq; exact ⟨by omega, heq⟩
  rw [← hfib]
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact le_trans (h.2.1 j).1 hj

noncomputable def histCountEquiv (w : List Step) (δ : ℕ → ℕ) (hδ : IsIncrement w δ) :
    ValidH (northCount w) (eastAfter w) δ ≃ DyckCount w where
  toFun h := ⟨histH h, histH_sum h, histH_prefix (isInc_of_isIncrement hδ) h⟩
  invFun c := rightFlushH (isInc_of_isIncrement hδ) c.1 c.2.1 c.2.2
  left_inv h := histH_injective _ h (histH_rightFlushH (isInc_of_isIncrement hδ) _ _ _)
  right_inv c := Subtype.ext (histH_rightFlushH (isInc_of_isIncrement hδ) c.1 c.2.1 c.2.2)

noncomputable def dyckValidHEquiv (w : List Step) (δ : ℕ → ℕ) (hδ : IsIncrement w δ) :
    Dyck w ≃ ValidH (northCount w) (eastAfter w) δ :=
  (dyckCountEquiv w).trans (histCountEquiv w δ hδ).symm

lemma rotationCount_iff_ascent {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    (h₁ h₂ : ValidH (northCount w) (eastAfter w) δ) :
    RotationCount w δ (histCountEquiv w δ hδ h₁) (histCountEquiv w δ hδ h₂) ↔
      ∃ idx y, isAsc h₁ idx y ∧ h₂ = toggle h₁ idx y := by
  have hinc := isInc_of_isIncrement hδ
  constructor
  · rintro ⟨y, hyn, hypos, y', hy'n, hyy', hge, hlt, hhist⟩
    set S := (Finset.univ : Finset (Fin (colCount (northCount w) (eastAfter w)))).filter
      (fun i => h₁.1 i = y)
    have hS_ne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have h0 : valAt (histH h₁) y = 0 := by
        rw [valAt_of_le _ hyn.le]
        change S.card = 0
        rw [hempty, Finset.card_empty]
      change 0 < valAt (histH h₁) y at hypos
      omega
    let idx := S.min' hS_ne
    have hidx_mem := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
    have ha : isAsc h₁ idx y := by
      rw [isAsc_iff]
      refine ⟨hidx_mem.2, hyn, fun i hilt heq => ?_⟩
      have hle : idx ≤ i := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
      exact not_lt_of_ge hle hilt
    have hrot := rotationCount_of_isAsc hinc ha
    dsimp only at hrot
    set z := (toggle h₁ idx y).1 idx
    obtain ⟨hyz, hzn, hge', hlt', hhist'⟩ := hrot
    have hy'_eq_z : y' = z := by
      rcases lt_trichotomy y' z with h1 | rfl | h2
      · exfalso
        have hne : y' ≠ northCount w := by omega
        have hge1 := hge.resolve_left hne
        have hlt1 := hlt' y' hyy' h1
        change (∑ j ∈ Finset.Icc (y + 1) y', δ j) ≤
          ∑ j ∈ Finset.Icc (y + 1) y', valAt (histH h₁) j at hge1
        unfold valAt at hge1
        omega
      · rfl
      · exfalso
        have hne : z ≠ northCount w := by omega
        have hge1 := hge'.resolve_left hne
        have hlt1 := hlt z hyz h2
        change (∑ j ∈ Finset.Icc (y + 1) z, valAt (histH h₁) j) <
          ∑ j ∈ Finset.Icc (y + 1) z, δ j at hlt1
        unfold valAt at hlt1
        omega
    refine ⟨idx, y, ha, histH_injective _ _ ?_⟩
    funext i
    rw [hhist' i, ← hy'_eq_z]
    exact hhist i
  · rintro ⟨idx, y, ha, rfl⟩
    have hrot := rotationCount_of_isAsc hinc ha
    dsimp only at hrot
    obtain ⟨hyz, hzn, hge, hlt, hhist⟩ := hrot
    have hypos : 0 < valAt (histH h₁) y := by
      rw [valAt_of_le _ ha.2.1.le]
      unfold histH
      exact Finset.card_pos.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, ha.1⟩⟩
    exact ⟨y, ha.2.1, hypos, (toggle h₁ idx y).1 idx, hzn, hyz, hge, hlt, hhist⟩

lemma reflTransGen_equiv_iff {α β : Type} (e : α ≃ β)
    (R : α → α → Prop) (S : β → β → Prop)
    (hRS : ∀ x y, R x y ↔ S (e x) (e y)) (a b : α) :
    Relation.ReflTransGen R a b ↔ Relation.ReflTransGen S (e a) (e b) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail ((hRS _ _).mp hstep)
  · intro h
    have h' : ∀ u v : β, Relation.ReflTransGen S u v →
        Relation.ReflTransGen R (e.symm u) (e.symm v) := by
      intro u v huv
      induction huv with
      | refl => exact .refl
      | tail _ hstep ih =>
        refine ih.tail ((hRS _ _).mpr ?_)
        simpa using hstep
    simpa using h' (e a) (e b) h

lemma altLE_iff_validH_le {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ) (p q : Dyck w) :
    AltLE δ p q ↔ dyckValidHEquiv w δ hδ p ≤ dyckValidHEquiv w δ hδ q := by
  unfold AltLE
  rw [le_iff_reflTransGen_ascent]
  refine reflTransGen_equiv_iff (dyckValidHEquiv w δ hδ) _ _ (fun x y => ?_) p q
  rw [rotation_iff_rotationCount w δ hδ x y]
  have hx : dyckToCount w x = histCountEquiv w δ hδ (dyckValidHEquiv w δ hδ x) := by
    simp only [dyckValidHEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
  have hy : dyckToCount w y = histCountEquiv w δ hδ (dyckValidHEquiv w δ hδ y) := by
    simp only [dyckValidHEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
  rw [hx, hy, rotationCount_iff_ascent hδ]

/-- Transport `rowPerm` from `ValidH n ν δ` to any lattice `L` order-isomorphic to `ValidH n ν δ`. -/
lemma transport_validH_rowmotion {n : ℕ} {ν δ : ℕ → ℕ}
    {L : Type} [Fintype L] [Lattice L]
    (Φ : L ≃ ValidH n ν δ) (hΦ : ∀ a b : L, a ≤ b ↔ Φ a ≤ Φ b) :
    let r : Equiv.Perm L := Φ.trans ((rowPerm n ν δ).trans Φ.symm)
    (∀ x, Φ (r x) = rowPerm n ν δ (Φ x)) ∧
    (∀ a b : L, Covers a b → ∃ j : L, Label a b j) ∧
    IsRowmotion r ∧
    (∀ x : L, upDegree x = udeg n (Φ x)) := by
  dsimp only
  let r : Equiv.Perm L := Φ.trans ((rowPerm n ν δ).trans Φ.symm)
  have hr_eq : ∀ x : L, Φ (r x) = rowPerm n ν δ (Φ x) := fun x => by simp [r]
  have hcov_label : ∀ a b : L, Covers a b → ∃ j : L, Label a b j := by
    intro a b hab
    have hc := (covers_iff_of_order Φ hΦ a b).mp hab
    obtain ⟨idx, y, ha, htoggle⟩ := (covers_validH_iff (Φ a) (Φ b)).mp hc
    refine ⟨Φ.symm (joinIrred (δ := δ) idx y ha.2.1), ?_⟩
    rw [label_iff_of_order Φ hΦ]
    refine ⟨hc, ?_⟩
    simpa only [Equiv.apply_symm_apply] using label_validH ha htoggle
  have hlabel_out : ∀ x j : L, (∃ y : L, Label x y j) ↔
      ∃ idx y, ∃ ha : isAsc (Φ x) idx y, Φ j = joinIrred (δ := δ) idx y ha.2.1 := by
    intro x j
    constructor
    · rintro ⟨y, hlab⟩
      rw [label_iff_of_order Φ hΦ] at hlab
      obtain ⟨idx, r0, ha, htog⟩ := (covers_validH_iff (Φ x) (Φ y)).mp hlab.1
      have hjl := label_validH ha htog
      dsimp only at hjl
      refine ⟨idx, r0, ha, le_antisymm ?_ ?_⟩
      · exact hlab.2.2.2 _ hjl.1 hjl.2.1
      · exact hjl.2.2 _ hlab.2.1 hlab.2.2.1
    · rintro ⟨idx, r0, ha, hjeq⟩
      refine ⟨Φ.symm (toggle (Φ x) idx r0), ?_⟩
      rw [label_iff_of_order Φ hΦ, Equiv.apply_symm_apply, hjeq]
      refine ⟨(covers_validH_iff (Φ x) (toggle (Φ x) idx r0)).mpr ⟨idx, r0, ha, rfl⟩, ?_⟩
      exact label_validH ha rfl
  have hlabel_in : ∀ x j : L, (∃ y : L, Label y (r x) j) ↔
      ∃ idx y, ∃ hd : isDesc (rowPerm n ν δ (Φ x)) idx y,
        Φ j = joinIrred (δ := δ) idx y (isAsc_toggle_of_isDesc hd).2.1 := by
    intro x j
    constructor
    · rintro ⟨y, hlab⟩
      rw [label_iff_of_order Φ hΦ, hr_eq] at hlab
      obtain ⟨idx, r0, ha, htog⟩ := (covers_validH_iff (Φ y) (rowPerm n ν δ (Φ x))).mp hlab.1
      have hd : isDesc (rowPerm n ν δ (Φ x)) idx r0 := by
        rw [htog]; exact isDesc_toggle_of_isAsc ha
      have hjl := label_validH ha htog
      dsimp only at hjl
      refine ⟨idx, r0, hd, le_antisymm ?_ ?_⟩
      · exact hlab.2.2.2 _ hjl.1 hjl.2.1
      · exact hjl.2.2 _ hlab.2.1 hlab.2.2.1
    · rintro ⟨idx, r0, hd, hjeq⟩
      have ha := isAsc_toggle_of_isDesc hd
      have htog : rowPerm n ν δ (Φ x) = toggle (toggle (rowPerm n ν δ (Φ x)) idx r0) idx r0 :=
        (toggle_involutive (rowPerm n ν δ (Φ x)) idx r0).symm
      refine ⟨Φ.symm (toggle (rowPerm n ν δ (Φ x)) idx r0), ?_⟩
      rw [label_iff_of_order Φ hΦ, Equiv.apply_symm_apply, hr_eq, hjeq]
      refine ⟨(covers_validH_iff _ _).mpr ⟨idx, r0, ha, htog⟩, ?_⟩
      exact label_validH ha htog
  have hrow : IsRowmotion r := by
    intro x j
    rw [hlabel_out, hlabel_in]
    constructor
    · rintro ⟨idx, r0, ha, hjeq⟩
      have hd : isDesc (rowPerm n ν δ (Φ x)) idx r0 := (isDesc_rowPerm_iff_isAsc (Φ x) idx r0).mpr ha
      exact ⟨idx, r0, hd, hjeq⟩
    · rintro ⟨idx, r0, hd, hjeq⟩
      have ha : isAsc (Φ x) idx r0 := (isDesc_rowPerm_iff_isAsc (Φ x) idx r0).mp hd
      exact ⟨idx, r0, ha, hjeq⟩
  have hudeg : ∀ x : L, upDegree x = udeg n (Φ x) := by
    intro x
    classical
    unfold upDegree udeg
    rw [Set.ncard_eq_toFinset_card']
    let S := (Finset.range n).filter (fun y => ∃ i : Fin (colCount n ν), (Φ x).1 i = y)
    change ({y : L | Covers x y}.toFinset).card = S.card
    symm
    refine Finset.card_bij (fun y hy => by
      have hne : ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => (Φ x).1 i = y)).Nonempty := by
        rcases (Finset.mem_filter.mp hy).2 with ⟨i, hi⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      exact Φ.symm (toggle (Φ x) (((Finset.univ : Finset (Fin (colCount n ν))).filter
        (fun i => (Φ x).1 i = y)).min' hne) y)) ?_ ?_ ?_
    · intro y hy
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
      have hyf := Finset.mem_filter.mp hy
      have hyn : y < n := Finset.mem_range.mp hyf.1
      have hne : ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => (Φ x).1 i = y)).Nonempty := by
        rcases hyf.2 with ⟨i, hi⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let idx := ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => (Φ x).1 i = y)).min' hne
      have ha : isAsc (Φ x) idx y := by
        rw [isAsc_iff]
        refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, hyn, fun i hi heq => ?_⟩
        have hle : idx ≤ i := Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        exact not_lt_of_ge hle hi
      rw [covers_iff_of_order Φ hΦ, Equiv.apply_symm_apply]
      exact (covers_validH_iff _ _).mpr ⟨idx, y, ha, rfl⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1f := Finset.mem_filter.mp hy₁
      have h2f := Finset.mem_filter.mp hy₂
      have hne1 : ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => (Φ x).1 i = y₁)).Nonempty := by
        rcases h1f.2 with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have hne2 : ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => (Φ x).1 i = y₂)).Nonempty := by
        rcases h2f.2 with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let idx₁ := ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => (Φ x).1 i = y₁)).min' hne1
      let idx₂ := ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => (Φ x).1 i = y₂)).min' hne2
      have ha₁ : isAsc (Φ x) idx₁ y₁ := by
        rw [isAsc_iff]
        refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hne1)).2, Finset.mem_range.mp h1f.1,
          fun i hi heq' => not_lt_of_ge (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq'⟩)) hi⟩
      have ha₂ : isAsc (Φ x) idx₂ y₂ := by
        rw [isAsc_iff]
        refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hne2)).2, Finset.mem_range.mp h2f.1,
          fun i hi heq' => not_lt_of_ge (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq'⟩)) hi⟩
      have hteq : toggle (Φ x) idx₁ y₁ = toggle (Φ x) idx₂ y₂ := Φ.symm.injective heq
      have hidx_eq : idx₁ = idx₂ := by
        by_contra hne
        have h1 : (toggle (Φ x) idx₁ y₁).1 idx₁ = (toggle (Φ x) idx₂ y₂).1 idx₁ := by rw [hteq]
        rw [toggle_of_isAsc ha₁, toggle_of_isAsc ha₂, Function.update_self,
          Function.update_of_ne hne] at h1
        have hgt := (Finset.mem_filter.mp (Finset.min'_mem _ ha₁.2.2)).2
        have hval := ha₁.1
        omega
      rw [← ha₁.1, hidx_eq, ha₂.1]
    · intro z hz
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hz
      obtain ⟨idx, y, ha, htog⟩ :=
        (covers_validH_iff (Φ x) (Φ z)).mp ((covers_iff_of_order Φ hΦ x z).mp hz)
      have hyS : y ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha.2.1, idx, ha.1⟩
      refine ⟨y, hyS, ?_⟩
      have hne : ((Finset.univ : Finset (Fin (colCount n ν))).filter (fun i => (Φ x).1 i = y)).Nonempty :=
        ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, ha.1⟩⟩
      have hidx_eq : ((Finset.univ : Finset (Fin (colCount n ν))).filter
          (fun i => (Φ x).1 i = y)).min' hne = idx := by
        apply le_antisymm
        · exact Finset.min'_le _ idx (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, ha.1⟩)
        · by_contra hlt; push Not at hlt
          have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
          exact ((isAsc_iff (Φ x) idx y).mp ha).2.2 _ hlt hmem.2
      dsimp only
      rw [hidx_eq, ← htog, Equiv.symm_apply_apply]
  exact ⟨hr_eq, hcov_label, hrow, hudeg⟩

end TamariGlue

open OMA.S_arxiv_2609_12983 TamariRowmotion TamariSec34 TamariSec5B TamariGlue in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_12983.main := by
  intro w δ₁ δ₂ hδ₁ hδ₂ L₁ L₂ _ _ _ _ e₁ e₂ he₁ he₂
  let n := northCount w
  let ν := eastAfter w
  let Φ₁ : L₁ ≃ ValidH n ν δ₁ := e₁.trans (dyckValidHEquiv w δ₁ hδ₁)
  let Φ₂ : L₂ ≃ ValidH n ν δ₂ := e₂.trans (dyckValidHEquiv w δ₂ hδ₂)
  have hΦ₁ : ∀ a b : L₁, a ≤ b ↔ Φ₁ a ≤ Φ₁ b := fun a b => by
    rw [he₁ a b, altLE_iff_validH_le hδ₁]; rfl
  have hΦ₂ : ∀ a b : L₂, a ≤ b ↔ Φ₂ a ≤ Φ₂ b := fun a b => by
    rw [he₂ a b, altLE_iff_validH_le hδ₂]; rfl
  have hinc₁ : IsInc n ν δ₁ := isInc_of_isIncrement hδ₁
  have hinc₂ : IsInc n ν δ₂ := isInc_of_isIncrement hδ₂
  obtain ⟨hr₁_eq, hcov₁, hr₁, hud₁⟩ := transport_validH_rowmotion Φ₁ hΦ₁
  obtain ⟨hr₂_eq, hcov₂, hr₂, hud₂⟩ := transport_validH_rowmotion Φ₂ hΦ₂
  let r₁ : Equiv.Perm L₁ := Φ₁.trans ((rowPerm n ν δ₁).trans Φ₁.symm)
  let r₂ : Equiv.Perm L₂ := Φ₂.trans ((rowPerm n ν δ₂).trans Φ₂.symm)
  obtain ⟨g₁, hg₁_row, hg₁_sum⟩ := validH_equiv_zero n ν δ₁ hinc₁
  obtain ⟨g₂, hg₂_row, hg₂_sum⟩ := validH_equiv_zero n ν δ₂ hinc₂
  let f : L₁ ≃ L₂ := Φ₁.trans (g₁.trans (g₂.symm.trans Φ₂.symm))
  have hg₂_symm_row : ∀ z : ValidH n ν (fun _ => 0),
      g₂.symm (rowPerm n ν (fun _ => 0) z) = rowPerm n ν δ₂ (g₂.symm z) := fun z => by
    apply g₂.injective
    rw [Equiv.apply_symm_apply, hg₂_row, Equiv.apply_symm_apply]
  have hΦ₂_symm_row : ∀ z : ValidH n ν δ₂,
      Φ₂.symm (rowPerm n ν δ₂ z) = r₂ (Φ₂.symm z) := fun z => by
    apply Φ₂.injective
    rw [Equiv.apply_symm_apply, hr₂_eq, Equiv.apply_symm_apply]
  have hf_row : ∀ x : L₁, f (r₁ x) = r₂ (f x) := fun x => by
    simp only [f, Equiv.trans_apply]
    rw [hr₁_eq, hg₁_row, hg₂_symm_row, hΦ₂_symm_row]
  refine ⟨r₁, r₂, f, hr₁, hr₂, hf_row, fun x => ?_⟩
  rw [orbit_sum_downDegree_eq_upDegree r₁ hr₁ hcov₁ x]
  have hrhs_up : (∑ y ∈ orbit r₁ x, downDegree (f y)) = ∑ y ∈ orbit r₁ x, upDegree (f y) := by
    classical
    have himg := orbit_image_equiv r₁ r₂ f hf_row x
    have h1 : (∑ y ∈ orbit r₁ x, downDegree (f y)) = ∑ z ∈ orbit r₂ (f x), downDegree z := by
      rw [← himg, Finset.sum_image (fun a _ b _ h => f.injective h)]
    have h2 : (∑ y ∈ orbit r₁ x, upDegree (f y)) = ∑ z ∈ orbit r₂ (f x), upDegree z := by
      rw [← himg, Finset.sum_image (fun a _ b _ h => f.injective h)]
    rw [h1, h2, orbit_sum_downDegree_eq_upDegree r₂ hr₂ hcov₂ (f x)]
  rw [hrhs_up]
  -- Chain `upDegree` on `L₁` -> `udeg` on `ValidH δ₁` -> `udeg` on `ValidH 0` -> `udeg` on `ValidH δ₂` -> `upDegree` on `L₂`!
  have hs1 : ∀ a : L₁, (∑ y ∈ orbit r₁ a, upDegree y) = ∑ y ∈ orbit r₁ a, udeg n (Φ₁ y) := fun a =>
    Finset.sum_congr rfl fun y _ => hud₁ y
  have hs3 : ∀ z : ValidH n ν (fun _ => 0),
      (∑ u ∈ orbit (rowPerm n ν (fun _ => 0)) z, udeg n u) =
      ∑ u ∈ orbit (rowPerm n ν (fun _ => 0)) z, udeg n (g₂.symm u) := fun z =>
    orbit_sum_symm (rowPerm n ν δ₂) (rowPerm n ν (fun _ => 0)) (udeg n) (udeg n) g₂ hg₂_row hg₂_sum z
  have hs4 : ∀ z : ValidH n ν δ₂,
      (∑ u ∈ orbit (rowPerm n ν δ₂) z, udeg n u) =
      ∑ u ∈ orbit (rowPerm n ν δ₂) z, upDegree (Φ₂.symm u) := fun z =>
    Finset.sum_congr rfl fun u _ => by rw [hud₂ (Φ₂.symm u), Equiv.apply_symm_apply]
  have h12 : ∀ a : L₁, (∑ y ∈ orbit r₁ a, upDegree y) =
      ∑ y ∈ orbit r₁ a, udeg n (g₁ (Φ₁ y)) := fun a =>
    orbit_sum_trans r₁ (rowPerm n ν δ₁) upDegree (udeg n) (udeg n) Φ₁ g₁ hr₁_eq hs1 hg₁_sum a
  have h123 : ∀ a : L₁, (∑ y ∈ orbit r₁ a, upDegree y) =
      ∑ y ∈ orbit r₁ a, udeg n (g₂.symm (g₁ (Φ₁ y))) := fun a =>
    orbit_sum_trans r₁ (rowPerm n ν (fun _ => 0)) upDegree (udeg n) (udeg n) (Φ₁.trans g₁) g₂.symm
      (fun u => by simp only [Equiv.trans_apply]; rw [hr₁_eq, hg₁_row]) h12 hs3 a
  have h1234 := orbit_sum_trans r₁ (rowPerm n ν δ₂) upDegree (udeg n) upDegree
    (Φ₁.trans (g₁.trans g₂.symm)) Φ₂.symm
    (fun u => by simp only [Equiv.trans_apply]; rw [hr₁_eq, hg₁_row, hg₂_symm_row]) h123 hs4 x
  simpa only [f, Equiv.trans_apply] using h1234
