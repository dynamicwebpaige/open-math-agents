-- Credit: @dynamicwebpaige

import OMAStatements.S_arxiv_2312_08911

namespace OMA.R_arxiv_2312_08911_R1

open OMA.S_arxiv_2312_08911

private lemma avoidsForbidden_equiv {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {d : ℕ} (s : Fin d → G₁) (input : DominoInput d)
    (x : G₂ → Fin input.1) :
    AvoidsForbidden (fun i => e (s i)) input x ↔ AvoidsForbidden s input (fun g => x (e g)) := by
  constructor
  · intro hx g i
    have h := hx (e g) i
    rwa [← map_mul] at h
  · intro hx g i
    have h := hx (e.symm g) i
    simpa [map_mul] using h

private lemma domino_equiv {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {d : ℕ} (s : Fin d → G₁) :
    Domino (fun i => e (s i)) = Domino s := by
  funext input
  apply propext
  unfold Domino
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun g => x (e g), (avoidsForbidden_equiv e s input x).mp hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun g => x (e.symm g), (avoidsForbidden_equiv e s input (fun g => x (e.symm g))).mpr ?_⟩
    simpa using hx

private lemma seededDomino_equiv {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {d : ℕ} (s : Fin d → G₁) :
    SeededDomino (fun i => e (s i)) = SeededDomino s := by
  funext input
  apply propext
  unfold SeededDomino
  constructor
  · rintro ⟨x, hx, h1⟩
    refine ⟨fun g => x (e g), (avoidsForbidden_equiv e s input.1 x).mp hx, ?_⟩
    simpa [map_one] using h1
  · rintro ⟨x, hx, h1⟩
    refine ⟨fun g => x (e.symm g),
      (avoidsForbidden_equiv e s input.1 (fun g => x (e.symm g))).mpr (by simpa using hx), ?_⟩
    simpa [map_one] using h1

private lemma recurrentDomino_equiv {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {d : ℕ} (s : Fin d → G₁) :
    RecurrentDomino (fun i => e (s i)) = RecurrentDomino s := by
  funext input
  apply propext
  unfold RecurrentDomino
  constructor
  · rintro ⟨x, hx, hinf⟩
    refine ⟨fun g => x (e g), (avoidsForbidden_equiv e s input.1 x).mp hx, ?_⟩
    have himg : {g : G₁ | (x (e g)).val = input.2} =
        e.symm '' {g : G₂ | (x g).val = input.2} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hg
        exact ⟨e g, hg, e.symm_apply_apply g⟩
      · rintro ⟨g₂, hg₂, rfl⟩
        simpa using hg₂
    rw [himg]
    exact hinf.image e.symm.injective.injOn
  · rintro ⟨x, hx, hinf⟩
    refine ⟨fun g => x (e.symm g),
      (avoidsForbidden_equiv e s input.1 (fun g => x (e.symm g))).mpr (by simpa using hx), ?_⟩
    have himg : {g : G₂ | (x (e.symm g)).val = input.2} =
        e '' {g : G₁ | (x g).val = input.2} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hg
        exact ⟨e.symm g, hg, e.apply_symm_apply g⟩
      · rintro ⟨g₁, hg₁, rfl⟩
        simpa using hg₁
    rw [himg]
    exact hinf.image e.injective.injOn

private lemma virtuallyFree_of_mulEquiv {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h : VirtuallyFree G₁) : VirtuallyFree G₂ := by
  rcases h with ⟨H, hfi, hfree⟩
  refine ⟨H.map e.toMonoidHom, ?_, ?_⟩
  · have hindex : (H.map e.toMonoidHom).index = H.index := Subgroup.index_map_equiv H e
    exact ⟨by rw [hindex]; exact hfi.index_ne_zero⟩
  · let eH : H ≃* H.map e.toMonoidHom := e.subgroupMap H
    exact IsFreeGroup.ofMulEquiv eH

private lemma virtuallyFree_equiv {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : VirtuallyFree G₁ ↔ VirtuallyFree G₂ :=
  ⟨virtuallyFree_of_mulEquiv e, virtuallyFree_of_mulEquiv e.symm⟩

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (d : ℕ) (s : Fin d → G),
    Subgroup.closure (Set.range s) = ⊤ →
    (VirtuallyFree G →
      ComputablePred (Domino s) ∧
      ComputablePred (SeededDomino s) ∧
      ComputablePred (RecurrentDomino s)) ∧
    (ComputablePred (SeededDomino s) → ComputablePred (Domino s)) ∧
    (ComputablePred (RecurrentDomino s) → ComputablePred (Domino s))

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (d : ℕ) (s : Fin d → G),
    Subgroup.closure (Set.range s) = ⊤ →
    ComputablePred (Domino s) → VirtuallyFree G

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2312_08911.main := by
  intro h1 h2 G _ _ d s hs
  let φ : FreeGroup (Fin d) →* G := FreeGroup.lift s
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top]
    rw [eq_top_iff, ← hs, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeGroup.of i, by simp [φ]⟩
  let G₀ : Type := FreeGroup (Fin d) ⧸ φ.ker
  let e : G₀ ≃* G := QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
  have : Infinite G₀ := Infinite.of_surjective e e.surjective
  let s₀ : Fin d → G₀ := fun i => e.symm (s i)
  have hs_eq : (fun i => e (s₀ i)) = s := by
    funext i
    simp [s₀]
  have hs₀ : Subgroup.closure (Set.range s₀) = ⊤ := by
    have hmap : (Subgroup.closure (Set.range s₀)).map e.toMonoidHom = ⊤ := by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      change Subgroup.closure (Set.range (fun i => e (s₀ i))) = ⊤
      rw [hs_eq, hs]
    rw [eq_top_iff]
    intro x _
    have hx : e x ∈ (Subgroup.closure (Set.range s₀)).map e.toMonoidHom := by
      rw [hmap]
      trivial
    rcases hx with ⟨y, hy, hyx⟩
    rwa [← e.injective hyx]
  have hdom : Domino s = Domino s₀ := by
    rw [← hs_eq]
    exact domino_equiv e s₀
  have hseed : SeededDomino s = SeededDomino s₀ := by
    rw [← hs_eq]
    exact seededDomino_equiv e s₀
  have hrec : RecurrentDomino s = RecurrentDomino s₀ := by
    rw [← hs_eq]
    exact recurrentDomino_equiv e s₀
  have hvf : VirtuallyFree G ↔ VirtuallyFree G₀ := (virtuallyFree_equiv e).symm
  rw [hvf, hdom, hseed, hrec]
  obtain ⟨hfwd, hseed_dom, hrec_dom⟩ := h1 G₀ d s₀ hs₀
  have hbwd : ComputablePred (Domino s₀) → VirtuallyFree G₀ := h2 G₀ d s₀ hs₀
  refine ⟨⟨fun h => (hfwd h).1, hbwd⟩, ⟨fun h => (hfwd h).2.1, fun h => hbwd (hseed_dom h)⟩,
    ⟨fun h => (hfwd h).2.2, fun h => hbwd (hrec_dom h)⟩⟩

end OMA.R_arxiv_2312_08911_R1
