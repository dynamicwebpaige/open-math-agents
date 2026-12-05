import OMAReductions.R_arxiv_2411_11537_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

-- Credit: @dynamicwebpaige

/-!
# Minh's Regularity Conjecture for Bipartite Graphs

Proof of `OMA.R_arxiv_2411_11537_R1.H1`.

We prove the Simis-Vasconcelos-Villarreal theorem (1994) via Hall's Marriage Theorem:
for every finite bipartite simple graph `G` and every `k : ℕ`, the symbolic power
monomials `IsSymbolicMonomial G k` coincide with the ordinary power monomials
`IsOrdinaryMonomial G k`.

Given a proper 2-coloring `color : Fin n → Bool` with sides `A` and `B`, and an exponent
vector `a` satisfying `IsSymbolicMonomial G k a`, let `M = ∑ u ∈ A, a u ≥ k`. We blow up
each `u ∈ A` into `a u` copies (`L`), each `v ∈ B` into `a v` copies (`R`), and add
`M - k` dummy vertices (`D`) adjacent to every vertex of `L`. For any nonempty `S ⊆ L`
with projection `U ⊆ A` and neighborhood `NB ⊆ B`, the set `(A \ U) ∪ NB` is a vertex
cover of `G`, so the symbolic condition directly yields Hall's condition
`S.card ≤ (S.biUnion t).card`. An injective matching `f : L → R ⊕ D` matches at most
`M - k` vertices of `L` to `D`, leaving at least `k` edges between `A` and `B` whose
vertex multiplicities are bounded by `a`.
-/

namespace OMA.Proof_arxiv_2411_11537_R1_H1

private lemma card_sigma_filter {n : ℕ} (a : Fin n → ℕ) (P Q : Finset (Fin n)) (hQP : Q ⊆ P) :
    ((Finset.univ : Finset (Σ u : P, Fin (a u.1))).filter (fun x => x.1.1 ∈ Q)).card =
      ∑ u ∈ Q, a u := by
  have hmaps :
      (((Finset.univ : Finset (Σ u : P, Fin (a u.1))).filter (fun x => x.1.1 ∈ Q)) :
          Set (Σ u : P, Fin (a u.1))).MapsTo (fun x => x.1.1) Q := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huP : u ∈ P := hQP hu
  have hEq :
      ((Finset.univ : Finset (Σ x : P, Fin (a x.1))).filter (fun x => x.1.1 ∈ Q)).filter
          (fun x => x.1.1 = u) =
        (Finset.univ : Finset (Fin (a u))).image
          (fun j => (⟨⟨u, huP⟩, j⟩ : Σ x : P, Fin (a x.1))) := by
    ext ⟨⟨v, hvP⟩, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j', hj'⟩
      cases hj'
      exact ⟨hu, rfl⟩
  rw [hEq, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ hj
    cases hj
    rfl

private lemma sum_ite_fst_le {n k : ℕ} (a : Fin n → ℕ) (P : Finset (Fin n))
    (g : Fin k → Σ x : P, Fin (a x.1)) (hg : Function.Injective g) (u : Fin n) :
    (∑ i : Fin k, (if (g i).1.1 = u then (1 : ℕ) else 0)) ≤ a u := by
  rw [← Finset.card_filter]
  calc
    (Finset.univ.filter (fun i : Fin k => (g i).1.1 = u)).card
        ≤ (Finset.range (a u)).card := by
      refine Finset.card_le_card_of_injOn (fun i => (g i).2.val) ?_ ?_
      · intro i hi
        have hui : (g i).1.1 = u := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_coe, Finset.mem_range, ← hui]
        exact (g i).2.isLt
      · intro i₁ hi₁ i₂ hi₂ hval
        dsimp only at hval
        have h1 : (g i₁).1.1 = u := (Finset.mem_filter.mp hi₁).2
        have h2 : (g i₂).1.1 = u := (Finset.mem_filter.mp hi₂).2
        apply hg
        rcases hx₁ : g i₁ with ⟨⟨u₁, hu₁⟩, j₁⟩
        rcases hx₂ : g i₂ with ⟨⟨u₂, hu₂⟩, j₂⟩
        rw [hx₁] at h1 hval
        rw [hx₂] at h2 hval
        dsimp only at h1 h2 hval
        subst h1
        have hu : u₂ = u₁ := h2
        subst hu
        have hj : j₁ = j₂ := Fin.ext hval
        subst hj
        rfl
    _ = a u := Finset.card_range (a u)

private theorem isOrdinary_of_isSymbolic_bipartite {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (color : Fin n → Bool) (hcolor : ∀ u v, G.Adj u v → color u ≠ color v)
    (a : OMA.S_arxiv_2411_11537.Exponent n)
    (hsym : OMA.S_arxiv_2411_11537.IsSymbolicMonomial G k a) :
    OMA.S_arxiv_2411_11537.IsOrdinaryMonomial G k a := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter (fun u => color u = false)
  let B : Finset (Fin n) := Finset.univ.filter (fun v => color v = true)
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u huA huB
    have h1 : color u = false := (Finset.mem_filter.mp huA).2
    have h2 : color u = true := (Finset.mem_filter.mp huB).2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  have hA_cov : ∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A := by
    intro u v huv
    have hne := hcolor u v huv
    cases hcu : color u
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩)
    · cases hcv : color v
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩)
      · exfalso
        exact hne (hcu.trans hcv.symm)
  let M : ℕ := ∑ u ∈ A, a u
  have hkM : k ≤ M := hsym A hA_cov
  let L := Σ u : A, Fin (a u.1)
  let R := Σ v : B, Fin (a v.1)
  let D := Fin (M - k)
  have hcardL : Fintype.card L = M := by
    have h := card_sigma_filter a A A (Finset.Subset.refl A)
    have hfilt :
        (Finset.univ : Finset L).filter (fun x => x.1.1 ∈ A) = Finset.univ := by
      ext x
      simp
    rw [hfilt, Finset.card_univ] at h
    exact h
  let t : L → Finset (R ⊕ D) := fun x =>
    ((Finset.univ : Finset R).filter (fun y => G.Adj x.1.1 y.1.1)).image Sum.inl ∪
      (Finset.univ : Finset D).image Sum.inr
  have hHall : ∀ S : Finset L, S.card ≤ (S.biUnion t).card := by
    intro S
    by_cases hS : S.Nonempty
    · let U : Finset (Fin n) := S.image (fun x => x.1.1)
      have hUA : U ⊆ A := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
        exact x.1.2
      have hS_le : S.card ≤ ∑ u ∈ U, a u := by
        calc
          S.card ≤ ((Finset.univ : Finset L).filter (fun x => x.1.1 ∈ U)).card := by
            refine Finset.card_le_card fun x hx => ?_
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.mem_image_of_mem _ hx⟩
          _ = ∑ u ∈ U, a u := card_sigma_filter a A U hUA
      let NB : Finset (Fin n) := B.filter (fun v => ∃ u ∈ U, G.Adj u v)
      have hNBB : NB ⊆ B := Finset.filter_subset _ B
      let RN : Finset R := Finset.univ.filter (fun y => y.1.1 ∈ NB)
      have hRN_card : RN.card = ∑ v ∈ NB, a v := card_sigma_filter a B NB hNBB
      have hbiUnion :
          S.biUnion t = RN.image Sum.inl ∪ (Finset.univ : Finset D).image Sum.inr := by
        ext z
        cases z with
        | inl y =>
          simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and, t, RN, NB, U]
          constructor
          · rintro ⟨x, hxS, (⟨y', hy', hyEq⟩ | ⟨d, hdEq⟩)⟩
            · cases hyEq
              exact Or.inl ⟨y, ⟨y.1.2, ⟨x.1.1, ⟨x, hxS, rfl⟩, hy'⟩⟩, rfl⟩
            · cases hdEq
          · rintro (⟨y', ⟨_, u, ⟨x, hxS, rfl⟩, hadj⟩, hyEq⟩ | ⟨d, hdEq⟩)
            · cases hyEq
              exact ⟨x, hxS, Or.inl ⟨y, hadj, rfl⟩⟩
            · cases hdEq
        | inr d =>
          simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and, t, RN]
          constructor
          · intro _
            exact Or.inr ⟨d, rfl⟩
          · intro _
            rcases hS with ⟨x, hxS⟩
            exact ⟨x, hxS, Or.inr ⟨d, rfl⟩⟩
      have hdisj_img :
          Disjoint (RN.image (Sum.inl : R → R ⊕ D))
            ((Finset.univ : Finset D).image (Sum.inr : D → R ⊕ D)) := by
        rw [Finset.disjoint_left]
        rintro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨y, _, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨d, _, hd⟩
        cases hd
      have hbiUnion_card : (S.biUnion t).card = (∑ v ∈ NB, a v) + (M - k) := by
        rw [hbiUnion, Finset.card_union_of_disjoint hdisj_img,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective,
          hRN_card, Finset.card_univ, Fintype.card_fin]
      let C : Finset (Fin n) := (A \ U) ∪ NB
      have hC_cov : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C := by
        intro u v huv
        have hne := hcolor u v huv
        cases hcu : color u
        · have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩
          cases hcv : color v
          · exfalso
            exact hne (hcu.trans hcv.symm)
          · have hvB : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩
            by_cases huU : u ∈ U
            · exact Or.inr (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hvB, u, huU, huv⟩))
            · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huA, huU⟩))
        · have huB : u ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩
          cases hcv : color v
          · have hvA : v ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩
            by_cases hvU : v ∈ U
            · exact Or.inl (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨huB, v, hvU, huv.symm⟩))
            · exact Or.inr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvA, hvU⟩))
          · exfalso
            exact hne (hcu.trans hcv.symm)
      have hdisjC : Disjoint (A \ U) NB :=
        Disjoint.mono Finset.sdiff_subset hNBB hdisjAB
      have hkC : k ≤ (∑ u ∈ A \ U, a u) + ∑ v ∈ NB, a v := by
        have h := hsym C hC_cov
        rwa [Finset.sum_union hdisjC] at h
      have hsplitA : (∑ u ∈ A \ U, a u) + ∑ u ∈ U, a u = M :=
        Finset.sum_sdiff hUA
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp
  rcases (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall with
    ⟨f, hfinj, hft⟩
  let Lreal : Finset L := Finset.univ.filter (fun x => (f x).isLeft)
  let Ldummy : Finset L := Finset.univ.filter (fun x => (f x).isRight)
  have hLcard : Lreal.card + Ldummy.card = M := by
    have hdisjL : Disjoint Lreal Ldummy := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 : (f x).isLeft = true := (Finset.mem_filter.mp hx1).2
      have h2 : (f x).isRight = true := (Finset.mem_filter.mp hx2).2
      cases hfx : f x <;> simp [hfx] at h1 h2
    have hunionL : Lreal ∪ Ldummy = Finset.univ := by
      ext x
      simp only [Lreal, Ldummy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases f x <;> simp
    rw [← Finset.card_union_of_disjoint hdisjL, hunionL, Finset.card_univ, hcardL]
  have hdummy_le : Ldummy.card ≤ M - k := by
    calc
      Ldummy.card = (Ldummy.image f).card := (Finset.card_image_of_injective Ldummy hfinj).symm
      _ ≤ ((Finset.univ : Finset D).image (Sum.inr : D → R ⊕ D)).card := by
        refine Finset.card_le_card fun z hz => ?_
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        have hr : (f x).isRight = true := (Finset.mem_filter.mp hx).2
        cases hfx : f x with
        | inl y => simp [hfx] at hr
        | inr d => exact Finset.mem_image_of_mem _ (Finset.mem_univ d)
      _ = M - k := by
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
          Fintype.card_fin]
  have hk_le : k ≤ Lreal.card := by omega
  let e : Lreal ≃ Fin Lreal.card := Fintype.equivFinOfCardEq (Fintype.card_coe Lreal)
  let pick : Fin k → L := fun i => (e.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩).1
  have pick_mem : ∀ i : Fin k, pick i ∈ Lreal := fun i =>
    (e.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩).2
  have pick_inj : Function.Injective pick := by
    intro i₁ i₂ h
    have hsub : e.symm ⟨i₁.1, Nat.lt_of_lt_of_le i₁.2 hk_le⟩ =
        e.symm ⟨i₂.1, Nat.lt_of_lt_of_le i₂.2 hk_le⟩ := Subtype.ext h
    have hfin := e.symm.injective hsub
    exact Fin.ext (Fin.mk.inj hfin)
  have hexR : ∀ i : Fin k, ∃ y : R, f (pick i) = Sum.inl y := by
    intro i
    have hL : (f (pick i)).isLeft = true := (Finset.mem_filter.mp (pick_mem i)).2
    cases hfx : f (pick i) with
    | inl y => exact ⟨y, rfl⟩
    | inr d => simp [hfx] at hL
  choose matchR hmatchR using hexR
  have matchR_inj : Function.Injective matchR := by
    intro i₁ i₂ h
    apply pick_inj
    apply hfinj
    rw [hmatchR i₁, hmatchR i₂, h]
  refine ⟨fun i => ((pick i).1.1, (matchR i).1.1), ?_, ?_⟩
  · intro i
    have hmem : Sum.inl (matchR i) ∈ t (pick i) := by
      rw [← hmatchR i]
      exact hft (pick i)
    simp only [t, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨y, hadj, hyEq⟩ | ⟨d, hdEq⟩
    · cases hyEq
      exact hadj
    · cases hdEq
  · intro u
    rw [Finset.sum_add_distrib]
    cases hcu : color u
    · have hright0 : ∑ i : Fin k, (if (matchR i).1.1 = u then (1 : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : (matchR i).1.1 ≠ u := by
          intro heq
          have hB : color (matchR i).1.1 = true := (Finset.mem_filter.mp (matchR i).1.2).2
          rw [heq, hcu] at hB
          exact Bool.false_ne_true hB
        simp [hne]
      rw [hright0, add_zero]
      exact sum_ite_fst_le a A pick pick_inj u
    · have hleft0 : ∑ i : Fin k, (if (pick i).1.1 = u then (1 : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : (pick i).1.1 ≠ u := by
          intro heq
          have hA : color (pick i).1.1 = false := (Finset.mem_filter.mp (pick i).1.2).2
          rw [heq, hcu] at hA
          exact Bool.false_ne_true hA.symm
        simp [hne]
      rw [hleft0, zero_add]
      exact sum_ite_fst_le a B matchR matchR_inj u

end OMA.Proof_arxiv_2411_11537_R1_H1

theorem OMA.solution : OMA.R_arxiv_2411_11537_R1.H1 := by
  intro n K _ G k _ ⟨color, hcolor⟩ r
  have heq :
      OMA.S_arxiv_2411_11537.IsSymbolicMonomial G k =
        OMA.S_arxiv_2411_11537.IsOrdinaryMonomial G k := by
    funext a
    exact propext
      ⟨OMA.Proof_arxiv_2411_11537_R1_H1.isOrdinary_of_isSymbolic_bipartite G k color hcolor a,
        OMA.R_arxiv_2411_11537_R1.isSymbolic_of_isOrdinary G k a⟩
  rw [heq]
