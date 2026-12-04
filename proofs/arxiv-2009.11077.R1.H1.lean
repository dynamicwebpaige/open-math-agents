import OMAReductions.R_arxiv_2009_11077_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for Conjecture 1.5 of arXiv:2009.11077 (Ehrenborg-Hetyei 2006 Theorem)

We prove `OMA.R_arxiv_2009_11077_R1.H1`: for every finite acyclic graph `G` on `Fin n` and
every vertex subset `U : Set (Fin n)`, the geometric realization `IndependenceRealization G U`
is either contractible or homotopy equivalent to `SphereIn d` for some `d : ℕ`.

Proof outline (strong induction on `U.toFinset.card`):
1. If `U = ∅`, then `IndependenceRealization G ∅` is homotopy equivalent to `SphereIn 0` (from `R1`).
2. If `G[U]` has an isolated vertex `u₀ ∈ U`, then `IndependenceRealization G U` is contractible
   (from `R1`).
3. Otherwise every vertex in `U` has a neighbor in `U`. Taking the connected component of any
   vertex in `G.induce U` yields a nontrivial finite tree, which has a leaf `x ∈ U` with a
   unique neighbor `y ∈ U`.
4. **Step 1 (Deformation retraction)**: moving all mass from `N_y \ {x}` onto `x` defines an
   explicit straight-line strong deformation retraction from `IndependenceRealization G U`
   onto `IndependenceRealization G U₁`, where `U₁ = insert x (insert y U')` and
   `U' = U \ insert y {z ∈ U | G.Adj y z}`. Notice `{x, y}` has no edges to `U'` and
   `U'.toFinset.card < U.toFinset.card`.
5. **Step 2 (Suspension step)**: let `K = IndependenceRealization G U'`. By the induction
   hypothesis:
   - If `K` is empty (including `K ≃ SphereIn 0`), every point of `I(U₁)` is supported on
     `{x, y}`, so `I(U₁) ≃ₜ I({x, y}) ≃ SphereIn 1`.
   - If `K` is contractible via a homotopy `C` to `q₀ ∈ K`, a 2-stage explicit contraction
     (`F₁` contracting `I(U₁)` onto the 2-segment arc joining `e_x`, `q₀`, `e_y`, followed by
     `F₂` scaling `s = p x - p y` linearly to `0`) proves `ContractibleSpace (I(U₁))`.
   - If `K ≃ SphereIn d` with `d ≥ 1`, suspending the homotopy equivalence and both
     round-trip homotopies explicitly produces `I(U₁) ≃ SphereIn (d + 1)`.
-/

namespace OMA.Proof_arxiv_2009_11077_R1_H1

open OMA.S_arxiv_2009_11077 OMA.R_arxiv_2009_11077_R1
open scoped BigOperators unitInterval Classical

private abbrev IsContractibleOrSphere {n : ℕ} (G : SimpleGraph (Fin n)) (U : Set (Fin n)) : Prop :=
  ContractibleSpace (IndependenceRealization G U) ∨
    ∃ d : ℕ, Nonempty (ContinuousMap.HomotopyEquiv (IndependenceRealization G U) (SphereIn d))

/-! ### Section 1: Homotopy-equivalence transport and boundary continuity helpers -/

private lemma contractible_or_sphere_of_homotopyEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y)
    (hY : ContractibleSpace Y ∨ ∃ d : ℕ, Nonempty (ContinuousMap.HomotopyEquiv Y (SphereIn d))) :
    ContractibleSpace X ∨ ∃ d : ℕ, Nonempty (ContinuousMap.HomotopyEquiv X (SphereIn d)) := by
  rcases hY with hcontr | ⟨d, ⟨e'⟩⟩
  · exact Or.inl e.contractibleSpace
  · exact Or.inr ⟨d, ⟨e.trans e'⟩⟩

private lemma continuousAt_mul_bounded_of_zero {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} {a : α}
    (hf : ContinuousAt f a) (hf0 : f a = 0) (hg : ∀ x, |g x| ≤ 1) :
    ContinuousAt (fun x => f x * g x) a := by
  rw [ContinuousAt, hf0, zero_mul]
  refine squeeze_zero_norm (a := fun x => |f x|) (fun x => ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (f x), hg x]
  · simpa [hf0] using hf.abs.tendsto

private lemma continuousAt_smul_unit_of_zero {α : Type*} [TopologicalSpace α] {d : ℕ}
    {f : α → ℝ} {g : α → EuclideanSpace ℝ (Fin d)} {a : α}
    (hf : ContinuousAt f a) (hf0 : f a = 0) (hg : ∀ x, ‖g x‖ = 1) :
    ContinuousAt (fun x => f x • g x) a := by
  rw [ContinuousAt, hf0, zero_smul]
  refine squeeze_zero_norm (a := fun x => |f x|) (fun x => ?_) ?_
  · rw [norm_smul, Real.norm_eq_abs, hg x, mul_one]
  · simpa [hf0] using hf.abs.tendsto

private lemma coord_abs_le_one {n : ℕ} {G : SimpleGraph (Fin n)} {U : Set (Fin n)}
    (p : IndependenceRealization G U) (i : Fin n) : |p.1 i| ≤ 1 := by
  have hnonneg : 0 ≤ p.1 i := p.2.1 i
  have hle : p.1 i ≤ ∑ j : Fin n, p.1 j :=
    Finset.single_le_sum (fun j _ => p.2.1 j) (Finset.mem_univ i)
  rw [p.2.2.1] at hle
  rw [abs_of_nonneg hnonneg]
  exact hle

/-! ### Section 2: Leaf existence in finite nonempty acyclic induced subgraphs -/

private lemma reachable_induce_of_walk_support_subset {V : Type*} {G : SimpleGraph V}
    {C : Set V} {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ C) :
    (G.induce C).Reachable ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w hadj rest ih =>
    have hu : u ∈ C := hp u (List.mem_cons_self ..)
    have hv : v ∈ C := hp v (List.mem_cons_of_mem _ rest.start_mem_support)
    have hadjC : (G.induce C).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    exact hadjC.reachable.trans (ih (fun z hz => hp z (List.mem_cons_of_mem _ hz)))

private lemma exists_leaf_in_forest {n : ℕ} (G : SimpleGraph (Fin n)) (hacyc : G.IsAcyclic)
    (U : Set (Fin n)) (hne : U.Nonempty) (hnoiso : ∀ u ∈ U, ∃ w ∈ U, G.Adj u w) :
    ∃ x ∈ U, ∃ y ∈ U, G.Adj x y ∧ ∀ w ∈ U, G.Adj x w → w = y := by
  classical
  rcases hne with ⟨u₀, hu₀⟩
  let GU : SimpleGraph U := G.induce U
  let r : U := ⟨u₀, hu₀⟩
  let C : Set U := {v : U | GU.Reachable r v}
  let H : SimpleGraph C := GU.induce C
  have hrC : r ∈ C := SimpleGraph.Reachable.refl r
  have hH_acyc : H.IsAcyclic := (hacyc.induce U).induce C
  have hH_conn : H.Connected := by
    have hreach : ∀ v : C, H.Reachable ⟨r, hrC⟩ v := by
      intro v
      rcases v.2 with ⟨p⟩
      have hp : ∀ z ∈ p.support, z ∈ C := fun z hz =>
        ⟨p.takeUntil z hz⟩
      exact reachable_induce_of_walk_support_subset p hp
    have : Nonempty C := ⟨⟨r, hrC⟩⟩
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  have hTree : H.IsTree := ⟨hH_conn, hH_acyc⟩
  obtain ⟨w₀, hw₀, hadj₀⟩ := hnoiso u₀ hu₀
  have hw₀C : (⟨w₀, hw₀⟩ : U) ∈ C :=
    SimpleGraph.Adj.reachable (show GU.Adj r ⟨w₀, hw₀⟩ from hadj₀)
  have hne_rw : (⟨r, hrC⟩ : C) ≠ ⟨⟨w₀, hw₀⟩, hw₀C⟩ := by
    intro h
    have hv : u₀ = w₀ := congrArg (fun z : C => z.1.1) h
    exact hadj₀.ne hv
  have : Nontrivial C := ⟨⟨⟨r, hrC⟩, ⟨⟨w₀, hw₀⟩, hw₀C⟩, hne_rw⟩⟩
  obtain ⟨xC, hxC_deg⟩ := hTree.exists_vert_degree_one_of_nontrivial
  have hcard : (H.neighborFinset xC).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hxC_deg
  obtain ⟨yC, hyC_eq⟩ := Finset.card_eq_one.mp hcard
  have hyC_mem : yC ∈ H.neighborFinset xC := by
    rw [hyC_eq]
    exact Finset.mem_singleton_self yC
  have hAdj_xy : G.Adj xC.1.1 yC.1.1 :=
    (SimpleGraph.mem_neighborFinset H xC yC).mp hyC_mem
  refine ⟨xC.1.1, xC.1.2, yC.1.1, yC.1.2, hAdj_xy, fun w hw hadj => ?_⟩
  have hwC : (⟨w, hw⟩ : U) ∈ C :=
    xC.2.trans (SimpleGraph.Adj.reachable (show GU.Adj xC.1 ⟨w, hw⟩ from hadj))
  have hw_mem : (⟨⟨w, hw⟩, hwC⟩ : C) ∈ H.neighborFinset xC :=
    (SimpleGraph.mem_neighborFinset H xC ⟨⟨w, hw⟩, hwC⟩).mpr hadj
  rw [hyC_eq, Finset.mem_singleton] at hw_mem
  exact congrArg (fun z : C => z.1.1) hw_mem

/-! ### Section 3: Step 1 — Explicit strong deformation retraction at a leaf -/

private lemma homotopyEquiv_retract_leaf {n : ℕ} (G : SimpleGraph (Fin n)) (U : Set (Fin n))
    (x y : Fin n) (hxU : x ∈ U) (hxy : G.Adj x y)
    (hx_uniq : ∀ w ∈ U, G.Adj x w → w = y) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (IndependenceRealization G U)
      (IndependenceRealization G (U \ {z ∈ U | G.Adj y z ∧ z ≠ x}))) := by
  classical
  let Ny' : Set (Fin n) := {z ∈ U | G.Adj y z ∧ z ≠ x}
  let U₁ : Set (Fin n) := U \ Ny'
  let F : Finset (Fin n) := Ny'.toFinset
  have hxF : x ∉ F := by simp [F, Ny']
  have hyF : y ∉ F := by simp [F, Ny']
  have hF_sub_U : ∀ z ∈ F, z ∈ U := by
    intro z hz
    exact (Set.mem_toFinset.mp hz).1
  have hF_adj_y : ∀ z ∈ F, G.Adj y z := by
    intro z hz
    exact (Set.mem_toFinset.mp hz).2.1
  have hU₁_sub : U₁ ⊆ U := Set.sdiff_subset
  let retractRaw : (Fin n → ℝ) → (Fin n → ℝ) := fun p i =>
    if i = x then p x + ∑ z ∈ F, p z
    else if i ∈ F then 0
    else p i
  have hret_mem : ∀ p : IndependenceRealization G U,
      (∀ i, 0 ≤ retractRaw p.1 i) ∧
      (∑ i : Fin n, retractRaw p.1 i) = 1 ∧
      (∀ i, i ∉ U₁ → retractRaw p.1 i = 0) ∧
      (∀ i j, G.Adj i j → retractRaw p.1 i = 0 ∨ retractRaw p.1 j = 0) := by
    intro p
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [retractRaw]
      split_ifs
      · exact add_nonneg (p.2.1 x) (Finset.sum_nonneg fun z _ => p.2.1 z)
      · exact le_rfl
      · exact p.2.1 i
    · have hsum_split : ∑ i : Fin n, retractRaw p.1 i =
          retractRaw p.1 x + ∑ i ∈ Finset.univ.erase x, retractRaw p.1 i :=
        (Finset.add_sum_erase Finset.univ (fun i => retractRaw p.1 i) (Finset.mem_univ x)).symm
      rw [hsum_split]
      have hrx : retractRaw p.1 x = p.1 x + ∑ z ∈ F, p.1 z := by simp [retractRaw]
      rw [hrx]
      have hF_sub_erase : F ⊆ Finset.univ.erase x := fun z hz =>
        Finset.mem_erase.mpr ⟨fun hzx => hxF (hzx ▸ hz), Finset.mem_univ z⟩
      have hsum_F : ∑ z ∈ F, p.1 z =
          ∑ i ∈ Finset.univ.erase x, if i ∈ F then p.1 i else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ]
        exact ⟨fun hi => ⟨⟨fun hix => hxF (hix ▸ hi), trivial⟩, hi⟩, fun h => h.2⟩
      have hsum_erase : ∑ i ∈ Finset.univ.erase x, retractRaw p.1 i =
          ∑ i ∈ Finset.univ.erase x, if i ∈ F then 0 else p.1 i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hix : i ≠ x := (Finset.mem_erase.mp hi).1
        simp [retractRaw, hix]
      rw [hsum_F, hsum_erase, add_assoc, ← Finset.sum_add_distrib]
      have hcombine : ∑ i ∈ Finset.univ.erase x,
            ((if i ∈ F then p.1 i else 0) + (if i ∈ F then 0 else p.1 i)) =
          ∑ i ∈ Finset.univ.erase x, p.1 i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hcombine, Finset.add_sum_erase Finset.univ p.1 (Finset.mem_univ x)]
      exact p.2.2.1
    · intro i hi
      dsimp only [retractRaw]
      by_cases hiF : i ∈ F
      · have hix : i ≠ x := fun h => hxF (h ▸ hiF)
        simp [hix, hiF]
      · have hiU : i ∉ U := by
          intro hU
          apply hi
          refine ⟨hU, ?_⟩
          simpa [F] using hiF
        have hix : i ≠ x := fun h => hiU (h ▸ hxU)
        simp [hix, hiF, p.2.2.2.1 i hiU]
    · intro i j hadj
      by_cases hiF : i ∈ F
      · left
        have hix : i ≠ x := fun h => hxF (h ▸ hiF)
        simp [retractRaw, hix, hiF]
      · by_cases hjF : j ∈ F
        · right
          have hjx : j ≠ x := fun h => hxF (h ▸ hjF)
          simp [retractRaw, hjx, hjF]
        · by_cases hix : i = x
          · subst i
            by_cases hjU : j ∈ U
            · have hjy : j = y := hx_uniq j hjU hadj
              subst j
              by_cases hpy : p.1 y = 0
              · right; simp [retractRaw, hxy.ne.symm, hyF, hpy]
              · left
                have hpx : p.1 x = 0 := (p.2.2.2.2 x y hxy).resolve_right hpy
                have hpF : ∀ z ∈ F, p.1 z = 0 := fun z hz =>
                  (p.2.2.2.2 y z (hF_adj_y z hz)).resolve_left hpy
                simp [retractRaw, hpx, Finset.sum_eq_zero hpF]
            · right
              have hjx : j ≠ x := hadj.ne.symm
              simp [retractRaw, hjx, hjF, p.2.2.2.1 j hjU]
          · by_cases hjx : j = x
            · subst j
              by_cases hiU : i ∈ U
              · have hiy : i = y := hx_uniq i hiU hadj.symm
                subst i
                by_cases hpy : p.1 y = 0
                · left; simp [retractRaw, hxy.ne.symm, hyF, hpy]
                · right
                  have hpx : p.1 x = 0 := (p.2.2.2.2 x y hxy).resolve_right hpy
                  have hpF : ∀ z ∈ F, p.1 z = 0 := fun z hz =>
                    (p.2.2.2.2 y z (hF_adj_y z hz)).resolve_left hpy
                  simp [retractRaw, hpx, Finset.sum_eq_zero hpF]
              · left
                simp [retractRaw, hix, hiF, p.2.2.2.1 i hiU]
            · simp only [retractRaw, hix, hiF, hjx, hjF, ↓reduceIte]
              exact p.2.2.2.2 i j hadj
  let rMap : C(IndependenceRealization G U, IndependenceRealization G U₁) :=
    { toFun := fun p => ⟨retractRaw p.1, hret_mem p⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        dsimp only [retractRaw]
        by_cases hix : i = x
        · simp only [hix, ↓reduceIte]
          exact ((continuous_apply x).comp continuous_subtype_val).add
            (continuous_finsetSum F fun z _ => (continuous_apply z).comp continuous_subtype_val)
        · by_cases hiF : i ∈ F
          · simp only [hix, hiF, ↓reduceIte]
            exact continuous_const
          · simp only [hix, hiF, ↓reduceIte]
            exact (continuous_apply i).comp continuous_subtype_val }
  let inclMap : C(IndependenceRealization G U₁, IndependenceRealization G U) :=
    { toFun := fun q => ⟨q.1, q.2.1, q.2.2.1, fun i hi => q.2.2.2.1 i (fun h => hi (hU₁_sub h)),
        q.2.2.2.2⟩
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val _ }
  have hright_eq : rMap.comp inclMap = ContinuousMap.id _ := by
    ext q i
    change retractRaw q.1 i = q.1 i
    have hqF : ∀ z ∈ F, q.1 z = 0 := fun z hz =>
      q.2.2.2.1 z (fun h => h.2 (by simpa [F] using hz))
    dsimp only [retractRaw]
    by_cases hix : i = x
    · subst hix
      simp [Finset.sum_eq_zero hqF]
    · by_cases hiF : i ∈ F
      · simp [hix, hiF, hqF i hiF]
      · simp [hix, hiF]
  have hleft_hom : (inclMap.comp rMap).Homotopic (ContinuousMap.id _) := by
    refine ⟨{
      toFun := fun tp =>
        ⟨fun i => (1 - (tp.1 : ℝ)) * retractRaw tp.2.1 i + (tp.1 : ℝ) * tp.2.1 i, by
          have hr := hret_mem tp.2
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro i
            exact add_nonneg (mul_nonneg (sub_nonneg.mpr tp.1.2.2) (hr.1 i))
              (mul_nonneg tp.1.2.1 (tp.2.2.1 i))
          · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr.2.1, tp.2.2.2.1]
            ring
          · intro i hi
            dsimp only
            rw [hr.2.2.1 i (fun h => hi (hU₁_sub h)), tp.2.2.2.2.1 i hi]
            ring
          · intro i j hadj
            have hzero_of_ne_x : ∀ k : Fin n, k ≠ x → tp.2.1 k = 0 → retractRaw tp.2.1 k = 0 := by
              intro k hkx hpk
              dsimp only [retractRaw]
              split_ifs
              · exact absurd ‹k = x› hkx
              · rfl
              · exact hpk
            by_cases hix : i = x
            · subst i
              by_cases hjU : j ∈ U
              · have hjy : j = y := hx_uniq j hjU hadj
                subst j
                by_cases hpy : tp.2.1 y = 0
                · right
                  dsimp only
                  rw [hzero_of_ne_x y hxy.ne.symm hpy, hpy]
                  ring
                · left
                  dsimp only
                  have hpx : tp.2.1 x = 0 := (tp.2.2.2.2.2 x y hxy).resolve_right hpy
                  have hpF : ∀ z ∈ F, tp.2.1 z = 0 := fun z hz =>
                    (tp.2.2.2.2.2 y z (hF_adj_y z hz)).resolve_left hpy
                  have hrx0 : retractRaw tp.2.1 x = 0 := by
                    simp [retractRaw, hpx, Finset.sum_eq_zero hpF]
                  rw [hrx0, hpx]
                  ring
              · right
                dsimp only
                rw [hr.2.2.1 j (fun h => hjU (hU₁_sub h)), tp.2.2.2.2.1 j hjU]
                ring
            · by_cases hjx : j = x
              · subst j
                by_cases hiU : i ∈ U
                · have hiy : i = y := hx_uniq i hiU hadj.symm
                  subst i
                  by_cases hpy : tp.2.1 y = 0
                  · left
                    dsimp only
                    rw [hzero_of_ne_x y hxy.ne.symm hpy, hpy]
                    ring
                  · right
                    dsimp only
                    have hpx : tp.2.1 x = 0 := (tp.2.2.2.2.2 x y hxy).resolve_right hpy
                    have hpF : ∀ z ∈ F, tp.2.1 z = 0 := fun z hz =>
                      (tp.2.2.2.2.2 y z (hF_adj_y z hz)).resolve_left hpy
                    have hrx0 : retractRaw tp.2.1 x = 0 := by
                      simp [retractRaw, hpx, Finset.sum_eq_zero hpF]
                    rw [hrx0, hpx]
                    ring
                · left
                  dsimp only
                  rw [hr.2.2.1 i (fun h => hiU (hU₁_sub h)), tp.2.2.2.2.1 i hiU]
                  ring
              · rcases tp.2.2.2.2.2 i j hadj with hpi | hpj
                · left
                  dsimp only
                  rw [hzero_of_ne_x i hix hpi, hpi]
                  ring
                · right
                  dsimp only
                  rw [hzero_of_ne_x j hjx hpj, hpj]
                  ring⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        have ht : Continuous (fun tp : I × IndependenceRealization G U => (tp.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hp : Continuous (fun tp : I × IndependenceRealization G U => tp.2.1 i) :=
          (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
        have hret : Continuous (fun tp : I × IndependenceRealization G U => retractRaw tp.2.1 i) :=
          (continuous_apply i).comp
            (continuous_subtype_val.comp (rMap.continuous.comp continuous_snd))
        exact ((continuous_const.sub ht).mul hret).add (ht.mul hp)
      map_zero_left := fun p => by
        apply Subtype.ext
        funext i
        simp [inclMap, rMap]
      map_one_left := fun p => by
        apply Subtype.ext
        funext i
        simp
    }⟩
  exact ⟨{
    toFun := rMap
    invFun := inclMap
    left_inv := hleft_hom
    right_inv := by rw [hright_eq]
  }⟩

/-! ### Section 4: Suspension coordinates on `insert x (insert y U')` -/

private lemma sVal_props {n : ℕ} {G : SimpleGraph (Fin n)} {U' : Set (Fin n)}
    {x y : Fin n} (hxy : G.Adj x y) (hxU' : x ∉ U') (hyU' : y ∉ U')
    (p : IndependenceRealization G (insert x (insert y U'))) :
    max (p.1 x - p.1 y) 0 = p.1 x ∧
    max (-(p.1 x - p.1 y)) 0 = p.1 y ∧
    |p.1 x - p.1 y| = p.1 x + p.1 y ∧
    |p.1 x - p.1 y| ≤ 1 ∧
    1 - |p.1 x - p.1 y| = ∑ w ∈ U'.toFinset, p.1 w ∧
    0 ≤ 1 - |p.1 x - p.1 y| := by
  have hne : x ≠ y := hxy.ne
  have hpx : 0 ≤ p.1 x := p.2.1 x
  have hpy : 0 ≤ p.1 y := p.2.1 y
  have hzero : p.1 x = 0 ∨ p.1 y = 0 := p.2.2.2.2 x y hxy
  have hmax1 : max (p.1 x - p.1 y) 0 = p.1 x := by
    rcases hzero with hx0 | hy0
    · rw [hx0, zero_sub, max_eq_right (neg_nonpos.mpr hpy)]
    · rw [hy0, sub_zero, max_eq_left hpx]
  have hmax2 : max (-(p.1 x - p.1 y)) 0 = p.1 y := by
    rcases hzero with hx0 | hy0
    · rw [hx0, zero_sub, neg_neg, max_eq_left hpy]
    · rw [hy0, sub_zero, max_eq_right (neg_nonpos.mpr hpx)]
  have habs : |p.1 x - p.1 y| = p.1 x + p.1 y := by
    rcases hzero with hx0 | hy0
    · rw [hx0, zero_sub, abs_neg, abs_of_nonneg hpy, zero_add]
    · rw [hy0, sub_zero, abs_of_nonneg hpx, add_zero]
  have hsum_all : ∑ i : Fin n, p.1 i = p.1 x + p.1 y + ∑ w ∈ U'.toFinset, p.1 w := by
    have hsub : ∑ i : Fin n, p.1 i =
        ∑ i ∈ insert x (insert y U'.toFinset), p.1 i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      apply p.2.2.2.1 i
      simpa using hi
    rw [hsub, Finset.sum_insert (by simp [hne, hxU']), Finset.sum_insert (by simp [hyU'])]
    ring
  have hsum_nonneg : 0 ≤ ∑ w ∈ U'.toFinset, p.1 w :=
    Finset.sum_nonneg fun w _ => p.2.1 w
  have ht : 1 - |p.1 x - p.1 y| = ∑ w ∈ U'.toFinset, p.1 w := by
    linarith [p.2.2.1, hsum_all, habs]
  refine ⟨hmax1, hmax2, habs, by linarith, ht, by linarith⟩

private lemma suspVec_mem {n : ℕ} (G : SimpleGraph (Fin n)) (U' : Set (Fin n))
    (x y : Fin n) (hxy : G.Adj x y) (hxU' : x ∉ U') (hyU' : y ∉ U')
    (hx_no : ∀ w ∈ U', ¬ G.Adj x w) (hy_no : ∀ w ∈ U', ¬ G.Adj y w)
    (s : ℝ) (hs : |s| ≤ 1) (q : IndependenceRealization G U') :
    let v : Fin n → ℝ := fun i =>
      (if i = x then max s 0 else 0) +
      (if i = y then max (-s) 0 else 0) +
      (1 - |s|) * q.1 i
    (∀ i, 0 ≤ v i) ∧
    (∑ i : Fin n, v i) = 1 ∧
    (∀ i, i ∉ insert x (insert y U') → v i = 0) ∧
    (∀ i j, G.Adj i j → v i = 0 ∨ v j = 0) := by
  have hne : x ≠ y := hxy.ne
  have ht_nn : 0 ≤ 1 - |s| := sub_nonneg.mpr hs
  have hqx : q.1 x = 0 := q.2.2.2.1 x hxU'
  have hqy : q.1 y = 0 := q.2.2.2.1 y hyU'
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have h1 : 0 ≤ (if i = x then max s 0 else 0) := by
      split_ifs
      · exact le_max_right s 0
      · exact le_rfl
    have h2 : 0 ≤ (if i = y then max (-s) 0 else 0) := by
      split_ifs
      · exact le_max_right (-s) 0
      · exact le_rfl
    have h3 : 0 ≤ (1 - |s|) * q.1 i := mul_nonneg ht_nn (q.2.1 i)
    linarith
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ← Finset.mul_sum, q.2.2.1]
    simp only [Finset.mem_univ, ↓reduceIte, mul_one]
    rcases le_total s 0 with hs0 | hs0
    · rw [max_eq_right hs0, max_eq_left (neg_nonneg.mpr hs0), abs_of_nonpos hs0]
      ring
    · rw [max_eq_left hs0, max_eq_right (neg_nonpos.mpr hs0), abs_of_nonneg hs0]
      ring
  · intro i hi
    simp only [Set.mem_insert_iff, not_or] at hi
    rw [if_neg hi.1, if_neg hi.2.1, q.2.2.2.1 i hi.2.2]
    ring
  · intro i j hadj
    by_cases hi : i ∈ insert x (insert y U')
    · by_cases hj : j ∈ insert x (insert y U')
      · rcases hi with rfl | rfl | hiU'
        · rcases hj with rfl | rfl | hjU'
          · exact absurd rfl hadj.ne
          · rcases le_total s 0 with hs0 | hs0
            · left
              simp [hne, hqx, max_eq_right hs0]
            · right
              simp [hne.symm, hqy, max_eq_right (neg_nonpos.mpr hs0)]
          · exact absurd hadj (hx_no j hjU')
        · rcases hj with rfl | rfl | hjU'
          · rcases le_total s 0 with hs0 | hs0
            · right
              simp [hne, hqx, max_eq_right hs0]
            · left
              simp [hne.symm, hqy, max_eq_right (neg_nonpos.mpr hs0)]
          · exact absurd rfl hadj.ne
          · exact absurd hadj (hy_no j hjU')
        · rcases hj with rfl | rfl | hjU'
          · exact absurd hadj.symm (hx_no i hiU')
          · exact absurd hadj.symm (hy_no i hiU')
          · have hix : i ≠ x := fun h => hxU' (h ▸ hiU')
            have hiy : i ≠ y := fun h => hyU' (h ▸ hiU')
            have hjx : j ≠ x := fun h => hxU' (h ▸ hjU')
            have hjy : j ≠ y := fun h => hyU' (h ▸ hjU')
            rcases q.2.2.2.2 i j hadj with hqi | hqj
            · left; simp [hix, hiy, hqi]
            · right; simp [hjx, hjy, hqj]
      · right
        simp only [Set.mem_insert_iff, not_or] at hj
        rw [if_neg hj.1, if_neg hj.2.1, q.2.2.2.1 j hj.2.2]
        ring
    · left
      simp only [Set.mem_insert_iff, not_or] at hi
      rw [if_neg hi.1, if_neg hi.2.1, q.2.2.2.1 i hi.2.2]
      ring

private noncomputable def suspVec {n : ℕ} {G : SimpleGraph (Fin n)} {U' : Set (Fin n)}
    {x y : Fin n} (hxy : G.Adj x y) (hxU' : x ∉ U') (hyU' : y ∉ U')
    (hx_no : ∀ w ∈ U', ¬ G.Adj x w) (hy_no : ∀ w ∈ U', ¬ G.Adj y w)
    (s : ℝ) (hs : |s| ≤ 1) (q : IndependenceRealization G U') :
    IndependenceRealization G (insert x (insert y U')) :=
  ⟨fun i =>
    (if i = x then max s 0 else 0) +
    (if i = y then max (-s) 0 else 0) +
    (1 - |s|) * q.1 i,
    suspVec_mem G U' x y hxy hxU' hyU' hx_no hy_no s hs q⟩

private lemma suspVec_sVal {n : ℕ} {G : SimpleGraph (Fin n)} {U' : Set (Fin n)}
    {x y : Fin n} (hxy : G.Adj x y) (hxU' : x ∉ U') (hyU' : y ∉ U')
    (hx_no : ∀ w ∈ U', ¬ G.Adj x w) (hy_no : ∀ w ∈ U', ¬ G.Adj y w)
    (s : ℝ) (hs : |s| ≤ 1) (q : IndependenceRealization G U') :
    (suspVec hxy hxU' hyU' hx_no hy_no s hs q).1 x -
    (suspVec hxy hxU' hyU' hx_no hy_no s hs q).1 y = s := by
  have hne : x ≠ y := hxy.ne
  have hqx : q.1 x = 0 := q.2.2.2.1 x hxU'
  have hqy : q.1 y = 0 := q.2.2.2.1 y hyU'
  simp only [suspVec, hne, hne.symm, hqx, hqy, ↓reduceIte, mul_zero, add_zero, zero_add]
  rcases le_total s 0 with hs0 | hs0
  · rw [max_eq_right hs0, max_eq_left (neg_nonneg.mpr hs0)]
    ring
  · rw [max_eq_left hs0, max_eq_right (neg_nonpos.mpr hs0)]
    ring

private lemma suspVec_of_abs_eq_one {n : ℕ} {G : SimpleGraph (Fin n)} {U' : Set (Fin n)}
    {x y : Fin n} (hxy : G.Adj x y) (hxU' : x ∉ U') (hyU' : y ∉ U')
    (hx_no : ∀ w ∈ U', ¬ G.Adj x w) (hy_no : ∀ w ∈ U', ¬ G.Adj y w)
    (s : ℝ) (hs : |s| ≤ 1) (hs1 : |s| = 1) (q₁ q₂ : IndependenceRealization G U') :
    suspVec hxy hxU' hyU' hx_no hy_no s hs q₁ = suspVec hxy hxU' hyU' hx_no hy_no s hs q₂ := by
  apply Subtype.ext
  funext i
  simp [suspVec, hs1]

private noncomputable def qTot {n : ℕ} {G : SimpleGraph (Fin n)} {U' : Set (Fin n)}
    {x y : Fin n} (hxy : G.Adj x y) (hxU' : x ∉ U') (hyU' : y ∉ U')
    (q₀ : IndependenceRealization G U')
    (p : IndependenceRealization G (insert x (insert y U'))) :
    IndependenceRealization G U' :=
  if h : 0 < 1 - |p.1 x - p.1 y| then
    ⟨fun i => if i ∈ U' then p.1 i / (1 - |p.1 x - p.1 y|) else 0, by
      have hp := sVal_props hxy hxU' hyU' p
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs
        · exact div_nonneg (p.2.1 i) h.le
        · exact le_rfl
      · have hsum : ∑ i : Fin n, (if i ∈ U' then p.1 i / (1 - |p.1 x - p.1 y|) else 0) =
            ∑ w ∈ U'.toFinset, p.1 w / (1 - |p.1 x - p.1 y|) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext i
          simp
        rw [hsum, ← Finset.sum_div, ← hp.2.2.2.2.1]
        exact div_self h.ne'
      · intro i hi
        simp [hi]
      · intro i j hadj
        rcases p.2.2.2.2 i j hadj with hpi | hpj
        · left; simp [hpi]
        · right; simp [hpj]⟩
  else q₀

private lemma suspVec_qTot {n : ℕ} {G : SimpleGraph (Fin n)} {U' : Set (Fin n)}
    {x y : Fin n} (hxy : G.Adj x y) (hxU' : x ∉ U') (hyU' : y ∉ U')
    (hx_no : ∀ w ∈ U', ¬ G.Adj x w) (hy_no : ∀ w ∈ U', ¬ G.Adj y w)
    (q₀ : IndependenceRealization G U')
    (p : IndependenceRealization G (insert x (insert y U'))) :
    suspVec hxy hxU' hyU' hx_no hy_no (p.1 x - p.1 y)
      (sVal_props hxy hxU' hyU' p).2.2.2.1 (qTot hxy hxU' hyU' q₀ p) = p := by
  have hp := sVal_props hxy hxU' hyU' p
  have hne : x ≠ y := hxy.ne
  apply Subtype.ext
  funext i
  dsimp only [suspVec]
  rw [hp.1, hp.2.1]
  by_cases ht : 0 < 1 - |p.1 x - p.1 y|
  · simp only [qTot, dif_pos ht]
    by_cases hix : i = x
    · subst hix; simp [hne, hxU']
    · by_cases hiy : i = y
      · subst hiy; simp [hne.symm, hyU']
      · by_cases hiU' : i ∈ U'
        · simp only [hix, hiy, hiU', ↓reduceIte, zero_add]
          exact mul_div_cancel₀ (p.1 i) ht.ne'
        · simp only [hix, hiy, hiU', ↓reduceIte, zero_add, mul_zero]
          exact (p.2.2.2.1 i (by simp [hix, hiy, hiU'])).symm
  · have ht0 : 1 - |p.1 x - p.1 y| = 0 := le_antisymm (not_lt.mp ht) hp.2.2.2.2.2
    have hsum0 : ∑ w ∈ U'.toFinset, p.1 w = 0 := by linarith [hp.2.2.2.2.1, ht0]
    rw [ht0, zero_mul, add_zero]
    by_cases hix : i = x
    · subst hix; simp [hne]
    · by_cases hiy : i = y
      · subst hiy; simp [hne.symm]
      · simp only [hix, hiy, ↓reduceIte, add_zero]
        by_cases hiU' : i ∈ U'
        · have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => p.2.1 w)).mp hsum0
          exact (hall0 i (Set.mem_toFinset.mpr hiU')).symm
        · exact (p.2.2.2.1 i (by simp [hix, hiy, hiU'])).symm

private lemma qTot_suspVec {n : ℕ} {G : SimpleGraph (Fin n)} {U' : Set (Fin n)}
    {x y : Fin n} (hxy : G.Adj x y) (hxU' : x ∉ U') (hyU' : y ∉ U')
    (hx_no : ∀ w ∈ U', ¬ G.Adj x w) (hy_no : ∀ w ∈ U', ¬ G.Adj y w)
    (q₀ : IndependenceRealization G U')
    (s : ℝ) (hs : |s| ≤ 1) (ht : 0 < 1 - |s|) (q : IndependenceRealization G U') :
    qTot hxy hxU' hyU' q₀ (suspVec hxy hxU' hyU' hx_no hy_no s hs q) = q := by
  have hs_eq := suspVec_sVal hxy hxU' hyU' hx_no hy_no s hs q
  apply Subtype.ext
  funext i
  simp only [qTot, hs_eq, dif_pos ht]
  by_cases hiU' : i ∈ U'
  · have hix : i ≠ x := fun h => hxU' (h ▸ hiU')
    have hiy : i ≠ y := fun h => hyU' (h ▸ hiU')
    simp only [suspVec, hiU', hix, hiy, ↓reduceIte, zero_add]
    exact mul_div_cancel_left₀ (q.1 i) ht.ne'
  · simp only [hiU', ↓reduceIte]
    exact (q.2.2.2.1 i hiU').symm

private lemma continuousAt_qTot {n : ℕ} {G : SimpleGraph (Fin n)} {U' : Set (Fin n)}
    {x y : Fin n} (hxy : G.Adj x y) (hxU' : x ∉ U') (hyU' : y ∉ U')
    (q₀ : IndependenceRealization G U')
    {p₀ : IndependenceRealization G (insert x (insert y U'))}
    (ht₀ : 0 < 1 - |p₀.1 x - p₀.1 y|) :
    ContinuousAt (qTot hxy hxU' hyU' q₀) p₀ := by
  have ht_cont : Continuous (fun p : IndependenceRealization G (insert x (insert y U')) =>
      1 - |p.1 x - p.1 y|) :=
    continuous_const.sub
      ((((continuous_apply x).comp continuous_subtype_val).sub
        ((continuous_apply y).comp continuous_subtype_val)).abs)
  have hopen : IsOpen {p : IndependenceRealization G (insert x (insert y U')) |
      0 < 1 - |p.1 x - p.1 y|} :=
    isOpen_lt continuous_const ht_cont
  have hnhds : {p : IndependenceRealization G (insert x (insert y U')) |
      0 < 1 - |p.1 x - p.1 y|} ∈ nhds p₀ :=
    hopen.mem_nhds ht₀
  have hind : Topology.IsInducing (Subtype.val : IndependenceRealization G U' → Fin n → ℝ) := ⟨rfl⟩
  rw [hind.continuousAt_iff]
  have hraw : ContinuousAt (fun p : IndependenceRealization G (insert x (insert y U')) =>
      fun i : Fin n => if i ∈ U' then p.1 i / (1 - |p.1 x - p.1 y|) else 0) p₀ := by
    rw [continuousAt_pi]
    intro i
    by_cases hiU' : i ∈ U'
    · simp only [hiU', ↓reduceIte]
      exact ((continuous_apply i).comp continuous_subtype_val).continuousAt.div
        ht_cont.continuousAt ht₀.ne'
    · simp only [hiU', ↓reduceIte]
      exact continuousAt_const
  refine hraw.congr ?_
  filter_upwards [hnhds] with p hp
  change (fun i => if i ∈ U' then p.1 i / (1 - |p.1 x - p.1 y|) else 0) =
    (qTot hxy hxU' hyU' q₀ p).1
  rw [qTot, dif_pos hp]

/-! ### Section 5: Sphere coordinates `snocVec`, `initVec`, `lastCoord`, `vTot` -/

private noncomputable def snocVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc v.ofLp s)

private noncomputable def initVec {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d => z.ofLp i.castSucc)

private def lastCoord {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  z.ofLp (Fin.last d)

private lemma norm_sq_snocVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ‖snocVec v s‖ ^ 2 = ‖v‖ ^ 2 + s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [snocVec]
  · simp [snocVec]

private lemma snocVec_initVec_lastCoord {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    snocVec (initVec z) (lastCoord z) = z := by
  apply PiLp.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [snocVec, lastCoord]
  · simp [snocVec, initVec]

private lemma initVec_snocVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    initVec (snocVec v s) = v := by
  apply PiLp.ext
  intro i
  simp [initVec, snocVec]

private lemma lastCoord_snocVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    lastCoord (snocVec v s) = s := by
  simp [lastCoord, snocVec]

private lemma continuous_snocVec {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ => snocVec p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using continuous_snd
  · simp only [Fin.snoc_castSucc]
    have hof : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ => p.1.ofLp) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).comp continuous_fst
    exact (continuous_apply j).comp hof

private lemma continuous_initVec {d : ℕ} :
    Continuous (initVec (d := d)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp (continuous_pi fun j => ?_)
  exact (continuous_apply j.castSucc).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (d + 1) => ℝ))

private lemma continuous_lastCoord {d : ℕ} :
    Continuous (lastCoord (d := d)) :=
  (continuous_apply (Fin.last d)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (d + 1) => ℝ))

private lemma sphereIn_succ_props {d : ℕ} (z : SphereIn (d + 1)) :
    ‖initVec z.1‖ ^ 2 + (lastCoord z.1) ^ 2 = 1 ∧
    |lastCoord z.1| ≤ 1 ∧
    ‖initVec z.1‖ = Real.sqrt (1 - (lastCoord z.1) ^ 2) := by
  have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hsq : ‖initVec z.1‖ ^ 2 + (lastCoord z.1) ^ 2 = 1 := by
    have h := norm_sq_snocVec (initVec z.1) (lastCoord z.1)
    rw [snocVec_initVec_lastCoord, hz, one_pow] at h
    exact h.symm
  have habs : |lastCoord z.1| ≤ 1 := by
    have hle : (lastCoord z.1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖initVec z.1‖]
    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  have hsqrt : ‖initVec z.1‖ = Real.sqrt (1 - (lastCoord z.1) ^ 2) := by
    have h1 : 1 - (lastCoord z.1) ^ 2 = ‖initVec z.1‖ ^ 2 := by linarith
    rw [h1, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨hsq, habs, hsqrt⟩

private lemma snocVec_sphere_mem {d : ℕ} (v : SphereIn d) (s : ℝ) (hs : |s| ≤ 1) :
    snocVec (Real.sqrt (1 - s ^ 2) • v.1) s ∈ SphereIn (d + 1) := by
  rw [mem_sphere_zero_iff_norm]
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hs2 : 0 ≤ 1 - s ^ 2 := by
    have h := abs_le.mp hs
    nlinarith
  have hsq : ‖snocVec (Real.sqrt (1 - s ^ 2) • v.1) s‖ ^ 2 = 1 := by
    rw [norm_sq_snocVec, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hv, mul_one,
      Real.sq_sqrt hs2]
    ring
  nlinarith [norm_nonneg (snocVec (Real.sqrt (1 - s ^ 2) • v.1) s)]

private noncomputable def vTot {d : ℕ} (v₀ : SphereIn d) (z : SphereIn (d + 1)) : SphereIn d :=
  if h : 0 < ‖initVec z.1‖ then
    ⟨‖initVec z.1‖⁻¹ • initVec z.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ h.ne'⟩
  else v₀

private lemma sqrt_smul_vTot {d : ℕ} (v₀ : SphereIn d) (z : SphereIn (d + 1)) :
    Real.sqrt (1 - (lastCoord z.1) ^ 2) • (vTot v₀ z).1 = initVec z.1 := by
  have hz := sphereIn_succ_props z
  rw [← hz.2.2]
  by_cases h : 0 < ‖initVec z.1‖
  · simp only [vTot, dif_pos h, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
  · have h0 : ‖initVec z.1‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    rw [h0, zero_smul, (norm_eq_zero.mp h0).symm]

private lemma vTot_snocVec {d : ℕ} (v₀ : SphereIn d) (v : SphereIn d)
    (s : ℝ) (hs : |s| ≤ 1) (ht : 0 < 1 - |s|) :
    vTot v₀ ⟨snocVec (Real.sqrt (1 - s ^ 2) • v.1) s, snocVec_sphere_mem v s hs⟩ = v := by
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hs2_pos : 0 < 1 - s ^ 2 := by
    have h := abs_le.mp hs
    have h1 : |s| < 1 := by linarith
    have h2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
    nlinarith [abs_nonneg s]
  have hsqrt_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hs2_pos
  have hnorm : ‖initVec (snocVec (Real.sqrt (1 - s ^ 2) • v.1) s)‖ = Real.sqrt (1 - s ^ 2) := by
    rw [initVec_snocVec, norm_smul, Real.norm_of_nonneg hsqrt_pos.le, hv, mul_one]
  apply Subtype.ext
  have hpos : 0 < ‖initVec (snocVec (Real.sqrt (1 - s ^ 2) • v.1) s)‖ := by
    rw [hnorm]; exact hsqrt_pos
  rw [vTot, dif_pos hpos]
  dsimp only
  rw [hnorm, initVec_snocVec, smul_smul, inv_mul_cancel₀ hsqrt_pos.ne', one_smul]

private lemma continuousAt_vTot {d : ℕ} (v₀ : SphereIn d) {z₀ : SphereIn (d + 1)}
    (hpos : 0 < ‖initVec z₀.1‖) : ContinuousAt (vTot v₀) z₀ := by
  have hinit_cont : Continuous (fun z : SphereIn (d + 1) => initVec z.1) :=
    continuous_initVec.comp continuous_subtype_val
  have hopen : IsOpen {z : SphereIn (d + 1) | 0 < ‖initVec z.1‖} :=
    isOpen_lt continuous_const hinit_cont.norm
  have hnhds : {z : SphereIn (d + 1) | 0 < ‖initVec z.1‖} ∈ nhds z₀ :=
    hopen.mem_nhds hpos
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  have hraw : ContinuousAt (fun z : SphereIn (d + 1) => ‖initVec z.1‖⁻¹ • initVec z.1) z₀ :=
    (hinit_cont.norm.continuousAt.inv₀ hpos.ne').smul hinit_cont.continuousAt
  refine hraw.congr ?_
  filter_upwards [hnhds] with z hz
  change ‖initVec z.1‖⁻¹ • initVec z.1 = (vTot v₀ z).1
  rw [vTot, dif_pos hz]

/-! ### Section 6: Suspension equivalences (Cases 2a, 2b, 2c) -/

private lemma suspension_of_isEmpty {n : ℕ} (G : SimpleGraph (Fin n)) (U' : Set (Fin n))
    (x y : Fin n) (hxy : G.Adj x y) (hxU' : x ∉ U') (hyU' : y ∉ U')
    (hempty : IsEmpty (IndependenceRealization G U')) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (IndependenceRealization G (insert x (insert y U'))) (SphereIn 1)) := by
  have hsupp_xy : ∀ p : IndependenceRealization G (insert x (insert y U')),
      ∀ i : Fin n, i ∉ ({x, y} : Set (Fin n)) → p.1 i = 0 := by
    intro p i hi
    have hp := sVal_props hxy hxU' hyU' p
    by_cases ht : 0 < 1 - |p.1 x - p.1 y|
    · exfalso
      have hq_mem : IndependenceRealization G U' := by
        refine ⟨fun j => if j ∈ U' then p.1 j / (1 - |p.1 x - p.1 y|) else 0, ?_, ?_, ?_, ?_⟩
        · intro j
          dsimp only
          split_ifs
          · exact div_nonneg (p.2.1 j) ht.le
          · exact le_rfl
        · have hsum : ∑ j : Fin n, (if j ∈ U' then p.1 j / (1 - |p.1 x - p.1 y|) else 0) =
              ∑ w ∈ U'.toFinset, p.1 w / (1 - |p.1 x - p.1 y|) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j
            simp
          rw [hsum, ← Finset.sum_div, ← hp.2.2.2.2.1]
          exact div_self ht.ne'
        · intro j hj; simp [hj]
        · intro j k hadj
          rcases p.2.2.2.2 j k hadj with hpj | hpk
          · left; simp [hpj]
          · right; simp [hpk]
      exact hempty.false hq_mem
    · have ht0 : 1 - |p.1 x - p.1 y| = 0 := le_antisymm (not_lt.mp ht) hp.2.2.2.2.2
      have hsum0 : ∑ w ∈ U'.toFinset, p.1 w = 0 := by linarith [hp.2.2.2.2.1, ht0]
      by_cases hiU' : i ∈ U'
      · exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => p.2.1 w)).mp hsum0 i
          (Set.mem_toFinset.mpr hiU')
      · apply p.2.2.2.1 i
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi ⊢
        exact ⟨hi.1, hi.2, hiU'⟩
  let hHomeo : IndependenceRealization G (insert x (insert y U')) ≃ₜ
      IndependenceRealization G ({x, y} : Set (Fin n)) :=
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, hsupp_xy p, p.2.2.2.2⟩
      invFun := fun q => ⟨q.1, q.2.1, q.2.2.1, fun i hi =>
        q.2.2.2.1 i (fun h => hi (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
          rcases h with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl))), q.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
      continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }
  obtain ⟨e⟩ := homotopyEquiv_sphereIn_one_of_edge G x y hxy
  exact ⟨hHomeo.toHomotopyEquiv.trans e⟩

private lemma suspension_of_contractible {n : ℕ} (G : SimpleGraph (Fin n)) (U' : Set (Fin n))
    (x y : Fin n) (hxy : G.Adj x y) (hxU' : x ∉ U') (hyU' : y ∉ U')
    (hx_no : ∀ w ∈ U', ¬ G.Adj x w) (hy_no : ∀ w ∈ U', ¬ G.Adj y w)
    (hcontr : ContractibleSpace (IndependenceRealization G U')) :
    ContractibleSpace (IndependenceRealization G (insert x (insert y U'))) := by
  have hnull := (contractible_iff_id_nullhomotopic (IndependenceRealization G U')).mp hcontr
  rcases hnull with ⟨q₀, ⟨C⟩⟩
  let U₁ : Set (Fin n) := insert x (insert y U')
  have hs_cont : Continuous (fun p : IndependenceRealization G U₁ => p.1 x - p.1 y) :=
    ((continuous_apply x).comp continuous_subtype_val).sub
      ((continuous_apply y).comp continuous_subtype_val)
  have ht_cont : Continuous (fun p : IndependenceRealization G U₁ => 1 - |p.1 x - p.1 y|) :=
    continuous_const.sub hs_cont.abs
  let midMap : C(IndependenceRealization G U₁, IndependenceRealization G U₁) :=
    { toFun := fun p => suspVec hxy hxU' hyU' hx_no hy_no (p.1 x - p.1 y)
        (sVal_props hxy hxU' hyU' p).2.2.2.1 q₀
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        have h1 : Continuous (fun p : IndependenceRealization G U₁ =>
            if i = x then max (p.1 x - p.1 y) 0 else 0) := by
          by_cases hix : i = x
          · simp only [hix, ↓reduceIte]; exact hs_cont.max continuous_const
          · simp only [hix, ↓reduceIte]; exact continuous_const
        have h2 : Continuous (fun p : IndependenceRealization G U₁ =>
            if i = y then max (-(p.1 x - p.1 y)) 0 else 0) := by
          by_cases hiy : i = y
          · simp only [hiy, ↓reduceIte]; exact hs_cont.neg.max continuous_const
          · simp only [hiy, ↓reduceIte]; exact continuous_const
        exact (h1.add h2).add (ht_cont.mul continuous_const) }
  have hF1 : (ContinuousMap.id (IndependenceRealization G U₁)).Homotopic midMap := by
    refine ⟨{
      toFun := fun up =>
        suspVec hxy hxU' hyU' hx_no hy_no (up.2.1 x - up.2.1 y)
          (sVal_props hxy hxU' hyU' up.2).2.2.2.1 (C (up.1, qTot hxy hxU' hyU' q₀ up.2))
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        have hs2 : Continuous (fun up : I × IndependenceRealization G U₁ =>
            up.2.1 x - up.2.1 y) := hs_cont.comp continuous_snd
        have ht2 : Continuous (fun up : I × IndependenceRealization G U₁ =>
            1 - |up.2.1 x - up.2.1 y|) := ht_cont.comp continuous_snd
        have h1 : Continuous (fun up : I × IndependenceRealization G U₁ =>
            if i = x then max (up.2.1 x - up.2.1 y) 0 else 0) := by
          by_cases hix : i = x
          · simp only [hix, ↓reduceIte]; exact hs2.max continuous_const
          · simp only [hix, ↓reduceIte]; exact continuous_const
        have h2 : Continuous (fun up : I × IndependenceRealization G U₁ =>
            if i = y then max (-(up.2.1 x - up.2.1 y)) 0 else 0) := by
          by_cases hiy : i = y
          · simp only [hiy, ↓reduceIte]; exact hs2.neg.max continuous_const
          · simp only [hiy, ↓reduceIte]; exact continuous_const
        refine (h1.add h2).add ?_
        rw [continuous_iff_continuousAt]
        intro ⟨u₀, p₀⟩
        by_cases ht₀ : 0 < 1 - |p₀.1 x - p₀.1 y|
        · have hq_at : ContinuousAt (fun up : I × IndependenceRealization G U₁ =>
              (up.1, qTot hxy hxU' hyU' q₀ up.2)) (u₀, p₀) :=
            continuousAt_fst.prodMk
              (ContinuousAt.comp (g := qTot hxy hxU' hyU' q₀) (f := Prod.snd)
                (continuousAt_qTot hxy hxU' hyU' q₀ ht₀) continuousAt_snd)
          have hC_at : ContinuousAt (fun up : I × IndependenceRealization G U₁ =>
              (C (up.1, qTot hxy hxU' hyU' q₀ up.2)).1 i) (u₀, p₀) :=
            ((continuous_apply i).comp (continuous_subtype_val.comp C.continuous)).continuousAt.comp
              hq_at
          exact ht2.continuousAt.mul hC_at
        · have ht_zero : 1 - |p₀.1 x - p₀.1 y| = 0 :=
            le_antisymm (not_lt.mp ht₀) (sVal_props hxy hxU' hyU' p₀).2.2.2.2.2
          exact continuousAt_mul_bounded_of_zero ht2.continuousAt ht_zero
            (fun up => coord_abs_le_one (C (up.1, qTot hxy hxU' hyU' q₀ up.2)) i)
      map_zero_left := fun p => by
        change suspVec hxy hxU' hyU' hx_no hy_no (p.1 x - p.1 y) _
          (C (0, qTot hxy hxU' hyU' q₀ p)) = p
        rw [C.apply_zero]
        exact suspVec_qTot hxy hxU' hyU' hx_no hy_no q₀ p
      map_one_left := fun p => by
        change suspVec hxy hxU' hyU' hx_no hy_no (p.1 x - p.1 y) _
          (C (1, qTot hxy hxU' hyU' q₀ p)) = midMap p
        rw [C.apply_one]
        rfl
    }⟩
  let q₀U₁ : IndependenceRealization G U₁ :=
    suspVec hxy hxU' hyU' hx_no hy_no 0 (by norm_num) q₀
  have hF2 : midMap.Homotopic (ContinuousMap.const (IndependenceRealization G U₁) q₀U₁) := by
    refine ⟨{
      toFun := fun up =>
        suspVec hxy hxU' hyU' hx_no hy_no ((1 - (up.1 : ℝ)) * (up.2.1 x - up.2.1 y))
          (by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr up.1.2.2)]
            have h1 : 1 - (up.1 : ℝ) ≤ 1 := by linarith [up.1.2.1]
            have h2 : |up.2.1 x - up.2.1 y| ≤ 1 := (sVal_props hxy hxU' hyU' up.2).2.2.2.1
            nlinarith [abs_nonneg (up.2.1 x - up.2.1 y)])
          q₀
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        have hlin : Continuous (fun up : I × IndependenceRealization G U₁ =>
            (1 - (up.1 : ℝ)) * (up.2.1 x - up.2.1 y)) :=
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (hs_cont.comp continuous_snd)
        have h1 : Continuous (fun up : I × IndependenceRealization G U₁ =>
            if i = x then max ((1 - (up.1 : ℝ)) * (up.2.1 x - up.2.1 y)) 0 else 0) := by
          by_cases hix : i = x
          · simp only [hix, ↓reduceIte]; exact hlin.max continuous_const
          · simp only [hix, ↓reduceIte]; exact continuous_const
        have h2 : Continuous (fun up : I × IndependenceRealization G U₁ =>
            if i = y then max (-((1 - (up.1 : ℝ)) * (up.2.1 x - up.2.1 y))) 0 else 0) := by
          by_cases hiy : i = y
          · simp only [hiy, ↓reduceIte]; exact hlin.neg.max continuous_const
          · simp only [hiy, ↓reduceIte]; exact continuous_const
        exact (h1.add h2).add ((continuous_const.sub hlin.abs).mul continuous_const)
      map_zero_left := fun p => by
        apply Subtype.ext
        funext i
        simp [suspVec, midMap]
      map_one_left := fun p => by
        apply Subtype.ext
        funext i
        simp [suspVec, q₀U₁]
    }⟩
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨q₀U₁, hF1.trans hF2⟩

private lemma suspension_of_sphere_succ {n d : ℕ} (G : SimpleGraph (Fin n)) (U' : Set (Fin n))
    (x y : Fin n) (hxy : G.Adj x y) (hxU' : x ∉ U') (hyU' : y ∉ U')
    (hx_no : ∀ w ∈ U', ¬ G.Adj x w) (hy_no : ∀ w ∈ U', ¬ G.Adj y w)
    (e : ContinuousMap.HomotopyEquiv (IndependenceRealization G U') (SphereIn (d + 1))) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (IndependenceRealization G (insert x (insert y U'))) (SphereIn (d + 2))) := by
  let U₁ : Set (Fin n) := insert x (insert y U')
  let v₀ : SphereIn (d + 1) :=
    ⟨WithLp.toLp 2 (fun i : Fin (d + 1) => if i = 0 then (1 : ℝ) else 0), by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖WithLp.toLp 2 (fun i : Fin (d + 1) => if i = 0 then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin (d + 1) => if i = 0 then (1 : ℝ) else 0))]⟩
  let q₀ : IndependenceRealization G U' := e.invFun v₀
  have hs_cont : Continuous (fun p : IndependenceRealization G U₁ => p.1 x - p.1 y) :=
    ((continuous_apply x).comp continuous_subtype_val).sub
      ((continuous_apply y).comp continuous_subtype_val)
  have ht_cont : Continuous (fun p : IndependenceRealization G U₁ => 1 - |p.1 x - p.1 y|) :=
    continuous_const.sub hs_cont.abs
  have hsqrt_p_cont : Continuous (fun p : IndependenceRealization G U₁ =>
      Real.sqrt (1 - (p.1 x - p.1 y) ^ 2)) :=
    (continuous_const.sub (hs_cont.pow 2)).sqrt
  have hlast_cont : Continuous (fun z : SphereIn (d + 2) => lastCoord z.1) :=
    continuous_lastCoord.comp continuous_subtype_val
  have hsqrt_z_cont : Continuous (fun z : SphereIn (d + 2) =>
      Real.sqrt (1 - (lastCoord z.1) ^ 2)) :=
    (continuous_const.sub (hlast_cont.pow 2)).sqrt
  let Φ : C(IndependenceRealization G U₁, SphereIn (d + 2)) :=
    { toFun := fun p =>
        ⟨snocVec (Real.sqrt (1 - (p.1 x - p.1 y) ^ 2) • (e.toFun (qTot hxy hxU' hyU' q₀ p)).1)
            (p.1 x - p.1 y),
          snocVec_sphere_mem (e.toFun (qTot hxy hxU' hyU' q₀ p)) (p.1 x - p.1 y)
            (sVal_props hxy hxU' hyU' p).2.2.2.1⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_snocVec.comp (Continuous.prodMk ?_ hs_cont)) _
        rw [continuous_iff_continuousAt]
        intro p₀
        by_cases ht₀ : 0 < 1 - |p₀.1 x - p₀.1 y|
        · have he_at : ContinuousAt (fun p : IndependenceRealization G U₁ =>
              (e.toFun (qTot hxy hxU' hyU' q₀ p)).1) p₀ :=
            (continuous_subtype_val.comp e.toFun.continuous).continuousAt.comp
              (continuousAt_qTot hxy hxU' hyU' q₀ ht₀)
          exact hsqrt_p_cont.continuousAt.smul he_at
        · have ht_zero : 1 - |p₀.1 x - p₀.1 y| = 0 :=
            le_antisymm (not_lt.mp ht₀) (sVal_props hxy hxU' hyU' p₀).2.2.2.2.2
          have hsq0 : Real.sqrt (1 - (p₀.1 x - p₀.1 y) ^ 2) = 0 := by
            have habs1 : |p₀.1 x - p₀.1 y| = 1 := by linarith
            have hs2 : (p₀.1 x - p₀.1 y) ^ 2 = 1 := by
              rw [← sq_abs, habs1, one_pow]
            simp [hs2]
          exact continuousAt_smul_unit_of_zero hsqrt_p_cont.continuousAt hsq0
            (fun p => mem_sphere_zero_iff_norm.mp (e.toFun (qTot hxy hxU' hyU' q₀ p)).2) }
  let Ψ : C(SphereIn (d + 2), IndependenceRealization G U₁) :=
    { toFun := fun z =>
        suspVec hxy hxU' hyU' hx_no hy_no (lastCoord z.1)
          (sphereIn_succ_props z).2.1 (e.invFun (vTot v₀ z))
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        have h1 : Continuous (fun z : SphereIn (d + 2) =>
            if i = x then max (lastCoord z.1) 0 else 0) := by
          by_cases hix : i = x
          · simp only [hix, ↓reduceIte]; exact hlast_cont.max continuous_const
          · simp only [hix, ↓reduceIte]; exact continuous_const
        have h2 : Continuous (fun z : SphereIn (d + 2) =>
            if i = y then max (-(lastCoord z.1)) 0 else 0) := by
          by_cases hiy : i = y
          · simp only [hiy, ↓reduceIte]; exact hlast_cont.neg.max continuous_const
          · simp only [hiy, ↓reduceIte]; exact continuous_const
        refine (h1.add h2).add ?_
        rw [continuous_iff_continuousAt]
        intro z₀
        by_cases hpos : 0 < ‖initVec z₀.1‖
        · have he_at : ContinuousAt (fun z : SphereIn (d + 2) =>
              (e.invFun (vTot v₀ z)).1 i) z₀ :=
            ((continuous_apply i).comp
              (continuous_subtype_val.comp e.invFun.continuous)).continuousAt.comp
              (continuousAt_vTot v₀ hpos)
          exact (continuous_const.sub hlast_cont.abs).continuousAt.mul he_at
        · have h0 : ‖initVec z₀.1‖ = 0 := le_antisymm (not_lt.mp hpos) (norm_nonneg _)
          have hsq := (sphereIn_succ_props z₀).1
          rw [h0, zero_pow two_ne_zero, zero_add] at hsq
          have habs1 : |lastCoord z₀.1| = 1 := by
            rw [← sq_abs] at hsq
            rcases sq_eq_one_iff.mp hsq with h | h
            · exact h
            · linarith [abs_nonneg (lastCoord z₀.1)]
          exact continuousAt_mul_bounded_of_zero
            (continuous_const.sub hlast_cont.abs).continuousAt (by linarith)
            (fun z => coord_abs_le_one (e.invFun (vTot v₀ z)) i) }
  rcases e.left_inv with ⟨HL⟩
  rcases e.right_inv with ⟨HR⟩
  have hleft : (Ψ.comp Φ).Homotopic (ContinuousMap.id (IndependenceRealization G U₁)) := by
    refine ⟨{
      toFun := fun up =>
        suspVec hxy hxU' hyU' hx_no hy_no (up.2.1 x - up.2.1 y)
          (sVal_props hxy hxU' hyU' up.2).2.2.2.1 (HL (up.1, qTot hxy hxU' hyU' q₀ up.2))
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        have hs2 : Continuous (fun up : I × IndependenceRealization G U₁ =>
            up.2.1 x - up.2.1 y) := hs_cont.comp continuous_snd
        have ht2 : Continuous (fun up : I × IndependenceRealization G U₁ =>
            1 - |up.2.1 x - up.2.1 y|) := ht_cont.comp continuous_snd
        have h1 : Continuous (fun up : I × IndependenceRealization G U₁ =>
            if i = x then max (up.2.1 x - up.2.1 y) 0 else 0) := by
          by_cases hix : i = x
          · simp only [hix, ↓reduceIte]; exact hs2.max continuous_const
          · simp only [hix, ↓reduceIte]; exact continuous_const
        have h2 : Continuous (fun up : I × IndependenceRealization G U₁ =>
            if i = y then max (-(up.2.1 x - up.2.1 y)) 0 else 0) := by
          by_cases hiy : i = y
          · simp only [hiy, ↓reduceIte]; exact hs2.neg.max continuous_const
          · simp only [hiy, ↓reduceIte]; exact continuous_const
        refine (h1.add h2).add ?_
        rw [continuous_iff_continuousAt]
        intro ⟨u₀, p₀⟩
        by_cases ht₀ : 0 < 1 - |p₀.1 x - p₀.1 y|
        · have hq_at : ContinuousAt (fun up : I × IndependenceRealization G U₁ =>
              (up.1, qTot hxy hxU' hyU' q₀ up.2)) (u₀, p₀) :=
            continuousAt_fst.prodMk
              (ContinuousAt.comp (g := qTot hxy hxU' hyU' q₀) (f := Prod.snd)
                (continuousAt_qTot hxy hxU' hyU' q₀ ht₀) continuousAt_snd)
          have hHL_at : ContinuousAt (fun up : I × IndependenceRealization G U₁ =>
              (HL (up.1, qTot hxy hxU' hyU' q₀ up.2)).1 i) (u₀, p₀) :=
            ((continuous_apply i).comp (continuous_subtype_val.comp HL.continuous)).continuousAt.comp
              hq_at
          exact ht2.continuousAt.mul hHL_at
        · have ht_zero : 1 - |p₀.1 x - p₀.1 y| = 0 :=
            le_antisymm (not_lt.mp ht₀) (sVal_props hxy hxU' hyU' p₀).2.2.2.2.2
          exact continuousAt_mul_bounded_of_zero ht2.continuousAt ht_zero
            (fun up => coord_abs_le_one (HL (up.1, qTot hxy hxU' hyU' q₀ up.2)) i)
      map_zero_left := fun p => by
        change suspVec hxy hxU' hyU' hx_no hy_no (p.1 x - p.1 y) _
            (HL (0, qTot hxy hxU' hyU' q₀ p)) = Ψ (Φ p)
        rw [HL.apply_zero]
        have hlast_eq : lastCoord (Φ p).1 = p.1 x - p.1 y := lastCoord_snocVec _ _
        by_cases ht : 0 < 1 - |p.1 x - p.1 y|
        · have hv_eq : vTot v₀ (Φ p) = e.toFun (qTot hxy hxU' hyU' q₀ p) :=
            vTot_snocVec v₀ (e.toFun (qTot hxy hxU' hyU' q₀ p))
              (p.1 x - p.1 y) (sVal_props hxy hxU' hyU' p).2.2.2.1 ht
          apply Subtype.ext
          funext i
          simp only [Ψ, ContinuousMap.coe_mk, suspVec, hlast_eq, hv_eq, ContinuousMap.comp_apply]
        · have ht0 : 1 - |p.1 x - p.1 y| = 0 :=
            le_antisymm (not_lt.mp ht) (sVal_props hxy hxU' hyU' p).2.2.2.2.2
          have habs1 : |p.1 x - p.1 y| = 1 := by linarith
          apply Subtype.ext
          funext i
          simp only [Ψ, ContinuousMap.coe_mk, suspVec, hlast_eq, habs1, sub_self, zero_mul, add_zero]
      map_one_left := fun p => by
        change suspVec hxy hxU' hyU' hx_no hy_no (p.1 x - p.1 y) _
            (HL (1, qTot hxy hxU' hyU' q₀ p)) = p
        rw [HL.apply_one]
        exact suspVec_qTot hxy hxU' hyU' hx_no hy_no q₀ p
    }⟩
  have hright : (Φ.comp Ψ).Homotopic (ContinuousMap.id (SphereIn (d + 2))) := by
    refine ⟨{
      toFun := fun uz =>
        ⟨snocVec (Real.sqrt (1 - (lastCoord uz.2.1) ^ 2) • (HR (uz.1, vTot v₀ uz.2)).1)
            (lastCoord uz.2.1),
          snocVec_sphere_mem (HR (uz.1, vTot v₀ uz.2)) (lastCoord uz.2.1)
            (sphereIn_succ_props uz.2).2.1⟩
      continuous_toFun := by
        refine Continuous.subtype_mk
          (continuous_snocVec.comp (Continuous.prodMk ?_ (hlast_cont.comp continuous_snd))) _
        rw [continuous_iff_continuousAt]
        intro ⟨u₀, z₀⟩
        by_cases hpos : 0 < ‖initVec z₀.1‖
        · have hv_at : ContinuousAt (fun uz : I × SphereIn (d + 2) =>
              (uz.1, vTot v₀ uz.2)) (u₀, z₀) :=
            continuousAt_fst.prodMk
              (ContinuousAt.comp (g := vTot v₀) (f := Prod.snd)
                (continuousAt_vTot v₀ hpos) continuousAt_snd)
          have hHR_at : ContinuousAt (fun uz : I × SphereIn (d + 2) =>
              (HR (uz.1, vTot v₀ uz.2)).1) (u₀, z₀) :=
            (continuous_subtype_val.comp HR.continuous).continuousAt.comp hv_at
          exact (hsqrt_z_cont.comp continuous_snd).continuousAt.smul hHR_at
        · have h0 : ‖initVec z₀.1‖ = 0 := le_antisymm (not_lt.mp hpos) (norm_nonneg _)
          have hsq0 : Real.sqrt (1 - (lastCoord z₀.1) ^ 2) = 0 := by
            rw [← (sphereIn_succ_props z₀).2.2, h0]
          exact continuousAt_smul_unit_of_zero
            (hsqrt_z_cont.comp continuous_snd).continuousAt hsq0
            (fun uz => mem_sphere_zero_iff_norm.mp (HR (uz.1, vTot v₀ uz.2)).2)
      map_zero_left := fun z => by
        apply Subtype.ext
        change snocVec (Real.sqrt (1 - (lastCoord z.1) ^ 2) • (HR (0, vTot v₀ z)).1)
            (lastCoord z.1) = (Φ (Ψ z)).1
        rw [HR.apply_zero]
        have hs_eq : (Ψ z).1 x - (Ψ z).1 y = lastCoord z.1 :=
          suspVec_sVal hxy hxU' hyU' hx_no hy_no (lastCoord z.1)
            (sphereIn_succ_props z).2.1 (e.invFun (vTot v₀ z))
        by_cases ht : 0 < 1 - |lastCoord z.1|
        · have hq_eq : qTot hxy hxU' hyU' q₀ (Ψ z) = e.invFun (vTot v₀ z) :=
            qTot_suspVec hxy hxU' hyU' hx_no hy_no q₀ (lastCoord z.1)
              (sphereIn_succ_props z).2.1 ht (e.invFun (vTot v₀ z))
          simp only [Φ, ContinuousMap.coe_mk, ContinuousMap.comp_apply, hs_eq, hq_eq]
        · have habs1 : |lastCoord z.1| = 1 := by
            have hle := (sphereIn_succ_props z).2.1
            linarith [not_lt.mp ht]
          have hsq0 : Real.sqrt (1 - (lastCoord z.1) ^ 2) = 0 := by
            have h2 : (lastCoord z.1) ^ 2 = 1 := by rw [← sq_abs, habs1, one_pow]
            simp [h2]
          simp only [Φ, ContinuousMap.coe_mk, ContinuousMap.comp_apply, hs_eq, hsq0, zero_smul]
      map_one_left := fun z => by
        apply Subtype.ext
        change snocVec (Real.sqrt (1 - (lastCoord z.1) ^ 2) • (HR (1, vTot v₀ z)).1)
            (lastCoord z.1) = z.1
        rw [HR.apply_one]
        dsimp only [ContinuousMap.id_apply]
        rw [sqrt_smul_vTot v₀ z, snocVec_initVec_lastCoord z.1]
    }⟩
  exact ⟨{
    toFun := Φ
    invFun := Ψ
    left_inv := hleft
    right_inv := hright
  }⟩

/-! ### Section 7: Strong induction on `U.toFinset.card` (Ehrenborg-Hetyei Theorem) -/

theorem proof_H1 : OMA.R_arxiv_2009_11077_R1.H1 := by
  intro n G hacyc U
  suffices h : ∀ m : ℕ, ∀ V : Set (Fin n), V.toFinset.card = m → IsContractibleOrSphere G V by
    exact h U.toFinset.card U rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V hcard
    by_cases hVempty : V = ∅
    · subst hVempty
      exact Or.inr ⟨0, independenceRealization_empty_homotopyEquiv G⟩
    · have hVne : V.Nonempty := Set.nonempty_iff_ne_empty.mpr hVempty
      by_cases hiso : ∃ u₀ ∈ V, ∀ w ∈ V, ¬ G.Adj u₀ w
      · rcases hiso with ⟨u₀, hu₀, hno⟩
        exact Or.inl (contractibleSpace_of_isolated G V u₀ hu₀ hno)
      · push Not at hiso
        obtain ⟨x, hxV, y, hyV, hxy, hx_uniq⟩ := exists_leaf_in_forest G hacyc V hVne hiso
        let Ny : Set (Fin n) := {z ∈ V | G.Adj y z}
        let Ny' : Set (Fin n) := {z ∈ V | G.Adj y z ∧ z ≠ x}
        let U' : Set (Fin n) := V \ insert y Ny
        have hU₁_eq : V \ Ny' = insert x (insert y U') := by
          ext w
          constructor
          · rintro ⟨hwV, hnot⟩
            by_cases hwx : w = x
            · exact Or.inl hwx
            · by_cases hwy : w = y
              · exact Or.inr (Or.inl hwy)
              · refine Or.inr (Or.inr ⟨hwV, ?_⟩)
                rintro (rfl | ⟨_, hadj⟩)
                · exact hwy rfl
                · exact hnot ⟨hwV, hadj, hwx⟩
          · rintro (rfl | rfl | ⟨hwV, hnot⟩)
            · exact ⟨hxV, fun h => h.2.2 rfl⟩
            · exact ⟨hyV, fun h => h.2.1.ne rfl⟩
            · exact ⟨hwV, fun h => hnot (Or.inr ⟨hwV, h.2.1⟩)⟩
        have hxU' : x ∉ U' := by
          simp [U', Ny, hxV, hxy.symm]
        have hyU' : y ∉ U' := by
          simp [U']
        have hx_no : ∀ w ∈ U', ¬ G.Adj x w := by
          intro w hw hadj
          have hwy : w = y := hx_uniq w hw.1 hadj
          exact hyU' (hwy ▸ hw)
        have hy_no : ∀ w ∈ U', ¬ G.Adj y w := by
          intro w hw hadj
          exact hw.2 (Or.inr ⟨hw.1, hadj⟩)
        have hlt : U'.toFinset.card < m := by
          rw [← hcard]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => ?_, fun heq => ?_⟩
          · exact Set.mem_toFinset.mpr (Set.mem_toFinset.mp hw).1
          · have hx_in : x ∈ U'.toFinset := by
              rw [heq]
              exact Set.mem_toFinset.mpr hxV
            exact hxU' (Set.mem_toFinset.mp hx_in)
        obtain ⟨er⟩ := homotopyEquiv_retract_leaf G V x y hxV hxy hx_uniq
        have hU₁_res : IsContractibleOrSphere G (insert x (insert y U')) := by
          rcases ih U'.toFinset.card hlt U' (by congr 1; ext w; simp) with hcontr | ⟨d, ⟨e⟩⟩
          · exact Or.inl (suspension_of_contractible G U' x y hxy hxU' hyU' hx_no hy_no hcontr)
          · match d with
            | 0 =>
              have hempty : IsEmpty (IndependenceRealization G U') :=
                ⟨fun q => sphereIn_zero_isEmpty.false (e.toFun q)⟩
              exact Or.inr ⟨1, suspension_of_isEmpty G U' x y hxy hxU' hyU' hempty⟩
            | d + 1 =>
              exact Or.inr ⟨d + 2, suspension_of_sphere_succ G U' x y hxy hxU' hyU' hx_no hy_no e⟩
        have hdiff_res : IsContractibleOrSphere G (V \ Ny') := by
          rw [hU₁_eq]
          exact hU₁_res
        exact contractible_or_sphere_of_homotopyEquiv er hdiff_res

end OMA.Proof_arxiv_2009_11077_R1_H1

theorem OMA.solution : OMA.R_arxiv_2009_11077_R1.H1 :=
  OMA.Proof_arxiv_2009_11077_R1_H1.proof_H1
