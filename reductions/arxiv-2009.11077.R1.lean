import OMAStatements.S_arxiv_2009_11077
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for Conjecture 1.5 of arXiv:2009.11077

We establish topological and combinatorial infrastructure for the independence complex
realization `IndependenceRealization G U` and unit spheres `SphereIn d`, proving
unconditionally:

1. **Path-component invariant of `SphereIn d` and `ContractibleSpace`**:
   - `IsEmpty (SphereIn 0)`,
   - every point of `SphereIn 1` has 0th coordinate `1` or `-1` (at most 2 points),
   - `PathConnectedSpace (SphereIn d)` for all `2 ≤ d`,
   - `ContractibleSpace X → PathConnectedSpace X`,
   - any topological space with 3 pairwise non-joined points is neither contractible nor
     homotopy equivalent to `SphereIn d` for any `d : ℕ`.
2. **Complete triangle (`C_3`) refutation**:
   - if `¬ G.CliqueFree 3`, then `HasForbiddenCycle G` holds (with `k = 1`) and the
     triangle vertex set `U = {a, b, c}` has 3 pairwise non-joined points in
     `IndependenceRealization G U`, refuting the contractible-or-sphere property.
   - `G.IsAcyclic → ¬ HasForbiddenCycle G`.
3. **Fundamental base cases of `IndependenceRealization G U`**:
   - `U = ∅`: empty, hence homotopy equivalent to `SphereIn 0`,
   - isolated vertex in `U`: explicitly contractible via linear cone homotopy,
   - single edge `U = {u, v}`: explicitly homeomorphic (hence homotopy equivalent) to `SphereIn 1`.

The remaining cases split cleanly into three hypotheses:
- `H1`: Ehrenborg-Hetyei (2006) theorem — all finite acyclic graphs (`G.IsAcyclic`),
- `H2`: open `←` direction for non-acyclic `C_{3k}`-free graphs,
- `H3`: `→` direction for triangle-free graphs containing an induced `C_{3k}` (`k ≥ 2`).
-/

namespace OMA.R_arxiv_2009_11077_R1

open OMA.S_arxiv_2009_11077
open scoped BigOperators unitInterval

/-! ### Section 1: Path-component invariant of `SphereIn d` and `ContractibleSpace` -/

/-- The 0-dimensional ambient sphere `SphereIn 0` is empty. -/
theorem sphereIn_zero_isEmpty : IsEmpty (SphereIn 0) := by
  refine ⟨fun x => ?_⟩
  have hnorm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hzero : x.1 = 0 := Subsingleton.elim _ _
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Every point of `SphereIn 1` has coordinate `0` equal to `1` or `-1`. -/
theorem sphereIn_one_coord_eq (x : SphereIn 1) :
    x.1.ofLp 0 = 1 ∨ x.1.ofLp 0 = -1 := by
  have hnorm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hsq : ‖x.1‖ ^ 2 = ∑ i : Fin 1, ‖x.1.ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq x.1
  rw [hnorm, one_pow, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hsq
  exact sq_eq_one_iff.mp hsq.symm

/-- Two points of `SphereIn 1` with the same 0th coordinate are equal. -/
theorem sphereIn_one_eq_of_coord_eq {x y : SphereIn 1}
    (h : x.1.ofLp 0 = y.1.ofLp 0) : x = y := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  exact h

private lemma sphereIn_joined_of_add_ne_zero {d : ℕ} (x y : SphereIn d)
    (hxy : x.1 + y.1 ≠ 0) : Joined x y := by
  have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hy : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  let γ : I → EuclideanSpace ℝ (Fin d) :=
    fun t => (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hγ_ne : ∀ t : I, γ t ≠ 0 := by
    intro t h0
    have heq : (1 - (t : ℝ)) • x.1 = -((t : ℝ) • y.1) := eq_neg_of_add_eq_zero_left h0
    have hnorm := congrArg norm heq
    rw [norm_neg, norm_smul, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
      Real.norm_of_nonneg t.2.1, hx, hy, mul_one, mul_one] at hnorm
    have ht : (t : ℝ) = (1 : ℝ) / 2 := by linarith
    have hhalf : ((1 : ℝ) / 2) • (x.1 + y.1) = 0 := by
      have h1 : (1 : ℝ) - (t : ℝ) = (1 : ℝ) / 2 := by linarith
      calc ((1 : ℝ) / 2) • (x.1 + y.1)
          = (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1 := by rw [smul_add, h1, ht]
        _ = 0 := h0
    rcases smul_eq_zero.mp hhalf with hzero | hsum
    · norm_num at hzero
    · exact hxy hsum
  refine ⟨{
    toFun := fun t => ⟨‖γ t‖⁻¹ • γ t, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hγ_ne t))⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact (hγ_cont.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hγ_ne t))).smul hγ_cont
    source' := by
      apply Subtype.ext
      simp [γ, hx]
    target' := by
      apply Subtype.ext
      simp [γ, hy]
  }⟩

/-- For `2 ≤ d`, the unit sphere `SphereIn d` is path-connected. -/
theorem sphereIn_pathConnectedSpace {d : ℕ} (hd : 2 ≤ d) :
    PathConnectedSpace (SphereIn d) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  let e0 : SphereIn d := ⟨WithLp.toLp 2 (fun i : Fin d => if i = i0 then (1 : ℝ) else 0), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖WithLp.toLp 2 (fun i : Fin d => if i = i0 then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin d => if i = i0 then (1 : ℝ) else 0))]⟩
  let e1 : SphereIn d := ⟨WithLp.toLp 2 (fun i : Fin d => if i = i1 then (1 : ℝ) else 0), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖WithLp.toLp 2 (fun i : Fin d => if i = i1 then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin d => if i = i1 then (1 : ℝ) else 0))]⟩
  refine ⟨⟨e0⟩, fun x y => ?_⟩
  by_cases hxy : x.1 + y.1 ≠ 0
  · exact sphereIn_joined_of_add_ne_zero x y hxy
  · push Not at hxy
    have hy : y.1 = -x.1 := eq_neg_of_add_eq_zero_right hxy
    by_cases h0 : x.1 + e0.1 ≠ 0 ∧ e0.1 + y.1 ≠ 0
    · exact (sphereIn_joined_of_add_ne_zero x e0 h0.1).trans
        (sphereIn_joined_of_add_ne_zero e0 y h0.2)
    · have h1 : x.1 + e1.1 ≠ 0 ∧ e1.1 + y.1 ≠ 0 := by
        have hx0 : x.1.ofLp i0 = 1 ∨ x.1.ofLp i0 = -1 := by
          rw [not_and_or, not_not, not_not] at h0
          rcases h0 with ha | hb
          · right
            have hxe : x.1 = -e0.1 := eq_neg_of_add_eq_zero_left ha
            have hc := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp i0) hxe
            simpa [e0] using hc
          · left
            have hxe : e0.1 = x.1 := by
              rw [hy] at hb
              exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hb)
            have hc := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp i0) hxe
            simpa [e0] using hc.symm
        constructor
        · intro ha
          have hxe : x.1 = -e1.1 := eq_neg_of_add_eq_zero_left ha
          have hc := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp i0) hxe
          simp [e1, hi01] at hc
          rcases hx0 with hpos | hneg <;> linarith
        · intro hb
          have hxe : e1.1 = x.1 := by
            rw [hy] at hb
            exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hb)
          have hc := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp i0) hxe
          simp [e1, hi01] at hc
          rcases hx0 with hpos | hneg <;> linarith
      exact (sphereIn_joined_of_add_ne_zero x e1 h1.1).trans
        (sphereIn_joined_of_add_ne_zero e1 y h1.2)

/-- Every contractible topological space is path-connected. -/
theorem contractibleSpace_pathConnectedSpace {X : Type*} [TopologicalSpace X]
    [ContractibleSpace X] : PathConnectedSpace X := by
  have hnull : (ContinuousMap.id X).Nullhomotopic :=
    (contractible_iff_id_nullhomotopic X).mp inferInstance
  rcases hnull with ⟨c, hhom⟩
  rcases hhom with ⟨H⟩
  have hjoin : ∀ x : X, Joined x c := fun x =>
    ⟨{
      toFun := fun t => H (t, x)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := H.map_zero_left x
      target' := H.map_one_left x
    }⟩
  exact ⟨⟨c⟩, fun x y => (hjoin x).trans (hjoin y).symm⟩

/-- A homotopy equivalence reflects the `Joined` relation. -/
theorem joined_of_homotopyEquiv_joined {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {a b : X}
    (hab : Joined (e.toFun a) (e.toFun b)) : Joined a b := by
  rcases e.left_inv with ⟨H⟩
  have hret : ∀ x : X, Joined (e.invFun (e.toFun x)) x := fun x =>
    ⟨{
      toFun := fun t => H (t, x)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := H.map_zero_left x
      target' := H.map_one_left x
    }⟩
  rcases hab with ⟨γ⟩
  have hmid : Joined (e.invFun (e.toFun a)) (e.invFun (e.toFun b)) :=
    ⟨γ.map e.invFun.continuous⟩
  exact (hret a).symm.trans (hmid.trans (hret b))

/-- A topological space containing 3 pairwise non-joined points is neither contractible nor
homotopy equivalent to `SphereIn d` for any `d : ℕ`. -/
theorem not_contractible_or_sphere_of_three_not_joined {X : Type*} [TopologicalSpace X]
    (a b c : X) (hab : ¬ Joined a b) (hac : ¬ Joined a c) (hbc : ¬ Joined b c) :
    ¬ (ContractibleSpace X ∨ ∃ d : ℕ, Nonempty (ContinuousMap.HomotopyEquiv X (SphereIn d))) := by
  rintro (hcontr | ⟨d, ⟨e⟩⟩)
  · have : PathConnectedSpace X := contractibleSpace_pathConnectedSpace
    exact hab (PathConnectedSpace.joined a b)
  · match d with
    | 0 => exact sphereIn_zero_isEmpty.false (e.toFun a)
    | 1 =>
      rcases sphereIn_one_coord_eq (e.toFun a) with ha | ha <;>
      rcases sphereIn_one_coord_eq (e.toFun b) with hb | hb <;>
      rcases sphereIn_one_coord_eq (e.toFun c) with hc | hc
      · exact hab (joined_of_homotopyEquiv_joined e
          (by rw [sphereIn_one_eq_of_coord_eq (ha.trans hb.symm)]))
      · exact hab (joined_of_homotopyEquiv_joined e
          (by rw [sphereIn_one_eq_of_coord_eq (ha.trans hb.symm)]))
      · exact hac (joined_of_homotopyEquiv_joined e
          (by rw [sphereIn_one_eq_of_coord_eq (ha.trans hc.symm)]))
      · exact hbc (joined_of_homotopyEquiv_joined e
          (by rw [sphereIn_one_eq_of_coord_eq (hb.trans hc.symm)]))
      · exact hbc (joined_of_homotopyEquiv_joined e
          (by rw [sphereIn_one_eq_of_coord_eq (hb.trans hc.symm)]))
      · exact hac (joined_of_homotopyEquiv_joined e
          (by rw [sphereIn_one_eq_of_coord_eq (ha.trans hc.symm)]))
      · exact hab (joined_of_homotopyEquiv_joined e
          (by rw [sphereIn_one_eq_of_coord_eq (ha.trans hb.symm)]))
      · exact hab (joined_of_homotopyEquiv_joined e
          (by rw [sphereIn_one_eq_of_coord_eq (ha.trans hb.symm)]))
    | d + 2 =>
      have : PathConnectedSpace (SphereIn (d + 2)) := sphereIn_pathConnectedSpace (by omega)
      exact hab (joined_of_homotopyEquiv_joined e
        (PathConnectedSpace.joined (e.toFun a) (e.toFun b)))

/-! ### Section 2: Triangle refutation and acyclicity -/

/-- If coordinate `u` only takes values `0` or `1` on `IndependenceRealization G U`, then a
point with value `1` at `u` cannot be joined by a path to a point with value `0` at `u`. -/
theorem not_joined_of_coord_zero_or_one {n : ℕ} {G : SimpleGraph (Fin n)} {U : Set (Fin n)}
    {p q : IndependenceRealization G U} (u : Fin n)
    (hp : p.1 u = 1) (hq : q.1 u = 0)
    (h01 : ∀ r : IndependenceRealization G U, r.1 u = 0 ∨ r.1 u = 1) :
    ¬ Joined p q := by
  rintro ⟨γ⟩
  let f : ℝ → ℝ := fun t => (γ (Set.projIcc (0 : ℝ) 1 zero_le_one t)).1 u
  have hf_cont : Continuous f :=
    (continuous_apply u).comp
      (continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc))
  have hf0 : f 0 = 1 := by
    simp [f, hp]
  have hf1 : f 1 = 0 := by
    simp [f, hq]
  have hmem : ((1 : ℝ) / 2) ∈ Set.Icc (f 1) (f 0) := by
    rw [hf0, hf1]
    constructor <;> norm_num
  have himg := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hf_cont.continuousOn hmem
  rcases himg with ⟨t, _, hft⟩
  rcases h01 (γ (Set.projIcc (0 : ℝ) 1 zero_le_one t)) with hzero | hone
  · change f t = 0 at hzero
    linarith
  · change f t = 1 at hone
    linarith

private lemma basis_mem_independenceRealization {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Set (Fin n)) {u : Fin n} (hu : u ∈ U) :
    (∀ i : Fin n, 0 ≤ (if i = u then (1 : ℝ) else 0)) ∧
    (∑ i : Fin n, (if i = u then (1 : ℝ) else 0)) = 1 ∧
    (∀ i : Fin n, i ∉ U → (if i = u then (1 : ℝ) else 0) = 0) ∧
    (∀ i j : Fin n, G.Adj i j →
      (if i = u then (1 : ℝ) else 0) = 0 ∨ (if j = u then (1 : ℝ) else 0) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    split_ifs <;> norm_num
  · simp
  · intro i hi
    have hne : i ≠ u := fun h => hi (h ▸ hu)
    simp [hne]
  · intro i j hadj
    by_cases hi : i = u
    · right
      have hj : j ≠ u := fun h => hadj.ne (hi.trans h.symm)
      simp [hj]
    · left
      simp [hi]

/-- Every graph containing a triangle fails the contractible-or-sphere property on that
triangle's 3-element vertex set. -/
theorem not_all_contractible_or_sphere_of_not_cliqueFree3 {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ¬ G.CliqueFree 3) :
    ¬ ∀ U : Set (Fin n),
      ContractibleSpace (IndependenceRealization G U) ∨
        ∃ d : ℕ, Nonempty (ContinuousMap.HomotopyEquiv (IndependenceRealization G U) (SphereIn d)) := by
  unfold SimpleGraph.CliqueFree at h
  push Not at h
  rcases h with ⟨t, ht⟩
  rcases Finset.card_eq_three.mp ht.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hAdj_ab : G.Adj a b := ht.1 (by simp) (by simp) hab
  have hAdj_ac : G.Adj a c := ht.1 (by simp) (by simp) hac
  have hAdj_bc : G.Adj b c := ht.1 (by simp) (by simp) hbc
  let U : Set (Fin n) := {a, b, c}
  have haU : a ∈ U := by simp [U]
  have hbU : b ∈ U := by simp [U]
  have hcU : c ∈ U := by simp [U]
  let ea : IndependenceRealization G U :=
    ⟨fun i => if i = a then 1 else 0, basis_mem_independenceRealization G U haU⟩
  let eb : IndependenceRealization G U :=
    ⟨fun i => if i = b then 1 else 0, basis_mem_independenceRealization G U hbU⟩
  let ec : IndependenceRealization G U :=
    ⟨fun i => if i = c then 1 else 0, basis_mem_independenceRealization G U hcU⟩
  have hsum3 : ∀ r : IndependenceRealization G U, r.1 a + r.1 b + r.1 c = 1 := by
    intro r
    have h1 : ∑ i : Fin n, r.1 i = 1 := r.2.2.1
    have hsub : ∑ i : Fin n, r.1 i = ∑ i ∈ ({a, b, c} : Finset (Fin n)), r.1 i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      apply r.2.2.2.1 i
      simpa [U] using hi
    rw [hsub, Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton] at h1
    linarith
  have ha01 : ∀ r : IndependenceRealization G U, r.1 a = 0 ∨ r.1 a = 1 := by
    intro r
    have hs := hsum3 r
    rcases r.2.2.2.2 a b hAdj_ab with ha0 | hb0
    · exact Or.inl ha0
    · rcases r.2.2.2.2 a c hAdj_ac with ha0 | hc0
      · exact Or.inl ha0
      · exact Or.inr (by linarith)
  have hb01 : ∀ r : IndependenceRealization G U, r.1 b = 0 ∨ r.1 b = 1 := by
    intro r
    have hs := hsum3 r
    rcases r.2.2.2.2 a b hAdj_ab with ha0 | hb0
    · rcases r.2.2.2.2 b c hAdj_bc with hb0 | hc0
      · exact Or.inl hb0
      · exact Or.inr (by linarith)
    · exact Or.inl hb0
  have hnj_ab : ¬ Joined ea eb :=
    not_joined_of_coord_zero_or_one a (by simp [ea]) (by simp [eb, hab]) ha01
  have hnj_ac : ¬ Joined ea ec :=
    not_joined_of_coord_zero_or_one a (by simp [ea]) (by simp [ec, hac]) ha01
  have hnj_bc : ¬ Joined eb ec :=
    not_joined_of_coord_zero_or_one b (by simp [eb]) (by simp [ec, hbc]) hb01
  intro hall
  exact not_contractible_or_sphere_of_three_not_joined ea eb ec hnj_ab hnj_ac hnj_bc (hall U)

/-- Every graph containing a triangle has a forbidden induced cycle (`k = 1`). -/
theorem hasForbiddenCycle_of_not_cliqueFree3 {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ¬ G.CliqueFree 3) : HasForbiddenCycle G := by
  unfold SimpleGraph.CliqueFree at h
  push Not at h
  rcases h with ⟨t, ht⟩
  rcases Finset.card_eq_three.mp ht.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hAdj_ab : G.Adj a b := ht.1 (by simp) (by simp) hab
  have hAdj_ac : G.Adj a c := ht.1 (by simp) (by simp) hac
  have hAdj_bc : G.Adj b c := ht.1 (by simp) (by simp) hbc
  refine ⟨1, Nat.one_pos, ?_⟩
  let f : Fin (3 * 1) → Fin n := fun i =>
    match i.val with
    | 0 => a
    | 1 => b
    | _ => c
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    · exact absurd hij hab
    · exact absurd hij hac
    · exact absurd hij.symm hab
    · exact absurd hij hbc
    · exact absurd hij.symm hac
    · exact absurd hij.symm hbc
  refine ⟨⟨f, hf_inj⟩, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [f, hAdj_ab, hAdj_ac, hAdj_bc, hAdj_ab.symm, hAdj_ac.symm, hAdj_bc.symm]

private lemma build_cycle_walk {n m : ℕ} (G : SimpleGraph (Fin n))
    (hm : 3 ≤ m) (v : Fin m ↪ Fin n)
    (hadj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    ∀ r : ℕ, (hr : r ≤ m) → (hr0 : 0 < r) →
      ∃ w : G.Walk (v ⟨m - r, by omega⟩) (v ⟨0, by omega⟩),
        w.length = r ∧
        (∀ x ∈ w.support.tail, ∃ j : Fin m, (m - r < j.val ∨ j.val = 0) ∧ v j = x) ∧
        w.support.tail.Nodup ∧
        w.edges.Nodup ∧
        (∀ e ∈ w.edges, ∃ j : Fin m, m - r ≤ j.val ∧
          e = s(v j, v ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) := by
  intro r
  induction r with
  | zero =>
    intro _ hr0
    exact absurd hr0 (lt_irrefl 0)
  | succ r ih =>
    intro hr _
    by_cases hr0 : r = 0
    · subst hr0
      have hmod : (m - 1 + 1) % m = 0 := by
        have h1 : m - 1 + 1 = m := by omega
        rw [h1, Nat.mod_self]
      have hstep : G.Adj (v ⟨m - 1, by omega⟩) (v ⟨0, by omega⟩) := by
        have h := hadj ⟨m - 1, by omega⟩
        simpa [hmod] using h
      refine ⟨SimpleGraph.Walk.cons hstep SimpleGraph.Walk.nil, rfl, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp at hx
        exact ⟨⟨0, by omega⟩, Or.inr rfl, hx.symm⟩
      · simp
      · simp
      · intro e he
        simp at he
        refine ⟨⟨m - 1, by omega⟩, le_rfl, ?_⟩
        simpa [hmod] using he
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      obtain ⟨w, hw_len, hw_supp, hw_nodup, hw_enodup, hw_edges⟩ := ih (by omega) hr_pos
      have hnext_val : (m - (r + 1) + 1) % m = m - r := by
        have h1 : m - (r + 1) + 1 = m - r := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hstep : G.Adj (v ⟨m - (r + 1), by omega⟩) (v ⟨m - r, by omega⟩) := by
        have h := hadj ⟨m - (r + 1), by omega⟩
        simpa [hnext_val] using h
      let w' : G.Walk (v ⟨m - (r + 1), by omega⟩) (v ⟨0, by omega⟩) :=
        SimpleGraph.Walk.cons hstep w
      have hw'_supp_tail : w'.support.tail = v ⟨m - r, by omega⟩ :: w.support.tail :=
        calc w'.support.tail
            = w.support := by
              rw [show w' = SimpleGraph.Walk.cons hstep w from rfl,
                SimpleGraph.Walk.support_cons, List.tail_cons]
          _ = v ⟨m - r, by omega⟩ :: w.support.tail := (SimpleGraph.Walk.cons_tail_support w).symm
      have hnot_mem_tail : v ⟨m - r, by omega⟩ ∉ w.support.tail := by
        intro hmem
        rcases hw_supp _ hmem with ⟨j, hj_ord, hj_eq⟩
        have hjeq := v.injective hj_eq
        have hjv : j.val = m - r := congrArg Fin.val hjeq
        omega
      have hnot_mem_edges : s(v ⟨m - (r + 1), by omega⟩, v ⟨m - r, by omega⟩) ∉ w.edges := by
        intro hmem
        rcases hw_edges _ hmem with ⟨j, hj_ge, hsym⟩
        have hjlt : j.val < m := j.isLt
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv1 : m - (r + 1) = j.val := congrArg Fin.val (v.injective h1)
          omega
        · have hv1 : m - (r + 1) = (j.val + 1) % m := congrArg Fin.val (v.injective h1)
          have hv2 : m - r = j.val := congrArg Fin.val (v.injective h2)
          by_cases hlast : j.val + 1 = m
          · rw [hlast, Nat.mod_self] at hv1
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv1
            omega
      refine ⟨w', ?_, ?_, ?_, ?_, ?_⟩
      · simp [w', hw_len]
      · intro x hx
        rw [hw'_supp_tail, List.mem_cons] at hx
        rcases hx with rfl | hx_tail
        · refine ⟨⟨m - r, by omega⟩, Or.inl ?_, rfl⟩
          dsimp only
          omega
        · rcases hw_supp x hx_tail with ⟨j, hj_ord, hj_eq⟩
          exact ⟨j, hj_ord.imp (fun h => by omega) id, hj_eq⟩
      · rw [hw'_supp_tail]
        exact List.nodup_cons.mpr ⟨hnot_mem_tail, hw_nodup⟩
      · exact List.nodup_cons.mpr ⟨hnot_mem_edges, hw_enodup⟩
      · intro e he
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he_tail
        · refine ⟨⟨m - (r + 1), by omega⟩, le_rfl, ?_⟩
          simp [hnext_val]
        · rcases hw_edges e he_tail with ⟨j, hj_ge, hj_eq⟩
          exact ⟨j, by omega, hj_eq⟩

/-- An acyclic graph cannot contain a forbidden induced cycle of length `3 * k` (`k > 0`). -/
theorem not_hasForbiddenCycle_of_isAcyclic {n : ℕ} (G : SimpleGraph (Fin n))
    (hacyc : G.IsAcyclic) : ¬ HasForbiddenCycle G := by
  rintro ⟨k, hk, v, hadj⟩
  have hm : 3 ≤ 3 * k := by omega
  have hstep : ∀ i : Fin (3 * k),
      G.Adj (v i) (v ⟨(i.val + 1) % (3 * k), Nat.mod_lt _ (by omega)⟩) := by
    intro i
    exact (hadj i ⟨(i.val + 1) % (3 * k), Nat.mod_lt _ (by omega)⟩).mpr (Or.inl rfl)
  obtain ⟨w, hw_len, _, hw_nodup, hw_enodup, _⟩ :=
    build_cycle_walk G hm v hstep (3 * k) le_rfl (by omega)
  have hw0 : (⟨3 * k - 3 * k, by omega⟩ : Fin (3 * k)) = ⟨0, by omega⟩ := by
    apply Fin.ext
    simp
  let c : G.Walk (v ⟨0, by omega⟩) (v ⟨0, by omega⟩) := w.copy (congrArg v hw0) rfl
  have hc_len : c.length = 3 * k := by
    rw [SimpleGraph.Walk.length_copy]
    exact hw_len
  have hc_nodup : c.support.tail.Nodup := by
    rw [SimpleGraph.Walk.support_copy]
    exact hw_nodup
  have hc_enodup : c.edges.Nodup := by
    rw [SimpleGraph.Walk.edges_copy]
    exact hw_enodup
  have hc_ne_nil : c ≠ SimpleGraph.Walk.nil := by
    intro hnil
    rw [hnil, SimpleGraph.Walk.length_nil] at hc_len
    omega
  have hc_cycle : c.IsCycle :=
    ⟨⟨⟨hc_enodup⟩, hc_ne_nil⟩, hc_nodup⟩
  exact hacyc c hc_cycle

/-! ### Section 3: Fundamental base cases of `IndependenceRealization G U` -/

/-- Any empty topological space is homotopy equivalent to `SphereIn 0`. -/
theorem homotopyEquiv_sphereIn_zero_of_isEmpty {X : Type*} [TopologicalSpace X] [IsEmpty X] :
    Nonempty (ContinuousMap.HomotopyEquiv X (SphereIn 0)) := by
  have : IsEmpty (SphereIn 0) := sphereIn_zero_isEmpty
  refine ⟨Homeomorph.toHomotopyEquiv {
    toFun := fun x => isEmptyElim x
    invFun := fun y => isEmptyElim y
    left_inv := fun x => isEmptyElim x
    right_inv := fun y => isEmptyElim y
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology
  }⟩

/-- `IndependenceRealization G ∅` is empty. -/
theorem independenceRealization_empty_isEmpty {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsEmpty (IndependenceRealization G ∅) := by
  refine ⟨fun p => ?_⟩
  have hsum : ∑ i : Fin n, p.1 i = 0 :=
    Finset.sum_eq_zero fun i _ => p.2.2.2.1 i (Set.notMem_empty i)
  linarith [p.2.2.1]

/-- For `U = ∅`, `IndependenceRealization G ∅` is homotopy equivalent to `SphereIn 0`. -/
theorem independenceRealization_empty_homotopyEquiv {n : ℕ} (G : SimpleGraph (Fin n)) :
    Nonempty (ContinuousMap.HomotopyEquiv (IndependenceRealization G ∅) (SphereIn 0)) := by
  have : IsEmpty (IndependenceRealization G ∅) := independenceRealization_empty_isEmpty G
  exact homotopyEquiv_sphereIn_zero_of_isEmpty

/-- If `U` contains a vertex `u₀` isolated in `G[U]`, then `IndependenceRealization G U` is
contractible via an explicit straight-line cone homotopy to the basis vector `e_{u₀}`. -/
theorem contractibleSpace_of_isolated {n : ℕ} (G : SimpleGraph (Fin n)) (U : Set (Fin n))
    (u₀ : Fin n) (hu₀ : u₀ ∈ U) (hiso : ∀ w ∈ U, ¬ G.Adj u₀ w) :
    ContractibleSpace (IndependenceRealization G U) := by
  let e0 : IndependenceRealization G U :=
    ⟨fun i => if i = u₀ then 1 else 0, basis_mem_independenceRealization G U hu₀⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨e0, ⟨{
    toFun := fun tp =>
      ⟨fun i => (1 - (tp.1 : ℝ)) * tp.2.1 i + (tp.1 : ℝ) * e0.1 i, by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr tp.1.2.2) (tp.2.2.1 i))
            (mul_nonneg tp.1.2.1 (e0.2.1 i))
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            tp.2.2.2.1, e0.2.2.1]
          ring
        · intro i hi
          dsimp only
          rw [tp.2.2.2.2.1 i hi, e0.2.2.2.1 i hi]
          ring
        · intro i j hadj
          by_cases hi : i ∈ U
          · by_cases hj : j ∈ U
            · have hiu : i ≠ u₀ := fun h => hiso j hj (h ▸ hadj)
              have hju : j ≠ u₀ := fun h => hiso i hi (h ▸ hadj.symm)
              have hei : e0.1 i = 0 := by simp [e0, hiu]
              have hej : e0.1 j = 0 := by simp [e0, hju]
              rcases tp.2.2.2.2.2 i j hadj with hpi | hpj
              · left; dsimp only; rw [hpi, hei]; ring
              · right; dsimp only; rw [hpj, hej]; ring
            · right
              dsimp only
              rw [tp.2.2.2.2.1 j hj, e0.2.2.2.1 j hj]
              ring
          · left
            dsimp only
            rw [tp.2.2.2.2.1 i hi, e0.2.2.2.1 i hi]
            ring⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      have ht : Continuous (fun tp : I × IndependenceRealization G U => (tp.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hp : Continuous (fun tp : I × IndependenceRealization G U => tp.2.1 i) :=
        (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
      exact ((continuous_const.sub ht).mul hp).add (ht.mul continuous_const)
    map_zero_left := fun p => by
      apply Subtype.ext
      funext i
      simp
    map_one_left := fun p => by
      apply Subtype.ext
      funext i
      simp
  }⟩⟩

/-- For a single edge `U = {u, v}` with `G.Adj u v`, `IndependenceRealization G {u, v}` is
homeomorphic (hence homotopy equivalent) to `SphereIn 1`. -/
theorem homotopyEquiv_sphereIn_one_of_edge {n : ℕ} (G : SimpleGraph (Fin n))
    (u v : Fin n) (huv : G.Adj u v) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (IndependenceRealization G ({u, v} : Set (Fin n))) (SphereIn 1)) := by
  have hne : u ≠ v := huv.ne
  have hcases : ∀ p : IndependenceRealization G ({u, v} : Set (Fin n)),
      (p.1 u = 1 ∧ p.1 v = 0) ∨ (p.1 u = 0 ∧ p.1 v = 1) := by
    intro p
    have h1 : ∑ i : Fin n, p.1 i = 1 := p.2.2.1
    have hsub : ∑ i : Fin n, p.1 i = ∑ i ∈ ({u, v} : Finset (Fin n)), p.1 i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      apply p.2.2.2.1 i
      simpa using hi
    rw [hsub, Finset.sum_pair hne] at h1
    rcases p.2.2.2.2 u v huv with hu0 | hv0
    · right; exact ⟨hu0, by linarith⟩
    · left; exact ⟨by linarith, hv0⟩
  refine ⟨Homeomorph.toHomotopyEquiv {
    toFun := fun p =>
      ⟨WithLp.toLp 2 (fun _ : Fin 1 => p.1 u - p.1 v), by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 => p.1 u - p.1 v)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
          rcases hcases p with ⟨hu1, hv0⟩ | ⟨hu0, hv1⟩
          · simp [hu1, hv0]
          · simp [hu0, hv1]
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 => p.1 u - p.1 v))]⟩
    invFun := fun x =>
      ⟨fun i => if i = u then (1 + x.1.ofLp 0) / 2 else if i = v then (1 - x.1.ofLp 0) / 2 else 0, by
        rcases sphereIn_one_coord_eq x with hx | hx
        · have heq : (fun i : Fin n => if i = u then (1 + x.1.ofLp 0) / 2
              else if i = v then (1 - x.1.ofLp 0) / 2 else 0) =
              (fun i : Fin n => if i = u then (1 : ℝ) else 0) := by
            funext i
            by_cases hi : i = u
            · simp [hi, hx]
            · by_cases hiv : i = v <;> simp [hi, hiv, hx]
          rw [heq]
          exact basis_mem_independenceRealization G ({u, v} : Set (Fin n)) (by simp)
        · have heq : (fun i : Fin n => if i = u then (1 + x.1.ofLp 0) / 2
              else if i = v then (1 - x.1.ofLp 0) / 2 else 0) =
              (fun i : Fin n => if i = v then (1 : ℝ) else 0) := by
            funext i
            by_cases hi : i = u
            · simp [hi, hne, hx]
            · by_cases hiv : i = v
              · simp [hiv, hne.symm, hx]
              · simp [hi, hiv]
          rw [heq]
          exact basis_mem_independenceRealization G ({u, v} : Set (Fin n)) (by simp)⟩
    left_inv := fun p => by
      apply Subtype.ext
      funext i
      rcases hcases p with ⟨hu1, hv0⟩ | ⟨hu0, hv1⟩
      · by_cases hiu : i = u
        · subst hiu; simp [hu1, hv0]
        · by_cases hiv : i = v
          · subst hiv; simp [hne.symm, hu1, hv0]
          · simp [hiu, hiv]
            exact (p.2.2.2.1 i (by simp [hiu, hiv])).symm
      · by_cases hiu : i = u
        · subst hiu; simp [hu0, hv1]
        · by_cases hiv : i = v
          · subst hiv; simp [hne.symm, hu0, hv1]
          · simp [hiu, hiv]
            exact (p.2.2.2.1 i (by simp [hiu, hiv])).symm
    right_inv := fun x => by
      apply sphereIn_one_eq_of_coord_eq
      simp [hne.symm]
      ring
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have hcoord : Continuous (fun p : IndependenceRealization G ({u, v} : Set (Fin n)) =>
          p.1 u - p.1 v) :=
        ((continuous_apply u).comp continuous_subtype_val).sub
          ((continuous_apply v).comp continuous_subtype_val)
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ => hcoord)
    continuous_invFun := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      have hx : Continuous (fun x : SphereIn 1 => x.1.ofLp 0) :=
        (continuous_apply 0).comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin 1 => ℝ)).comp continuous_subtype_val)
      by_cases hiu : i = u
      · simp only [hiu, ↓reduceIte]
        exact (continuous_const.add hx).div_const 2
      · by_cases hiv : i = v
        · subst hiv
          simp only [hne.symm, ↓reduceIte]
          exact (continuous_const.sub hx).div_const 2
        · simp only [hiu, hiv, ↓reduceIte]
          exact continuous_const
  }⟩

/-! ### Section 4: Reduction hypotheses and main theorem -/

/-- Ehrenborg-Hetyei (2006) theorem: for every finite acyclic graph `G` and every induced
vertex subset `U`, `IndependenceRealization G U` is contractible or homotopy equivalent to
a sphere `SphereIn d`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsAcyclic →
    ∀ U : Set (Fin n),
      ContractibleSpace (OMA.S_arxiv_2009_11077.IndependenceRealization G U) ∨
        ∃ d : ℕ, Nonempty (ContinuousMap.HomotopyEquiv
          (OMA.S_arxiv_2009_11077.IndependenceRealization G U)
          (OMA.S_arxiv_2009_11077.SphereIn d))

/-- Open reverse direction for non-acyclic graphs with no induced cycle of length `3 * k`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ G.IsAcyclic →
    ¬ OMA.S_arxiv_2009_11077.HasForbiddenCycle G →
    ∀ U : Set (Fin n),
      ContractibleSpace (OMA.S_arxiv_2009_11077.IndependenceRealization G U) ∨
        ∃ d : ℕ, Nonempty (ContinuousMap.HomotopyEquiv
          (OMA.S_arxiv_2009_11077.IndependenceRealization G U)
          (OMA.S_arxiv_2009_11077.SphereIn d))

/-- Forward direction for triangle-free graphs containing an induced cycle of length `3 * k`
(`k ≥ 2`). -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
    OMA.S_arxiv_2009_11077.HasForbiddenCycle G →
    ¬ ∀ U : Set (Fin n),
      ContractibleSpace (OMA.S_arxiv_2009_11077.IndependenceRealization G U) ∨
        ∃ d : ℕ, Nonempty (ContinuousMap.HomotopyEquiv
          (OMA.S_arxiv_2009_11077.IndependenceRealization G U)
          (OMA.S_arxiv_2009_11077.SphereIn d))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2009_11077.main := by
  intro h1 h2 h3 n G
  constructor
  · intro hall hforb
    by_cases hcf : G.CliqueFree 3
    · exact h3 n G hcf hforb hall
    · exact not_all_contractible_or_sphere_of_not_cliqueFree3 G hcf hall
  · intro hnoforb
    by_cases hacyc : G.IsAcyclic
    · exact h1 n G hacyc
    · exact h2 n G hacyc hnoforb

end OMA.R_arxiv_2009_11077_R1
