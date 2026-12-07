-- Credit: @dynamicwebpaige

import OMAReductions.R_arxiv_2605_18116_R1
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Sum.Order
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.SetTheory.Cardinal.Order

namespace OMAProof.SierraWalton

universe u v w

private lemma finset_sum_lie {L : Type v} [LieRing L] {α : Type w}
    (s : Finset α) (f : α → L) (y : L) :
    ⁅∑ a ∈ s, f a, y⁆ = ∑ a ∈ s, ⁅f a, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_lie, ih]

private lemma finset_lie_sum {L : Type v} [LieRing L] {α : Type w}
    (x : L) (s : Finset α) (f : α → L) :
    ⁅x, ∑ a ∈ s, f a⁆ = ∑ a ∈ s, ⁅x, f a⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, lie_add, ih]

private noncomputable def monDeg {ι : Type w} (m : ι →₀ ℕ) : ℕ :=
  m.sum (fun _ k => k)

private lemma monDeg_zero {ι : Type w} : monDeg (0 : ι →₀ ℕ) = 0 := by
  simp [monDeg]

private lemma monDeg_add {ι : Type w} (m₁ m₂ : ι →₀ ℕ) :
    monDeg (m₁ + m₂) = monDeg m₁ + monDeg m₂ := by
  unfold monDeg
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma monDeg_single {ι : Type w} (i : ι) (k : ℕ) :
    monDeg (Finsupp.single i k) = k := by
  unfold monDeg
  exact Finsupp.sum_single_index rfl

private lemma monDeg_add_single {ι : Type w} (m : ι →₀ ℕ) (i : ι) :
    monDeg (m + Finsupp.single i 1) = monDeg m + 1 := by
  rw [monDeg_add, monDeg_single]

private lemma eq_zero_of_monDeg_eq_zero {ι : Type w} {m : ι →₀ ℕ} (h : monDeg m = 0) : m = 0 := by
  ext i
  have hle : m i ≤ monDeg m := by
    by_cases hi : i ∈ m.support
    · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact Nat.zero_le _
  rw [Finsupp.coe_zero, Pi.zero_apply]
  exact Nat.eq_zero_of_le_zero (h ▸ hle)

private lemma sub_single_add_single {ι : Type w} {m : ι →₀ ℕ} {j : ι} (hj : j ∈ m.support) :
    (m - Finsupp.single j 1) + Finsupp.single j 1 = m := by
  classical
  ext k
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hpos : 0 < m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    omega
  · simp [hjk]

private lemma monDeg_sub_single {ι : Type w} {m : ι →₀ ℕ} {j : ι} (hj : j ∈ m.support) :
    monDeg (m - Finsupp.single j 1) + 1 = monDeg m := by
  have h := congrArg monDeg (sub_single_add_single hj)
  rwa [monDeg_add_single] at h

private lemma support_sub_single_subset {ι : Type w} {m : ι →₀ ℕ} {j : ι} :
    (m - Finsupp.single j 1).support ⊆ m.support := by
  intro k hk
  rw [Finsupp.mem_support_iff] at hk ⊢
  intro hm
  apply hk
  simp [Finsupp.tsub_apply, hm]

private lemma mem_support_add_single {ι : Type w} {m : ι →₀ ℕ} {i k : ι} :
    k ∈ (m + Finsupp.single i 1).support ↔ k = i ∨ k ∈ m.support := by
  classical
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hik : i = k
  · subst hik
    simp
  · simp [hik, Ne.symm hik]

private lemma min_of_add_single {ι : Type w} [LinearOrder ι] {m : ι →₀ ℕ} {i : ι}
    (hle : ∀ k ∈ m.support, i ≤ k) (hne : (m + Finsupp.single i 1).support.Nonempty) :
    (m + Finsupp.single i 1).support.min' hne = i := by
  apply le_antisymm
  · exact Finset.min'_le _ i (mem_support_add_single.mpr (Or.inl rfl))
  · refine Finset.le_min' _ _ _ ?_
    intro k hk
    rcases mem_support_add_single.mp hk with rfl | hkm
    · exact le_rfl
    · exact hle k hkm

private lemma add_single_sub_single {ι : Type w} (m : ι →₀ ℕ) (i : ι) :
    (m + Finsupp.single i 1) - Finsupp.single i 1 = m := by
  classical
  ext k
  simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hik : i = k
  · subst hik
    simp
  · simp [hik]

private noncomputable def pbwElem {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L)
    (m : ι →₀ ℕ) : UniversalEnvelopingAlgebra K L :=
  ((m.support.sort (· ≤ ·)).map (fun i => UniversalEnvelopingAlgebra.ι K (b i) ^ m i)).prod

private lemma pbwElem_zero {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L) :
    pbwElem b 0 = 1 := by
  simp [pbwElem]

private lemma pbwElem_add_single {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L)
    {m : ι →₀ ℕ} {i : ι} (hle : ∀ k ∈ m.support, i ≤ k) :
    pbwElem b (m + Finsupp.single i 1) =
      UniversalEnvelopingAlgebra.ι K (b i) * pbwElem b m := by
  classical
  unfold pbwElem
  by_cases hi : i ∈ m.support
  · have hsupp : (m + Finsupp.single i 1).support = m.support := by
      ext k
      rw [mem_support_add_single]
      exact ⟨fun h => h.elim (fun hk => hk ▸ hi) id, fun h => Or.inr h⟩
    have hins : insert i (m.support.erase i) = m.support := Finset.insert_erase hi
    have hsort : m.support.sort (· ≤ ·) = i :: (m.support.erase i).sort (· ≤ ·) := by
      conv_lhs => rw [← hins]
      exact Finset.sort_insert (· ≤ ·) (fun k hk => hle k (Finset.mem_of_mem_erase hk))
        (Finset.notMem_erase i m.support)
    rw [hsupp, hsort]
    simp only [List.map_cons, List.prod_cons, Finsupp.add_apply, Finsupp.single_eq_same, pow_succ']
    rw [mul_assoc]
    congr 2
    apply congrArg List.prod
    refine List.map_congr_left ?_
    intro k hk
    have hne : k ≠ i := (Finset.mem_erase.mp ((Finset.mem_sort (· ≤ ·)).mp hk)).1
    simp only [Finsupp.single_apply, if_neg hne.symm, add_zero]
  · have hsupp : (m + Finsupp.single i 1).support = insert i m.support := by
      ext k
      rw [mem_support_add_single, Finset.mem_insert]
    rw [hsupp, Finset.sort_insert (· ≤ ·) hle hi]
    simp only [List.map_cons, List.prod_cons, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.notMem_support_iff.mp hi, zero_add, pow_one]
    congr 1
    apply congrArg List.prod
    refine List.map_congr_left ?_
    intro k hk
    have hk' : k ∈ m.support := (Finset.mem_sort (· ≤ ·)).mp hk
    have hne : k ≠ i := fun h => hi (h ▸ hk')
    simp only [Finsupp.single_apply, if_neg hne.symm, add_zero]

private noncomputable def pbwBasisVec {K : Type u} [Field K] {ι : Type w} (m : ι →₀ ℕ) :
    (ι →₀ ℕ) →₀ K :=
  Finsupp.single m (1 : K)

private noncomputable def pbwActOf {K : Type u} [Field K] {ι : Type w}
    (f : ι → (ι →₀ ℕ) → ((ι →₀ ℕ) →₀ K)) (i : ι) (m : ι →₀ ℕ) : (ι →₀ ℕ) →₀ K :=
  pbwBasisVec (m + Finsupp.single i 1) + f i m

private noncomputable def pbwOpOf {K : Type u} [Field K] {ι : Type w}
    (f : ι → (ι →₀ ℕ) → ((ι →₀ ℕ) →₀ K)) (i : ι) :
    ((ι →₀ ℕ) →₀ K) →ₗ[K] ((ι →₀ ℕ) →₀ K) :=
  Finsupp.linearCombination K (pbwActOf f i)

private noncomputable def pbwRhoOf {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} (b : Module.Basis ι K L)
    (f : ι → (ι →₀ ℕ) → ((ι →₀ ℕ) →₀ K)) :
    L →ₗ[K] Module.End K ((ι →₀ ℕ) →₀ K) :=
  b.constr K (pbwOpOf f)

private lemma pbwOpOf_basisVec {K : Type u} [Field K] {ι : Type w}
    (f : ι → (ι →₀ ℕ) → ((ι →₀ ℕ) →₀ K)) (i : ι) (m : ι →₀ ℕ) :
    pbwOpOf f i (pbwBasisVec m) = pbwActOf f i m := by
  simp [pbwOpOf, pbwBasisVec]

private lemma pbwRhoOf_basis {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} (b : Module.Basis ι K L)
    (f : ι → (ι →₀ ℕ) → ((ι →₀ ℕ) →₀ K)) (i : ι) :
    pbwRhoOf b f (b i) = pbwOpOf f i := by
  simp [pbwRhoOf]

private lemma pbwRhoOf_apply_eq_sum {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} (b : Module.Basis ι K L)
    (f : ι → (ι →₀ ℕ) → ((ι →₀ ℕ) →₀ K)) (x : L) (v : (ι →₀ ℕ) →₀ K) :
    pbwRhoOf b f x v = ∑ i ∈ (b.repr x).support, (b.repr x) i • pbwOpOf f i v := by
  conv_lhs => rw [← b.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, pbwRhoOf_basis]

private noncomputable def pbwTailAt {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L) :
    ℕ → ι → (ι →₀ ℕ) → ((ι →₀ ℕ) →₀ K)
  | 0, _, _ => 0
  | d + 1, i, m =>
    if h : ∀ k ∈ m.support, i ≤ k then 0
    else
      let hne : m.support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact h (by simp [hempty])
      let j : ι := m.support.min' hne
      let m' : ι →₀ ℕ := m - Finsupp.single j 1
      pbwOpOf (pbwTailAt b d) j (pbwTailAt b d i m') +
        pbwRhoOf b (pbwTailAt b d) ⁅b i, b j⁆ (pbwBasisVec m')

private lemma pbwOpOf_deg_bound {K : Type u} [Field K] {ι : Type w}
    {f : ι → (ι →₀ ℕ) → ((ι →₀ ℕ) →₀ K)} {d : ℕ}
    (hf : ∀ i m, monDeg m ≤ d → ∀ n ∈ (f i m).support, monDeg n ≤ monDeg m)
    {i : ι} {v : (ι →₀ ℕ) →₀ K} {k : ℕ} (hk : k ≤ d)
    (hv : ∀ m ∈ v.support, monDeg m ≤ k) :
    ∀ n ∈ (pbwOpOf f i v).support, monDeg n ≤ k + 1 := by
  classical
  have hlin : pbwOpOf f i v = v.sum (fun m c => c • pbwActOf f i m) := by
    simp [pbwOpOf, Finsupp.linearCombination_apply]
  rw [hlin]
  intro n hn
  have hex : ∃ m ∈ v.support, n ∈ (v m • pbwActOf f i m).support := by
    by_contra hall
    push Not at hall
    have hzero : (v.sum fun m c => c • pbwActOf f i m) n = 0 := by
      rw [Finsupp.sum_apply]
      refine Finset.sum_eq_zero fun m hm => ?_
      exact Finsupp.notMem_support_iff.mp (hall m hm)
    exact (Finsupp.mem_support_iff.mp hn) hzero
  obtain ⟨m, hm, hnm⟩ := hex
  have hact : n ∈ (pbwActOf f i m).support := Finsupp.support_smul hnm
  have hmk : monDeg m ≤ k := hv m hm
  have hmd : monDeg m ≤ d := le_trans hmk hk
  rcases Finset.mem_union.mp (Finsupp.support_add hact) with h1 | h2
  · have hneq : n = m + Finsupp.single i 1 :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
    rw [hneq, monDeg_add_single]
    omega
  · have hdeg := hf i m hmd n h2
    omega

private lemma pbwRhoOf_deg_bound {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} (b : Module.Basis ι K L)
    {f : ι → (ι →₀ ℕ) → ((ι →₀ ℕ) →₀ K)} {d : ℕ}
    (hf : ∀ i m, monDeg m ≤ d → ∀ n ∈ (f i m).support, monDeg n ≤ monDeg m)
    (x : L) {v : (ι →₀ ℕ) →₀ K} {k : ℕ} (hk : k ≤ d)
    (hv : ∀ m ∈ v.support, monDeg m ≤ k) :
    ∀ n ∈ (pbwRhoOf b f x v).support, monDeg n ≤ k + 1 := by
  classical
  rw [pbwRhoOf_apply_eq_sum]
  intro n hn
  have hex : ∃ i ∈ (b.repr x).support, n ∈ ((b.repr x) i • pbwOpOf f i v).support := by
    by_contra hall
    push Not at hall
    have hzero : (∑ i ∈ (b.repr x).support, (b.repr x) i • pbwOpOf f i v) n = 0 := by
      rw [Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i hi => ?_
      exact Finsupp.notMem_support_iff.mp (hall i hi)
    exact (Finsupp.mem_support_iff.mp hn) hzero
  obtain ⟨i, _, hni⟩ := hex
  exact pbwOpOf_deg_bound hf hk hv n (Finsupp.support_smul hni)

private lemma pbwTailAt_deg_bound {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L) :
    ∀ (d : ℕ) (i : ι) (m : ι →₀ ℕ), monDeg m ≤ d →
      ∀ n ∈ (pbwTailAt b d i m).support, monDeg n ≤ monDeg m := by
  intro d
  induction d with
  | zero =>
    intro i m _ n hn
    simp [pbwTailAt] at hn
  | succ d ih =>
    intro i m hm n hn
    simp only [pbwTailAt] at hn
    split_ifs at hn with hle
    · simp at hn
    · have hne : m.support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact hle (by simp [hempty])
      set j : ι := m.support.min' hne
      set m' : ι →₀ ℕ := m - Finsupp.single j 1
      have hj : j ∈ m.support := Finset.min'_mem m.support hne
      have hdegm' : monDeg m' + 1 = monDeg m := monDeg_sub_single hj
      have hm'd : monDeg m' ≤ d := by omega
      rcases Finset.mem_union.mp (Finsupp.support_add hn) with h1 | h2
      · have hbound := pbwOpOf_deg_bound ih hm'd (ih i m' hm'd) n h1
        omega
      · have hvec : ∀ r ∈ (pbwBasisVec (K := K) m').support, monDeg r ≤ monDeg m' := by
          intro r hr
          have : r = m' := Finset.mem_singleton.mp (Finsupp.support_single_subset hr)
          rw [this]
        have hbound := pbwRhoOf_deg_bound b ih ⁅b i, b j⁆ hm'd hvec n h2
        omega

private lemma pbwOpOf_eq_on {K : Type u} [Field K] {ι : Type w}
    {f g : ι → (ι →₀ ℕ) → ((ι →₀ ℕ) →₀ K)} {i : ι} {v : (ι →₀ ℕ) →₀ K}
    (h : ∀ m ∈ v.support, f i m = g i m) :
    pbwOpOf f i v = pbwOpOf g i v := by
  simp only [pbwOpOf, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun m hm => ?_
  simp [pbwActOf, h m hm]

private lemma pbwRhoOf_eq_on {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} (b : Module.Basis ι K L)
    {f g : ι → (ι →₀ ℕ) → ((ι →₀ ℕ) →₀ K)} {x : L} {v : (ι →₀ ℕ) →₀ K}
    (h : ∀ i, ∀ m ∈ v.support, f i m = g i m) :
    pbwRhoOf b f x v = pbwRhoOf b g x v := by
  rw [pbwRhoOf_apply_eq_sum, pbwRhoOf_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pbwOpOf_eq_on (h i)]

private lemma pbwTailAt_stable {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L) :
    ∀ (d d' : ℕ), d ≤ d' → ∀ (i : ι) (m : ι →₀ ℕ), monDeg m ≤ d →
      pbwTailAt b d' i m = pbwTailAt b d i m := by
  intro d
  induction d with
  | zero =>
    intro d' _ i m hm
    have hm0 : m = 0 := eq_zero_of_monDeg_eq_zero (Nat.eq_zero_of_le_zero hm)
    subst hm0
    cases d' with
    | zero => rfl
    | succ d' => simp [pbwTailAt]
  | succ d ih =>
    intro d' hdd' i m hm
    cases d' with
    | zero => omega
    | succ d' =>
      have hle' : d ≤ d' := Nat.le_of_succ_le_succ hdd'
      simp only [pbwTailAt]
      split_ifs with hle
      · rfl
      · have hne : m.support.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          exact hle (by simp [hempty])
        set j : ι := m.support.min' hne
        set m' : ι →₀ ℕ := m - Finsupp.single j 1
        have hj : j ∈ m.support := Finset.min'_mem m.support hne
        have hdegm' : monDeg m' + 1 = monDeg m := monDeg_sub_single hj
        have hm'd : monDeg m' ≤ d := by omega
        have htail : pbwTailAt b d' i m' = pbwTailAt b d i m' := ih d' hle' i m' hm'd
        rw [htail]
        congr 1
        · refine pbwOpOf_eq_on fun n hn => ?_
          have hnd : monDeg n ≤ d := le_trans (pbwTailAt_deg_bound b d i m' hm'd n hn) hm'd
          exact ih d' hle' j n hnd
        · refine pbwRhoOf_eq_on b fun k n hn => ?_
          have hnm' : n = m' := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
          rw [hnm']
          exact ih d' hle' k m' hm'd

private noncomputable def pbwTail {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L)
    (i : ι) (m : ι →₀ ℕ) : (ι →₀ ℕ) →₀ K :=
  pbwTailAt b (monDeg m) i m

private noncomputable def pbwOp {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L)
    (i : ι) : Module.End K ((ι →₀ ℕ) →₀ K) :=
  pbwOpOf (pbwTail b) i

private noncomputable def pbwRho {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L) :
    L →ₗ[K] Module.End K ((ι →₀ ℕ) →₀ K) :=
  pbwRhoOf b (pbwTail b)

private lemma pbwTail_deg_bound {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L)
    (i : ι) (m : ι →₀ ℕ) :
    ∀ n ∈ (pbwTail b i m).support, monDeg n ≤ monDeg m :=
  pbwTailAt_deg_bound b (monDeg m) i m le_rfl

private lemma pbwTail_eq_tailAt {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L)
    {d : ℕ} {i : ι} {m : ι →₀ ℕ} (hm : monDeg m ≤ d) :
    pbwTail b i m = pbwTailAt b d i m :=
  (pbwTailAt_stable b (monDeg m) d hm i m le_rfl).symm

private lemma pbwTail_of_le {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L)
    {i : ι} {m : ι →₀ ℕ} (hle : ∀ k ∈ m.support, i ≤ k) :
    pbwTail b i m = 0 := by
  rw [pbwTail_eq_tailAt b (d := monDeg m + 1) (Nat.le_succ _)]
  simp only [pbwTailAt, dif_pos hle]

private lemma pbwOp_basisVec {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L)
    (i : ι) (m : ι →₀ ℕ) :
    pbwOp b i (pbwBasisVec m) = pbwBasisVec (m + Finsupp.single i 1) + pbwTail b i m :=
  pbwOpOf_basisVec (pbwTail b) i m

private lemma pbwOp_of_le {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L)
    {i : ι} {m : ι →₀ ℕ} (hle : ∀ k ∈ m.support, i ≤ k) :
    pbwOp b i (pbwBasisVec m) = pbwBasisVec (m + Finsupp.single i 1) := by
  rw [pbwOp_basisVec, pbwTail_of_le b hle, add_zero]

private lemma pbwOp_rec {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L)
    {i : ι} {m : ι →₀ ℕ} (hnot : ¬ ∀ k ∈ m.support, i ≤ k) :
    let hne : m.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hnot (by simp [hempty])
    let j : ι := m.support.min' hne
    let m' : ι →₀ ℕ := m - Finsupp.single j 1
    pbwOp b i (pbwBasisVec m) =
      pbwOp b j (pbwOp b i (pbwBasisVec m')) + pbwRho b ⁅b i, b j⁆ (pbwBasisVec m') := by
  intro hne j m'
  have hj : j ∈ m.support := Finset.min'_mem m.support hne
  have hdegm' : monDeg m' + 1 = monDeg m := monDeg_sub_single hj
  have hji : j < i := by
    push Not at hnot
    obtain ⟨k, hk, hki⟩ := hnot
    exact lt_of_le_of_lt (Finset.min'_le m.support k hk) hki
  have hjle : ∀ k ∈ (m' + Finsupp.single i 1).support, j ≤ k := by
    intro k hk
    rcases mem_support_add_single.mp hk with rfl | hkm'
    · exact le_of_lt hji
    · exact Finset.min'_le m.support k (support_sub_single_subset hkm')
  have htail_eq : pbwTail b i m =
      pbwOp b j (pbwTail b i m') + pbwRho b ⁅b i, b j⁆ (pbwBasisVec m') := by
    have hstep : pbwTail b i m =
        pbwOpOf (pbwTailAt b (monDeg m')) j (pbwTailAt b (monDeg m') i m') +
          pbwRhoOf b (pbwTailAt b (monDeg m')) ⁅b i, b j⁆ (pbwBasisVec m') := by
      unfold pbwTail
      rw [← hdegm']
      simp only [pbwTailAt, dif_neg hnot]
      rfl
    rw [hstep]
    have h1 : pbwTailAt b (monDeg m') i m' = pbwTail b i m' := rfl
    rw [h1]
    exact congrArg₂ (· + ·)
      (pbwOpOf_eq_on fun n hn => (pbwTail_eq_tailAt b (pbwTail_deg_bound b i m' n hn)).symm)
      (pbwRhoOf_eq_on b fun k n hn => by
        have hnm' : n = m' := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
        rw [hnm']
        exact (pbwTail_eq_tailAt b le_rfl).symm)
  have hlead : pbwOp b j (pbwBasisVec (m' + Finsupp.single i 1)) =
      pbwBasisVec (m + Finsupp.single i 1) := by
    rw [pbwOp_of_le b hjle]
    congr 1
    rw [add_right_comm, sub_single_add_single hj]
  rw [pbwOp_basisVec, htail_eq, ← hlead, ← add_assoc, ← map_add, ← pbwOp_basisVec]

private lemma pbwOp_comm_of_le {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L)
    {i₁ i₂ : ι} (hlt : i₂ < i₁) {m : ι →₀ ℕ} (hle : ∀ k ∈ m.support, i₂ ≤ k) :
    pbwOp b i₁ (pbwOp b i₂ (pbwBasisVec m)) - pbwOp b i₂ (pbwOp b i₁ (pbwBasisVec m)) =
      pbwRho b ⁅b i₁, b i₂⁆ (pbwBasisVec m) := by
  rw [pbwOp_of_le b hle]
  have hnot : ¬ ∀ k ∈ (m + Finsupp.single i₂ 1).support, i₁ ≤ k := by
    intro hall
    exact not_le_of_gt hlt (hall i₂ (mem_support_add_single.mpr (Or.inl rfl)))
  have hrec := pbwOp_rec b (i := i₁) (m := m + Finsupp.single i₂ 1) hnot
  dsimp only at hrec
  have hmin : (m + Finsupp.single i₂ 1).support.min'
      (by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact hnot (by simp [hempty])) = i₂ :=
    min_of_add_single hle _
  rw [hmin, add_single_sub_single] at hrec
  rw [hrec]
  abel

private lemma pbwRho_comm_of_basis {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L)
    {v : (ι →₀ ℕ) →₀ K}
    (hbasis : ∀ (i₁ i₂ : ι),
      pbwOp b i₁ (pbwOp b i₂ v) - pbwOp b i₂ (pbwOp b i₁ v) = pbwRho b ⁅b i₁, b i₂⁆ v)
    (x y : L) :
    pbwRho b x (pbwRho b y v) - pbwRho b y (pbwRho b x v) = pbwRho b ⁅x, y⁆ v := by
  have hxy_lhs : pbwRho b x (pbwRho b y v) =
      ∑ i₁ ∈ (b.repr x).support, ∑ i₂ ∈ (b.repr y).support,
        (b.repr x) i₁ • (b.repr y) i₂ • pbwOp b i₁ (pbwOp b i₂ v) := by
    rw [pbwRho, pbwRhoOf_apply_eq_sum]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [pbwRhoOf_apply_eq_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [map_smul]
    rfl
  have hyx_lhs : pbwRho b y (pbwRho b x v) =
      ∑ i₁ ∈ (b.repr x).support, ∑ i₂ ∈ (b.repr y).support,
        (b.repr x) i₁ • (b.repr y) i₂ • pbwOp b i₂ (pbwOp b i₁ v) := by
    rw [pbwRho, pbwRhoOf_apply_eq_sum]
    calc
      ∑ i₂ ∈ (b.repr y).support, (b.repr y) i₂ • pbwOp b i₂ (pbwRho b x v)
          = ∑ i₂ ∈ (b.repr y).support, ∑ i₁ ∈ (b.repr x).support,
              (b.repr x) i₁ • (b.repr y) i₂ • pbwOp b i₂ (pbwOp b i₁ v) := by
            refine Finset.sum_congr rfl fun i₂ _ => ?_
            rw [pbwRho, pbwRhoOf_apply_eq_sum, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i₁ _ => ?_
            rw [map_smul, smul_comm]
            rfl
      _ = ∑ i₁ ∈ (b.repr x).support, ∑ i₂ ∈ (b.repr y).support,
            (b.repr x) i₁ • (b.repr y) i₂ • pbwOp b i₂ (pbwOp b i₁ v) := Finset.sum_comm
  have hrhs : pbwRho b ⁅x, y⁆ v =
      ∑ i₁ ∈ (b.repr x).support, ∑ i₂ ∈ (b.repr y).support,
        (b.repr x) i₁ • (b.repr y) i₂ • pbwRho b ⁅b i₁, b i₂⁆ v := by
    conv_lhs => rw [← b.linearCombination_repr x, ← b.linearCombination_repr y]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      finset_sum_lie, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [finset_lie_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [smul_lie, lie_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
  rw [hxy_lhs, hyx_lhs, hrhs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [← smul_sub, ← smul_sub, hbasis i₁ i₂]

private lemma pbwOp_comm_deg {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L) :
    ∀ (d : ℕ) (i₁ i₂ : ι) (m : ι →₀ ℕ), monDeg m ≤ d →
      pbwOp b i₁ (pbwOp b i₂ (pbwBasisVec m)) - pbwOp b i₂ (pbwOp b i₁ (pbwBasisVec m)) =
        pbwRho b ⁅b i₁, b i₂⁆ (pbwBasisVec m) := by
  intro d
  induction d with
  | zero =>
    intro i₁ i₂ m hm
    have hm0 : m = 0 := eq_zero_of_monDeg_eq_zero (Nat.eq_zero_of_le_zero hm)
    subst hm0
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have h := pbwOp_comm_of_le b hlt (m := 0) (by simp)
      rw [← lie_skew (b i₂) (b i₁), map_neg, LinearMap.neg_apply] at h
      calc
        pbwOp b i₁ (pbwOp b i₂ (pbwBasisVec 0)) - pbwOp b i₂ (pbwOp b i₁ (pbwBasisVec 0))
            = -(pbwOp b i₂ (pbwOp b i₁ (pbwBasisVec 0)) -
                pbwOp b i₁ (pbwOp b i₂ (pbwBasisVec 0))) := by abel
        _ = -(-pbwRho b ⁅b i₁, b i₂⁆ (pbwBasisVec 0)) := by rw [h]
        _ = pbwRho b ⁅b i₁, b i₂⁆ (pbwBasisVec 0) := neg_neg _
    · simp
    · exact pbwOp_comm_of_le b hgt (by simp)
  | succ d ih =>
    have ih_vec : ∀ (x y : L) (v : (ι →₀ ℕ) →₀ K),
        (∀ r ∈ v.support, monDeg r ≤ d) →
        pbwRho b x (pbwRho b y v) - pbwRho b y (pbwRho b x v) = pbwRho b ⁅x, y⁆ v := by
      intro x y v hv
      refine pbwRho_comm_of_basis b ?_ x y
      intro i₁ i₂
      conv_lhs => rw [← Finsupp.sum_single v]
      conv_rhs => rw [← Finsupp.sum_single v]
      simp only [Finsupp.sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hsr : Finsupp.single r (v r) = v r • pbwBasisVec (K := K) r := by
        simp [pbwBasisVec]
      rw [hsr, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub,
        ih i₁ i₂ r (hv r hr)]
    have hstep : ∀ (i₁ i₂ : ι) (m : ι →₀ ℕ), i₂ < i₁ → monDeg m ≤ d + 1 →
        pbwOp b i₁ (pbwOp b i₂ (pbwBasisVec m)) - pbwOp b i₂ (pbwOp b i₁ (pbwBasisVec m)) =
          pbwRho b ⁅b i₁, b i₂⁆ (pbwBasisVec m) := by
      intro i₁ i₂ m hlt hm
      by_cases hle : ∀ k ∈ m.support, i₂ ≤ k
      · exact pbwOp_comm_of_le b hlt hle
      · have hnot₁ : ¬ ∀ k ∈ m.support, i₁ ≤ k := by
          intro hall
          exact hle fun k hk => le_trans (le_of_lt hlt) (hall k hk)
        have hne : m.support.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          exact hle (by simp [hempty])
        set j : ι := m.support.min' hne
        set m' : ι →₀ ℕ := m - Finsupp.single j 1
        have hj : j ∈ m.support := Finset.min'_mem m.support hne
        have hdegm' : monDeg m' + 1 = monDeg m := monDeg_sub_single hj
        have hm'd : monDeg m' ≤ d := by omega
        have hji₂ : j < i₂ := by
          push Not at hle
          obtain ⟨k, hk, hki⟩ := hle
          exact lt_of_le_of_lt (Finset.min'_le m.support k hk) hki
        have hji₁ : j < i₁ := lt_trans hji₂ hlt
        have hjm' : ∀ k ∈ m'.support, j ≤ k := fun k hk =>
          Finset.min'_le m.support k (support_sub_single_subset hk)
        have hem : pbwBasisVec (K := K) m = pbwOp b j (pbwBasisVec m') := by
          rw [pbwOp_of_le b hjm', sub_single_add_single hj]
        have hrec₂ : pbwOp b i₂ (pbwBasisVec m) =
            pbwOp b j (pbwOp b i₂ (pbwBasisVec m')) + pbwRho b ⁅b i₂, b j⁆ (pbwBasisVec m') :=
          pbwOp_rec b hle
        have hrec₁ : pbwOp b i₁ (pbwBasisVec m) =
            pbwOp b j (pbwOp b i₁ (pbwBasisVec m')) + pbwRho b ⁅b i₁, b j⁆ (pbwBasisVec m') :=
          pbwOp_rec b hnot₁
        have hcomm_i₁_j : pbwOp b i₁ (pbwOp b j (pbwOp b i₂ (pbwBasisVec m'))) -
            pbwOp b j (pbwOp b i₁ (pbwOp b i₂ (pbwBasisVec m'))) =
            pbwRho b ⁅b i₁, b j⁆ (pbwOp b i₂ (pbwBasisVec m')) := by
          rw [pbwOp_basisVec b i₂ m', map_add, map_add, map_add, map_add, map_add]
          have h1 : pbwOp b i₁ (pbwOp b j (pbwBasisVec (m' + Finsupp.single i₂ 1))) -
              pbwOp b j (pbwOp b i₁ (pbwBasisVec (m' + Finsupp.single i₂ 1))) =
              pbwRho b ⁅b i₁, b j⁆ (pbwBasisVec (m' + Finsupp.single i₂ 1)) := by
            refine pbwOp_comm_of_le b hji₁ fun k hk => ?_
            rcases mem_support_add_single.mp hk with rfl | hkm'
            · exact le_of_lt hji₂
            · exact hjm' k hkm'
          have h2 : pbwOp b i₁ (pbwOp b j (pbwTail b i₂ m')) -
              pbwOp b j (pbwOp b i₁ (pbwTail b i₂ m')) =
              pbwRho b ⁅b i₁, b j⁆ (pbwTail b i₂ m') := by
            have := ih_vec (b i₁) (b j) (pbwTail b i₂ m') fun r hr =>
              le_trans (pbwTail_deg_bound b i₂ m' r hr) hm'd
            simpa only [pbwRho, pbwRhoOf_basis, pbwOp] using this
          rw [← h1, ← h2]
          abel
        have hcomm_i₂_j : pbwOp b i₂ (pbwOp b j (pbwOp b i₁ (pbwBasisVec m'))) -
            pbwOp b j (pbwOp b i₂ (pbwOp b i₁ (pbwBasisVec m'))) =
            pbwRho b ⁅b i₂, b j⁆ (pbwOp b i₁ (pbwBasisVec m')) := by
          rw [pbwOp_basisVec b i₁ m', map_add, map_add, map_add, map_add, map_add]
          have h1 : pbwOp b i₂ (pbwOp b j (pbwBasisVec (m' + Finsupp.single i₁ 1))) -
              pbwOp b j (pbwOp b i₂ (pbwBasisVec (m' + Finsupp.single i₁ 1))) =
              pbwRho b ⁅b i₂, b j⁆ (pbwBasisVec (m' + Finsupp.single i₁ 1)) := by
            refine pbwOp_comm_of_le b hji₂ fun k hk => ?_
            rcases mem_support_add_single.mp hk with rfl | hkm'
            · exact le_of_lt hji₁
            · exact hjm' k hkm'
          have h2 : pbwOp b i₂ (pbwOp b j (pbwTail b i₁ m')) -
              pbwOp b j (pbwOp b i₂ (pbwTail b i₁ m')) =
              pbwRho b ⁅b i₂, b j⁆ (pbwTail b i₁ m') := by
            have := ih_vec (b i₂) (b j) (pbwTail b i₁ m') fun r hr =>
              le_trans (pbwTail_deg_bound b i₁ m' r hr) hm'd
            simpa only [pbwRho, pbwRhoOf_basis, pbwOp] using this
          rw [← h1, ← h2]
          abel
        have hvm' : ∀ r ∈ (pbwBasisVec (K := K) m').support, monDeg r ≤ d := by
          intro r hr
          have : r = m' := Finset.mem_singleton.mp (Finsupp.support_single_subset hr)
          rw [this]
          exact hm'd
        have hA := ih i₁ i₂ m' hm'd
        have hB : pbwRho b ⁅b i₁, b j⁆ (pbwOp b i₂ (pbwBasisVec m')) -
            pbwOp b i₂ (pbwRho b ⁅b i₁, b j⁆ (pbwBasisVec m')) =
            pbwRho b ⁅⁅b i₁, b j⁆, b i₂⁆ (pbwBasisVec m') := by
          simpa only [pbwRho, pbwRhoOf_basis, pbwOp] using
            ih_vec ⁅b i₁, b j⁆ (b i₂) (pbwBasisVec m') hvm'
        have hC : pbwOp b i₁ (pbwRho b ⁅b i₂, b j⁆ (pbwBasisVec m')) -
            pbwRho b ⁅b i₂, b j⁆ (pbwOp b i₁ (pbwBasisVec m')) =
            pbwRho b ⁅b i₁, ⁅b i₂, b j⁆⁆ (pbwBasisVec m') := by
          simpa only [pbwRho, pbwRhoOf_basis, pbwOp] using
            ih_vec (b i₁) ⁅b i₂, b j⁆ (pbwBasisVec m') hvm'
        have hD : pbwRho b ⁅b i₁, b i₂⁆ (pbwOp b j (pbwBasisVec m')) -
            pbwOp b j (pbwRho b ⁅b i₁, b i₂⁆ (pbwBasisVec m')) =
            pbwRho b ⁅⁅b i₁, b i₂⁆, b j⁆ (pbwBasisVec m') := by
          simpa only [pbwRho, pbwRhoOf_basis, pbwOp] using
            ih_vec ⁅b i₁, b i₂⁆ (b j) (pbwBasisVec m') hvm'
        have hjac : ⁅b i₁, ⁅b i₂, b j⁆⁆ + ⁅⁅b i₁, b j⁆, b i₂⁆ - ⁅⁅b i₁, b i₂⁆, b j⁆ = 0 := by
          have hl := leibniz_lie (b i₁) (b i₂) (b j)
          have hsk : ⁅⁅b i₁, b j⁆, b i₂⁆ = -⁅b i₂, ⁅b i₁, b j⁆⁆ := by
            rw [← lie_skew]
          rw [hl, hsk]
          abel
        have hjac_app : pbwRho b ⁅b i₁, ⁅b i₂, b j⁆⁆ (pbwBasisVec m') +
            pbwRho b ⁅⁅b i₁, b j⁆, b i₂⁆ (pbwBasisVec m') -
            pbwRho b ⁅⁅b i₁, b i₂⁆, b j⁆ (pbwBasisVec m') = 0 := by
          have : pbwRho b (⁅b i₁, ⁅b i₂, b j⁆⁆ + ⁅⁅b i₁, b j⁆, b i₂⁆ - ⁅⁅b i₁, b i₂⁆, b j⁆)
              (pbwBasisVec m') = 0 := by rw [hjac, map_zero, LinearMap.zero_apply]
          simpa only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] using this
        have h1 : pbwOp b i₁ (pbwOp b i₂ (pbwBasisVec m)) - pbwOp b i₂ (pbwOp b i₁ (pbwBasisVec m)) =
            pbwOp b j (pbwOp b i₁ (pbwOp b i₂ (pbwBasisVec m')) -
              pbwOp b i₂ (pbwOp b i₁ (pbwBasisVec m'))) +
            (pbwOp b i₁ (pbwOp b j (pbwOp b i₂ (pbwBasisVec m'))) -
              pbwOp b j (pbwOp b i₁ (pbwOp b i₂ (pbwBasisVec m')))) -
            (pbwOp b i₂ (pbwOp b j (pbwOp b i₁ (pbwBasisVec m'))) -
              pbwOp b j (pbwOp b i₂ (pbwOp b i₁ (pbwBasisVec m')))) +
            pbwOp b i₁ (pbwRho b ⁅b i₂, b j⁆ (pbwBasisVec m')) -
            pbwOp b i₂ (pbwRho b ⁅b i₁, b j⁆ (pbwBasisVec m')) := by
          rw [hrec₂, hrec₁, map_add, map_add, map_sub]
          abel
        rw [h1, hA, hcomm_i₁_j, hcomm_i₂_j]
        have h2 : pbwOp b j (pbwRho b ⁅b i₁, b i₂⁆ (pbwBasisVec m')) +
            pbwRho b ⁅b i₁, b j⁆ (pbwOp b i₂ (pbwBasisVec m')) -
            pbwRho b ⁅b i₂, b j⁆ (pbwOp b i₁ (pbwBasisVec m')) +
            pbwOp b i₁ (pbwRho b ⁅b i₂, b j⁆ (pbwBasisVec m')) -
            pbwOp b i₂ (pbwRho b ⁅b i₁, b j⁆ (pbwBasisVec m')) =
            pbwRho b ⁅b i₁, b i₂⁆ (pbwOp b j (pbwBasisVec m')) -
            (pbwRho b ⁅b i₁, b i₂⁆ (pbwOp b j (pbwBasisVec m')) -
              pbwOp b j (pbwRho b ⁅b i₁, b i₂⁆ (pbwBasisVec m'))) +
            (pbwOp b i₁ (pbwRho b ⁅b i₂, b j⁆ (pbwBasisVec m')) -
              pbwRho b ⁅b i₂, b j⁆ (pbwOp b i₁ (pbwBasisVec m'))) +
            (pbwRho b ⁅b i₁, b j⁆ (pbwOp b i₂ (pbwBasisVec m')) -
              pbwOp b i₂ (pbwRho b ⁅b i₁, b j⁆ (pbwBasisVec m'))) := by abel
        rw [h2, hD, hC, hB, ← hem]
        have h3 : pbwRho b ⁅b i₁, b i₂⁆ (pbwBasisVec m) -
            pbwRho b ⁅⁅b i₁, b i₂⁆, b j⁆ (pbwBasisVec m') +
            pbwRho b ⁅b i₁, ⁅b i₂, b j⁆⁆ (pbwBasisVec m') +
            pbwRho b ⁅⁅b i₁, b j⁆, b i₂⁆ (pbwBasisVec m') =
            pbwRho b ⁅b i₁, b i₂⁆ (pbwBasisVec m) +
            (pbwRho b ⁅b i₁, ⁅b i₂, b j⁆⁆ (pbwBasisVec m') +
              pbwRho b ⁅⁅b i₁, b j⁆, b i₂⁆ (pbwBasisVec m') -
              pbwRho b ⁅⁅b i₁, b i₂⁆, b j⁆ (pbwBasisVec m')) := by abel
        rw [h3, hjac_app, add_zero]
    intro i₁ i₂ m hm
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have h := hstep i₂ i₁ m hlt hm
      rw [← lie_skew (b i₂) (b i₁), map_neg, LinearMap.neg_apply] at h
      calc
        pbwOp b i₁ (pbwOp b i₂ (pbwBasisVec m)) - pbwOp b i₂ (pbwOp b i₁ (pbwBasisVec m))
            = -(pbwOp b i₂ (pbwOp b i₁ (pbwBasisVec m)) -
                pbwOp b i₁ (pbwOp b i₂ (pbwBasisVec m))) := by abel
        _ = -(-pbwRho b ⁅b i₁, b i₂⁆ (pbwBasisVec m)) := by rw [h]
        _ = pbwRho b ⁅b i₁, b i₂⁆ (pbwBasisVec m) := neg_neg _
    · simp
    · exact hstep i₁ i₂ m hgt hm

private noncomputable def pbwLieHom {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L) :
    letI : LieRing (Module.End K ((ι →₀ ℕ) →₀ K)) := LieRing.ofAssociativeRing
    L →ₗ⁅K⁆ Module.End K ((ι →₀ ℕ) →₀ K) :=
  letI : LieRing (Module.End K ((ι →₀ ℕ) →₀ K)) := LieRing.ofAssociativeRing
  { pbwRho b with
    map_lie' := fun {x y} => by
      apply LinearMap.ext
      intro v
      change pbwRho b ⁅x, y⁆ v = pbwRho b x (pbwRho b y v) - pbwRho b y (pbwRho b x v)
      symm
      refine pbwRho_comm_of_basis b ?_ x y
      intro i₁ i₂
      conv_lhs => rw [← Finsupp.sum_single v]
      conv_rhs => rw [← Finsupp.sum_single v]
      simp only [Finsupp.sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsr : Finsupp.single r (v r) = v r • pbwBasisVec (K := K) r := by
        simp [pbwBasisVec]
      rw [hsr, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub,
        pbwOp_comm_deg b (monDeg r) i₁ i₂ r le_rfl] }

private noncomputable def pbwPhi {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L) :
    UniversalEnvelopingAlgebra K L →ₐ[K] Module.End K ((ι →₀ ℕ) →₀ K) :=
  letI : LieRing (Module.End K ((ι →₀ ℕ) →₀ K)) := LieRing.ofAssociativeRing
  UniversalEnvelopingAlgebra.lift K (pbwLieHom b)

private lemma pbwPhi_ι {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L) (x : L) :
    pbwPhi b (UniversalEnvelopingAlgebra.ι K x) = pbwRho b x := by
  let : LieRing (Module.End K ((ι →₀ ℕ) →₀ K)) := LieRing.ofAssociativeRing
  exact UniversalEnvelopingAlgebra.lift_ι_apply K (pbwLieHom b) x

private lemma pbwPhi_pbwElem {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L)
    (m : ι →₀ ℕ) :
    pbwPhi b (pbwElem b m) (pbwBasisVec 0) = pbwBasisVec m := by
  have haux : ∀ (d : ℕ) (m : ι →₀ ℕ), monDeg m = d →
      pbwPhi b (pbwElem b m) (pbwBasisVec 0) = pbwBasisVec m := by
    intro d
    induction d with
    | zero =>
      intro m hm
      rw [eq_zero_of_monDeg_eq_zero hm, pbwElem_zero, map_one]
      rfl
    | succ d ih =>
      intro m hm
      have hne : m.support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
        rw [hempty, monDeg_zero] at hm
        omega
      set i : ι := m.support.min' hne
      set m' : ι →₀ ℕ := m - Finsupp.single i 1
      have hi : i ∈ m.support := Finset.min'_mem m.support hne
      have hle : ∀ k ∈ m'.support, i ≤ k := fun k hk =>
        Finset.min'_le m.support k (support_sub_single_subset hk)
      have hdegm' : monDeg m' = d := by
        have h1 : monDeg m' + 1 = monDeg m := monDeg_sub_single hi
        omega
      have hmul : pbwElem b m = UniversalEnvelopingAlgebra.ι K (b i) * pbwElem b m' := by
        conv_lhs => rw [← sub_single_add_single hi]
        exact pbwElem_add_single b hle
      rw [hmul, map_mul, Module.End.mul_apply, ih m' hdegm', pbwPhi_ι, pbwRho, pbwRhoOf_basis]
      change pbwOp b i (pbwBasisVec m') = pbwBasisVec m
      rw [pbwOp_of_le b hle, sub_single_add_single hi]
  exact haux (monDeg m) m rfl

private lemma pbwLinearIndependent {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L) :
    LinearIndependent K (pbwElem b) := by
  let eval0 : UniversalEnvelopingAlgebra K L →ₗ[K] ((ι →₀ ℕ) →₀ K) :=
    (LinearMap.applyₗ (pbwBasisVec (K := K) (ι := ι) 0)).comp (pbwPhi b).toLinearMap
  have hcomp : eval0 ∘ pbwElem b = fun m => Finsupp.single m (1 : K) := by
    ext m n
    exact congrArg (fun f => f n) (pbwPhi_pbwElem b m)
  refine LinearIndependent.of_comp eval0 ?_
  rw [hcomp]
  exact (Finsupp.basisSingleOne : Module.Basis (ι →₀ ℕ) K ((ι →₀ ℕ) →₀ K)).linearIndependent

private lemma pbwSpan_top {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L) :
    Submodule.span K (Set.range (pbwElem b)) = ⊤ := by
  let : LieRing (UniversalEnvelopingAlgebra K L) := LieRing.ofAssociativeRing
  let Sle (k : ℕ) : Submodule K (UniversalEnvelopingAlgebra K L) :=
    Submodule.span K {u | ∃ m : ι →₀ ℕ, monDeg m ≤ k ∧ u = pbwElem b m}
  have hSle_mono : ∀ {a c : ℕ}, a ≤ c → Sle a ≤ Sle c := by
    intro a c hac
    refine Submodule.span_mono ?_
    rintro u ⟨m, hm, rfl⟩
    exact ⟨m, le_trans hm hac, rfl⟩
  have hmem_Sle : ∀ (m : ι →₀ ℕ), pbwElem b m ∈ Sle (monDeg m) := fun m =>
    Submodule.subset_span ⟨m, le_rfl, rfl⟩
  have hmain : ∀ (d : ℕ) (i : ι) (m : ι →₀ ℕ), monDeg m ≤ d →
      UniversalEnvelopingAlgebra.ι K (b i) * pbwElem b m - pbwElem b (m + Finsupp.single i 1) ∈
        Sle (monDeg m) := by
    intro d
    induction d with
    | zero =>
      intro i m hm
      have hm0 : m = 0 := eq_zero_of_monDeg_eq_zero (Nat.eq_zero_of_le_zero hm)
      subst hm0
      rw [pbwElem_add_single b (by simp), sub_self]
      exact Submodule.zero_mem _
    | succ d ih =>
      have hmul_Sle : ∀ (k : ι) {v : UniversalEnvelopingAlgebra K L} {r : ℕ}, r ≤ d →
          v ∈ Sle r → UniversalEnvelopingAlgebra.ι K (b k) * v ∈ Sle (r + 1) := by
        intro k v r hr hv
        refine Submodule.span_induction (p := fun w _ =>
          UniversalEnvelopingAlgebra.ι K (b k) * w ∈ Sle (r + 1)) ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨n, hnr, rfl⟩
          have hdiff := ih k n (le_trans hnr hr)
          have h1 : pbwElem b (n + Finsupp.single k 1) ∈ Sle (r + 1) := by
            have := hmem_Sle (n + Finsupp.single k 1)
            rw [monDeg_add_single] at this
            exact hSle_mono (by omega) this
          have h2 : UniversalEnvelopingAlgebra.ι K (b k) * pbwElem b n -
              pbwElem b (n + Finsupp.single k 1) ∈ Sle (r + 1) :=
            hSle_mono (by omega) hdiff
          have := Submodule.add_mem _ h2 h1
          simpa using this
        · simp
        · intro w₁ w₂ _ _ hw₁ hw₂
          rw [mul_add]
          exact Submodule.add_mem _ hw₁ hw₂
        · intro c w _ hw
          rw [mul_smul_comm]
          exact Submodule.smul_mem _ c hw
      have hmul_L : ∀ (x : L) {m' : ι →₀ ℕ}, monDeg m' ≤ d →
          UniversalEnvelopingAlgebra.ι K x * pbwElem b m' ∈ Sle (monDeg m' + 1) := by
        intro x m' hm'
        rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
          map_sum, Finset.sum_mul]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [map_smul, smul_mul_assoc]
        exact Submodule.smul_mem _ _ (hmul_Sle k hm' (hmem_Sle m'))
      intro i m hm
      by_cases hle : ∀ k ∈ m.support, i ≤ k
      · rw [pbwElem_add_single b hle, sub_self]
        exact Submodule.zero_mem _
      · have hne : m.support.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          exact hle (by simp [hempty])
        set j : ι := m.support.min' hne
        set m' : ι →₀ ℕ := m - Finsupp.single j 1
        have hj : j ∈ m.support := Finset.min'_mem m.support hne
        have hdegm' : monDeg m' + 1 = monDeg m := monDeg_sub_single hj
        have hm'd : monDeg m' ≤ d := by omega
        have hji : j < i := by
          push Not at hle
          obtain ⟨k, hk, hki⟩ := hle
          exact lt_of_le_of_lt (Finset.min'_le m.support k hk) hki
        have hjm' : ∀ k ∈ m'.support, j ≤ k := fun k hk =>
          Finset.min'_le m.support k (support_sub_single_subset hk)
        have hjmi : ∀ k ∈ (m' + Finsupp.single i 1).support, j ≤ k := by
          intro k hk
          rcases mem_support_add_single.mp hk with rfl | hkm'
          · exact le_of_lt hji
          · exact hjm' k hkm'
        have hm_eq : pbwElem b m = UniversalEnvelopingAlgebra.ι K (b j) * pbwElem b m' := by
          conv_lhs => rw [← sub_single_add_single hj]
          exact pbwElem_add_single b hjm'
        have hmi_eq : pbwElem b (m + Finsupp.single i 1) =
            UniversalEnvelopingAlgebra.ι K (b j) * pbwElem b (m' + Finsupp.single i 1) := by
          have : m + Finsupp.single i 1 = (m' + Finsupp.single i 1) + Finsupp.single j 1 := by
            rw [add_right_comm, sub_single_add_single hj]
          rw [this]
          exact pbwElem_add_single b hjmi
        have hlie : UniversalEnvelopingAlgebra.ι K (b i) * UniversalEnvelopingAlgebra.ι K (b j) =
            UniversalEnvelopingAlgebra.ι K (b j) * UniversalEnvelopingAlgebra.ι K (b i) +
              UniversalEnvelopingAlgebra.ι K ⁅b i, b j⁆ := by
          have h := LieHom.map_lie (UniversalEnvelopingAlgebra.ι K) (b i) (b j)
          change UniversalEnvelopingAlgebra.ι K ⁅b i, b j⁆ =
            UniversalEnvelopingAlgebra.ι K (b i) * UniversalEnvelopingAlgebra.ι K (b j) -
              UniversalEnvelopingAlgebra.ι K (b j) * UniversalEnvelopingAlgebra.ι K (b i) at h
          rw [h]
          abel
        have hrew : UniversalEnvelopingAlgebra.ι K (b i) * pbwElem b m -
            pbwElem b (m + Finsupp.single i 1) =
            UniversalEnvelopingAlgebra.ι K (b j) *
              (UniversalEnvelopingAlgebra.ι K (b i) * pbwElem b m' -
                pbwElem b (m' + Finsupp.single i 1)) +
            UniversalEnvelopingAlgebra.ι K ⁅b i, b j⁆ * pbwElem b m' := by
          rw [hm_eq, hmi_eq, ← mul_assoc, hlie, add_mul, mul_assoc, mul_sub]
          abel
        rw [hrew, ← hdegm']
        exact Submodule.add_mem _
          (hmul_Sle j hm'd (ih i m' hm'd))
          (hmul_L ⁅b i, b j⁆ hm'd)
  let S : Submodule K (UniversalEnvelopingAlgebra K L) := Submodule.span K (Set.range (pbwElem b))
  have hSle_le_S : ∀ k, Sle k ≤ S := by
    intro k
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, _, rfl⟩
    exact Submodule.subset_span ⟨m, rfl⟩
  have hmul_S : ∀ (x : L) (u : UniversalEnvelopingAlgebra K L), u ∈ S →
      UniversalEnvelopingAlgebra.ι K x * u ∈ S := by
    intro x u hu
    refine Submodule.span_induction (p := fun w _ =>
      UniversalEnvelopingAlgebra.ι K x * w ∈ S) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨m, rfl⟩
      rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
        map_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      have hdiff := hSle_le_S (monDeg m) (hmain (monDeg m) i m le_rfl)
      have hlead : pbwElem b (m + Finsupp.single i 1) ∈ S := Submodule.subset_span ⟨_, rfl⟩
      simpa using Submodule.add_mem _ hdiff hlead
    · simp
    · intro w₁ w₂ _ _ hw₁ hw₂
      rw [mul_add]
      exact Submodule.add_mem _ hw₁ hw₂
    · intro c w _ hw
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hw
  let A : Subalgebra K (UniversalEnvelopingAlgebra K L) :=
    { carrier := {u | ∀ s ∈ S, u * s ∈ S}
      mul_mem' := fun {u v} hu hv s hs => by
        rw [mul_assoc]
        exact hu _ (hv s hs)
      one_mem' := fun s hs => by simpa using hs
      add_mem' := fun {u v} hu hv s hs => by
        rw [add_mul]
        exact S.add_mem (hu s hs) (hv s hs)
      zero_mem' := fun s _ => by simp
      algebraMap_mem' := fun c s hs => by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact S.smul_mem c hs }
  have hA_all : ∀ u : UniversalEnvelopingAlgebra K L, u ∈ A := by
    intro u
    obtain ⟨t, rfl⟩ := Quotient.exists_rep u
    change UniversalEnvelopingAlgebra.mkAlgHom K L t ∈ A
    induction t using TensorAlgebra.induction with
    | algebraMap c =>
      rw [AlgHom.commutes]
      exact A.algebraMap_mem c
    | ι x =>
      exact fun s hs => hmul_S x s hs
    | mul a c ha hc =>
      rw [map_mul]
      exact A.mul_mem ha hc
    | add a c ha hc =>
      rw [map_add]
      exact A.add_mem ha hc
  rw [eq_top_iff]
  intro u _
  have h1 : (1 : UniversalEnvelopingAlgebra K L) ∈ S := by
    rw [← pbwElem_zero b]
    exact Submodule.subset_span ⟨0, rfl⟩
  simpa using hA_all u 1 h1

private noncomputable def pbwBasis {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L) :
    Module.Basis (ι →₀ ℕ) K (UniversalEnvelopingAlgebra K L) :=
  Module.Basis.mk (pbwLinearIndependent b) (le_of_eq (pbwSpan_top b).symm)

private lemma pbwBasis_apply {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K L) (m : ι →₀ ℕ) :
    pbwBasis b m = pbwElem b m := by
  simp [pbwBasis]

private lemma isNoetherianRing_of_rightRetract {A : Type u} {B : Type v} [Ring A] [Ring B]
    (f : A →+* B) (π : B →+ A) (hπ_mul : ∀ (b : B) (a : A), π (b * f a) = π b * a)
    (hπ_one : π 1 = 1) (hB : IsNoetherianRing B) : IsNoetherianRing A := by
  rw [IsNoetherianRing, ← monotone_stabilizes_iff_noetherian]
  intro I
  let J : ℕ →o Ideal B :=
    { toFun := fun n => Submodule.span B (f '' (I n : Set A))
      monotone' := fun n m hnm => Submodule.span_mono (Set.image_mono (I.monotone hnm)) }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr hB J
  refine ⟨N, fun m hNm => le_antisymm (I.monotone hNm) ?_⟩
  intro a ha
  have hfa : f a ∈ J N := by
    rw [hN m hNm]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  let M : Ideal B :=
    { carrier := {x : B | ∀ r : B, π (r * x) ∈ I N}
      zero_mem' := fun r => by simp
      add_mem' := fun {x y} hx hy r => by
        rw [mul_add, map_add]
        exact (I N).add_mem (hx r) (hy r)
      smul_mem' := fun s {x} hx r => by
        change π (r * (s * x)) ∈ I N
        rw [← mul_assoc]
        exact hx (r * s) }
  have hJM : J N ≤ M := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ r
    rw [hπ_mul]
    exact (I N).smul_mem (π r) hx
  have haM : f a ∈ M := hJM hfa
  have h1 := haM 1
  rw [hπ_mul, hπ_one, one_mul] at h1
  exact h1

private lemma isNoetherianRing_subalgebra {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] (H : LieSubalgebra K L)
    (hL : IsNoetherianRing (UniversalEnvelopingAlgebra K L)) :
    IsNoetherianRing (UniversalEnvelopingAlgebra K H) := by
  classical
  let : LieRing (UniversalEnvelopingAlgebra K L) := LieRing.ofAssociativeRing
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl H.toSubmodule
  let bC := Module.Basis.ofVectorSpace K C
  let bH := Module.Basis.ofVectorSpace K H
  let ιC := Module.Basis.ofVectorSpaceIndex K C
  let ιH := Module.Basis.ofVectorSpaceIndex K H
  let : LinearOrder ιC := linearOrderOfSTO WellOrderingRel
  let : LinearOrder ιH := linearOrderOfSTO WellOrderingRel
  let eProd : (C × H) ≃ₗ[K] L :=
    (LinearEquiv.prodCongr (LinearEquiv.refl K C) (LinearEquiv.refl K H)).trans
      (Submodule.prodEquivOfIsCompl C H.toSubmodule hcompl.symm)
  let bSum : Module.Basis (ιC ⊕ ιH) K L := (bC.prod bH).map eProd
  let bL : Module.Basis (ιC ⊕ₗ ιH) K L := bSum.reindex toLex
  have hbL_inr : ∀ h : ιH, bL (toLex (Sum.inr h)) = (bH h : L) := by
    intro h
    simp only [bL, bSum, eProd, Module.Basis.reindex_apply, Module.Basis.map_apply,
      LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
      Module.Basis.prod_apply, LinearMap.coe_inr, Submodule.prodEquivOfIsCompl]
    change (0 : L) + (bH h : L) = (bH h : L)
    rw [zero_add]
  let f : UniversalEnvelopingAlgebra K H →ₐ[K] UniversalEnvelopingAlgebra K L :=
    UniversalEnvelopingAlgebra.lift K ((UniversalEnvelopingAlgebra.ι K).comp H.incl)
  have hf_ι : ∀ h : H, f (UniversalEnvelopingAlgebra.ι K h) =
      UniversalEnvelopingAlgebra.ι K (h : L) := fun h =>
    UniversalEnvelopingAlgebra.lift_ι_apply K ((UniversalEnvelopingAlgebra.ι K).comp H.incl) h
  let embL : ιC ↪ (ιC ⊕ₗ ιH) :=
    ⟨fun c => toLex (Sum.inl c), fun _ _ h => Sum.inl.inj (toLex.injective h)⟩
  let embR : ιH ↪ (ιC ⊕ₗ ιH) :=
    ⟨fun h => toLex (Sum.inr h), fun _ _ h => Sum.inr.inj (toLex.injective h)⟩
  have hf_pbw : ∀ mH : ιH →₀ ℕ,
      f (pbwElem bH mH) = pbwElem bL (mH.mapDomain embR) := by
    have haux : ∀ (d : ℕ) (mH : ιH →₀ ℕ), monDeg mH = d →
        f (pbwElem bH mH) = pbwElem bL (mH.mapDomain embR) := by
      intro d
      induction d with
      | zero =>
        intro mH hm
        rw [eq_zero_of_monDeg_eq_zero hm, pbwElem_zero, map_one, Finsupp.mapDomain_zero, pbwElem_zero]
      | succ d ih =>
        intro mH hm
        have hne : mH.support.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
          rw [hempty, monDeg_zero] at hm
          omega
        set h : ιH := mH.support.min' hne
        set mH' : ιH →₀ ℕ := mH - Finsupp.single h 1
        have hh : h ∈ mH.support := Finset.min'_mem mH.support hne
        have hleH : ∀ k ∈ mH'.support, h ≤ k := fun k hk =>
          Finset.min'_le mH.support k (support_sub_single_subset hk)
        have hdeg' : monDeg mH' = d := by
          have h1 : monDeg mH' + 1 = monDeg mH := monDeg_sub_single hh
          omega
        have hleR : ∀ x ∈ (mH'.mapDomain embR).support, embR h ≤ x := by
          intro x hx
          have hx' := Finsupp.mapDomain_support hx
          rw [Finset.mem_image] at hx'
          obtain ⟨k, hk, rfl⟩ := hx'
          exact Sum.Lex.inr (hleH k hk)
        have hsplitH : pbwElem bH mH = UniversalEnvelopingAlgebra.ι K (bH h) * pbwElem bH mH' := by
          conv_lhs => rw [← sub_single_add_single hh]
          exact pbwElem_add_single bH hleH
        have hsplitL : pbwElem bL (mH.mapDomain embR) =
            UniversalEnvelopingAlgebra.ι K (bL (embR h)) * pbwElem bL (mH'.mapDomain embR) := by
          conv_lhs => rw [← sub_single_add_single hh, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
          exact pbwElem_add_single bL hleR
        rw [hsplitH, map_mul, hf_ι, ih mH' hdeg', hsplitL, ← hbL_inr h]
        rfl
    intro mH
    exact haux (monDeg mH) mH rfl
  have hfactor : ∀ (mC : ιC →₀ ℕ) (mH : ιH →₀ ℕ),
      pbwElem bL (mC.mapDomain embL + mH.mapDomain embR) =
        pbwElem bL (mC.mapDomain embL) * f (pbwElem bH mH) := by
    have haux : ∀ (d : ℕ) (mC : ιC →₀ ℕ) (mH : ιH →₀ ℕ), monDeg mC = d →
        pbwElem bL (mC.mapDomain embL + mH.mapDomain embR) =
          pbwElem bL (mC.mapDomain embL) * f (pbwElem bH mH) := by
      intro d
      induction d with
      | zero =>
        intro mC mH hm
        rw [eq_zero_of_monDeg_eq_zero hm, Finsupp.mapDomain_zero, zero_add, pbwElem_zero, one_mul,
          hf_pbw]
      | succ d ih =>
        intro mC mH hm
        have hne : mC.support.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
          rw [hempty, monDeg_zero] at hm
          omega
        set c : ιC := mC.support.min' hne
        set mC' : ιC →₀ ℕ := mC - Finsupp.single c 1
        have hc : c ∈ mC.support := Finset.min'_mem mC.support hne
        have hleC : ∀ k ∈ mC'.support, c ≤ k := fun k hk =>
          Finset.min'_le mC.support k (support_sub_single_subset hk)
        have hdeg' : monDeg mC' = d := by
          have h1 : monDeg mC' + 1 = monDeg mC := monDeg_sub_single hc
          omega
        have hleL : ∀ x ∈ (mC'.mapDomain embL).support, embL c ≤ x := by
          intro x hx
          have hx' := Finsupp.mapDomain_support hx
          rw [Finset.mem_image] at hx'
          obtain ⟨k, hk, rfl⟩ := hx'
          exact Sum.Lex.inl (hleC k hk)
        have hleLR : ∀ x ∈ (mC'.mapDomain embL + mH.mapDomain embR).support, embL c ≤ x := by
          intro x hx
          rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
          · exact hleL x h1
          · have hx' := Finsupp.mapDomain_support h2
            rw [Finset.mem_image] at hx'
            obtain ⟨k, _, rfl⟩ := hx'
            exact Sum.Lex.sep c k
        have h1 : mC.mapDomain embL + mH.mapDomain embR =
            (mC'.mapDomain embL + mH.mapDomain embR) + Finsupp.single (embL c) 1 := by
          conv_lhs => rw [← sub_single_add_single hc, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
          abel
        have h2 : mC.mapDomain embL = mC'.mapDomain embL + Finsupp.single (embL c) 1 := by
          conv_lhs => rw [← sub_single_add_single hc, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        rw [h1, pbwElem_add_single bL hleLR, ih mC' mH hdeg', ← mul_assoc, h2,
          pbwElem_add_single bL hleL]
    intro mC mH
    exact haux (monDeg mC) mC mH rfl
  have hnotR : ∀ c : ιC, embL c ∉ Set.range embR := by
    rintro c ⟨h, hh⟩
    have h1 : (Sum.inr h : ιC ⊕ ιH) = Sum.inl c := congrArg (ofLex : (ιC ⊕ₗ ιH) → _) hh
    cases h1
  have hnotL : ∀ h : ιH, embR h ∉ Set.range embL := by
    rintro h ⟨c, hc⟩
    have h1 : (Sum.inl c : ιC ⊕ ιH) = Sum.inr h := congrArg (ofLex : (ιC ⊕ₗ ιH) → _) hc
    cases h1
  let splitC (m : (ιC ⊕ₗ ιH) →₀ ℕ) : ιC →₀ ℕ := m.comapDomain embL embL.injective.injOn
  let splitH (m : (ιC ⊕ₗ ιH) →₀ ℕ) : ιH →₀ ℕ := m.comapDomain embR embR.injective.injOn
  have hsplit_eq : ∀ m : (ιC ⊕ₗ ιH) →₀ ℕ,
      m = (splitC m).mapDomain embL + (splitH m).mapDomain embR := by
    intro m
    ext x
    cases hx : ofLex x with
    | inl c =>
      have hx' : x = embL c := (toLex_ofLex x).symm.trans (congrArg toLex hx)
      subst hx'
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply embL.injective,
        Finsupp.mapDomain_of_notMem_range _ _ (hnotR c), add_zero]
      exact (Finsupp.comapDomain_apply _ _ _ _).symm
    | inr h =>
      have hx' : x = embR h := (toLex_ofLex x).symm.trans (congrArg toLex hx)
      subst hx'
      rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (hnotL h), zero_add,
        Finsupp.mapDomain_apply embR.injective]
      exact (Finsupp.comapDomain_apply _ _ _ _).symm
  have hsplitC_add : ∀ (mC : ιC →₀ ℕ) (mH : ιH →₀ ℕ),
      splitC (mC.mapDomain embL + mH.mapDomain embR) = mC := by
    intro mC mH
    ext c
    simp [splitC, Finsupp.mapDomain_apply embL.injective,
      Finsupp.mapDomain_of_notMem_range _ _ (hnotR c)]
  have hsplitH_add : ∀ (mC : ιC →₀ ℕ) (mH : ιH →₀ ℕ),
      splitH (mC.mapDomain embL + mH.mapDomain embR) = mH := by
    intro mC mH
    ext h
    simp [splitH, Finsupp.mapDomain_apply embR.injective,
      Finsupp.mapDomain_of_notMem_range _ _ (hnotL h)]
  let πLin : UniversalEnvelopingAlgebra K L →ₗ[K] UniversalEnvelopingAlgebra K H :=
    (pbwBasis bL).constr K fun m => if splitC m = 0 then pbwElem bH (splitH m) else 0
  have hπ_pbw : ∀ m : (ιC ⊕ₗ ιH) →₀ ℕ,
      πLin (pbwElem bL m) = if splitC m = 0 then pbwElem bH (splitH m) else 0 := by
    intro m
    rw [← pbwBasis_apply bL m]
    simp [πLin]
  have hπ_one : πLin 1 = 1 := by
    rw [← pbwElem_zero bL, hπ_pbw]
    have h0C : splitC 0 = 0 := by ext c; simp [splitC]
    have h0H : splitH 0 = 0 := by ext h; simp [splitH]
    rw [h0C, h0H, if_pos rfl, pbwElem_zero]
  have hπ_mul : ∀ (u : UniversalEnvelopingAlgebra K L) (a : UniversalEnvelopingAlgebra K H),
      πLin (u * f a) = πLin u * a := by
    intro u a
    have hbasis : ∀ (m : (ιC ⊕ₗ ιH) →₀ ℕ) (n : ιH →₀ ℕ),
        πLin (pbwElem bL m * f (pbwElem bH n)) = πLin (pbwElem bL m) * pbwElem bH n := by
      intro m n
      set mC := splitC m
      set mH := splitH m
      have hm : pbwElem bL m = pbwElem bL (mC.mapDomain embL) * f (pbwElem bH mH) := by
        conv_lhs => rw [hsplit_eq m]
        exact hfactor mC mH
      set coeffs := (pbwBasis bH).repr (pbwElem bH mH * pbwElem bH n)
      have hprod : pbwElem bH mH * pbwElem bH n =
          ∑ r ∈ coeffs.support, coeffs r • pbwElem bH r := by
        conv_lhs => rw [← (pbwBasis bH).linearCombination_repr (pbwElem bH mH * pbwElem bH n)]
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, pbwBasis_apply, coeffs]
      conv_lhs => rw [hm, mul_assoc, ← map_mul, hprod, map_sum, Finset.mul_sum, map_sum]
      by_cases hC0 : mC = 0
      · have hπm : πLin (pbwElem bL m) = pbwElem bH mH := by
          rw [hπ_pbw, if_pos hC0]
        rw [hπm, hprod]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul, mul_smul_comm, map_smul, ← hfactor mC r, hπ_pbw, hsplitC_add, hsplitH_add,
          if_pos hC0]
      · have hπm : πLin (pbwElem bL m) = 0 := by
          rw [hπ_pbw, if_neg hC0]
        rw [hπm, zero_mul]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [map_smul, mul_smul_comm, map_smul, ← hfactor mC r, hπ_pbw, hsplitC_add,
          if_neg hC0, smul_zero]
    conv_lhs =>
      rw [← (pbwBasis bL).linearCombination_repr u, ← (pbwBasis bH).linearCombination_repr a]
    conv_rhs =>
      rw [← (pbwBasis bL).linearCombination_repr u, ← (pbwBasis bH).linearCombination_repr a]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, pbwBasis_apply, map_sum, map_smul,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hbasis m n]
  exact isNoetherianRing_of_rightRetract f.toRingHom πLin.toAddMonoidHom hπ_mul hπ_one hL

private lemma isNoetherianRing_of_surjective_lieHom {K : Type} [Field K]
    {L L' : Type} [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (f : L →ₗ⁅K⁆ L') (hf : Function.Surjective f)
    (hL : IsNoetherianRing (UniversalEnvelopingAlgebra K L)) :
    IsNoetherianRing (UniversalEnvelopingAlgebra K L') := by
  let : LieRing (UniversalEnvelopingAlgebra K L') := LieRing.ofAssociativeRing
  let F : UniversalEnvelopingAlgebra K L →ₐ[K] UniversalEnvelopingAlgebra K L' :=
    UniversalEnvelopingAlgebra.lift K ((UniversalEnvelopingAlgebra.ι K).comp f)
  have hsurj : Function.Surjective F.toRingHom := by
    intro u
    obtain ⟨t, rfl⟩ := Quotient.exists_rep u
    change UniversalEnvelopingAlgebra.mkAlgHom K L' t ∈ F.range
    induction t using TensorAlgebra.induction with
    | algebraMap c =>
      rw [AlgHom.commutes]
      exact F.range.algebraMap_mem c
    | ι y =>
      obtain ⟨x, rfl⟩ := hf y
      refine ⟨UniversalEnvelopingAlgebra.ι K x, ?_⟩
      exact UniversalEnvelopingAlgebra.lift_ι_apply K
        ((UniversalEnvelopingAlgebra.ι K).comp f) x
    | mul a c ha hc =>
      rw [map_mul]
      exact F.range.mul_mem ha hc
    | add a c ha hc =>
      rw [map_add]
      exact F.range.add_mem ha hc
  exact isNoetherianRing_of_surjective (UniversalEnvelopingAlgebra K L)
    (UniversalEnvelopingAlgebra K L') F.toRingHom hsurj

private lemma isNoetherianRing_quotient {K : Type} [Field K]
    {L : Type} [LieRing L] [LieAlgebra K L] (I : LieIdeal K L)
    (hL : IsNoetherianRing (UniversalEnvelopingAlgebra K L)) :
    IsNoetherianRing (UniversalEnvelopingAlgebra K (L ⧸ I)) := by
  let mkLie : L →ₗ⁅K⁆ (L ⧸ I) :=
    { I.toSubmodule.mkQ with
      map_lie' := fun {_ _} => rfl }
  exact isNoetherianRing_of_surjective_lieHom mkLie (Submodule.Quotient.mk_surjective _) hL

private lemma finite_of_isLieAbelian {K : Type} [Field K]
    {L : Type} [LieRing L] [LieAlgebra K L] [IsLieAbelian L]
    (hL : IsNoetherianRing (UniversalEnvelopingAlgebra K L)) :
    Module.Finite K L := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  let ι := Module.Basis.ofVectorSpaceIndex K L
  let : LieRing (MvPolynomial ι K) := LieRing.ofAssociativeRing
  let φ : L →ₗ⁅K⁆ MvPolynomial ι K :=
    { b.constr K MvPolynomial.X with
      map_lie' := fun {x y} => by
        rw [trivial_lie_zero]
        change b.constr K MvPolynomial.X 0 = _ * _ - _ * _
        rw [map_zero, mul_comm, sub_self] }
  let Φ : UniversalEnvelopingAlgebra K L →ₐ[K] MvPolynomial ι K :=
    UniversalEnvelopingAlgebra.lift K φ
  have hsurj : Function.Surjective Φ.toRingHom := by
    intro p
    change p ∈ Φ.range
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨algebraMap K _ a, ?_⟩
      change Φ (algebraMap K _ a) = algebraMap K _ a
      rw [AlgHom.commutes]
    | add p q hp hq =>
      exact Φ.range.add_mem hp hq
    | mul_X p i hp =>
      have hi : MvPolynomial.X i ∈ Φ.range := by
        refine ⟨UniversalEnvelopingAlgebra.ι K (b i), ?_⟩
        change Φ (UniversalEnvelopingAlgebra.ι K (b i)) = MvPolynomial.X i
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        change b.constr K MvPolynomial.X (b i) = MvPolynomial.X i
        simp
      exact Φ.range.mul_mem hp hi
  have hPoly : IsNoetherianRing (MvPolynomial ι K) :=
    isNoetherianRing_of_surjective (UniversalEnvelopingAlgebra K L)
      (MvPolynomial ι K) Φ.toRingHom hsurj
  by_contra hInf
  have hι_inf : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hInf (Module.Finite.of_basis b)
  let g : ℕ ↪ ι := Infinite.natEmbedding ι
  let J : ℕ →o Ideal (MvPolynomial ι K) :=
    { toFun := fun n => Ideal.span {p : MvPolynomial ι K | ∃ k < n, p = MvPolynomial.X (g k)}
      monotone' := fun m n hmn => Ideal.span_mono fun p ⟨k, hk, hp⟩ => ⟨k, lt_of_lt_of_le hk hmn, hp⟩ }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr hPoly J
  have hmem : MvPolynomial.X (g N) ∈ J N := by
    rw [hN (N + 1) (Nat.le_succ N)]
    exact Ideal.subset_span ⟨N, Nat.lt_succ_self N, rfl⟩
  let ev : MvPolynomial ι K →ₐ[K] K :=
    MvPolynomial.aeval (fun i : ι => if ∃ k < N, g k = i then (0 : K) else 1)
  have hle : J N ≤ RingHom.ker ev.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro p ⟨k, hk, rfl⟩
    change ev (MvPolynomial.X (g k)) = 0
    rw [MvPolynomial.aeval_X]
    exact if_pos ⟨k, hk, rfl⟩
  have hev0 : ev (MvPolynomial.X (g N)) = 0 := hle hmem
  have hnot : ¬ ∃ k < N, g k = g N := by
    rintro ⟨k, hk, hgk⟩
    have := g.injective hgk
    omega
  have hev1 : ev (MvPolynomial.X (g N)) = 1 := by
    rw [MvPolynomial.aeval_X]
    exact if_neg hnot
  exact one_ne_zero (hev1.symm.trans hev0)

private lemma finite_of_derivedSeries_eq_bot {K : Type} [Field K] :
    ∀ (n : ℕ) (L : Type) [LieRing L] [LieAlgebra K L],
      LieAlgebra.derivedSeries K L n = ⊥ →
      IsNoetherianRing (UniversalEnvelopingAlgebra K L) →
      Module.Finite K L := by
  intro n
  induction n with
  | zero =>
    intro L _ _ hder _
    have hzero : ∀ x : L, x = 0 := by
      intro x
      have hx : x ∈ (⊥ : LieIdeal K L) := by
        rw [← hder]
        exact LieSubmodule.mem_top x
      exact (LieSubmodule.mem_bot x).mp hx
    refine ⟨⟨∅, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    rw [hzero x]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro L _ _ hder hNoeth
    let I : LieIdeal K L := LieAlgebra.derivedSeries K L 1
    have : IsLieAbelian (L ⧸ I) :=
      ⟨fun x y => by
        induction x using Submodule.Quotient.induction_on with | _ x =>
        induction y using Submodule.Quotient.induction_on with | _ y =>
        change LieSubmodule.Quotient.mk ⁅x, y⁆ = (0 : L ⧸ I)
        rw [LieSubmodule.Quotient.mk_eq_zero']
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)⟩
    have hNoethQ : IsNoetherianRing (UniversalEnvelopingAlgebra K (L ⧸ I)) :=
      isNoetherianRing_quotient I hNoeth
    have hFinQ : Module.Finite K (L ⧸ I) := finite_of_isLieAbelian hNoethQ
    have hNoethI : IsNoetherianRing (UniversalEnvelopingAlgebra K I) :=
      isNoetherianRing_subalgebra I.toLieSubalgebra hNoeth
    have hDerI : LieAlgebra.derivedSeries K I n = ⊥ := by
      rw [LieIdeal.derivedSeries_eq_bot_iff]
      change LieAlgebra.derivedSeriesOfIdeal K L n (LieAlgebra.derivedSeriesOfIdeal K L 1 ⊤) = ⊥
      rw [← LieAlgebra.derivedSeriesOfIdeal_add]
      exact hder
    have hFinI : Module.Finite K I := ih I hDerI hNoethI
    have hNI : IsNoetherian K I.toSubmodule :=
      isNoetherian_of_isNoetherianRing_of_finite K I
    have hNQ : IsNoetherian K (L ⧸ I.toSubmodule) :=
      isNoetherian_of_isNoetherianRing_of_finite K (L ⧸ I)
    have hNL : IsNoetherian K L :=
      (isNoetherian_iff_submodule_quotient I.toSubmodule).mpr ⟨hNI, hNQ⟩
    exact ⟨hNL.noetherian ⊤⟩

end OMAProof.SierraWalton

theorem OMA.solution : OMA.R_arxiv_2605_18116_R1.H1 := by
  intro K _ _ L _ _ hP hNoeth
  rcases hP with hSolv | ⟨H, hSolvH, hInfH⟩ | ⟨I, hSolvQ, hInfQ⟩
  · obtain ⟨n, hn⟩ := @LieAlgebra.IsSolvable.solvable K L _ _ _ hSolv
    exact OMAProof.SierraWalton.finite_of_derivedSeries_eq_bot n L hn hNoeth
  · obtain ⟨n, hn⟩ := @LieAlgebra.IsSolvable.solvable K H _ _ _ hSolvH
    exact False.elim (hInfH (OMAProof.SierraWalton.finite_of_derivedSeries_eq_bot n H hn
      (OMAProof.SierraWalton.isNoetherianRing_subalgebra H hNoeth)))
  · obtain ⟨n, hn⟩ := @LieAlgebra.IsSolvable.solvable K (L ⧸ I) _ _ _ hSolvQ
    exact False.elim (hInfQ (OMAProof.SierraWalton.finite_of_derivedSeries_eq_bot n (L ⧸ I) hn
      (OMAProof.SierraWalton.isNoetherianRing_quotient I hNoeth)))
