-- Credit: @dynamicwebpaige

import OMAStatements.S_arxiv_2605_18116
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.TransferInstance
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Countable.Small
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Sum.Order
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.SetTheory.Cardinal.Order

namespace OMA.R_arxiv_2605_18116_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (L : Type) [LieRing L] [LieAlgebra K L],
    (LieAlgebra.IsSolvable L ∨
      (∃ H : LieSubalgebra K L, LieAlgebra.IsSolvable H ∧ ¬ Module.Finite K H) ∨
      (∃ I : LieIdeal K L, LieAlgebra.IsSolvable (L ⧸ I) ∧ ¬ Module.Finite K (L ⧸ I))) →
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) → Module.Finite K L

def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (L : Type) [LieRing L] [LieAlgebra K L],
    ¬ (LieAlgebra.IsSolvable L ∨
      (∃ H : LieSubalgebra K L, LieAlgebra.IsSolvable H ∧ ¬ Module.Finite K H) ∨
      (∃ I : LieIdeal K L, LieAlgebra.IsSolvable (L ⧸ I) ∧ ¬ Module.Finite K (L ⧸ I))) →
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) → Module.Finite K L

section

universe u v w

private def SmallCopy (α : Type u) [Small.{0} α] : Type := Shrink.{0} α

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

private lemma isNoetherianRing_subfield {K : Type u} [Field K] (K₀ : Subfield K)
    {L₁ : Type v} [LieRing L₁] [LieAlgebra K L₁]
    {L₀ : Type v} [LieRing L₀] [LieAlgebra K₀ L₀]
    {ι : Type w} (b₀ : Module.Basis ι K₀ L₀) (b₁ : Module.Basis ι K L₁)
    (g : L₀ →+ L₁) (hg_smul : ∀ (c : K₀) (x : L₀), g (c • x) = (c : K) • g x)
    (hg_lie : ∀ x y : L₀, g ⁅x, y⁆ = ⁅g x, g y⁆) (hg_basis : ∀ i : ι, g (b₀ i) = b₁ i)
    (hL₁ : IsNoetherianRing (UniversalEnvelopingAlgebra K L₁)) :
    IsNoetherianRing (UniversalEnvelopingAlgebra K₀ L₀) := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let : Algebra K₀ (UniversalEnvelopingAlgebra K L₁) :=
    Algebra.compHom (UniversalEnvelopingAlgebra K L₁) K₀.subtype
  let : LieRing (UniversalEnvelopingAlgebra K L₁) := LieRing.ofAssociativeRing
  let gLie : L₀ →ₗ⁅K₀⁆ UniversalEnvelopingAlgebra K L₁ :=
    { toFun := fun x => UniversalEnvelopingAlgebra.ι K (g x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, hg_smul, map_smul]
        change (c : K) • UniversalEnvelopingAlgebra.ι K (g x) =
          algebraMap K₀ (UniversalEnvelopingAlgebra K L₁) c * UniversalEnvelopingAlgebra.ι K (g x)
        rw [← Algebra.smul_def]
        rfl
      map_lie' := fun {x y} => by
        rw [hg_lie]
        exact LieHom.map_lie (UniversalEnvelopingAlgebra.ι K) (g x) (g y) }
  let f : UniversalEnvelopingAlgebra K₀ L₀ →ₐ[K₀] UniversalEnvelopingAlgebra K L₁ :=
    UniversalEnvelopingAlgebra.lift K₀ gLie
  have hf_ι : ∀ x : L₀, f (UniversalEnvelopingAlgebra.ι K₀ x) =
      UniversalEnvelopingAlgebra.ι K (g x) := fun x =>
    UniversalEnvelopingAlgebra.lift_ι_apply K₀ gLie x
  have hf_pbw : ∀ m : ι →₀ ℕ, f (pbwElem b₀ m) = pbwElem b₁ m := by
    have haux : ∀ (d : ℕ) (m : ι →₀ ℕ), monDeg m = d → f (pbwElem b₀ m) = pbwElem b₁ m := by
      intro d
      induction d with
      | zero =>
        intro m hm
        rw [eq_zero_of_monDeg_eq_zero hm, pbwElem_zero, map_one, pbwElem_zero]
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
        have hdeg' : monDeg m' = d := by
          have h1 : monDeg m' + 1 = monDeg m := monDeg_sub_single hi
          omega
        have h0 : pbwElem b₀ m = UniversalEnvelopingAlgebra.ι K₀ (b₀ i) * pbwElem b₀ m' := by
          conv_lhs => rw [← sub_single_add_single hi]
          exact pbwElem_add_single b₀ hle
        have h1 : pbwElem b₁ m = UniversalEnvelopingAlgebra.ι K (b₁ i) * pbwElem b₁ m' := by
          conv_lhs => rw [← sub_single_add_single hi]
          exact pbwElem_add_single b₁ hle
        rw [h0, map_mul, hf_ι, hg_basis, ih m' hdeg', h1]
    intro m
    exact haux (monDeg m) m rfl
  let : Algebra K₀ K := K₀.subtype.toAlgebra
  have hretK : ∃ r : K →ₗ[K₀] K₀, r 1 = 1 := by
    let algLin : K₀ →ₗ[K₀] K := Algebra.linearMap K₀ K
    have hinj : Function.Injective algLin := K₀.subtype.injective
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective algLin (LinearMap.ker_eq_bot.mpr hinj)
    refine ⟨r, ?_⟩
    have h1 : algLin 1 = (1 : K) := map_one K₀.subtype
    rw [← h1]
    exact LinearMap.congr_fun hr 1
  obtain ⟨r, hr1⟩ := hretK
  have hr_mul : ∀ (c : K) (a : K₀), r (c * (a : K)) = a * r c := by
    intro c a
    have hsmul : (a : K) * c = a • c := rfl
    rw [mul_comm c (a : K), hsmul, r.map_smul, smul_eq_mul]
  let π : UniversalEnvelopingAlgebra K L₁ →+ UniversalEnvelopingAlgebra K₀ L₀ :=
    { toFun := fun u => (pbwBasis b₀).repr.symm
        (((pbwBasis b₁).repr u).mapRange r (map_zero r))
      map_zero' := by simp
      map_add' := fun u v => by
        rw [map_add, Finsupp.mapRange_add (fun x y => map_add r x y), map_add] }
  have hπ_smul_pbw : ∀ (c : K) (m : ι →₀ ℕ),
      π (c • pbwElem b₁ m) = r c • pbwElem b₀ m := by
    intro c m
    rw [← pbwBasis_apply b₁ m, ← pbwBasis_apply b₀ m]
    change (pbwBasis b₀).repr.symm
        (((pbwBasis b₁).repr (c • pbwBasis b₁ m)).mapRange r (map_zero r)) =
      r c • pbwBasis b₀ m
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.mapRange_single, LinearEquiv.symm_apply_eq, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one]
  have hπ_one : π 1 = 1 := by
    have h1 : (1 : UniversalEnvelopingAlgebra K L₁) = (1 : K) • pbwElem b₁ 0 := by
      rw [one_smul, pbwElem_zero]
    rw [h1, hπ_smul_pbw, hr1, one_smul, pbwElem_zero]
  have hπ_smul_K₀ : ∀ (d : K₀) (u : UniversalEnvelopingAlgebra K L₁),
      π (d • u) = d • π u := by
    intro d u
    change (pbwBasis b₀).repr.symm
        (((pbwBasis b₁).repr ((d : K) • u)).mapRange r (map_zero r)) =
      d • (pbwBasis b₀).repr.symm (((pbwBasis b₁).repr u).mapRange r (map_zero r))
    rw [← map_smul, LinearEquiv.symm_apply_eq, LinearEquiv.apply_symm_apply]
    refine Finsupp.ext fun m => ?_
    simp only [map_smul, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [mul_comm (d : K), hr_mul]
  have hπ_mul : ∀ (u : UniversalEnvelopingAlgebra K L₁) (a : UniversalEnvelopingAlgebra K₀ L₀),
      π (u * f a) = π u * a := by
    intro u a
    have hbasis : ∀ (c : K) (m n : ι →₀ ℕ),
        π ((c • pbwElem b₁ m) * f (pbwElem b₀ n)) = π (c • pbwElem b₁ m) * pbwElem b₀ n := by
      intro c m n
      set coeffs := (pbwBasis b₀).repr (pbwElem b₀ m * pbwElem b₀ n)
      have hprod : pbwElem b₀ m * pbwElem b₀ n =
          ∑ k ∈ coeffs.support, coeffs k • pbwElem b₀ k := by
        conv_lhs => rw [← (pbwBasis b₀).linearCombination_repr (pbwElem b₀ m * pbwElem b₀ n)]
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, pbwBasis_apply, coeffs]
      have hmulL : (c • pbwElem b₁ m) * f (pbwElem b₀ n) =
          ∑ k ∈ coeffs.support, (c * (coeffs k : K)) • pbwElem b₁ k := by
        rw [smul_mul_assoc, ← hf_pbw m, ← map_mul, hprod, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, hf_pbw k]
        change c • (algebraMap K₀ (UniversalEnvelopingAlgebra K L₁) (coeffs k) * pbwElem b₁ k) = _
        rw [← Algebra.smul_def]
        change c • ((coeffs k : K) • pbwElem b₁ k) = _
        rw [smul_smul]
      rw [hmulL, map_sum, hπ_smul_pbw, smul_mul_assoc, hprod, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hπ_smul_pbw, hr_mul, mul_comm, smul_smul]
    conv_lhs =>
      rw [← (pbwBasis b₁).linearCombination_repr u, ← (pbwBasis b₀).linearCombination_repr a]
    conv_rhs =>
      rw [← (pbwBasis b₁).linearCombination_repr u, ← (pbwBasis b₀).linearCombination_repr a]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, pbwBasis_apply, map_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, mul_smul_comm, hπ_smul_K₀, hbasis, mul_smul_comm]
  exact isNoetherianRing_of_rightRetract f.toRingHom π hπ_mul hπ_one hL₁

private lemma countable_subfield_closure {K : Type u} [Field K] {s : Set K} (hs : s.Countable) :
    Countable (Subfield.closure s) := by
  classical
  let step (A : Set K) : Set K :=
    A ∪ {0, 1} ∪ (fun p : K × K => p.1 + p.2) '' (A ×ˢ A) ∪
      (fun x : K => -x) '' A ∪ (fun p : K × K => p.1 * p.2) '' (A ×ˢ A) ∪
      (fun x : K => x⁻¹) '' A
  let seq : ℕ → Set K := fun n => step^[n] s
  have hseq_succ : ∀ n, seq (n + 1) = step (seq n) := fun n =>
    Function.iterate_succ_apply' step n s
  have hcnt : ∀ n, (seq n).Countable := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih =>
      rw [hseq_succ]
      exact (((((ih.union (Set.to_countable _)).union ((ih.prod ih).image _)).union
        (ih.image _)).union ((ih.prod ih).image _)).union (ih.image _))
  have hmono : ∀ n, seq n ⊆ seq (n + 1) := by
    intro n x hx
    rw [hseq_succ]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hmono_le : ∀ {m n}, m ≤ n → seq m ⊆ seq n := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.Subset.trans ih (hmono _)
  let U : Set K := ⋃ n, seq n
  have hU_cnt : U.Countable := Set.countable_iUnion hcnt
  let F : Subfield K :=
    { carrier := U
      zero_mem' := Set.mem_iUnion.mpr ⟨1, by
        rw [hseq_succ]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))⟩
      one_mem' := Set.mem_iUnion.mpr ⟨1, by
        rw [hseq_succ]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))⟩
      add_mem' := fun {x y} hx hy => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
        rw [hseq_succ]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, y),
          ⟨hmono_le (le_max_left m n) hm, hmono_le (le_max_right m n) hn⟩, rfl⟩)))
      neg_mem' := fun {x} hx => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
        rw [hseq_succ]
        exact Or.inl (Or.inl (Or.inr ⟨x, hm, rfl⟩))
      mul_mem' := fun {x y} hx hy => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
        rw [hseq_succ]
        exact Or.inl (Or.inr ⟨(x, y),
          ⟨hmono_le (le_max_left m n) hm, hmono_le (le_max_right m n) hn⟩, rfl⟩)
      inv_mem' := fun {x} hx => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
        rw [hseq_succ]
        exact Or.inr ⟨x, hm, rfl⟩ }
  have hle : Subfield.closure s ≤ F :=
    Subfield.closure_le.mpr fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩
  exact Set.Countable.to_subtype (hU_cnt.mono hle)

private lemma isNoetherianRing_uea_of_ringEquiv {K₀ : Type u} [Field K₀]
    {L₀ : Type v} [LieRing L₀] [LieAlgebra K₀ L₀]
    {K' : Type} [Field K'] {L' : Type} [LieRing L'] [LieAlgebra K' L']
    (eK : K' ≃+* K₀) (eL : L' ≃ L₀)
    (heL_add : ∀ x y, eL (x + y) = eL x + eL y)
    (heL_smul : ∀ (c : K') (x : L'), eL (c • x) = eK c • eL x)
    (heL_lie : ∀ x y, eL ⁅x, y⁆ = ⁅eL x, eL y⁆)
    (hNoeth : IsNoetherianRing (UniversalEnvelopingAlgebra K₀ L₀)) :
    IsNoetherianRing (UniversalEnvelopingAlgebra K' L') := by
  let : Algebra K' (UniversalEnvelopingAlgebra K₀ L₀) :=
    Algebra.compHom (UniversalEnvelopingAlgebra K₀ L₀) eK.toRingHom
  let : Algebra K₀ (UniversalEnvelopingAlgebra K' L') :=
    Algebra.compHom (UniversalEnvelopingAlgebra K' L') eK.symm.toRingHom
  let : LieRing (UniversalEnvelopingAlgebra K₀ L₀) := LieRing.ofAssociativeRing
  let : LieRing (UniversalEnvelopingAlgebra K' L') := LieRing.ofAssociativeRing
  let toLie : L' →ₗ⁅K'⁆ UniversalEnvelopingAlgebra K₀ L₀ :=
    { toFun := fun x => UniversalEnvelopingAlgebra.ι K₀ (eL x)
      map_add' := fun x y => by rw [heL_add, map_add]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, heL_smul, map_smul]
        change eK c • UniversalEnvelopingAlgebra.ι K₀ (eL x) =
          algebraMap K' (UniversalEnvelopingAlgebra K₀ L₀) c *
            UniversalEnvelopingAlgebra.ι K₀ (eL x)
        rw [← Algebra.smul_def]
        rfl
      map_lie' := fun {x y} => by
        rw [heL_lie]
        exact LieHom.map_lie (UniversalEnvelopingAlgebra.ι K₀) (eL x) (eL y) }
  have heL_symm_add : ∀ x y, eL.symm (x + y) = eL.symm x + eL.symm y := fun x y =>
    eL.injective (by rw [heL_add, eL.apply_symm_apply, eL.apply_symm_apply, eL.apply_symm_apply])
  have heL_symm_smul : ∀ (c : K₀) (x : L₀), eL.symm (c • x) = eK.symm c • eL.symm x := fun c x =>
    eL.injective (by rw [heL_smul, eK.apply_symm_apply, eL.apply_symm_apply, eL.apply_symm_apply])
  have heL_symm_lie : ∀ x y, eL.symm ⁅x, y⁆ = ⁅eL.symm x, eL.symm y⁆ := fun x y =>
    eL.injective (by rw [heL_lie, eL.apply_symm_apply, eL.apply_symm_apply, eL.apply_symm_apply])
  let invLie : L₀ →ₗ⁅K₀⁆ UniversalEnvelopingAlgebra K' L' :=
    { toFun := fun x => UniversalEnvelopingAlgebra.ι K' (eL.symm x)
      map_add' := fun x y => by rw [heL_symm_add, map_add]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, heL_symm_smul, map_smul]
        change eK.symm c • UniversalEnvelopingAlgebra.ι K' (eL.symm x) =
          algebraMap K₀ (UniversalEnvelopingAlgebra K' L') c *
            UniversalEnvelopingAlgebra.ι K' (eL.symm x)
        rw [← Algebra.smul_def]
        rfl
      map_lie' := fun {x y} => by
        rw [heL_symm_lie]
        exact LieHom.map_lie (UniversalEnvelopingAlgebra.ι K') (eL.symm x) (eL.symm y) }
  let F : UniversalEnvelopingAlgebra K' L' →ₐ[K'] UniversalEnvelopingAlgebra K₀ L₀ :=
    UniversalEnvelopingAlgebra.lift K' toLie
  let G : UniversalEnvelopingAlgebra K₀ L₀ →ₐ[K₀] UniversalEnvelopingAlgebra K' L' :=
    UniversalEnvelopingAlgebra.lift K₀ invLie
  have hGF : ∀ u : UniversalEnvelopingAlgebra K' L', G (F u) = u := by
    let GF : UniversalEnvelopingAlgebra K' L' →ₐ[K'] UniversalEnvelopingAlgebra K' L' :=
      { G.toRingHom.comp F.toRingHom with
        commutes' := fun c => by
          change G (F (algebraMap K' (UniversalEnvelopingAlgebra K' L') c)) =
            algebraMap K' (UniversalEnvelopingAlgebra K' L') c
          rw [AlgHom.commutes]
          change G (algebraMap K₀ (UniversalEnvelopingAlgebra K₀ L₀) (eK c)) =
            algebraMap K' (UniversalEnvelopingAlgebra K' L') c
          rw [AlgHom.commutes]
          change algebraMap K' (UniversalEnvelopingAlgebra K' L') (eK.symm (eK c)) = _
          rw [eK.symm_apply_apply] }
    have hEq : GF = AlgHom.id K' (UniversalEnvelopingAlgebra K' L') := by
      apply UniversalEnvelopingAlgebra.hom_ext
      ext x
      change G (F (UniversalEnvelopingAlgebra.ι K' x)) = UniversalEnvelopingAlgebra.ι K' x
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      change G (UniversalEnvelopingAlgebra.ι K₀ (eL x)) = UniversalEnvelopingAlgebra.ι K' x
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      change UniversalEnvelopingAlgebra.ι K' (eL.symm (eL x)) = UniversalEnvelopingAlgebra.ι K' x
      rw [eL.symm_apply_apply]
    intro u
    exact AlgHom.congr_fun hEq u
  have hFG : ∀ u : UniversalEnvelopingAlgebra K₀ L₀, F (G u) = u := by
    let FG : UniversalEnvelopingAlgebra K₀ L₀ →ₐ[K₀] UniversalEnvelopingAlgebra K₀ L₀ :=
      { F.toRingHom.comp G.toRingHom with
        commutes' := fun c => by
          change F (G (algebraMap K₀ (UniversalEnvelopingAlgebra K₀ L₀) c)) =
            algebraMap K₀ (UniversalEnvelopingAlgebra K₀ L₀) c
          rw [AlgHom.commutes]
          change F (algebraMap K' (UniversalEnvelopingAlgebra K' L') (eK.symm c)) =
            algebraMap K₀ (UniversalEnvelopingAlgebra K₀ L₀) c
          rw [AlgHom.commutes]
          change algebraMap K₀ (UniversalEnvelopingAlgebra K₀ L₀) (eK (eK.symm c)) = _
          rw [eK.apply_symm_apply] }
    have hEq : FG = AlgHom.id K₀ (UniversalEnvelopingAlgebra K₀ L₀) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      ext x
      change F (G (UniversalEnvelopingAlgebra.ι K₀ x)) = UniversalEnvelopingAlgebra.ι K₀ x
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      change F (UniversalEnvelopingAlgebra.ι K' (eL.symm x)) = UniversalEnvelopingAlgebra.ι K₀ x
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      change UniversalEnvelopingAlgebra.ι K₀ (eL (eL.symm x)) = UniversalEnvelopingAlgebra.ι K₀ x
      rw [eL.apply_symm_apply]
    intro u
    exact AlgHom.congr_fun hEq u
  let eU : UniversalEnvelopingAlgebra K₀ L₀ ≃+* UniversalEnvelopingAlgebra K' L' :=
    { G.toRingHom with
      invFun := F
      left_inv := hFG
      right_inv := hGF }
  exact isNoetherianRing_of_ringEquiv (UniversalEnvelopingAlgebra K₀ L₀) eU

private lemma universe_descent
    (h0 : ∀ (K : Type) [Field K] [CharZero K] (L : Type) [LieRing L] [LieAlgebra K L],
      IsNoetherianRing (UniversalEnvelopingAlgebra K L) → Module.Finite K L)
    (K : Type u) [Field K] [CharZero K] (L : Type v) [LieRing L] [LieAlgebra K L]
    (hNoeth : IsNoetherianRing (UniversalEnvelopingAlgebra K L)) :
    Module.Finite K L := by
  classical
  by_contra hInf
  let e := Module.Basis.ofVectorSpace K L
  let I := Module.Basis.ofVectorSpaceIndex K L
  have hI_inf : Infinite I := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hInf (Module.Finite.of_basis e)
  let gNat : ℕ ↪ I := Infinite.natEmbedding I
  let Sseq : ℕ → Set I := Nat.rec (Set.range gNat) fun _ S =>
    S ∪ ⋃ (p : S × S), ((e.repr ⁅e p.1.1, e p.2.1⁆).support : Set I)
  have hS_cnt : ∀ n, (Sseq n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_range gNat
    | succ n ih =>
      have : Countable ↥(Sseq n) := ih.to_subtype
      refine ih.union (Set.countable_iUnion fun p => ?_)
      exact Finset.countable_toSet _
  have hS_mono : ∀ n, Sseq n ⊆ Sseq (n + 1) := fun n _ hx => Or.inl hx
  have hS_mono_le : ∀ {m n}, m ≤ n → Sseq m ⊆ Sseq n := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.Subset.trans ih (hS_mono _)
  let S : Set I := ⋃ n, Sseq n
  have hS_countable : S.Countable := Set.countable_iUnion hS_cnt
  have : Countable S := hS_countable.to_subtype
  have hS_inf : Infinite S := by
    refine Infinite.of_injective (fun n => ⟨gNat n, Set.mem_iUnion.mpr ⟨0, ⟨n, rfl⟩⟩⟩) ?_
    intro a b hab
    exact gNat.injective (congrArg Subtype.val hab)
  have hS_closed : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ (e.repr ⁅e i, e j⁆).support, k ∈ S := by
    intro i hi j hj k hk
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hi
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hj
    set M := max m n
    have hiM : i ∈ Sseq M := hS_mono_le (le_max_left m n) hm
    have hjM : j ∈ Sseq M := hS_mono_le (le_max_right m n) hn
    refine Set.mem_iUnion.mpr ⟨M + 1, Or.inr ?_⟩
    exact Set.mem_iUnion.mpr ⟨(⟨i, hiM⟩, ⟨j, hjM⟩), hk⟩
  let genK : Set K :=
    Set.range (fun t : S × S × S => e.repr ⁅e t.1.1, e t.2.1.1⁆ t.2.2.1)
  let K₀ : Subfield K := Subfield.closure genK
  have : Countable K₀ := countable_subfield_closure (Set.countable_range _)
  have : CharZero K₀ :=
    ⟨fun a b hab => Nat.cast_injective
      (show (a : K) = (b : K) by simpa using congrArg K₀.subtype hab)⟩
  let spanS : Submodule K L := Submodule.span K (e '' S)
  have hlie_spanS : ∀ {x y : L}, x ∈ spanS → y ∈ spanS → ⁅x, y⁆ ∈ spanS := by
    intro x y hx hy
    refine Submodule.span_induction (p := fun u _ => ⁅u, y⁆ ∈ spanS) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, hi, rfl⟩
      refine Submodule.span_induction (p := fun v _ => ⁅e i, v⁆ ∈ spanS) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, hj, rfl⟩
        rw [← e.linearCombination_repr ⁅e i, e j⁆, Finsupp.linearCombination_apply, Finsupp.sum]
        refine Submodule.sum_mem _ fun k hk => ?_
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hS_closed i hi j hj k hk, rfl⟩)
      · simp
      · intro v₁ v₂ _ _ hv₁ hv₂
        rw [lie_add]
        exact Submodule.add_mem _ hv₁ hv₂
      · intro c v _ hv
        rw [lie_smul]
        exact Submodule.smul_mem _ c hv
    · simp
    · intro u₁ u₂ _ _ hu₁ hu₂
      rw [add_lie]
      exact Submodule.add_mem _ hu₁ hu₂
    · intro c u _ hu
      rw [smul_lie]
      exact Submodule.smul_mem _ c hu
  let L₁ : LieSubalgebra K L :=
    { spanS with lie_mem' := hlie_spanS }
  have hNoeth₁ : IsNoetherianRing (UniversalEnvelopingAlgebra K L₁) :=
    isNoetherianRing_subalgebra L₁ hNoeth
  let b₁Vec : S → L₁ := fun s => ⟨e s.1, Submodule.subset_span ⟨s.1, s.2, rfl⟩⟩
  have hb₁_indep : LinearIndependent K b₁Vec := by
    have hcomp : (L₁.toSubmodule.subtype ∘ b₁Vec) = e ∘ Subtype.val := rfl
    refine LinearIndependent.of_comp L₁.toSubmodule.subtype ?_
    rw [hcomp]
    exact e.linearIndependent.comp Subtype.val Subtype.val_injective
  have hb₁_span : ⊤ ≤ Submodule.span K (Set.range b₁Vec) := by
    intro x _
    have hx : (x : L) ∈ Submodule.span K (e '' S) := x.2
    have hmap : Submodule.map L₁.toSubmodule.subtype (Submodule.span K (Set.range b₁Vec)) =
        Submodule.span K (e '' S) := by
      rw [Submodule.map_span]
      congr 1
      ext y
      constructor
      · rintro ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨b₁Vec ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
    have hx' : (x : L) ∈ Submodule.map L₁.toSubmodule.subtype
        (Submodule.span K (Set.range b₁Vec)) := hmap.symm ▸ hx
    obtain ⟨y, hy, hyx⟩ := hx'
    have : y = x := Subtype.ext hyx
    exact this ▸ hy
  let b₁ : Module.Basis S K L₁ := Module.Basis.mk hb₁_indep hb₁_span
  have hb₁_apply : ∀ s : S, (b₁ s : L) = e s.1 := fun s => by
    simp [b₁, b₁Vec]
  have hb₁_repr_eq : ∀ (x : L₁) (s : S), b₁.repr x s = e.repr (x : L) s.1 := by
    intro x s
    have hsum : (x : L) = (b₁.repr x).sum (fun t c => c • e t.1) := by
      conv_lhs => rw [← b₁.linearCombination_repr x]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [SetLike.val_smul, hb₁_apply]
    rw [hsum, Finsupp.sum, map_sum]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single s]
    · by_cases hs : s ∈ (b₁.repr x).support
      · simp
      · simp [Finsupp.notMem_support_iff.mp hs]
    · intro t _ hts
      have : t.1 ≠ s.1 := fun h => hts (Subtype.ext h)
      simp [this]
    · intro hs
      simp [Finsupp.notMem_support_iff.mp hs]
  have hb₁_struct : ∀ (i j k : S), b₁.repr ⁅b₁ i, b₁ j⁆ k ∈ K₀ := by
    intro i j k
    rw [hb₁_repr_eq, LieSubalgebra.coe_bracket, hb₁_apply, hb₁_apply]
    exact Subfield.subset_closure ⟨(i, j, k), rfl⟩
  let L₀Car : Set L₁ := {x : L₁ | ∀ s : S, b₁.repr x s ∈ K₀}
  let L₀Sub : AddSubgroup L₁ :=
    { carrier := L₀Car
      zero_mem' := fun s => by simp
      add_mem' := fun {x y} hx hy s => by
        rw [map_add, Finsupp.add_apply]
        exact K₀.add_mem (hx s) (hy s)
      neg_mem' := fun {x} hx s => by
        rw [map_neg, Finsupp.neg_apply]
        exact K₀.neg_mem (hx s) }
  let L₀ : Type v := L₀Sub
  have hL₀_smul : ∀ (c : K₀) (x : L₀), (c : K) • (x : L₁) ∈ L₀Sub := by
    intro c x s
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact K₀.mul_mem c.2 (x.2 s)
  have hL₀_lie : ∀ (x y : L₀), ⁅(x : L₁), (y : L₁)⁆ ∈ L₀Sub := by
    intro x y k
    have hEq : b₁.repr ⁅(x : L₁), (y : L₁)⁆ k =
        ∑ i ∈ (b₁.repr (x : L₁)).support, ∑ j ∈ (b₁.repr (y : L₁)).support,
          b₁.repr (x : L₁) i * (b₁.repr (y : L₁) j * b₁.repr ⁅b₁ i, b₁ j⁆ k) := by
      conv_lhs => rw [← b₁.linearCombination_repr (x : L₁), ← b₁.linearCombination_repr (y : L₁)]
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
        finset_sum_lie, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [finset_lie_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_lie, lie_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul]
    rw [hEq]
    refine K₀.sum_mem fun i _ => K₀.sum_mem fun j _ => ?_
    exact K₀.mul_mem (x.2 i) (K₀.mul_mem (y.2 j) (hb₁_struct i j k))
  let : SMul K₀ L₀ := ⟨fun c x => ⟨(c : K) • (x : L₁), hL₀_smul c x⟩⟩
  let : Module K₀ L₀ :=
    { one_smul := fun x => Subtype.ext (one_smul K (x : L₁))
      mul_smul := fun c d x => Subtype.ext (mul_smul (c : K) (d : K) (x : L₁))
      smul_zero := fun c => Subtype.ext (smul_zero (c : K))
      smul_add := fun c x y => Subtype.ext (smul_add (c : K) (x : L₁) (y : L₁))
      add_smul := fun c d x => Subtype.ext (add_smul (c : K) (d : K) (x : L₁))
      zero_smul := fun x => Subtype.ext (zero_smul K (x : L₁)) }
  let : Bracket L₀ L₀ := ⟨fun x y => ⟨⁅(x : L₁), (y : L₁)⁆, hL₀_lie x y⟩⟩
  let : LieRing L₀ :=
    { add_lie := fun x y z => Subtype.ext (add_lie (x : L₁) (y : L₁) (z : L₁))
      lie_add := fun x y z => Subtype.ext (lie_add (x : L₁) (y : L₁) (z : L₁))
      lie_self := fun x => Subtype.ext (lie_self (x : L₁))
      leibniz_lie := fun x y z => Subtype.ext (leibniz_lie (x : L₁) (y : L₁) (z : L₁)) }
  let : LieAlgebra K₀ L₀ :=
    { lie_smul := fun c x y => Subtype.ext (lie_smul (c : K) (x : L₁) (y : L₁)) }
  let repr₀Fun : L₀ → (S →₀ K₀) := fun x =>
    { support := (b₁.repr (x : L₁)).support
      toFun := fun s => ⟨b₁.repr (x : L₁) s, x.2 s⟩
      mem_support_toFun := fun s => by
        rw [Finsupp.mem_support_iff, ne_eq, ne_eq, Subtype.ext_iff]
        rfl }
  let inv₀Fun : (S →₀ K₀) → L₀ := fun f =>
    ⟨b₁.repr.symm (f.mapRange K₀.subtype (map_zero K₀.subtype)), fun s => by
      rw [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]
      exact (f s).2⟩
  let repr₀ : L₀ ≃ₗ[K₀] (S →₀ K₀) :=
    { toFun := repr₀Fun
      invFun := inv₀Fun
      map_add' := fun x y => by
        ext s
        change (b₁.repr ((x : L₁) + (y : L₁)) s : K) = b₁.repr (x : L₁) s + b₁.repr (y : L₁) s
        rw [map_add, Finsupp.add_apply]
      map_smul' := fun c x => by
        ext s
        change (b₁.repr ((c : K) • (x : L₁)) s : K) = (c : K) * b₁.repr (x : L₁) s
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      left_inv := fun x => by
        apply Subtype.ext
        change b₁.repr.symm ((repr₀Fun x).mapRange K₀.subtype (map_zero K₀.subtype)) = (x : L₁)
        rw [LinearEquiv.symm_apply_eq]
        ext s
        rfl
      right_inv := fun f => by
        ext s
        change (b₁.repr (b₁.repr.symm (f.mapRange K₀.subtype (map_zero K₀.subtype))) s : K) =
          (f s : K)
        rw [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]
        rfl }
  let b₀ : Module.Basis S K₀ L₀ := Module.Basis.ofRepr repr₀
  have hb₀_val : ∀ s : S, (b₀ s : L₁) = b₁ s := by
    intro s
    apply b₁.repr.injective
    change b₁.repr (b₁.repr.symm ((Finsupp.single s (1 : K₀)).mapRange K₀.subtype
      (map_zero K₀.subtype))) = b₁.repr (b₁ s)
    rw [LinearEquiv.apply_symm_apply, Finsupp.mapRange_single, Module.Basis.repr_self]
    rfl
  have hNoeth₀ : IsNoetherianRing (UniversalEnvelopingAlgebra K₀ L₀) :=
    isNoetherianRing_subfield K₀ b₀ b₁ L₀Sub.subtype
      (fun _ _ => rfl) (fun _ _ => rfl) hb₀_val hNoeth₁
  have : Countable (S →₀ K₀) := inferInstance
  have : Countable L₀ := Function.Injective.countable repr₀.injective
  let K' : Type := SmallCopy K₀
  let L' : Type := SmallCopy L₀
  let eK : K' ≃ K₀ := (equivShrink.{0} K₀).symm
  let eL : L' ≃ L₀ := (equivShrink.{0} L₀).symm
  let : Field K' := eK.field
  let φK : K' ≃+* K₀ :=
    { eK with
      map_mul' := fun x y => by
        change eK (eK.symm (eK x * eK y)) = eK x * eK y
        rw [eK.apply_symm_apply]
      map_add' := fun x y => by
        change eK (eK.symm (eK x + eK y)) = eK x + eK y
        rw [eK.apply_symm_apply] }
  have : CharZero K' :=
    ⟨fun a b hab => Nat.cast_injective
      (show (a : K₀) = (b : K₀) by simpa using congrArg φK hab)⟩
  let : AddCommGroup L' := eL.addCommGroup
  let : Bracket L' L' := ⟨fun x y => eL.symm ⁅eL x, eL y⁆⟩
  have heL_add : ∀ x y : L', eL (x + y) = eL x + eL y := fun x y => by
    change eL (eL.symm (eL x + eL y)) = eL x + eL y
    rw [eL.apply_symm_apply]
  have heL_zero : eL (0 : L') = 0 := by
    change eL (eL.symm 0) = 0
    rw [eL.apply_symm_apply]
  have heL_lie : ∀ x y : L', eL ⁅x, y⁆ = ⁅eL x, eL y⁆ := fun x y => by
    change eL (eL.symm ⁅eL x, eL y⁆) = ⁅eL x, eL y⁆
    rw [eL.apply_symm_apply]
  let : LieRing L' :=
    { add_lie := fun x y z => eL.injective (by rw [heL_lie, heL_add, heL_add, heL_lie, heL_lie, add_lie])
      lie_add := fun x y z => eL.injective (by rw [heL_lie, heL_add, heL_add, heL_lie, heL_lie, lie_add])
      lie_self := fun x => eL.injective (by rw [heL_lie, heL_zero, lie_self])
      leibniz_lie := fun x y z => eL.injective (by
        rw [heL_lie, heL_lie, heL_add, heL_lie, heL_lie, heL_lie, heL_lie, leibniz_lie]) }
  let : SMul K' L' := ⟨fun c x => eL.symm (φK c • eL x)⟩
  have heL_smul : ∀ (c : K') (x : L'), eL (c • x) = φK c • eL x := fun c x => by
    change eL (eL.symm (φK c • eL x)) = φK c • eL x
    rw [eL.apply_symm_apply]
  let : Module K' L' :=
    { one_smul := fun x => eL.injective (by rw [heL_smul, map_one, one_smul])
      mul_smul := fun c d x => eL.injective (by rw [heL_smul, heL_smul, heL_smul, map_mul, mul_smul])
      smul_zero := fun c => eL.injective (by rw [heL_smul, heL_zero, smul_zero])
      smul_add := fun c x y => eL.injective (by
        rw [heL_smul, heL_add, heL_add, heL_smul, heL_smul, smul_add])
      add_smul := fun c d x => eL.injective (by
        rw [heL_smul, map_add, heL_add, heL_smul, heL_smul, add_smul])
      zero_smul := fun x => eL.injective (by rw [heL_smul, map_zero, zero_smul, heL_zero]) }
  let : LieAlgebra K' L' :=
    { lie_smul := fun c x y => eL.injective (by
        rw [heL_lie, heL_smul, heL_smul, heL_lie, lie_smul]) }
  have hNoeth' : IsNoetherianRing (UniversalEnvelopingAlgebra K' L') :=
    isNoetherianRing_uea_of_ringEquiv φK eL heL_add heL_smul heL_lie hNoeth₀
  have hFin' : Module.Finite K' L' := h0 K' L' hNoeth'
  have hFin₀ : Module.Finite K₀ L₀ := by
    obtain ⟨s, hs⟩ := hFin'.fg_top
    refine ⟨⟨s.image eL, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have hx : eL.symm x ∈ Submodule.span K' (s : Set L') := by
      rw [hs]
      trivial
    have himg : eL (eL.symm x) ∈ Submodule.span K₀ ((s.image eL : Finset L₀) : Set L₀) := by
      refine Submodule.span_induction
        (p := fun y _ => eL y ∈ Submodule.span K₀ ((s.image eL : Finset L₀) : Set L₀))
        ?_ ?_ ?_ ?_ hx
      · intro y hy
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem eL hy))
      · rw [heL_zero]
        exact Submodule.zero_mem _
      · intro y₁ y₂ _ _ hy₁ hy₂
        rw [heL_add]
        exact Submodule.add_mem _ hy₁ hy₂
      · intro c y _ hy
        rw [heL_smul]
        exact Submodule.smul_mem _ (φK c) hy
    rwa [eL.apply_symm_apply] at himg
  have hS_fin : Finite S := Module.Finite.finite_basis b₀
  exact @not_finite _ hS_inf hS_fin

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2605_18116.main := by
  intro h1 h2 K _ _ L _ _ hNoeth
  refine universe_descent ?_ K L hNoeth
  intro K' _ _ L' _ _ hNoeth'
  by_cases hP : LieAlgebra.IsSolvable L' ∨
      (∃ H : LieSubalgebra K' L', LieAlgebra.IsSolvable H ∧ ¬ Module.Finite K' H) ∨
      (∃ I : LieIdeal K' L', LieAlgebra.IsSolvable (L' ⧸ I) ∧ ¬ Module.Finite K' (L' ⧸ I))
  · exact h1 K' L' hP hNoeth'
  · exact h2 K' L' hP hNoeth'

end OMA.R_arxiv_2605_18116_R1
