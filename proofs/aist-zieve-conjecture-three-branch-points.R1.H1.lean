import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Credit: @dynamicwebpaige

/-!
# Proof of `H1` for `aist-zieve-conjecture-three-branch-points.R1`

Establishes realizability in `OMA.R_aist_zieve_conjecture_three_branch_points_R1.H1` across:

1. **Almost-full-cycle factorization (`a = {d - 1, 1} ∨ b = {d - 1, 1} ∨ c = {d - 1, 1}`)** for
   all `d ≥ 3` and all genera `h ≥ 0`:
   - Base genus `h = 0` (`a.card + b.card = d`, not both all-2s) by induction on `d ≥ 3`:
     at `d = 3`, explicit witness in `S_3`; for `d ≥ 4`, some part equals `1` (else both
     partitions consist solely of `2`s), reducing to `d - 1` and splicing the new point via a
     transposition `swap q new`.
   - Genus induction `h' → h' + 1` (`a.card + b.card + 2 * (h' + 1) = d`): some part `k ≥ 3`
     exists; split `k` into `{k - 2, 1, 1}`, invoke the induction hypothesis, and multiply by the
     3-cycle `swap v₁ v₃ * swap v₁ v₂` ordered along the `(d - 1)`-cycle, simultaneously merging
     the three cycles of lengths `k - 2, 1, 1` into a `k`-cycle and preserving the `(d - 1)`-cycle.
2. **Low-ramification / two-cycle-split family (`a.card = d - 2 ∨ b.card = d - 2 ∨ c.card = d - 2`)**
   for all `d ≥ 5`: forces `h = 0`, two coprime 2-part partitions `{p, d - p}` and `{q, d - q}`,
   and the third partition equal to `{3} + replicate (d - 3) 1` or `{2, 2} + replicate (d - 4) 1`,
   realized explicitly using `swap 0 p * twoCycle d p = stdCycle d`.
3. **Small degrees (`d ≤ 6`)**: directly reduced to families (1) and (2) under `Branch` and
   Riemann-Hurwitz.
-/

namespace OMAProof.ZieveHurwitz

open Equiv Equiv.Perm Finset Multiset
open OMA.S_aist_zieve_conjecture_three_branch_points

/-! ### Section 1: Basic `fullCycleType`, `Branch`, and realizability symmetry -/

private lemma perm_apply_inv {d : ℕ} (p : Perm (Fin d)) (x : Fin d) :
    p (p⁻¹ x) = x := by
  rw [← mul_apply, mul_inv_cancel, one_apply]

private lemma perm_inv_apply {d : ℕ} (p : Perm (Fin d)) (x : Fin d) :
    p⁻¹ (p x) = x := by
  rw [← mul_apply, inv_mul_cancel, one_apply]

private lemma perm_inv_apply_eq {d : ℕ} {p : Perm (Fin d)} {x y : Fin d} :
    p⁻¹ x = y ↔ x = p y :=
  ⟨fun h => by rw [← h, perm_apply_inv], fun h => by rw [h, perm_inv_apply]⟩

private lemma erase_add_singleton {s : Multiset ℕ} {m : ℕ} (hm : m ∈ s) :
    s.erase m + {m} = s := by
  rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hm]

private def Realizable (d : ℕ) (a b c : Multiset ℕ) : Prop :=
  ∃ x y z : Perm (Fin d),
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType, Equiv.Perm.cycleType_inv]

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType, Equiv.Perm.cycleType_conj]

private lemma Realizable.rotate {d : ℕ} {a b c : Multiset ℕ}
    (h : Realizable d a b c) : Realizable d b c a := by
  rcases h with ⟨x, y, z, hx, hy, hz, hmul, htr⟩
  refine ⟨y, z, x, hy, hz, hx, ?_, ?_⟩
  · have : y * z * x = x⁻¹ * (x * y * z) * x := by group
    rw [this, hmul, mul_one, inv_mul_cancel]
  · intro i j
    obtain ⟨g, hg, hij⟩ := htr i j
    refine ⟨g, ?_, hij⟩
    have hset : ({x, y, z} : Set (Perm (Fin d))) = {y, z, x} := by
      ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [← hset]

private lemma card_le_sum_of_pos {l : Multiset ℕ} (hpos : ∀ n ∈ l, 0 < n) :
    l.card ≤ l.sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx : 0 < x := hpos x (mem_cons_self x s)
    have hs : ∀ n ∈ s, 0 < n := fun n hn => hpos n (mem_cons_of_mem hn)
    have := ih hs
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private lemma card_lt_sum_of_exists_gt_one {l : Multiset ℕ}
    (hpos : ∀ n ∈ l, 0 < n) (hgt : ∃ n ∈ l, 1 < n) :
    l.card < l.sum := by
  rcases hgt with ⟨m, hm, hm1⟩
  have h1 := card_le_sum_of_pos (l := l.erase m) (fun n hn => hpos n (mem_of_mem_erase hn))
  have hcard : l.card = (l.erase m).card + 1 := by
    rw [← Multiset.card_cons m (l.erase m), Multiset.cons_erase hm]
  have hsum : l.sum = m + (l.erase m).sum := by
    rw [← Multiset.sum_cons m (l.erase m), Multiset.cons_erase hm]
  omega

private lemma two_le_card_of_branch {d : ℕ} {l : Multiset ℕ} (hd : 2 ≤ d) (hb : Branch d l) :
    2 ≤ l.card := by
  rcases hb with ⟨hpos, hsum, _, hgcd⟩
  by_contra hlt
  push Not at hlt
  interval_cases hc : l.card
  · rw [Multiset.card_eq_zero] at hc
    rw [hc, Multiset.sum_zero] at hsum
    omega
  · rw [Multiset.card_eq_one] at hc
    rcases hc with ⟨m, rfl⟩
    simp only [Multiset.sum_singleton, Multiset.gcd_singleton, normalize_eq] at hsum hgcd
    omega

private lemma card_lt_of_branch {d : ℕ} {l : Multiset ℕ} (hb : Branch d l) :
    l.card < d := by
  rcases hb with ⟨hpos, hsum, hgt, _⟩
  rw [← hsum]
  exact card_lt_sum_of_exists_gt_one hpos hgt

private lemma not_forall_eq_two_of_branch {d : ℕ} {l : Multiset ℕ} (hb : Branch d l) :
    ¬ (∀ n ∈ l, n = 2) := by
  intro hall
  have hdvd : 2 ∣ l.gcd := Multiset.dvd_gcd.mpr (fun n hn => by rw [hall n hn])
  rw [hb.2.2.2] at hdvd
  omega

private lemma multiset_eq_pair_of_card_two {l : Multiset ℕ} (h : l.card = 2) :
    ∃ x y : ℕ, l = {x, y} := by
  have hne : l ≠ 0 := by intro h0; simp [h0] at h
  obtain ⟨x, hx⟩ := exists_mem_of_ne_zero hne
  have h1 : (l.erase x).card = 1 := by
    have hc : l.card = (l.erase x).card + 1 := by
      rw [← Multiset.card_cons x (l.erase x), Multiset.cons_erase hx]
    omega
  rw [Multiset.card_eq_one] at h1
  rcases h1 with ⟨y, hy⟩
  refine ⟨x, y, ?_⟩
  rw [← Multiset.cons_erase hx, hy]
  rfl

private lemma pair_gcd_eq_one_iff {x y : ℕ} :
    ({x, y} : Multiset ℕ).gcd = 1 ↔ Nat.Coprime x y := by
  simp only [Nat.Coprime, Multiset.insert_eq_cons, Multiset.gcd_cons, Multiset.gcd_singleton,
    normalize_eq]
  rfl

/-! ### Section 2: Orbits, cycle merging, and 3-cycle re-routing -/

private def orbitFinset {d : ℕ} (σ : Perm (Fin d)) (x : Fin d) : Finset (Fin d) :=
  Finset.univ.filter (fun y => σ.SameCycle x y)

private lemma mem_orbitFinset {d : ℕ} {σ : Perm (Fin d)} {x y : Fin d} :
    y ∈ orbitFinset σ x ↔ σ.SameCycle x y := by
  simp [orbitFinset]

private lemma self_mem_orbitFinset {d : ℕ} (σ : Perm (Fin d)) (x : Fin d) :
    x ∈ orbitFinset σ x :=
  mem_orbitFinset.mpr (SameCycle.refl σ x)

private lemma orbitFinset_eq_of_sameCycle {d : ℕ} {σ : Perm (Fin d)} {x y : Fin d}
    (h : σ.SameCycle x y) : orbitFinset σ x = orbitFinset σ y := by
  ext z
  simp only [mem_orbitFinset]
  exact ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩

private lemma disjoint_orbitFinset {d : ℕ} {σ : Perm (Fin d)} {x y : Fin d}
    (h : ¬ σ.SameCycle x y) : Disjoint (orbitFinset σ x) (orbitFinset σ y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  exact h ((mem_orbitFinset.mp hzx).trans (mem_orbitFinset.mp hzy).symm)

private lemma orbitFinset_eq_singleton_of_fixed {d : ℕ} {σ : Perm (Fin d)} {x : Fin d}
    (hx : σ x = x) : orbitFinset σ x = {x} := by
  ext y
  simp only [mem_orbitFinset, Finset.mem_singleton]
  exact ⟨fun h => (h.eq_of_left hx).symm, fun h => h ▸ SameCycle.refl σ x⟩

private lemma orbitFinset_eq_support_cycleOf {d : ℕ} {σ : Perm (Fin d)} {x : Fin d}
    (hx : σ x ≠ x) : orbitFinset σ x = (σ.cycleOf x).support := by
  ext y
  rw [mem_orbitFinset, Equiv.Perm.mem_support_cycleOf_iff' hx]

private lemma card_orbitFinset_pos {d : ℕ} (σ : Perm (Fin d)) (x : Fin d) :
    0 < (orbitFinset σ x).card :=
  Finset.card_pos.mpr ⟨x, self_mem_orbitFinset σ x⟩

private lemma card_orbitFinset_eq_one_iff {d : ℕ} {σ : Perm (Fin d)} {x : Fin d} :
    (orbitFinset σ x).card = 1 ↔ σ x = x := by
  constructor
  · intro hcard
    have hsub : orbitFinset σ x = {x} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨self_mem_orbitFinset σ x, fun y hy => ?_⟩
      by_contra hyx
      have h2 : 2 ≤ (orbitFinset σ x).card := by
        have hsub' : ({x, y} : Finset (Fin d)) ⊆ orbitFinset σ x := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact self_mem_orbitFinset σ z
          · exact hy
        have := Finset.card_le_card hsub'
        rw [Finset.card_pair (Ne.symm hyx)] at this
        exact this
      omega
    have hmem : σ x ∈ orbitFinset σ x :=
      mem_orbitFinset.mpr (sameCycle_apply_right.mpr (SameCycle.refl σ x))
    rw [hsub, Finset.mem_singleton] at hmem
    exact hmem
  · intro hx
    rw [orbitFinset_eq_singleton_of_fixed hx, Finset.card_singleton]

private lemma pow_card_orbitFinset_apply {d : ℕ} (σ : Perm (Fin d)) (x : Fin d) :
    (σ ^ (orbitFinset σ x).card) x = x := by
  by_cases hx : σ x = x
  · rw [orbitFinset_eq_singleton_of_fixed hx, Finset.card_singleton, pow_one, hx]
  · rw [orbitFinset_eq_support_cycleOf hx, ← (isCycle_cycleOf σ hx).orderOf,
      ← cycleOf_pow_apply_self, pow_orderOf_eq_one, one_apply]

private lemma pow_apply_ne_of_lt_card_orbitFinset {d : ℕ} {σ : Perm (Fin d)} {x : Fin d}
    {k : ℕ} (hk0 : 0 < k) (hk : k < (orbitFinset σ x).card) :
    (σ ^ k) x ≠ x := by
  have hx : σ x ≠ x := by
    intro hfx
    rw [orbitFinset_eq_singleton_of_fixed hfx, Finset.card_singleton] at hk
    omega
  rw [orbitFinset_eq_support_cycleOf hx] at hk
  intro heq
  have h1 : (σ ^ (k : ℤ)) x = (σ ^ (0 : ℤ)) x := by simpa using heq
  rw [zpow_eq_zpow_on_iff σ hx] at h1
  simp only [Int.zero_emod] at h1
  have h2 : (k : ℤ) % ((σ.cycleOf x).support.card : ℤ) = (k : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg k) (Int.ofNat_lt.mpr hk)
  rw [h2] at h1
  omega

private lemma pow_injOn_lt_card_orbitFinset {d : ℕ} {σ : Perm (Fin d)} {x : Fin d}
    {i j : ℕ} (hi : i < (orbitFinset σ x).card) (hj : j < (orbitFinset σ x).card)
    (heq : (σ ^ i) x = (σ ^ j) x) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hsub : (σ ^ (j - i)) x = x := by
      apply (σ ^ i).injective
      rw [← mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le, heq]
    exact pow_apply_ne_of_lt_card_orbitFinset (by omega) (by omega) hsub
  · rfl
  · exfalso
    have hsub : (σ ^ (i - j)) x = x := by
      apply (σ ^ j).injective
      rw [← mul_apply, ← pow_add, Nat.add_sub_of_le hgt.le, heq.symm]
    exact pow_apply_ne_of_lt_card_orbitFinset (by omega) (by omega) hsub

private lemma exists_pow_lt_card_orbitFinset {d : ℕ} {σ : Perm (Fin d)} {x y : Fin d}
    (h : σ.SameCycle x y) : ∃ k < (orbitFinset σ x).card, (σ ^ k) x = y := by
  by_cases hx : σ x = x
  · refine ⟨0, card_orbitFinset_pos σ x, ?_⟩
    simp [h.eq_of_left hx]
  · rw [orbitFinset_eq_support_cycleOf hx]
    exact h.exists_pow_eq_of_mem_support (mem_support.mpr hx)

private lemma count_one_fullCycleType {d : ℕ} (σ : Perm (Fin d)) :
    (fullCycleType σ).count 1 = (Finset.univ.filter (fun u => σ u = u)).card := by
  have hnotmem : (1 : ℕ) ∉ σ.cycleType := by
    intro h
    have := two_le_of_mem_cycleType h
    omega
  rw [fullCycleType, Multiset.count_add, Multiset.count_eq_zero.mpr hnotmem, zero_add,
    Multiset.count_replicate_self, sum_cycleType]
  have hpart : (Finset.univ.filter (fun u : Fin d => σ u ≠ u)).card +
      (Finset.univ.filter (fun u : Fin d => σ u = u)).card = d := by
    have hdisj : Disjoint (Finset.univ.filter (fun u : Fin d => σ u ≠ u))
        (Finset.univ.filter (fun u : Fin d => σ u = u)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
    have hunion : Finset.univ.filter (fun u : Fin d => σ u ≠ u) ∪
        Finset.univ.filter (fun u : Fin d => σ u = u) = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em (σ u = u)).symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsupp : σ.support = Finset.univ.filter (fun u : Fin d => σ u ≠ u) := by
    ext u; simp [mem_support]
  rw [← hsupp] at hpart
  omega

/-- Multiplying `σ` on the left by `swap u v` where `u` and `v` lie in distinct orbits merges
those two orbits into a single cycle of length `|O(u)| + |O(v)|`, leaving all other orbits
unchanged. -/
private lemma swap_mul_of_not_sameCycle {d : ℕ} {σ : Perm (Fin d)} {u v : Fin d}
    (huv : ¬ σ.SameCycle u v) :
    let f := Equiv.swap u v * σ
    orbitFinset f u = orbitFinset σ u ∪ orbitFinset σ v ∧
    (∀ w, w ∉ orbitFinset σ u ∪ orbitFinset σ v →
      ¬ f.SameCycle u w ∧ orbitFinset f w = orbitFinset σ w) ∧
    fullCycleType f + {(orbitFinset σ u).card, (orbitFinset σ v).card} =
      fullCycleType σ + {(orbitFinset σ u).card + (orbitFinset σ v).card} := by
  intro f
  set S₁ := orbitFinset σ u
  set S₂ := orbitFinset σ v
  set L₁ := S₁.card
  set L₂ := S₂.card
  have hL1 : 0 < L₁ := card_orbitFinset_pos σ u
  have hL2 : 0 < L₂ := card_orbitFinset_pos σ v
  have hdisj : Disjoint S₁ S₂ := disjoint_orbitFinset huv
  have huv_ne : u ≠ v := fun h => huv (h ▸ SameCycle.refl σ u)
  have hf_pow1 : ∀ t < L₁, (f ^ t) u = (σ ^ t) u := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have ht' : t < L₁ := Nat.lt_of_succ_lt ht
      rw [pow_succ', mul_apply, ih ht', show f ((σ ^ t) u) = Equiv.swap u v ((σ ^ (t + 1)) u) by
        simp [f, mul_apply, pow_succ']]
      have hne_u : (σ ^ (t + 1)) u ≠ u :=
        pow_apply_ne_of_lt_card_orbitFinset (Nat.succ_pos t) ht
      have hne_v : (σ ^ (t + 1)) u ≠ v := by
        intro heq
        exact huv ⟨(t + 1 : ℕ), by rw [zpow_natCast]; exact heq⟩
      exact Equiv.swap_apply_of_ne_of_ne hne_u hne_v
  have hf_L1 : (f ^ L₁) u = v := by
    have hL1eq : L₁ = (L₁ - 1) + 1 := (Nat.sub_add_cancel hL1).symm
    conv_lhs => rw [hL1eq, pow_succ', mul_apply]
    rw [hf_pow1 (L₁ - 1) (by omega)]
    have hstep : σ ((σ ^ (L₁ - 1)) u) = u := by
      rw [← mul_apply, ← pow_succ', Nat.sub_add_cancel hL1]
      exact pow_card_orbitFinset_apply σ u
    simp [f, mul_apply, hstep]
  have hf_pow2 : ∀ t < L₂, (f ^ (L₁ + t)) u = (σ ^ t) v := by
    intro t ht
    induction t with
    | zero => simpa using hf_L1
    | succ t ih =>
      have ht' : t < L₂ := Nat.lt_of_succ_lt ht
      rw [← Nat.add_assoc, pow_succ', mul_apply, ih ht',
        show f ((σ ^ t) v) = Equiv.swap u v ((σ ^ (t + 1)) v) by simp [f, mul_apply, pow_succ']]
      have hne_v : (σ ^ (t + 1)) v ≠ v :=
        pow_apply_ne_of_lt_card_orbitFinset (Nat.succ_pos t) ht
      have hne_u : (σ ^ (t + 1)) v ≠ u := by
        intro heq
        exact huv (SameCycle.symm ⟨(t + 1 : ℕ), by rw [zpow_natCast]; exact heq⟩)
      exact Equiv.swap_apply_of_ne_of_ne hne_u hne_v
  have hf_mem_union : ∀ y ∈ S₁ ∪ S₂, f y ∈ S₁ ∪ S₂ := by
    intro y hy
    rw [Finset.mem_union] at hy ⊢
    rcases hy with hy | hy
    · have hsy : σ y ∈ S₁ := mem_orbitFinset.mpr
        (sameCycle_apply_right.mpr (mem_orbitFinset.mp hy))
      by_cases hsu : σ y = u
      · right; simp [f, mul_apply, hsu, S₂, self_mem_orbitFinset]
      · left
        have hsv : σ y ≠ v := fun h => Finset.disjoint_left.mp hdisj hsy (h ▸ self_mem_orbitFinset σ v)
        simpa [f, mul_apply, Equiv.swap_apply_of_ne_of_ne hsu hsv] using hsy
    · have hsy : σ y ∈ S₂ := mem_orbitFinset.mpr
        (sameCycle_apply_right.mpr (mem_orbitFinset.mp hy))
      by_cases hsv : σ y = v
      · left; simp [f, mul_apply, hsv, S₁, self_mem_orbitFinset]
      · right
        have hsu : σ y ≠ u := fun h => Finset.disjoint_right.mp hdisj hsy (h ▸ self_mem_orbitFinset σ u)
        simpa [f, mul_apply, Equiv.swap_apply_of_ne_of_ne hsu hsv] using hsy
  have hf_eq_outside : ∀ y, y ∉ S₁ ∪ S₂ → f y = σ y ∧ σ y ∉ S₁ ∪ S₂ := by
    intro y hy
    have hsy : σ y ∉ S₁ ∪ S₂ := by
      intro hmem
      apply hy
      rw [Finset.mem_union] at hmem ⊢
      rcases hmem with hmem | hmem
      · left; exact mem_orbitFinset.mpr (sameCycle_apply_right.mp (mem_orbitFinset.mp hmem))
      · right; exact mem_orbitFinset.mpr (sameCycle_apply_right.mp (mem_orbitFinset.mp hmem))
    have hsu : σ y ≠ u := fun h => hsy (Finset.mem_union_left S₂ (h ▸ self_mem_orbitFinset σ u))
    have hsv : σ y ≠ v := fun h => hsy (Finset.mem_union_right S₁ (h ▸ self_mem_orbitFinset σ v))
    exact ⟨by simp [f, mul_apply, Equiv.swap_apply_of_ne_of_ne hsu hsv], hsy⟩
  have hfp_pow_closed : ∀ (n : ℕ) (y : Fin d), y ∈ S₁ ∪ S₂ → (f ^ n) y ∈ S₁ ∪ S₂ := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih =>
      intro y hy
      rw [pow_succ', mul_apply]
      exact hf_mem_union _ (ih y hy)
  have hf_inv_mem_union : ∀ y ∈ S₁ ∪ S₂, f⁻¹ y ∈ S₁ ∪ S₂ := by
    intro y hy
    by_contra hnot
    have h1 := (hf_eq_outside (f⁻¹ y) hnot).1
    have h2 := (hf_eq_outside (f⁻¹ y) hnot).2
    rw [perm_apply_inv] at h1
    rw [← h1] at h2
    exact h2 hy
  have hf_zpow_closed : ∀ (k : ℤ) (y : Fin d), y ∈ S₁ ∪ S₂ → (f ^ k) y ∈ S₁ ∪ S₂ := by
    intro k y hy
    cases k with
    | ofNat n => simpa using hfp_pow_closed n y hy
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow]
      induction n + 1 with
      | zero => simpa using hy
      | succ m ih =>
        rw [pow_succ', mul_apply]
        exact hf_inv_mem_union _ ih
  have horb_u : orbitFinset f u = S₁ ∪ S₂ := by
    ext y
    rw [mem_orbitFinset]
    constructor
    · rintro ⟨k, rfl⟩
      exact hf_zpow_closed k u (Finset.mem_union_left S₂ (self_mem_orbitFinset σ u))
    · intro hy
      rw [Finset.mem_union] at hy
      rcases hy with hy | hy
      · obtain ⟨k, hk, rfl⟩ := exists_pow_lt_card_orbitFinset (mem_orbitFinset.mp hy)
        exact ⟨k, by simpa using hf_pow1 k hk⟩
      · obtain ⟨k, hk, rfl⟩ := exists_pow_lt_card_orbitFinset (mem_orbitFinset.mp hy)
        exact ⟨(L₁ + k : ℕ), by rw [zpow_natCast]; exact hf_pow2 k hk⟩
  have hout : ∀ w, w ∉ S₁ ∪ S₂ → ¬ f.SameCycle u w ∧ orbitFinset f w = orbitFinset σ w := by
    intro w hw
    have hnu : ¬ f.SameCycle u w := by
      intro h
      have : w ∈ orbitFinset f u := mem_orbitFinset.mpr h
      rw [horb_u] at this
      exact hw this
    have hpow_eq : ∀ n : ℕ, (f ^ n) w = (σ ^ n) w ∧ (σ ^ n) w ∉ S₁ ∪ S₂ := by
      intro n
      induction n with
      | zero => exact ⟨rfl, hw⟩
      | succ n ih =>
        rw [pow_succ', mul_apply, pow_succ', mul_apply, ih.1]
        exact hf_eq_outside _ ih.2
    have hsc : ∀ y, f.SameCycle w y ↔ σ.SameCycle w y := by
      intro y
      constructor
      · intro h
        obtain ⟨k, _, rfl⟩ := exists_pow_lt_card_orbitFinset h
        rw [(hpow_eq k).1]
        exact ⟨k, by simp⟩
      · intro h
        obtain ⟨k, _, rfl⟩ := exists_pow_lt_card_orbitFinset h
        rw [← (hpow_eq k).1]
        exact ⟨k, by simp⟩
    refine ⟨hnu, ?_⟩
    ext y
    simp only [mem_orbitFinset, hsc]
  have hf_ne_u : f u ≠ u := by
    have hcard_u : (orbitFinset f u).card = L₁ + L₂ := by
      rw [horb_u, Finset.card_union_of_disjoint hdisj]
    intro hfix
    rw [card_orbitFinset_eq_one_iff.mpr hfix] at hcard_u
    omega
  have hfc_supp : (f.cycleOf u).support = S₁ ∪ S₂ := by
    rw [← orbitFinset_eq_support_cycleOf hf_ne_u, horb_u]
  -- Decompose σ = c₁ * c₂ * ρ and f = (f.cycleOf u) * ρ with disjoint factors.
  set c₁ := σ.cycleOf u
  set c₂ := σ.cycleOf v
  set ρ := (c₁ * c₂)⁻¹ * σ
  have hc12_disj : Perm.Disjoint c₁ c₂ := by
    rw [disjoint_iff_eq_or_eq]
    intro x
    by_cases hx : σ.SameCycle u x
    · right
      exact cycleOf_apply_of_not_sameCycle (fun h => huv (hx.trans h.symm))
    · left
      exact cycleOf_apply_of_not_sameCycle hx
  have hσ_eq : σ = c₁ * c₂ * ρ := by simp only [ρ]; group
  have hρ_fix : ∀ x ∈ S₁ ∪ S₂, ρ x = x := by
    intro x hx
    rw [Finset.mem_union] at hx
    have h12 : (c₁ * c₂) x = σ x := by
      rcases hx with hx | hx
      · have hx1 : σ.SameCycle u x := mem_orbitFinset.mp hx
        have hx2 : ¬ σ.SameCycle v x := fun h => huv (hx1.trans h.symm)
        rw [mul_apply, cycleOf_apply_of_not_sameCycle hx2, hx1.cycleOf_apply]
      · have hx2 : σ.SameCycle v x := mem_orbitFinset.mp hx
        have hx1 : ¬ σ.SameCycle u x := fun h => huv (h.trans hx2.symm)
        rw [mul_apply, hx2.cycleOf_apply,
          cycleOf_apply_of_not_sameCycle (fun h => hx1 (sameCycle_apply_right.mp h))]
    change ((c₁ * c₂)⁻¹ * σ) x = x
    rw [mul_apply, perm_inv_apply_eq]
    exact h12.symm
  have hρ_out : ∀ x, x ∉ S₁ ∪ S₂ → ρ x = σ x := by
    intro x hx
    have hsy : σ x ∉ S₁ ∪ S₂ := (hf_eq_outside x hx).2
    have h1 : ¬ σ.SameCycle u (σ x) := fun h => hsy (Finset.mem_union_left S₂ (mem_orbitFinset.mpr h))
    have h2 : ¬ σ.SameCycle v (σ x) := fun h => hsy (Finset.mem_union_right S₁ (mem_orbitFinset.mpr h))
    have h12 : (c₁ * c₂) (σ x) = σ x := by
      rw [mul_apply, cycleOf_apply_of_not_sameCycle h2, cycleOf_apply_of_not_sameCycle h1]
    change ((c₁ * c₂)⁻¹ * σ) x = σ x
    rw [mul_apply, perm_inv_apply_eq]
    exact h12.symm
  have hdisj_c1_ρ : Perm.Disjoint c₁ ρ := by
    rw [disjoint_iff_eq_or_eq]
    intro x
    by_cases hx : x ∈ S₁ ∪ S₂
    · right; exact hρ_fix x hx
    · left; exact cycleOf_apply_of_not_sameCycle (fun h => hx (Finset.mem_union_left S₂ (mem_orbitFinset.mpr h)))
  have hdisj_c2_ρ : Perm.Disjoint c₂ ρ := by
    rw [disjoint_iff_eq_or_eq]
    intro x
    by_cases hx : x ∈ S₁ ∪ S₂
    · right; exact hρ_fix x hx
    · left; exact cycleOf_apply_of_not_sameCycle (fun h => hx (Finset.mem_union_right S₁ (mem_orbitFinset.mpr h)))
  have hdisj_c12_ρ : Perm.Disjoint (c₁ * c₂) ρ :=
    Perm.Disjoint.mul_left hdisj_c1_ρ hdisj_c2_ρ
  have hdisj_fu_ρ : Perm.Disjoint (f.cycleOf u) ρ := by
    rw [disjoint_iff_eq_or_eq]
    intro x
    by_cases hx : x ∈ S₁ ∪ S₂
    · right; exact hρ_fix x hx
    · left
      rw [← notMem_support, hfc_supp]
      exact hx
  have hf_eq : f = f.cycleOf u * ρ := by
    refine Equiv.ext fun x => ?_
    change f x = f.cycleOf u (ρ x)
    by_cases hx : x ∈ S₁ ∪ S₂
    · rw [hρ_fix x hx]
      have hsc : f.SameCycle u x := mem_orbitFinset.mp (horb_u ▸ hx)
      exact hsc.cycleOf_apply.symm
    · rw [hρ_out x hx]
      have hsy : σ x ∉ S₁ ∪ S₂ := (hf_eq_outside x hx).2
      have hfix : f.cycleOf u (σ x) = σ x := by
        exact notMem_support.mp (by rwa [hfc_supp])
      rw [hfix, (hf_eq_outside x hx).1]
  have hσ_ct : σ.cycleType = c₁.cycleType + c₂.cycleType + ρ.cycleType := by
    conv_lhs => rw [hσ_eq]
    rw [hdisj_c12_ρ.cycleType_mul, hc12_disj.cycleType_mul]
  have hf_ct : f.cycleType = {L₁ + L₂} + ρ.cycleType := by
    conv_lhs => rw [hf_eq]
    rw [hdisj_fu_ρ.cycleType_mul, (isCycle_cycleOf f hf_ne_u).cycleType, hfc_supp,
      Finset.card_union_of_disjoint hdisj]
  have hρ_sum_le : ρ.cycleType.sum + (L₁ + L₂) ≤ d := by
    have h := f.sum_cycleType_le
    rw [Fintype.card_fin, hf_ct, Multiset.sum_add, Multiset.sum_singleton] at h
    omega
  have hc_char : ∀ x : Fin d,
      (σ.cycleOf x).cycleType + Multiset.replicate (if σ x = x then 1 else 0) 1 =
        {(orbitFinset σ x).card} ∧
      (σ.cycleOf x).cycleType.sum + (if σ x = x then 1 else 0) = (orbitFinset σ x).card := by
    intro x
    by_cases hx : σ x = x
    · have h1 : σ.cycleOf x = 1 := (cycleOf_eq_one_iff σ).mpr hx
      rw [if_pos hx, h1, cycleType_one, orbitFinset_eq_singleton_of_fixed hx, Finset.card_singleton]
      simp
    · rw [if_neg hx, (isCycle_cycleOf σ hx).cycleType, orbitFinset_eq_support_cycleOf hx]
      simp
  have h1 := hc_char u
  have h2 := hc_char v
  set k₁ := if σ u = u then 1 else 0
  set k₂ := if σ v = v then 1 else 0
  have h1s : c₁.cycleType.sum + k₁ = L₁ := h1.2
  have h2s : c₂.cycleType.sum + k₂ = L₂ := h2.2
  have hσ_sub : d - σ.cycleType.sum = (d - (L₁ + L₂ + ρ.cycleType.sum)) + (k₁ + k₂) := by
    rw [hσ_ct, Multiset.sum_add, Multiset.sum_add]
    omega
  have hf_sub : d - f.cycleType.sum = d - (L₁ + L₂ + ρ.cycleType.sum) := by
    rw [hf_ct, Multiset.sum_add, Multiset.sum_singleton]
  have hfull : fullCycleType f + {L₁, L₂} = fullCycleType σ + {L₁ + L₂} := by
    unfold fullCycleType
    rw [hf_sub, hσ_sub, hf_ct, hσ_ct, Multiset.replicate_add, Multiset.replicate_add]
    have hpair : ({L₁, L₂} : Multiset ℕ) = {L₁} + {L₂} := rfl
    rw [hpair, ← h1.1, ← h2.1]
    abel
  exact ⟨horb_u, hout, hfull⟩

/-- Merging 3 distinct cycles of `σ` via `swap v₁ v₃ * swap v₁ v₂`. -/
private lemma fullCycleType_threeCycle_merge {d : ℕ} {σ : Perm (Fin d)} {v₁ v₂ v₃ : Fin d}
    (h12 : ¬ σ.SameCycle v₁ v₂) (h13 : ¬ σ.SameCycle v₁ v₃) (h23 : ¬ σ.SameCycle v₂ v₃) :
    fullCycleType (Equiv.swap v₁ v₃ * Equiv.swap v₁ v₂ * σ) +
        {(orbitFinset σ v₁).card, (orbitFinset σ v₂).card, (orbitFinset σ v₃).card} =
      fullCycleType σ +
        {(orbitFinset σ v₁).card + (orbitFinset σ v₂).card + (orbitFinset σ v₃).card} := by
  set σ₁ := Equiv.swap v₁ v₂ * σ
  have hm1 := swap_mul_of_not_sameCycle h12
  have hv3_not : v₃ ∉ orbitFinset σ v₁ ∪ orbitFinset σ v₂ := by
    simp only [Finset.mem_union, mem_orbitFinset, not_or]
    exact ⟨h13, h23⟩
  have h13' : ¬ σ₁.SameCycle v₁ v₃ := (hm1.2.1 v₃ hv3_not).1
  have horb3 : orbitFinset σ₁ v₃ = orbitFinset σ v₃ := (hm1.2.1 v₃ hv3_not).2
  have horb1 : (orbitFinset σ₁ v₁).card = (orbitFinset σ v₁).card + (orbitFinset σ v₂).card := by
    rw [hm1.1, Finset.card_union_of_disjoint (disjoint_orbitFinset h12)]
  have hm2 := swap_mul_of_not_sameCycle h13'
  have hstep2 := hm2.2.2
  rw [horb1, horb3] at hstep2
  have hstep1 := hm1.2.2
  set L₁ := (orbitFinset σ v₁).card
  set L₂ := (orbitFinset σ v₂).card
  set L₃ := (orbitFinset σ v₃).card
  have hassoc : Equiv.swap v₁ v₃ * Equiv.swap v₁ v₂ * σ = Equiv.swap v₁ v₃ * σ₁ := by
    simp [σ₁, mul_assoc]
  rw [hassoc]
  have hcomb :
      fullCycleType (Equiv.swap v₁ v₃ * σ₁) + {L₁, L₂, L₃} + {L₁ + L₂} =
      fullCycleType σ + {L₁ + L₂ + L₃} + {L₁ + L₂} := by
    calc fullCycleType (Equiv.swap v₁ v₃ * σ₁) + {L₁, L₂, L₃} + {L₁ + L₂}
        = (fullCycleType (Equiv.swap v₁ v₃ * σ₁) + {L₁ + L₂, L₃}) + {L₁, L₂} := by
          have h1 : ({L₁, L₂, L₃} : Multiset ℕ) = {L₁} + {L₂} + {L₃} := by
            simp [Multiset.insert_eq_cons]
          have h2 : ({L₁ + L₂, L₃} : Multiset ℕ) = {L₁ + L₂} + {L₃} := rfl
          have h3 : ({L₁, L₂} : Multiset ℕ) = {L₁} + {L₂} := rfl
          rw [h1, h2, h3]; abel
      _ = (fullCycleType σ₁ + {L₁ + L₂ + L₃}) + {L₁, L₂} := by rw [hstep2]
      _ = (fullCycleType σ₁ + {L₁, L₂}) + {L₁ + L₂ + L₃} := by abel
      _ = (fullCycleType σ + {L₁ + L₂}) + {L₁ + L₂ + L₃} := by rw [hstep1]
      _ = fullCycleType σ + {L₁ + L₂ + L₃} + {L₁ + L₂} := by abel
  exact add_right_cancel hcomb

/-- Re-routing a cycle `w` by multiplying on the left by `swap v₁ v₃ * swap v₁ v₂` where
`v₁, v₂, v₃` appear in cyclic order along `w` preserves both `IsCycle` and `support`. -/
private lemma threeCycle_reroute {d : ℕ} {w : Perm (Fin d)} {v₁ : Fin d} {i j : ℕ}
    (hw : w.IsCycle) (hv1 : v₁ ∈ w.support) (hi0 : 0 < i) (hij : i < j)
    (hjm : j < w.support.card) :
    let v₂ := (w ^ i) v₁
    let v₃ := (w ^ j) v₁
    let τ := Equiv.swap v₁ v₃ * Equiv.swap v₁ v₂
    (τ * w).IsCycle ∧ (τ * w).support = w.support := by
  intro v₂ v₃ τ
  set m := w.support.card
  have hv1_ne : w v₁ ≠ v₁ := mem_support.mp hv1
  have horb_w : orbitFinset w v₁ = w.support := by
    rw [orbitFinset_eq_support_cycleOf hv1_ne, hw.cycleOf_eq hv1_ne]
  have hcard_orb : (orbitFinset w v₁).card = m := by rw [horb_w]
  have hpow_ne : ∀ a b, a < m → b < m → a ≠ b → (w ^ a) v₁ ≠ (w ^ b) v₁ := by
    intro a b ha hb hab heq
    exact hab (pow_injOn_lt_card_orbitFinset (hcard_orb.symm ▸ ha) (hcard_orb.symm ▸ hb) heq)
  have hv12 : v₁ ≠ v₂ := hpow_ne 0 i (by omega) (by omega) (by omega)
  have hv13 : v₁ ≠ v₃ := hpow_ne 0 j (by omega) (by omega) (by omega)
  have hv23 : v₂ ≠ v₃ := hpow_ne i j (by omega) (by omega) (by omega)
  have hτ1 : τ v₁ = v₂ := by
    simp [τ, mul_apply, Equiv.swap_apply_of_ne_of_ne hv12.symm hv23]
  have hτ2 : τ v₂ = v₃ := by
    simp [τ, mul_apply]
  have hτ3 : τ v₃ = v₁ := by
    simp [τ, mul_apply, Equiv.swap_apply_of_ne_of_ne hv13.symm hv23.symm]
  have hτ_fix : ∀ x, x ≠ v₁ → x ≠ v₂ → x ≠ v₃ → τ x = x := by
    intro x h1 h2 h3
    simp [τ, mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h3]
  have hwm : (w ^ m) v₁ = v₁ := by
    rw [← hcard_orb]
    exact pow_card_orbitFinset_apply w v₁
  set f := τ * w
  have hf_seg1 : ∀ t < i, (f ^ t) v₁ = (w ^ t) v₁ := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have ht' : t < i := Nat.lt_of_succ_lt ht
      rw [pow_succ', mul_apply, ih ht', show f ((w ^ t) v₁) = τ ((w ^ (t + 1)) v₁) by
        simp [f, mul_apply, pow_succ']]
      exact hτ_fix _ (hpow_ne (t + 1) 0 (by omega) (by omega) (by omega))
        (hpow_ne (t + 1) i (by omega) (by omega) (by omega))
        (hpow_ne (t + 1) j (by omega) (by omega) (by omega))
  have hf_i : (f ^ i) v₁ = (w ^ j) v₁ := by
    have hieq : i = (i - 1) + 1 := (Nat.sub_add_cancel hi0).symm
    conv_lhs => rw [hieq, pow_succ', mul_apply]
    rw [hf_seg1 (i - 1) (by omega)]
    have hstep : w ((w ^ (i - 1)) v₁) = v₂ := by
      rw [← mul_apply, ← pow_succ', Nat.sub_add_cancel hi0]
    simp [f, mul_apply, hstep, hτ2, v₃]
  have hf_seg2 : ∀ t < m - j, (f ^ (i + t)) v₁ = (w ^ (j + t)) v₁ := by
    intro t ht
    induction t with
    | zero => simpa using hf_i
    | succ t ih =>
      have ht' : t < m - j := Nat.lt_of_succ_lt ht
      rw [← Nat.add_assoc, pow_succ', mul_apply, ih ht',
        show f ((w ^ (j + t)) v₁) = τ ((w ^ (j + t + 1)) v₁) by
          simp only [f, mul_apply]
          congr 1
          rw [← mul_apply, ← pow_succ']]
      exact hτ_fix _ (hpow_ne (j + t + 1) 0 (by omega) (by omega) (by omega))
        (hpow_ne (j + t + 1) i (by omega) (by omega) (by omega))
        (hpow_ne (j + t + 1) j (by omega) (by omega) (by omega))
  have hf_imj : (f ^ (i + (m - j))) v₁ = (w ^ i) v₁ := by
    have hmj0 : 0 < m - j := by omega
    have hmjeq : i + (m - j) = (i + (m - j - 1)) + 1 := by omega
    conv_lhs => rw [hmjeq, pow_succ', mul_apply]
    rw [hf_seg2 (m - j - 1) (by omega)]
    have hstep : w ((w ^ (j + (m - j - 1))) v₁) = v₁ := by
      rw [← mul_apply, ← pow_succ', show j + (m - j - 1) + 1 = m by omega, hwm]
    simp [f, mul_apply, hstep, hτ1, v₂]
  have hf_seg3 : ∀ t < j - i, (f ^ (i + (m - j) + t)) v₁ = (w ^ (i + t)) v₁ := by
    intro t ht
    induction t with
    | zero => simpa using hf_imj
    | succ t ih =>
      have ht' : t < j - i := Nat.lt_of_succ_lt ht
      rw [← Nat.add_assoc, pow_succ', mul_apply, ih ht',
        show f ((w ^ (i + t)) v₁) = τ ((w ^ (i + t + 1)) v₁) by
          simp only [f, mul_apply]
          congr 1
          rw [← mul_apply, ← pow_succ']]
      exact hτ_fix _ (hpow_ne (i + t + 1) 0 (by omega) (by omega) (by omega))
        (hpow_ne (i + t + 1) i (by omega) (by omega) (by omega))
        (hpow_ne (i + t + 1) j (by omega) (by omega) (by omega))
  have hsupp : f.support = w.support := by
    ext y
    simp only [mem_support]
    constructor
    · intro hy
      by_contra hwy
      have hy1 : y ≠ v₁ := fun h => hv1_ne (h ▸ hwy)
      have hv2_mem : v₂ ∈ w.support := by rw [← horb_w, mem_orbitFinset]; exact ⟨i, by simp [v₂]⟩
      have hv3_mem : v₃ ∈ w.support := by rw [← horb_w, mem_orbitFinset]; exact ⟨j, by simp [v₃]⟩
      have hy2 : y ≠ v₂ := fun h => (mem_support.mp hv2_mem) (h ▸ hwy)
      have hy3 : y ≠ v₃ := fun h => (mem_support.mp hv3_mem) (h ▸ hwy)
      apply hy
      simp [f, mul_apply, hwy, hτ_fix y hy1 hy2 hy3]
    · intro hy
      have hy_mem : y ∈ orbitFinset w v₁ := horb_w.symm ▸ mem_support.mpr hy
      obtain ⟨k, hk, rfl⟩ := exists_pow_lt_card_orbitFinset (mem_orbitFinset.mp hy_mem)
      rw [hcard_orb] at hk
      have hwk : w ((w ^ k) v₁) = (w ^ (k + 1)) v₁ := by rw [← mul_apply, ← pow_succ']
      change τ (w ((w ^ k) v₁)) ≠ (w ^ k) v₁
      rw [hwk]
      by_cases hk1 : k + 1 = i
      · rw [hk1, show (w ^ i) v₁ = v₂ from rfl, hτ2]
        exact hpow_ne j k (by omega) hk (by omega)
      · by_cases hk2 : k + 1 = j
        · rw [hk2, show (w ^ j) v₁ = v₃ from rfl, hτ3]
          exact hpow_ne 0 k (by omega) hk (by omega)
        · by_cases hk3 : k + 1 = m
          · rw [hk3, hwm, hτ1]
            exact hpow_ne i k (by omega) hk (by omega)
          · rw [hτ_fix _ (hpow_ne (k + 1) 0 (by omega) (by omega) (by omega))
              (hpow_ne (k + 1) i (by omega) (by omega) hk1)
              (hpow_ne (k + 1) j (by omega) (by omega) hk2)]
            exact hpow_ne (k + 1) k (by omega) hk (by omega)
  refine ⟨?_, hsupp⟩
  refine ⟨v₁, mem_support.mp (hsupp.symm ▸ hv1), fun y hy => ?_⟩
  have hy_mem : y ∈ orbitFinset w v₁ := by
    rw [horb_w, ← hsupp]
    exact mem_support.mpr hy
  obtain ⟨k, hk, rfl⟩ := exists_pow_lt_card_orbitFinset (mem_orbitFinset.mp hy_mem)
  rw [hcard_orb] at hk
  by_cases hki : k < i
  · exact ⟨k, by rw [zpow_natCast]; exact hf_seg1 k hki⟩
  · by_cases hkj : k < j
    · refine ⟨(i + (m - j) + (k - i) : ℕ), ?_⟩
      rw [zpow_natCast, hf_seg3 (k - i) (by omega), show i + (k - i) = k by omega]
    · refine ⟨(i + (k - j) : ℕ), ?_⟩
      rw [zpow_natCast, hf_seg2 (k - j) (by omega), show j + (k - j) = k by omega]

/-! ### Section 3: Lifting permutations from `Fin n` to `Fin (n + 1)` -/

private def castSuccEquiv (n : ℕ) : Fin n ≃ { i : Fin (n + 1) // i ≠ Fin.last n } where
  toFun i := ⟨i.castSucc, Fin.castSucc_ne_last i⟩
  invFun j := j.1.castPred j.2
  left_inv i := by ext; simp
  right_inv j := by ext; simp

private def liftPerm {n : ℕ} (g : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  g.extendDomain (castSuccEquiv n)

private lemma liftPerm_castSucc {n : ℕ} (g : Perm (Fin n)) (i : Fin n) :
    liftPerm g i.castSucc = (g i).castSucc := by
  have h := Equiv.Perm.extendDomain_apply_image g (castSuccEquiv n) i
  simpa [liftPerm, castSuccEquiv] using h

private lemma liftPerm_last {n : ℕ} (g : Perm (Fin n)) :
    liftPerm g (Fin.last n) = Fin.last n := by
  apply Equiv.Perm.extendDomain_apply_not_subtype
  simp

private lemma liftPerm_mul {n : ℕ} (g h : Perm (Fin n)) :
    liftPerm (g * h) = liftPerm g * liftPerm h := by
  refine Equiv.ext fun x => ?_
  refine Fin.lastCases ?_ ?_ x
  · simp [mul_apply, liftPerm_last]
  · intro i
    simp [mul_apply, liftPerm_castSucc]

private lemma liftPerm_inv {n : ℕ} (g : Perm (Fin n)) :
    liftPerm g⁻¹ = (liftPerm g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← liftPerm_mul, inv_mul_cancel]
  refine Equiv.ext fun x => ?_
  refine Fin.lastCases ?_ ?_ x
  · exact liftPerm_last 1
  · intro i; simpa using liftPerm_castSucc (1 : Perm (Fin n)) i

private lemma liftPerm_zpow_castSucc {n : ℕ} (g : Perm (Fin n)) (k : ℤ) (i : Fin n) :
    (liftPerm g ^ k) i.castSucc = ((g ^ k) i).castSucc := by
  have hpow : ∀ (m : ℕ) (p : Perm (Fin n)) (j : Fin n),
      (liftPerm p ^ m) j.castSucc = ((p ^ m) j).castSucc := by
    intro m p j
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', mul_apply, ih, liftPerm_castSucc, pow_succ', mul_apply]
  cases k with
  | ofNat m => simpa using hpow m g i
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, ← liftPerm_inv]
    exact hpow (m + 1) g⁻¹ i

private lemma sameCycle_liftPerm {n : ℕ} (g : Perm (Fin n)) (i j : Fin n) :
    (liftPerm g).SameCycle i.castSucc j.castSucc ↔ g.SameCycle i j := by
  constructor
  · rintro ⟨k, hk⟩
    rw [liftPerm_zpow_castSucc] at hk
    exact ⟨k, Fin.castSucc_inj.mp hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [liftPerm_zpow_castSucc, hk]⟩

private lemma fullCycleType_liftPerm {n : ℕ} (g : Perm (Fin n)) :
    fullCycleType (liftPerm g) = fullCycleType g + {1} := by
  unfold fullCycleType
  rw [liftPerm, Equiv.Perm.cycleType_extendDomain]
  have hle : g.cycleType.sum ≤ n := by simpa using g.sum_cycleType_le
  have hsub : n + 1 - g.cycleType.sum = (n - g.cycleType.sum) + 1 := by omega
  rw [hsub, Multiset.replicate_add, Multiset.replicate_one, add_assoc]

private lemma liftPerm_support_of_erase {n : ℕ} {w : Perm (Fin n)} {p₀ : Fin n}
    (hw : w.support = Finset.univ.erase p₀) :
    (liftPerm w).support = (Finset.univ.erase p₀.castSucc).erase (Fin.last n) := by
  ext x
  simp only [mem_support, Finset.mem_erase, Finset.mem_univ, and_true]
  refine Fin.lastCases ?_ ?_ x
  · simp [liftPerm_last]
  · intro i
    rw [liftPerm_castSucc]
    have hne_last : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
    have h1 : (w i).castSucc ≠ i.castSucc ↔ w i ≠ i := by
      simp [Fin.castSucc_inj]
    have h2 : w i ≠ i ↔ i ≠ p₀ := by
      have := Finset.ext_iff.mp hw i
      simpa [mem_support] using this
    rw [h1, h2]
    simp [hne_last, Fin.castSucc_inj]

/-! ### Section 4: Master Almost-Full-Cycle Factorization Theorem -/

/-- Swap symmetry for the almost-full-cycle invariant. -/
private lemma afc_swap_ab {d : ℕ} {a b : Multiset ℕ}
    (h : ∃ x y : Perm (Fin d), ∃ p₀ : Fin d,
      fullCycleType x = b ∧ fullCycleType y = a ∧
      (x * y).IsCycle ∧ (x * y).support = Finset.univ.erase p₀ ∧ x p₀ ≠ p₀) :
    ∃ x y : Perm (Fin d), ∃ p₀ : Fin d,
      fullCycleType x = a ∧ fullCycleType y = b ∧
      (x * y).IsCycle ∧ (x * y).support = Finset.univ.erase p₀ ∧ x p₀ ≠ p₀ := by
  rcases h with ⟨x, y, p₀, hx, hy, hcyc, hsupp, hxp⟩
  refine ⟨y, x, y p₀, hy, hx, ?_, ?_, ?_⟩
  · have hconj : y * x = y * (x * y) * y⁻¹ := by group
    rw [hconj]
    exact hcyc.conj
  · have hconj : y * x = y * (x * y) * y⁻¹ := by group
    rw [hconj]
    ext z
    simp only [mem_support, Finset.mem_erase, Finset.mem_univ, and_true]
    have h1 : (y * (x * y) * y⁻¹) z ≠ z ↔ (x * y) (y⁻¹ z) ≠ y⁻¹ z := by
      simp only [mul_apply, ne_eq]
      constructor
      · intro hne heq; apply hne; rw [heq, perm_apply_inv]
      · intro hne heq; apply hne; exact perm_inv_apply_eq.mpr heq.symm |>.symm
    have h2 : (x * y) (y⁻¹ z) ≠ y⁻¹ z ↔ y⁻¹ z ≠ p₀ := by
      have := Finset.ext_iff.mp hsupp (y⁻¹ z)
      simpa [mem_support] using this
    rw [h1, h2]
    exact ⟨fun hne heq => hne (by rw [heq, perm_inv_apply]),
      fun hne heq => hne (by rw [← heq, perm_apply_inv])⟩
  · intro heq
    have hyp : y p₀ = p₀ := y.injective heq
    have hfix : (x * y) p₀ = p₀ := by
      have : p₀ ∉ (x * y).support := by simp [hsupp]
      exact notMem_support.mp this
    rw [mul_apply, hyp] at hfix
    exact hxp hfix

/-- Base genus `h = 0` for the Almost-Full-Cycle Theorem, by induction on `d ≥ 3`. -/
private lemma afc_genus_zero :
    ∀ (d : ℕ), 3 ≤ d → ∀ a b : Multiset ℕ,
      (∀ n ∈ a, 0 < n) → a.sum = d →
      (∀ n ∈ b, 0 < n) → b.sum = d →
      a.card + b.card = d →
      ¬ ((∀ n ∈ a, n = 2) ∧ (∀ n ∈ b, n = 2)) →
      ∃ x y : Perm (Fin d), ∃ p₀ : Fin d,
        fullCycleType x = a ∧ fullCycleType y = b ∧
        (x * y).IsCycle ∧ (x * y).support = Finset.univ.erase p₀ ∧ x p₀ ≠ p₀ := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ n ih =>
    intro hd a b hap has hbp hbs hcard hnot2
    by_cases hn2 : n = 2
    · -- Base case `d = 3`.
      subst hn2
      have ha_pos : 0 < a.card := by
        by_contra h0; push Not at h0
        rw [Nat.le_zero, Multiset.card_eq_zero] at h0
        simp [h0] at has
      have hb_pos : 0 < b.card := by
        by_contra h0; push Not at h0
        rw [Nat.le_zero, Multiset.card_eq_zero] at h0
        simp [h0] at hbs
      -- Witness for `a = {3}, b = {2, 1}` in `S_3`.
      have h321 : ∃ x y : Perm (Fin 3), ∃ p₀ : Fin 3,
          fullCycleType x = {3} ∧ fullCycleType y = {2, 1} ∧
          (x * y).IsCycle ∧ (x * y).support = Finset.univ.erase p₀ ∧ x p₀ ≠ p₀ := by
        let x : Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
        let y : Perm (Fin 3) := Equiv.swap 0 1
        refine ⟨x, y, 1, ?_, ?_, ?_, ?_, ?_⟩
        · have hx3 : x.IsThreeCycle :=
            isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
          simp [fullCycleType, hx3.cycleType]
        · have hy2 : y.cycleType = {2} :=
            isSwap_iff_cycleType.mp (swap_isSwap_iff.mpr (by decide))
          simp [fullCycleType, hy2]
        · have hxy : x * y = Equiv.swap 0 2 := by
            ext i; fin_cases i <;> decide
          rw [hxy]
          exact isCycle_swap (by decide)
        · have hxy : x * y = Equiv.swap 0 2 := by
            ext i; fin_cases i <;> decide
          rw [hxy]
          ext i; fin_cases i <;> decide
        · decide
      have ha_cases : a.card = 1 ∨ a.card = 2 := by omega
      rcases ha_cases with ha1 | ha2
      · have hb2 : b.card = 2 := by omega
        rw [Multiset.card_eq_one] at ha1
        rcases ha1 with ⟨m, rfl⟩
        simp only [Multiset.sum_singleton] at has
        subst has
        obtain ⟨u, v, rfl⟩ := multiset_eq_pair_of_card_two hb2
        have hu : 0 < u := hbp u (by simp)
        have hv : 0 < v := hbp v (by simp)
        have huv : u + v = 3 := by simpa using hbs
        have hpair : ({u, v} : Multiset ℕ) = {2, 1} := by
          have : (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Multiset.pair_comm 1 2
        rw [hpair]
        exact h321
      · have hb1 : b.card = 1 := by omega
        rw [Multiset.card_eq_one] at hb1
        rcases hb1 with ⟨m, rfl⟩
        simp only [Multiset.sum_singleton] at hbs
        subst hbs
        obtain ⟨u, v, rfl⟩ := multiset_eq_pair_of_card_two ha2
        have hu : 0 < u := hap u (by simp)
        have hv : 0 < v := hap v (by simp)
        have huv : u + v = 3 := by simpa using has
        have hpair : ({u, v} : Multiset ℕ) = {2, 1} := by
          have : (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Multiset.pair_comm 1 2
        rw [hpair]
        exact afc_swap_ab h321
    · -- Inductive step `n ≥ 3`, so `n + 1 ≥ 4`.
      have hn3 : 3 ≤ n := by omega
      -- First prove `1 ∈ a ∨ 1 ∈ b`.
      have h1_mem : (1 : ℕ) ∈ a ∨ (1 : ℕ) ∈ b := by
        by_contra hno
        push Not at hno
        have ha2 : ∀ m ∈ a, 2 ≤ m := fun m hm => by
          have := hap m hm
          have hne : m ≠ 1 := fun h => hno.1 (h ▸ hm)
          omega
        have hb2 : ∀ m ∈ b, 2 ≤ m := fun m hm => by
          have := hbp m hm
          have hne : m ≠ 1 := fun h => hno.2 (h ▸ hm)
          omega
        have hsum_ge : ∀ s : Multiset ℕ, (∀ m ∈ s, 2 ≤ m) → 2 * s.card ≤ s.sum := by
          intro s hs
          induction s using Multiset.induction_on with
          | empty => simp
          | cons x t iht =>
            have hx := hs x (mem_cons_self x t)
            have ht := iht (fun m hm => hs m (mem_cons_of_mem hm))
            simp only [Multiset.card_cons, Multiset.sum_cons]
            omega
        have hsum_eq : ∀ s : Multiset ℕ, (∀ m ∈ s, 2 ≤ m) → s.sum = 2 * s.card →
            ∀ m ∈ s, m = 2 := by
          intro s hs hse m hm
          have hrest := hsum_ge (s.erase m) (fun x hx => hs x (mem_of_mem_erase hx))
          have hsc : s.card = (s.erase m).card + 1 := by
            rw [← Multiset.card_cons m (s.erase m), Multiset.cons_erase hm]
          have hss : s.sum = m + (s.erase m).sum := by
            rw [← Multiset.sum_cons m (s.erase m), Multiset.cons_erase hm]
          have hm2 := hs m hm
          omega
        have hsa := hsum_ge a ha2
        have hsb := hsum_ge b hb2
        exact hnot2 ⟨hsum_eq a ha2 (by omega), hsum_eq b hb2 (by omega)⟩
      -- Handle the symmetric step given `1 ∈ a`.
      suffices hstep : ∀ a₀ b₀ : Multiset ℕ,
          (∀ m ∈ a₀, 0 < m) → a₀.sum = n + 1 →
          (∀ m ∈ b₀, 0 < m) → b₀.sum = n + 1 →
          a₀.card + b₀.card = n + 1 →
          (1 : ℕ) ∈ a₀ →
          ∃ x y : Perm (Fin (n + 1)), ∃ p₀ : Fin (n + 1),
            fullCycleType x = a₀ ∧ fullCycleType y = b₀ ∧
            (x * y).IsCycle ∧ (x * y).support = Finset.univ.erase p₀ ∧ x p₀ ≠ p₀ by
        rcases h1_mem with ha1 | hb1
        · exact hstep a b hap has hbp hbs hcard ha1
        · exact afc_swap_ab (hstep b a hbp hbs hap has (by omega) hb1)
      intro a₀ b₀ hap₀ has₀ hbp₀ hbs₀ hcard₀ ha1
      -- Pick `k ∈ b₀` with `2 ≤ k` such that `(b₀.erase k) + {k - 1}` is not all `2`s.
      have hk_exists : ∃ k ∈ b₀, 2 ≤ k ∧ ¬ (∀ m ∈ b₀.erase k + {k - 1}, m = 2) := by
        by_cases hne3 : ∃ k ∈ b₀, 2 ≤ k ∧ k ≠ 3
        · rcases hne3 with ⟨k, hkb, hk2, hk3⟩
          refine ⟨k, hkb, hk2, fun hall => ?_⟩
          have := hall (k - 1) (by simp)
          omega
        · push Not at hne3
          have hb_has2 : ∃ k ∈ b₀, 2 ≤ k := by
            by_contra hall1
            push Not at hall1
            have hb_all1 : ∀ m ∈ b₀, m = 1 := fun m hm => by
              have := hbp₀ m hm; have := hall1 m hm; omega
            have hbc : b₀.card = b₀.sum := by
              have hrep : b₀ = Multiset.replicate b₀.card 1 := eq_replicate.mpr ⟨rfl, hb_all1⟩
              conv_rhs => rw [hrep]
              simp
            have ha_pos : 0 < a₀.card := Multiset.card_pos.mpr (by intro h0; simp [h0] at ha1)
            omega
          rcases hb_has2 with ⟨k, hkb, hk2⟩
          have hk3 : k = 3 := hne3 k hkb hk2
          subst hk3
          refine ⟨3, hkb, by omega, fun hall => ?_⟩
          have hsum_er : (b₀.erase 3).sum = n + 1 - 3 := by
            have := Multiset.sum_cons 3 (b₀.erase 3)
            rw [Multiset.cons_erase hkb] at this
            omega
          have hne_er : b₀.erase 3 ≠ 0 := by
            intro h0; simp [h0] at hsum_er; omega
          obtain ⟨m, hm⟩ := exists_mem_of_ne_zero hne_er
          have hm2 : m = 2 := hall m (Multiset.mem_add.mpr (Or.inl hm))
          have hmb : m ∈ b₀ := mem_of_mem_erase hm
          have := hne3 m hmb (by omega)
          omega
      rcases hk_exists with ⟨k, hkb, hk2, hb'_not2⟩
      set a' := a₀.erase 1
      set b' := b₀.erase k + {k - 1}
      have ha'_pos : ∀ m ∈ a', 0 < m := fun m hm => hap₀ m (mem_of_mem_erase hm)
      have ha'_sum : a'.sum = n := by
        have := Multiset.sum_cons 1 a'
        rw [Multiset.cons_erase ha1] at this
        omega
      have hb'_pos : ∀ m ∈ b', 0 < m := by
        intro m hm
        rw [Multiset.mem_add, Multiset.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hbp₀ m (mem_of_mem_erase hm)
        · omega
      have hb'_sum : b'.sum = n := by
        have := Multiset.sum_cons k (b₀.erase k)
        rw [Multiset.cons_erase hkb] at this
        simp only [b', Multiset.sum_add, Multiset.sum_singleton]
        omega
      have hcard' : a'.card + b'.card = n := by
        have h1 : a₀.card = a'.card + 1 := by
          rw [← Multiset.card_cons 1 a', Multiset.cons_erase ha1]
        have h2 : b₀.card = (b₀.erase k).card + 1 := by
          rw [← Multiset.card_cons k (b₀.erase k), Multiset.cons_erase hkb]
        have h3 : b'.card = (b₀.erase k).card + 1 := by simp [b']
        omega
      obtain ⟨x', y', p₀, hx', hy', hw'_cyc, hw'_supp, hx'p⟩ :=
        ih hn3 a' b' ha'_pos ha'_sum hb'_pos hb'_sum hcard' (fun h => hb'_not2 h.2)
      -- Pick `q : Fin n` with `(orbitFinset y' q).card = k - 1` and `x' q ≠ p₀`.
      have hq_exists : ∃ q : Fin n, (orbitFinset y' q).card = k - 1 ∧ x' q ≠ p₀ := by
        have hkm : k - 1 ∈ fullCycleType y' := by rw [hy']; simp [b']
        by_cases hk_eq2 : k = 2
        · rw [hk_eq2] at hkm ⊢
          have hcnt : 0 < (fullCycleType y').count 1 := Multiset.count_pos.mpr hkm
          rw [count_one_fullCycleType] at hcnt
          obtain ⟨q, hq⟩ := Finset.card_pos.mp hcnt
          have hyq : y' q = q := (Finset.mem_filter.mp hq).2
          refine ⟨q, card_orbitFinset_eq_one_iff.mpr hyq, fun hxq => ?_⟩
          have hwq : (x' * y') q = p₀ := by simp [mul_apply, hyq, hxq]
          have hwp : (x' * y') p₀ = p₀ := notMem_support.mp (by simp [hw'_supp])
          have hqp : q = p₀ := (x' * y').injective (hwq.trans hwp.symm)
          exact hx'p (hqp ▸ hxq)
        · have hk1_ge2 : 2 ≤ k - 1 := by omega
          have hmem_ct : k - 1 ∈ y'.cycleType := by
            rw [fullCycleType, Multiset.mem_add] at hkm
            rcases hkm with h | h
            · exact h
            · have := Multiset.eq_of_mem_replicate h; omega
          obtain ⟨c, τ, hy_eq, hdisj, hc_cyc, hc_card⟩ := Equiv.Perm.mem_cycleType_iff.mp hmem_ct
          have h1lt : 1 < c.support.card := by omega
          obtain ⟨q, hq_mem, hq_ne⟩ := Finset.exists_mem_ne h1lt (x'⁻¹ p₀)
          have hcq : c q ≠ q := mem_support.mp hq_mem
          have hτq : τ q = q := by
            rcases (disjoint_iff_eq_or_eq.mp hdisj) q with h | h
            · exact absurd h hcq
            · exact h
          have hyq : y' q ≠ q := by rw [hy_eq, mul_apply, hτq]; exact hcq
          have hcyq : y'.cycleOf q = c := by
            rw [hy_eq, hdisj.cycleOf_mul_distrib, hc_cyc.cycleOf_eq hcq,
              (cycleOf_eq_one_iff τ).mpr hτq, mul_one]
          refine ⟨q, ?_, ?_⟩
          · rw [orbitFinset_eq_support_cycleOf hyq, hcyq, hc_card]
          · intro hxq
            apply hq_ne
            rw [← hxq, perm_inv_apply]
      rcases hq_exists with ⟨q, hq_orb, hxq_ne⟩
      -- Lift to `Fin (n + 1)` and splice `Fin.last n`.
      set newPt : Fin (n + 1) := Fin.last n
      set x : Perm (Fin (n + 1)) := liftPerm x'
      set y : Perm (Fin (n + 1)) := Equiv.swap q.castSucc newPt * liftPerm y'
      have hxy_eq : x * y = Equiv.swap (x' q).castSucc newPt * liftPerm (x' * y') := by
        have hcomm : liftPerm x' * Equiv.swap q.castSucc newPt =
            Equiv.swap (x' q).castSucc newPt * liftPerm x' := by
          refine Equiv.ext fun z => ?_
          simp only [mul_apply]
          by_cases hz1 : z = q.castSucc
          · rw [hz1, Equiv.swap_apply_left, liftPerm_last, liftPerm_castSucc,
              Equiv.swap_apply_left]
          · by_cases hz2 : z = newPt
            · rw [hz2, Equiv.swap_apply_right, liftPerm_castSucc, liftPerm_last,
                Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hz1 hz2]
              have hne1 : liftPerm x' z ≠ (x' q).castSucc := by
                rw [← liftPerm_castSucc]
                exact (liftPerm x').injective.ne hz1
              have hne2 : liftPerm x' z ≠ newPt := by
                change liftPerm x' z ≠ Fin.last n
                rw [← liftPerm_last x']
                exact (liftPerm x').injective.ne hz2
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        calc x * y = (liftPerm x' * Equiv.swap q.castSucc newPt) * liftPerm y' := by
              simp [x, y, mul_assoc]
          _ = Equiv.swap (x' q).castSucc newPt * (liftPerm x' * liftPerm y') := by
              rw [hcomm, mul_assoc]
          _ = Equiv.swap (x' q).castSucc newPt * liftPerm (x' * y') := by
              rw [liftPerm_mul]
      set w₀ := liftPerm (x' * y')
      set u₀ := (x' q).castSucc
      have hw₀_supp : w₀.support = (Finset.univ.erase p₀.castSucc).erase newPt :=
        liftPerm_support_of_erase hw'_supp
      have hw₀_cyc : w₀.IsCycle := hw'_cyc.extendDomain (castSuccEquiv n)
      have hu₀_mem : u₀ ∈ w₀.support := by
        rw [hw₀_supp, Finset.mem_erase, Finset.mem_erase]
        exact ⟨Fin.castSucc_ne_last (x' q), by simpa [u₀, Fin.castSucc_inj] using hxq_ne,
          Finset.mem_univ _⟩
      have hnotsc_w : ¬ w₀.SameCycle u₀ newPt := by
        intro h
        have heq := h.eq_of_right (liftPerm_last (x' * y'))
        exact Fin.castSucc_ne_last (x' q) heq
      have horb_u₀ : orbitFinset w₀ u₀ = w₀.support := by
        rw [orbitFinset_eq_support_cycleOf (mem_support.mp hu₀_mem),
          hw₀_cyc.cycleOf_eq (mem_support.mp hu₀_mem)]
      have horb_new₀ : orbitFinset w₀ newPt = {newPt} :=
        orbitFinset_eq_singleton_of_fixed (liftPerm_last (x' * y'))
      have hm := swap_mul_of_not_sameCycle hnotsc_w
      have horb_xy : orbitFinset (x * y) u₀ = Finset.univ.erase p₀.castSucc := by
        rw [hxy_eq, hm.1, horb_u₀, horb_new₀, hw₀_supp]
        ext z
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.mem_univ,
          and_true]
        constructor
        · rintro (⟨_, hzp⟩ | rfl)
          · exact hzp
          · exact (Fin.castSucc_ne_last p₀).symm
        · intro hzp
          by_cases hzn : z = newPt
          · exact Or.inr hzn
          · exact Or.inl ⟨hzn, hzp⟩
      have hxy_fix_p : (x * y) p₀.castSucc = p₀.castSucc := by
        rw [hxy_eq, mul_apply]
        have hwp : w₀ p₀.castSucc = p₀.castSucc :=
          notMem_support.mp (by simp [hw₀_supp])
        rw [hwp]
        exact Equiv.swap_apply_of_ne_of_ne
          (by simpa [u₀, Fin.castSucc_inj] using hxq_ne.symm)
          (Fin.castSucc_ne_last p₀)
      have hxy_ne_u₀ : (x * y) u₀ ≠ u₀ := by
        intro hfix
        have h1 := card_orbitFinset_eq_one_iff.mpr hfix
        rw [horb_xy, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin] at h1
        omega
      refine ⟨x, y, p₀.castSucc, ?_, ?_, ?_, ?_, ?_⟩
      · -- `fullCycleType x = a₀`
        rw [fullCycleType_liftPerm, hx']
        exact erase_add_singleton ha1
      · -- `fullCycleType y = b₀`
        have hnotsc : ¬ (liftPerm y').SameCycle q.castSucc newPt := by
          intro h
          have heq := h.eq_of_right (liftPerm_last y')
          exact Fin.castSucc_ne_last q heq
        have horb_new : (orbitFinset (liftPerm y') newPt).card = 1 :=
          card_orbitFinset_eq_one_iff.mpr (liftPerm_last y')
        have horb_q : (orbitFinset (liftPerm y') q.castSucc).card = k - 1 := by
          have hmap : orbitFinset (liftPerm y') q.castSucc =
              (orbitFinset y' q).map Fin.castSuccEmb := by
            ext z
            rw [mem_orbitFinset, Finset.mem_map]
            refine Fin.lastCases ?_ ?_ z
            · constructor
              · intro h; exact absurd h hnotsc
              · rintro ⟨i, _, hi⟩; exact absurd hi (Fin.castSucc_ne_last i)
            · intro j
              simp only [Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, mem_orbitFinset]
              exact sameCycle_liftPerm y' q j
          rw [hmap, Finset.card_map, hq_orb]
        have hmerge := (swap_mul_of_not_sameCycle hnotsc).2.2
        rw [horb_q, horb_new, fullCycleType_liftPerm, hy', Nat.sub_add_cancel (by omega)] at hmerge
        have hcancel : fullCycleType y + {k - 1, 1} = b₀ + {k - 1, 1} := by
          calc fullCycleType y + {k - 1, 1}
              = b' + {1} + {k} := hmerge
            _ = (b₀.erase k + {k}) + ({k - 1} + {1}) := by simp only [b']; abel
            _ = b₀ + {k - 1, 1} := by rw [erase_add_singleton hkb]; rfl
        exact add_right_cancel hcancel
      · -- `(x * y).IsCycle`
        refine ⟨u₀, hxy_ne_u₀, fun z hz => ?_⟩
        have hzp : z ≠ p₀.castSucc := fun heq => hz (heq ▸ hxy_fix_p)
        have hz_mem : z ∈ orbitFinset (x * y) u₀ := by
          rw [horb_xy, Finset.mem_erase]
          exact ⟨hzp, Finset.mem_univ _⟩
        exact mem_orbitFinset.mp hz_mem
      · -- `(x * y).support = Finset.univ.erase p₀.castSucc`
        ext z
        simp only [mem_support, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hz heq
          exact hz (heq ▸ hxy_fix_p)
        · intro hzp
          have hz_mem : z ∈ orbitFinset (x * y) u₀ := by
            rw [horb_xy, Finset.mem_erase]
            exact ⟨hzp, Finset.mem_univ _⟩
          exact (mem_orbitFinset.mp hz_mem).apply_eq_self_iff.not.mp hxy_ne_u₀
      · -- `x p₀.castSucc ≠ p₀.castSucc`
        rw [show x p₀.castSucc = (x' p₀).castSucc from liftPerm_castSucc x' p₀]
        simpa [Fin.castSucc_inj] using hx'p

/-- Full Almost-Full-Cycle Factorization Theorem for ALL genera `h ≥ 0` and ALL `d ≥ 3`. -/
private lemma afc_all_genus :
    ∀ (h d : ℕ), 3 ≤ d → ∀ a b : Multiset ℕ,
      (∀ n ∈ a, 0 < n) → a.sum = d →
      (∀ n ∈ b, 0 < n) → b.sum = d →
      a.card + b.card + 2 * h = d →
      ¬ ((∀ n ∈ a, n = 2) ∧ (∀ n ∈ b, n = 2)) →
      ∃ x y : Perm (Fin d), ∃ p₀ : Fin d,
        fullCycleType x = a ∧ fullCycleType y = b ∧
        (x * y).IsCycle ∧ (x * y).support = Finset.univ.erase p₀ ∧ x p₀ ≠ p₀ := by
  intro h
  induction h with
  | zero =>
    intro d hd a b hap has hbp hbs hcard hnot2
    exact afc_genus_zero d hd a b hap has hbp hbs (by omega) hnot2
  | succ h' ih =>
    intro d hd a b hap has hbp hbs hcard _
    -- Since `a.card + b.card ≤ d - 2`, some part `k ≥ 3` lies in `a` or `b`.
    have hge3 : (∃ k ∈ a, 3 ≤ k) ∨ (∃ k ∈ b, 3 ≤ k) := by
      by_contra hno
      push Not at hno
      have hsum_le : ∀ s : Multiset ℕ, (∀ m ∈ s, m ≤ 2) → s.sum ≤ 2 * s.card := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons x t iht =>
          have hx := hs x (mem_cons_self x t)
          have ht := iht (fun m hm => hs m (mem_cons_of_mem hm))
          simp only [Multiset.card_cons, Multiset.sum_cons]
          omega
      have ha_le := hsum_le a (fun m hm => by have := hno.1 m hm; omega)
      have hb_le := hsum_le b (fun m hm => by have := hno.2 m hm; omega)
      omega
    suffices hstep : ∀ a₀ b₀ : Multiset ℕ,
        (∀ m ∈ a₀, 0 < m) → a₀.sum = d →
        (∀ m ∈ b₀, 0 < m) → b₀.sum = d →
        a₀.card + b₀.card + 2 * (h' + 1) = d →
        (∃ k ∈ a₀, 3 ≤ k) →
        ∃ x y : Perm (Fin d), ∃ p₀ : Fin d,
          fullCycleType x = a₀ ∧ fullCycleType y = b₀ ∧
          (x * y).IsCycle ∧ (x * y).support = Finset.univ.erase p₀ ∧ x p₀ ≠ p₀ by
      rcases hge3 with ha3 | hb3
      · exact hstep a b hap has hbp hbs hcard ha3
      · exact afc_swap_ab (hstep b a hbp hbs hap has (by omega) hb3)
    intro a₀ b₀ hap₀ has₀ hbp₀ hbs₀ hcard₀ ⟨k, hka, hk3⟩
    set a' := a₀.erase k + {k - 2, 1, 1}
    have ha'_pos : ∀ m ∈ a', 0 < m := by
      intro m hm
      rw [Multiset.mem_add] at hm
      rcases hm with hm | hm
      · exact hap₀ m (mem_of_mem_erase hm)
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> omega
    have ha'_sum : a'.sum = d := by
      have h1 := Multiset.sum_cons k (a₀.erase k)
      rw [Multiset.cons_erase hka] at h1
      have h2 : ({k - 2, 1, 1} : Multiset ℕ).sum = k := by
        simp [Multiset.insert_eq_cons]; omega
      simp only [a', Multiset.sum_add, h2]
      omega
    have hcard' : a'.card + b₀.card + 2 * h' = d := by
      have h1 : a₀.card = (a₀.erase k).card + 1 := by
        rw [← Multiset.card_cons k (a₀.erase k), Multiset.cons_erase hka]
      have h2 : ({k - 2, 1, 1} : Multiset ℕ).card = 3 := by
        simp [Multiset.insert_eq_cons]
      have h3 : a'.card = (a₀.erase k).card + 3 := by simp [a']
      omega
    have ha'_not2 : ¬ ((∀ m ∈ a', m = 2) ∧ (∀ m ∈ b₀, m = 2)) := by
      intro hall
      have h1 : (1 : ℕ) ∈ a' := by simp [a']
      have := hall.1 1 h1
      omega
    obtain ⟨x', y, p₀, hx', hy, hw_cyc, hw_supp, hx'p⟩ :=
      ih d hd a' b₀ ha'_pos ha'_sum hbp₀ hbs₀ hcard' ha'_not2
    -- Pick three elements `u₁, u₂, u₃` in distinct cycles of `x'` of lengths `k - 2, 1, 1`,
    -- all distinct from `p₀`.
    have hu_exists : ∃ u₁ u₂ u₃ : Fin d,
        ¬ x'.SameCycle u₁ u₂ ∧ ¬ x'.SameCycle u₁ u₃ ∧ ¬ x'.SameCycle u₂ u₃ ∧
        (orbitFinset x' u₁).card = k - 2 ∧
        (orbitFinset x' u₂).card = 1 ∧
        (orbitFinset x' u₃).card = 1 ∧
        u₁ ≠ p₀ ∧ u₂ ≠ p₀ ∧ u₃ ≠ p₀ := by
      by_cases hk_eq3 : k = 3
      · subst hk_eq3
        have hcnt3 : 3 ≤ (fullCycleType x').count 1 := by
          rw [hx']
          have hle : ({1, 1, 1} : Multiset ℕ) ≤ a' := by simp [a']
          have := Multiset.count_le_of_le 1 hle
          simpa [Multiset.insert_eq_cons] using this
        rw [count_one_fullCycleType] at hcnt3
        set F := Finset.univ.filter (fun u : Fin d => x' u = u)
        obtain ⟨u₁, hu1⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
        have hF1 : 0 < (F.erase u₁).card := by
          rw [Finset.card_erase_of_mem hu1]; omega
        obtain ⟨u₂, hu2'⟩ := Finset.card_pos.mp hF1
        have hu2 : u₂ ∈ F := Finset.mem_of_mem_erase hu2'
        have h12 : u₁ ≠ u₂ := (Finset.ne_of_mem_erase hu2').symm
        have hF2 : 0 < ((F.erase u₁).erase u₂).card := by
          rw [Finset.card_erase_of_mem hu2', Finset.card_erase_of_mem hu1]; omega
        obtain ⟨u₃, hu3''⟩ := Finset.card_pos.mp hF2
        have hu3' : u₃ ∈ F.erase u₁ := Finset.mem_of_mem_erase hu3''
        have hu3 : u₃ ∈ F := Finset.mem_of_mem_erase hu3'
        have h23 : u₂ ≠ u₃ := (Finset.ne_of_mem_erase hu3'').symm
        have h13 : u₁ ≠ u₃ := (Finset.ne_of_mem_erase hu3').symm
        have hfx1 : x' u₁ = u₁ := (Finset.mem_filter.mp hu1).2
        have hfx2 : x' u₂ = u₂ := (Finset.mem_filter.mp hu2).2
        have hfx3 : x' u₃ = u₃ := (Finset.mem_filter.mp hu3).2
        refine ⟨u₁, u₂, u₃,
          fun h => h12 (h.eq_of_left hfx1),
          fun h => h13 (h.eq_of_left hfx1),
          fun h => h23 (h.eq_of_left hfx2),
          card_orbitFinset_eq_one_iff.mpr hfx1,
          card_orbitFinset_eq_one_iff.mpr hfx2,
          card_orbitFinset_eq_one_iff.mpr hfx3,
          fun h => hx'p (h ▸ hfx1),
          fun h => hx'p (h ▸ hfx2),
          fun h => hx'p (h ▸ hfx3)⟩
      · have hk2_ge2 : 2 ≤ k - 2 := by omega
        -- Two distinct fixed points `u₂, u₃`
        have hcnt2 : 2 ≤ (fullCycleType x').count 1 := by
          rw [hx']
          have hle : ({1, 1} : Multiset ℕ) ≤ a' := by
            have : ({1, 1} : Multiset ℕ) ≤ {k - 2, 1, 1} := by
              rw [Multiset.insert_eq_cons (k - 2)]
              exact Multiset.le_cons_self _ _
            exact le_trans this (le_add_left _ _)
          have := Multiset.count_le_of_le 1 hle
          simpa [Multiset.insert_eq_cons] using this
        rw [count_one_fullCycleType] at hcnt2
        set F := Finset.univ.filter (fun u : Fin d => x' u = u)
        obtain ⟨u₂, hu2⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
        have hF1 : 0 < (F.erase u₂).card := by
          rw [Finset.card_erase_of_mem hu2]; omega
        obtain ⟨u₃, hu3'⟩ := Finset.card_pos.mp hF1
        have hu3 : u₃ ∈ F := Finset.mem_of_mem_erase hu3'
        have h23 : u₂ ≠ u₃ := (Finset.ne_of_mem_erase hu3').symm
        have hfx2 : x' u₂ = u₂ := (Finset.mem_filter.mp hu2).2
        have hfx3 : x' u₃ = u₃ := (Finset.mem_filter.mp hu3).2
        -- One element `u₁ ≠ p₀` in a `(k - 2)`-cycle of `x'`
        have hmem_ct : k - 2 ∈ x'.cycleType := by
          have hmem : k - 2 ∈ fullCycleType x' := by rw [hx']; simp [a']
          rw [fullCycleType, Multiset.mem_add] at hmem
          rcases hmem with h | h
          · exact h
          · have := Multiset.eq_of_mem_replicate h; omega
        obtain ⟨c, τ, hx_eq, hdisj, hc_cyc, hc_card⟩ := Equiv.Perm.mem_cycleType_iff.mp hmem_ct
        obtain ⟨u₁, hu1_mem, hu1_ne⟩ := Finset.exists_mem_ne (by omega : 1 < c.support.card) p₀
        have hcu1 : c u₁ ≠ u₁ := mem_support.mp hu1_mem
        have hτu1 : τ u₁ = u₁ := by
          rcases (disjoint_iff_eq_or_eq.mp hdisj) u₁ with h | h
          · exact absurd h hcu1
          · exact h
        have hxu1 : x' u₁ ≠ u₁ := by rw [hx_eq, mul_apply, hτu1]; exact hcu1
        have hcyu1 : x'.cycleOf u₁ = c := by
          rw [hx_eq, hdisj.cycleOf_mul_distrib, hc_cyc.cycleOf_eq hcu1,
            (cycleOf_eq_one_iff τ).mpr hτu1, mul_one]
        have horb1 : (orbitFinset x' u₁).card = k - 2 := by
          rw [orbitFinset_eq_support_cycleOf hxu1, hcyu1, hc_card]
        refine ⟨u₁, u₂, u₃,
          fun h => hxu1 (h.apply_eq_self_iff.mpr hfx2),
          fun h => hxu1 (h.apply_eq_self_iff.mpr hfx3),
          fun h => h23 (h.eq_of_left hfx2),
          horb1,
          card_orbitFinset_eq_one_iff.mpr hfx2,
          card_orbitFinset_eq_one_iff.mpr hfx3,
          hu1_ne,
          fun h => hx'p (h ▸ hfx2),
          fun h => hx'p (h ▸ hfx3)⟩
    rcases hu_exists with ⟨u₁, u₂, u₃, h12, h13, h23, ho1, ho2, ho3, hp1, hp2, hp3⟩
    -- Order `(u₁, u₂, u₃)` cyclically along `w = x' * y`.
    set w := x' * y
    have hu1_w : u₁ ∈ w.support := by rw [hw_supp]; simp [hp1]
    have hu2_w : u₂ ∈ w.support := by rw [hw_supp]; simp [hp2]
    have hu3_w : u₃ ∈ w.support := by rw [hw_supp]; simp [hp3]
    have horb_w : orbitFinset w u₁ = w.support := by
      rw [orbitFinset_eq_support_cycleOf (mem_support.mp hu1_w),
        hw_cyc.cycleOf_eq (mem_support.mp hu1_w)]
    have hsc12_w : w.SameCycle u₁ u₂ := hw_cyc.sameCycle (mem_support.mp hu1_w) (mem_support.mp hu2_w)
    have hsc13_w : w.SameCycle u₁ u₃ := hw_cyc.sameCycle (mem_support.mp hu1_w) (mem_support.mp hu3_w)
    obtain ⟨i₂, hi₂, heq₂⟩ := exists_pow_lt_card_orbitFinset hsc12_w
    obtain ⟨i₃, hi₃, heq₃⟩ := exists_pow_lt_card_orbitFinset hsc13_w
    rw [horb_w] at hi₂ hi₃
    have hu12_ne : u₁ ≠ u₂ := fun h => h12 (h ▸ SameCycle.refl x' u₁)
    have hu13_ne : u₁ ≠ u₃ := fun h => h13 (h ▸ SameCycle.refl x' u₁)
    have hu23_ne : u₂ ≠ u₃ := fun h => h23 (h ▸ SameCycle.refl x' u₂)
    have hi2_pos : 0 < i₂ := by
      by_contra h0; push Not at h0
      rw [Nat.le_zero.mp h0, pow_zero, one_apply] at heq₂
      exact hu12_ne heq₂
    have hi3_pos : 0 < i₃ := by
      by_contra h0; push Not at h0
      rw [Nat.le_zero.mp h0, pow_zero, one_apply] at heq₃
      exact hu13_ne heq₃
    have hi23_ne : i₂ ≠ i₃ := fun h => hu23_ne (by rw [← heq₂, ← heq₃, h])
    -- Pick `(v₂, v₃)` to be `(u₂, u₃)` if `i₂ < i₃`, else `(u₃, u₂)`.
    have hbuild : ∀ (v₂ v₃ : Fin d) (i j : ℕ),
        0 < i → i < j → j < w.support.card →
        (w ^ i) u₁ = v₂ → (w ^ j) u₁ = v₃ →
        ¬ x'.SameCycle u₁ v₂ → ¬ x'.SameCycle u₁ v₃ → ¬ x'.SameCycle v₂ v₃ →
        (orbitFinset x' v₂).card = 1 → (orbitFinset x' v₃).card = 1 →
        v₂ ≠ p₀ → v₃ ≠ p₀ →
        ∃ x : Perm (Fin d),
          fullCycleType x = a₀ ∧
          (x * y).IsCycle ∧ (x * y).support = Finset.univ.erase p₀ ∧ x p₀ ≠ p₀ := by
      intro v₂ v₃ i j hi0 hij hjm hwi hwj h12' h13' h23' hv2o hv3o hv2p hv3p
      set τ := Equiv.swap u₁ v₃ * Equiv.swap u₁ v₂
      refine ⟨τ * x', ?_, ?_, ?_, ?_⟩
      · have hmerge := fullCycleType_threeCycle_merge h12' h13' h23'
        rw [ho1, hv2o, hv3o, hx'] at hmerge
        have hsum_k : k - 2 + 1 + 1 = k := by omega
        rw [hsum_k] at hmerge
        have hcancel : fullCycleType (τ * x') + {k - 2, 1, 1} = a₀ + {k - 2, 1, 1} := by
          calc fullCycleType (τ * x') + {k - 2, 1, 1}
              = a' + {k} := hmerge
            _ = (a₀.erase k + {k}) + {k - 2, 1, 1} := by simp only [a']; abel
            _ = a₀ + {k - 2, 1, 1} := by rw [erase_add_singleton hka]
        exact add_right_cancel hcancel
      · have hr := threeCycle_reroute hw_cyc hu1_w hi0 hij hjm
        dsimp only at hr
        rw [hwi, hwj] at hr
        rw [mul_assoc]
        exact hr.1
      · have hr := threeCycle_reroute hw_cyc hu1_w hi0 hij hjm
        dsimp only at hr
        rw [hwi, hwj] at hr
        rw [mul_assoc, hr.2, hw_supp]
      · intro hfix
        have hτp : τ p₀ = p₀ := by
          simp [τ, mul_apply, Equiv.swap_apply_of_ne_of_ne hp1.symm hv2p.symm,
            Equiv.swap_apply_of_ne_of_ne hp1.symm hv3p.symm]
        apply hx'p
        apply τ.injective
        rw [hτp]
        exact hfix
    rcases lt_or_gt_of_ne hi23_ne with hlt | hgt
    · obtain ⟨x, hx, hcyc, hsupp, hxp⟩ :=
        hbuild u₂ u₃ i₂ i₃ hi2_pos hlt hi₃ heq₂ heq₃ h12 h13 h23 ho2 ho3 hp2 hp3
      exact ⟨x, y, p₀, hx, hy, hcyc, hsupp, hxp⟩
    · obtain ⟨x, hx, hcyc, hsupp, hxp⟩ :=
        hbuild u₃ u₂ i₃ i₂ hi3_pos hgt hi₂ heq₃ heq₂ h13 h12 (fun h => h23 h.symm) ho3 ho2 hp3 hp2
      exact ⟨x, y, p₀, hx, hy, hcyc, hsupp, hxp⟩

/-- Realizability whenever `c = {d - 1, 1}` (for all `d ≥ 2` and all genera `h ≥ 0`). -/
private lemma realizable_of_c_eq_almost_full {d : ℕ} (hd : 2 ≤ d)
    {a b c : Multiset ℕ} (ha : Branch d a) (hb : Branch d b) (_hc : Branch d c)
    (hrh : ∃ h : ℕ, (d - a.card) + (d - b.card) + (d - c.card) = 2 * (d + h - 1))
    (hc_eq : c = {d - 1, 1}) :
    Realizable d a b c := by
  have hd3 : 3 ≤ d := by
    have h2 := two_le_card_of_branch hd ha
    have hlt := card_lt_of_branch ha
    omega
  rcases hrh with ⟨h, hh⟩
  have hccard : c.card = 2 := by rw [hc_eq]; simp
  have ha_le : a.card ≤ d := (card_lt_of_branch ha).le
  have hb_le : b.card ≤ d := (card_lt_of_branch hb).le
  have hsum_card : a.card + b.card + 2 * h = d := by omega
  have hnot2 : ¬ ((∀ n ∈ a, n = 2) ∧ (∀ n ∈ b, n = 2)) :=
    fun h2 => not_forall_eq_two_of_branch ha h2.1
  obtain ⟨x, y, p₀, hx, hy, hcyc, hsupp, hxp⟩ :=
    afc_all_genus h d hd3 a b ha.1 ha.2.1 hb.1 hb.2.1 hsum_card hnot2
  refine ⟨x, y, (x * y)⁻¹, hx, hy, ?_, by group, ?_⟩
  · rw [fullCycleType_inv]
    unfold fullCycleType
    rw [hcyc.cycleType, hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Multiset.sum_singleton, show d - (d - 1) = 1 by omega,
      Multiset.replicate_one, hc_eq]
    rfl
  · -- `Transitive x y (x * y)⁻¹`
    set G := Subgroup.closure ({x, y, (x * y)⁻¹} : Set (Perm (Fin d)))
    have hxG : x ∈ G := Subgroup.subset_closure (by simp)
    have hyG : y ∈ G := Subgroup.subset_closure (by simp)
    have hwG : x * y ∈ G := Subgroup.mul_mem G hxG hyG
    have hreach : ∀ i : Fin d, ∃ g ∈ G, g p₀ = i := by
      intro i
      by_cases hip : i = p₀
      · exact ⟨1, Subgroup.one_mem G, hip.symm⟩
      · have hi_supp : i ∈ (x * y).support := by rw [hsupp]; simp [hip]
        have hxp_supp : x p₀ ∈ (x * y).support := by rw [hsupp]; simp [hxp]
        obtain ⟨k, hk⟩ := hcyc.exists_zpow_eq (mem_support.mp hxp_supp) (mem_support.mp hi_supp)
        refine ⟨(x * y) ^ k * x, Subgroup.mul_mem G (Subgroup.zpow_mem G hwG k) hxG, ?_⟩
        simpa [mul_apply] using hk
    intro i j
    obtain ⟨g₁, hg1, h1⟩ := hreach i
    obtain ⟨g₂, hg2, h2⟩ := hreach j
    refine ⟨g₂ * g₁⁻¹, Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hg1), ?_⟩
    rw [mul_apply, ← h1, perm_inv_apply, h2]

/-! ### Section 5: Standard cycles and the low-ramification (`card = d - 2`) family -/

private def stdCycle (d : ℕ) : Perm (Fin d) where
  toFun i := if h : i.1 + 1 < d then ⟨i.1 + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt i.2⟩
  invFun i := if h : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else ⟨d - 1, by omega⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    by_cases h : i.1 + 1 < d
    · simp only [dif_pos h, Fin.val_mk, dif_pos (by omega : 0 < i.1 + 1)]
      omega
    · simp only [dif_neg h, Fin.val_mk, dif_neg (by omega : ¬ 0 < 0)]
      omega
  right_inv i := by
    apply Fin.ext; dsimp only
    by_cases h : 0 < i.1
    · simp only [dif_pos h, Fin.val_mk, dif_pos (by omega : i.1 - 1 + 1 < d)]
      omega
    · simp only [dif_neg h, Fin.val_mk, dif_neg (by omega : ¬ d - 1 + 1 < d)]
      omega

private def twoCycle (d p : ℕ) (hp : 0 < p) (hpd : p < d) : Perm (Fin d) where
  toFun i :=
    if h1 : i.1 < p then
      if h2 : i.1 + 1 < p then ⟨i.1 + 1, by omega⟩ else ⟨0, by omega⟩
    else
      if h3 : i.1 + 1 < d then ⟨i.1 + 1, h3⟩ else ⟨p, hpd⟩
  invFun i :=
    if h1 : i.1 < p then
      if h2 : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else ⟨p - 1, by omega⟩
    else
      if h3 : p < i.1 then ⟨i.1 - 1, by omega⟩ else ⟨d - 1, by omega⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    by_cases h1 : i.1 < p
    · by_cases h2 : i.1 + 1 < p
      · simp only [dif_pos h1, dif_pos h2, Fin.val_mk, dif_pos (by omega : 0 < i.1 + 1)]
        omega
      · simp only [dif_pos h1, dif_neg h2, Fin.val_mk, dif_pos hp, dif_neg (by omega : ¬ 0 < 0)]
        omega
    · by_cases h3 : i.1 + 1 < d
      · simp only [dif_neg h1, dif_pos h3, Fin.val_mk, dif_neg (by omega : ¬ i.1 + 1 < p),
          dif_pos (by omega : p < i.1 + 1)]
        omega
      · simp only [dif_neg h1, dif_neg h3, Fin.val_mk, dif_neg (by omega : ¬ p < p)]
        omega
  right_inv i := by
    apply Fin.ext; dsimp only
    by_cases h1 : i.1 < p
    · by_cases h2 : 0 < i.1
      · simp only [dif_pos h1, dif_pos h2, Fin.val_mk, dif_pos (by omega : i.1 - 1 < p),
          dif_pos (by omega : i.1 - 1 + 1 < p)]
        omega
      · simp only [dif_pos h1, dif_neg h2, Fin.val_mk, dif_pos (by omega : p - 1 < p),
          dif_neg (by omega : ¬ p - 1 + 1 < p)]
        omega
    · by_cases h3 : p < i.1
      · simp only [dif_neg h1, dif_pos h3, Fin.val_mk, dif_neg (by omega : ¬ i.1 - 1 < p),
          dif_pos (by omega : i.1 - 1 + 1 < d)]
        omega
      · simp only [dif_neg h1, dif_neg h3, Fin.val_mk, dif_neg (by omega : ¬ d - 1 < p),
          dif_neg (by omega : ¬ d - 1 + 1 < d)]
        omega

private def segCycle (d a b : ℕ) (hab : a < b) (hbd : b ≤ d) : Perm (Fin d) where
  toFun i :=
    if h1 : a ≤ i.1 ∧ i.1 < b then
      if h2 : i.1 + 1 < b then ⟨i.1 + 1, by omega⟩ else ⟨a, by omega⟩
    else i
  invFun i :=
    if h1 : a ≤ i.1 ∧ i.1 < b then
      if h2 : a < i.1 then ⟨i.1 - 1, by omega⟩ else ⟨b - 1, by omega⟩
    else i
  left_inv i := by
    apply Fin.ext; dsimp only
    by_cases h1 : a ≤ i.1 ∧ i.1 < b
    · by_cases h2 : i.1 + 1 < b
      · simp only [dif_pos h1, dif_pos h2, Fin.val_mk,
          dif_pos (by omega : a ≤ i.1 + 1 ∧ i.1 + 1 < b), dif_pos (by omega : a < i.1 + 1)]
        omega
      · simp only [dif_pos h1, dif_neg h2, Fin.val_mk,
          dif_pos (by omega : a ≤ a ∧ a < b), dif_neg (by omega : ¬ a < a)]
        omega
    · simp only [dif_neg h1]
  right_inv i := by
    apply Fin.ext; dsimp only
    by_cases h1 : a ≤ i.1 ∧ i.1 < b
    · by_cases h2 : a < i.1
      · simp only [dif_pos h1, dif_pos h2, Fin.val_mk,
          dif_pos (by omega : a ≤ i.1 - 1 ∧ i.1 - 1 < b), dif_pos (by omega : i.1 - 1 + 1 < b)]
        omega
      · simp only [dif_pos h1, dif_neg h2, Fin.val_mk,
          dif_pos (by omega : a ≤ b - 1 ∧ b - 1 < b), dif_neg (by omega : ¬ b - 1 + 1 < b)]
        omega
    · simp only [dif_neg h1]

private lemma segCycle_pow {d a b : ℕ} (hab : a < b) (hbd : b ≤ d) :
    ∀ (t : ℕ) (ht : t < b - a),
      ((segCycle d a b hab hbd) ^ t) ⟨a, by omega⟩ = ⟨a + t, by omega⟩ := by
  intro t
  induction t with
  | zero => intro _; ext; simp
  | succ t ih =>
    intro ht
    rw [pow_succ', mul_apply, ih (by omega)]
    apply Fin.ext
    simp only [segCycle, Equiv.coe_fn_mk, Fin.val_mk,
      dif_pos (by omega : a ≤ a + t ∧ a + t < b), dif_pos (by omega : a + t + 1 < b)]
    omega

private lemma segCycle_cycleType {d a b : ℕ} (hab : a < b) (hbd : b ≤ d) :
    (segCycle d a b hab hbd).cycleType = if b - a = 1 then 0 else {b - a} := by
  by_cases h1 : b - a = 1
  · rw [if_pos h1]
    have hone : segCycle d a b hab hbd = 1 := by
      refine Equiv.ext fun i => Fin.ext ?_
      simp only [segCycle, Equiv.coe_fn_mk, one_apply]
      by_cases hi : a ≤ i.1 ∧ i.1 < b
      · simp only [dif_pos hi, dif_neg (by omega : ¬ i.1 + 1 < b), Fin.val_mk]
        omega
      · simp only [dif_neg hi]
    rw [hone, cycleType_one]
  · rw [if_neg h1]
    have hsupp : (segCycle d a b hab hbd).support =
        Finset.univ.filter (fun i : Fin d => a ≤ i.1 ∧ i.1 < b) := by
      ext i
      simp only [mem_support, Finset.mem_filter, Finset.mem_univ, true_and,
        segCycle, Equiv.coe_fn_mk]
      by_cases hi : a ≤ i.1 ∧ i.1 < b
      · rw [dif_pos hi, iff_true_intro hi, iff_true]
        intro heq
        have hv := congrArg Fin.val heq
        by_cases hi2 : i.1 + 1 < b
        · rw [dif_pos hi2] at hv; dsimp only at hv; omega
        · rw [dif_neg hi2] at hv; dsimp only at hv; omega
      · rw [dif_neg hi]
        simp only [hi, iff_false, not_not]
    have hcyc : (segCycle d a b hab hbd).IsCycle := by
      refine ⟨⟨a, by omega⟩, ?_, fun y hy => ?_⟩
      · rw [← mem_support, hsupp]; simp; omega
      · rw [← mem_support, hsupp, Finset.mem_filter] at hy
        refine ⟨(y.1 - a : ℕ), ?_⟩
        rw [zpow_natCast, segCycle_pow hab hbd (y.1 - a) (by omega)]
        ext; dsimp; omega
    have hcard : (Finset.univ.filter (fun i : Fin d => a ≤ i.1 ∧ i.1 < b)).card = b - a := by
      have hbij : (Finset.univ.filter (fun i : Fin d => a ≤ i.1 ∧ i.1 < b)) =
          (Finset.range (b - a)).attach.image (fun t => (⟨a + t.1, by
            have := Finset.mem_range.mp t.2; omega⟩ : Fin d)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Fin.ext_iff]
        constructor
        · intro ⟨hi1, hi2⟩; exact ⟨i.1 - a, by omega, by omega⟩
        · rintro ⟨t, ht, h⟩; omega
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => by
        ext; simp only [Fin.ext_iff] at h; omega), Finset.card_attach, Finset.card_range]
    rw [hcyc.cycleType, hsupp, hcard]

private lemma fullCycleType_twoCycle {d p : ℕ} (hp : 0 < p) (hpd : p < d) :
    fullCycleType (twoCycle d p hp hpd) = {p, d - p} := by
  set c₁ := segCycle d 0 p hp hpd.le
  set c₂ := segCycle d p d hpd le_rfl
  have hmul : twoCycle d p hp hpd = c₁ * c₂ := by
    refine Equiv.ext fun i => Fin.ext ?_
    simp only [mul_apply, twoCycle, c₁, c₂, segCycle, Equiv.coe_fn_mk]
    by_cases h1 : i.1 < p
    · have hnot2 : ¬ (p ≤ i.1 ∧ i.1 < d) := by omega
      have hmem1 : 0 ≤ i.1 ∧ i.1 < p := by omega
      simp only [dif_pos h1, dif_neg hnot2, dif_pos hmem1]
    · have hmem2 : p ≤ i.1 ∧ i.1 < d := ⟨by omega, i.2⟩
      simp only [dif_neg h1, dif_pos hmem2]
      by_cases h3 : i.1 + 1 < d
      · simp only [dif_pos h3, Fin.val_mk, dif_neg (by omega : ¬ (0 ≤ i.1 + 1 ∧ i.1 + 1 < p))]
      · simp only [dif_neg h3, Fin.val_mk, dif_neg (by omega : ¬ (0 ≤ p ∧ p < p))]
  have hdisj : Perm.Disjoint c₁ c₂ := by
    rw [disjoint_iff_eq_or_eq]
    intro i
    by_cases hi : i.1 < p
    · right; apply Fin.ext; simp only [c₂, segCycle, Equiv.coe_fn_mk,
        dif_neg (by omega : ¬ (p ≤ i.1 ∧ i.1 < d))]
    · left; apply Fin.ext; simp only [c₁, segCycle, Equiv.coe_fn_mk,
        dif_neg (by omega : ¬ (0 ≤ i.1 ∧ i.1 < p))]
  rw [fullCycleType, hmul, hdisj.cycleType_mul, segCycle_cycleType, segCycle_cycleType]
  simp only [Nat.sub_zero]
  by_cases hp1 : p = 1 <;> by_cases hdp1 : d - p = 1
  · subst hp1
    simp [show d = 2 by omega]
  · subst hp1
    rw [if_pos rfl, if_neg hdp1]
    simp only [zero_add, Multiset.sum_singleton, show d - (d - 1) = 1 by omega,
      Multiset.replicate_one]
    rw [add_comm]; rfl
  · rw [if_neg hp1, if_pos hdp1]
    simp only [add_zero, Multiset.sum_singleton, hdp1, Multiset.replicate_one]
    rfl
  · rw [if_neg hp1, if_neg hdp1]
    simp only [Multiset.sum_add, Multiset.sum_singleton, show d - (p + (d - p)) = 0 by omega,
      Multiset.replicate_zero, add_zero]
    rfl

private lemma swap_zero_p_mul_twoCycle {d p : ℕ} (hp : 0 < p) (hpd : p < d) :
    Equiv.swap ⟨0, by omega⟩ ⟨p, hpd⟩ * twoCycle d p hp hpd = stdCycle d := by
  refine Equiv.ext fun i => Fin.ext ?_
  simp only [mul_apply, Equiv.swap_apply_def, twoCycle, stdCycle, Equiv.coe_fn_mk]
  by_cases h1 : i.1 < p
  · by_cases h2 : i.1 + 1 < p
    · simp only [dif_pos h1, dif_pos h2, dif_pos (by omega : i.1 + 1 < d), Fin.ext_iff, Fin.val_mk,
        if_neg (by omega : ¬ i.1 + 1 = 0), if_neg (by omega : ¬ i.1 + 1 = p)]
    · simp only [dif_pos h1, dif_neg h2, dif_pos (by omega : i.1 + 1 < d), Fin.ext_iff, Fin.val_mk,
        if_true]
      omega
  · by_cases h3 : i.1 + 1 < d
    · simp only [dif_neg h1, dif_pos h3, Fin.ext_iff, Fin.val_mk,
        if_neg (by omega : ¬ i.1 + 1 = 0), if_neg (by omega : ¬ i.1 + 1 = p)]
    · simp only [dif_neg h1, dif_neg h3, Fin.ext_iff, Fin.val_mk,
        if_neg (by omega : ¬ p = 0), if_true]

private lemma stdCycle_pow_val {d : ℕ} (k : ℕ) (i : Fin d) :
    ((stdCycle d ^ k) i).1 = (i.1 + k) % d := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', mul_apply]
    have hmod_step : ((i.1 + k) % d + 1) % d = (i.1 + (k + 1)) % d := by
      rw [show i.1 + (k + 1) = (i.1 + k) + 1 by omega]
      exact (Nat.add_mod ((i.1 + k) % d) 1 d).trans (by rw [Nat.mod_mod, ← Nat.add_mod])
    have hlt_r : (i.1 + k) % d < d := Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)
    change (if h : ((stdCycle d ^ k) i).1 + 1 < d then
      (⟨((stdCycle d ^ k) i).1 + 1, h⟩ : Fin d)
      else ⟨0, Nat.zero_lt_of_lt ((stdCycle d ^ k) i).2⟩).1 = _
    split_ifs with h
    · dsimp only
      rw [ih] at h ⊢
      rw [← hmod_step, Nat.mod_eq_of_lt h]
    · dsimp only
      rw [ih] at h
      have heq : (i.1 + k) % d + 1 = d := by omega
      rw [← hmod_step, heq, Nat.mod_self]

private lemma swap_mul_stdCycle_conj {d u v : ℕ} (hu : 0 < u) (huv : u < v) (hvd : v < d) :
    Equiv.swap ⟨u, by omega⟩ ⟨v, hvd⟩ * stdCycle d =
      (stdCycle d ^ u) * twoCycle d (v - u) (by omega) (by omega) * (stdCycle d ^ u)⁻¹ := by
  apply eq_mul_inv_of_mul_eq
  refine Equiv.ext fun k => Fin.ext ?_
  have hstep : (stdCycle d ((stdCycle d ^ u) k)).1 = (k.1 + u + 1) % d := by
    have := stdCycle_pow_val (u + 1) k
    rw [pow_succ', mul_apply] at this
    simpa [Nat.add_assoc] using this
  have hmod_cases : ∀ x : ℕ, x < d → (x + u) % d = if x + u < d then x + u else x + u - d := by
    intro x hx
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have hmod1 : (k.1 + u + 1) % d =
      if k.1 + u + 1 < d then k.1 + u + 1 else k.1 + u + 1 - d := by
    have hk : k.1 < d := k.2
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have hrhs : ((stdCycle d ^ u) (twoCycle d (v - u) (by omega) (by omega) k)).1 =
      ((twoCycle d (v - u) (by omega) (by omega) k).1 + u) % d :=
    stdCycle_pow_val u _
  change (Equiv.swap ⟨u, by omega⟩ ⟨v, hvd⟩ (stdCycle d ((stdCycle d ^ u) k))).1 =
      ((stdCycle d ^ u) (twoCycle d (v - u) (by omega) (by omega) k)).1
  rw [hrhs]
  have hk_lt : k.1 < d := k.2
  simp only [Equiv.swap_apply_def, twoCycle, Equiv.coe_fn_mk]
  by_cases h1 : k.1 < v - u
  · by_cases h2 : k.1 + 1 < v - u
    · simp only [dif_pos h1, dif_pos h2, Fin.val_mk]
      have hne_u : stdCycle d ((stdCycle d ^ u) k) ≠ ⟨u, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv
        rw [hstep, hmod1] at hv; split_ifs at hv <;> omega
      have hne_v : stdCycle d ((stdCycle d ^ u) k) ≠ ⟨v, hvd⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv
        rw [hstep, hmod1] at hv; split_ifs at hv <;> omega
      rw [if_neg hne_u, if_neg hne_v, hstep, hmod_cases _ (by omega), hmod1]
      split_ifs <;> omega
    · simp only [dif_pos h1, dif_neg h2, Fin.val_mk]
      have hne_u : stdCycle d ((stdCycle d ^ u) k) ≠ ⟨u, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv
        rw [hstep, hmod1] at hv; split_ifs at hv <;> omega
      have heq_v : stdCycle d ((stdCycle d ^ u) k) = ⟨v, hvd⟩ := by
        apply Fin.ext; dsimp only; rw [hstep, hmod1]; split_ifs <;> omega
      rw [if_neg hne_u, if_pos heq_v, Fin.val_mk, hmod_cases 0 (by omega)]
      split_ifs <;> omega
  · by_cases h3 : k.1 + 1 < d
    · simp only [dif_neg h1, dif_pos h3, Fin.val_mk]
      have hne_u : stdCycle d ((stdCycle d ^ u) k) ≠ ⟨u, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv
        rw [hstep, hmod1] at hv; split_ifs at hv <;> omega
      have hne_v : stdCycle d ((stdCycle d ^ u) k) ≠ ⟨v, hvd⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv
        rw [hstep, hmod1] at hv; split_ifs at hv <;> omega
      rw [if_neg hne_u, if_neg hne_v, hstep, hmod_cases _ (by omega), hmod1]
      split_ifs <;> omega
    · simp only [dif_neg h1, dif_neg h3, Fin.val_mk]
      have heq_u : stdCycle d ((stdCycle d ^ u) k) = ⟨u, by omega⟩ := by
        apply Fin.ext; dsimp only; rw [hstep, hmod1]; split_ifs <;> omega
      rw [if_pos heq_u, Fin.val_mk, hmod_cases (v - u) (by omega)]
      split_ifs <;> omega

private lemma twoCycle_reach {d p : ℕ} (hp : 0 < p) (hpd : p < d) :
    (∀ i : Fin d, i.1 < p → ∃ k : ℕ, ((twoCycle d p hp hpd) ^ k) ⟨0, by omega⟩ = i) ∧
    (∀ i : Fin d, p ≤ i.1 → ∃ k : ℕ, ((twoCycle d p hp hpd) ^ k) ⟨p, hpd⟩ = i) := by
  have hpow1 : ∀ (t : ℕ) (ht : t < p),
      ((twoCycle d p hp hpd) ^ t) ⟨0, by omega⟩ = ⟨t, by omega⟩ := by
    intro t
    induction t with
    | zero => intro _; ext; simp
    | succ t ih =>
      intro ht
      rw [pow_succ', mul_apply, ih (by omega)]
      apply Fin.ext
      simp only [twoCycle, Equiv.coe_fn_mk, Fin.val_mk,
        dif_pos (by omega : t < p), dif_pos (by omega : t + 1 < p)]
  have hpow2 : ∀ (t : ℕ) (ht : t < d - p),
      ((twoCycle d p hp hpd) ^ t) ⟨p, hpd⟩ = ⟨p + t, by omega⟩ := by
    intro t
    induction t with
    | zero => intro _; ext; simp
    | succ t ih =>
      intro ht
      rw [pow_succ', mul_apply, ih (by omega)]
      apply Fin.ext
      simp only [twoCycle, Equiv.coe_fn_mk, Fin.val_mk,
        dif_neg (by omega : ¬ p + t < p), dif_pos (by omega : p + t + 1 < d)]
      omega
  refine ⟨fun i hi => ⟨i.1, ?_⟩, fun i hi => ⟨i.1 - p, ?_⟩⟩
  · ext; rw [hpow1 i.1 hi]
  · ext; rw [hpow2 (i.1 - p) (by omega)]; dsimp; omega

private lemma transitive_of_twoCycle_and_bridge {d p : ℕ} (hp : 0 < p) (hpd : p < d)
    {y z : Perm (Fin d)} (hz : z ⟨0, by omega⟩ = ⟨p, hpd⟩) :
    Transitive (twoCycle d p hp hpd) y z := by
  set x := twoCycle d p hp hpd
  set G := Subgroup.closure ({x, y, z} : Set (Perm (Fin d)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hzG : z ∈ G := Subgroup.subset_closure (by simp)
  have hreach := twoCycle_reach hp hpd
  have hall : ∀ i : Fin d, ∃ g ∈ G, g ⟨0, by omega⟩ = i := by
    intro i
    by_cases hi : i.1 < p
    · obtain ⟨k, hk⟩ := hreach.1 i hi
      exact ⟨x ^ k, Subgroup.pow_mem G hxG k, hk⟩
    · obtain ⟨k, hk⟩ := hreach.2 i (by omega)
      refine ⟨x ^ k * z, Subgroup.mul_mem G (Subgroup.pow_mem G hxG k) hzG, ?_⟩
      rw [mul_apply, hz, hk]
  intro i j
  obtain ⟨g₁, hg1, h1⟩ := hall i
  obtain ⟨g₂, hg2, h2⟩ := hall j
  refine ⟨g₂ * g₁⁻¹, Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hg1), ?_⟩
  rw [mul_apply, ← h1, perm_inv_apply, h2]

/-- Classification of partitions of `d` into `d - 2` positive parts (`d ≥ 4`). -/
private lemma classify_card_sub_two {d : ℕ} {c : Multiset ℕ} (hd : 4 ≤ d)
    (hpos : ∀ n ∈ c, 0 < n) (hsum : c.sum = d) (hcard : c.card = d - 2) :
    c = {3} + Multiset.replicate (d - 3) 1 ∨ c = {2, 2} + Multiset.replicate (d - 4) 1 := by
  set s := c.filter (· ≠ 1)
  set r := c.filter (· = 1)
  have hsplit : s + r = c := by
    have := Multiset.filter_add_not (fun n : ℕ => n ≠ 1) c
    simpa [s, r, not_not] using this
  have hr_rep : r = Multiset.replicate r.card 1 :=
    eq_replicate.mpr ⟨rfl, fun n hn => (Multiset.mem_filter.mp hn).2⟩
  have hs_ge2 : ∀ n ∈ s, 2 ≤ n := fun n hn => by
    have h1 := Multiset.mem_filter.mp hn
    have h2 := hpos n h1.1
    omega
  have hr_sum : r.sum = r.card := by
    conv_lhs => rw [hr_rep]
    simp
  have hs_sum_card : s.sum = s.card + 2 := by
    have h1 : s.sum + r.sum = d := by rw [← Multiset.sum_add, hsplit, hsum]
    have h2 : s.card + r.card = d - 2 := by rw [← Multiset.card_add, hsplit, hcard]
    omega
  have hs_ge : 2 * s.card ≤ s.sum := by
    have haux : ∀ t : Multiset ℕ, (∀ n ∈ t, 2 ≤ n) → 2 * t.card ≤ t.sum := by
      intro t ht
      induction t using Multiset.induction_on with
      | empty => simp
      | cons x u ihu =>
        have hx := ht x (mem_cons_self x u)
        have hu := ihu (fun m hm => ht m (mem_cons_of_mem hm))
        simp only [Multiset.card_cons, Multiset.sum_cons]
        omega
    exact haux s hs_ge2
  have hs_le : s.card ≤ 2 := by omega
  interval_cases hsc : s.card
  · rw [Multiset.card_eq_zero] at hsc
    simp [hsc] at hs_sum_card
  · left
    rw [Multiset.card_eq_one] at hsc
    rcases hsc with ⟨m, hm⟩
    rw [hm, Multiset.sum_singleton] at hs_sum_card
    have hm3 : m = 3 := by omega
    subst hm3
    have hrc : r.card = d - 3 := by
      have : s.card + r.card = d - 2 := by rw [← Multiset.card_add, hsplit, hcard]
      rw [hm, Multiset.card_singleton] at this
      omega
    rw [← hsplit, hm, hr_rep, hrc]
  · right
    obtain ⟨m₁, m₂, hm⟩ := multiset_eq_pair_of_card_two hsc
    have hm1 : 2 ≤ m₁ := hs_ge2 m₁ (by rw [hm]; simp)
    have hm2 : 2 ≤ m₂ := hs_ge2 m₂ (by rw [hm]; simp)
    have hms : m₁ + m₂ = 4 := by
      rw [hm] at hs_sum_card
      simpa using hs_sum_card
    have h22 : m₁ = 2 ∧ m₂ = 2 := by omega
    have hrc : r.card = d - 4 := by
      have : s.card + r.card = d - 2 := by rw [← Multiset.card_add, hsplit, hcard]
      rw [hm] at this
      simp at this
      omega
    rw [← hsplit, hm, h22.1, h22.2, hr_rep, hrc]

/-- Realizability whenever `c.card = d - 2`. -/
private lemma realizable_of_c_card_sub_two {d : ℕ} (hd : 2 ≤ d)
    {a b c : Multiset ℕ} (ha : Branch d a) (hb : Branch d b) (hc : Branch d c)
    (hrh : ∃ h : ℕ, (d - a.card) + (d - b.card) + (d - c.card) = 2 * (d + h - 1))
    (hcc : c.card = d - 2) :
    Realizable d a b c := by
  have hc2 := two_le_card_of_branch hd hc
  have hd4 : 4 ≤ d := by omega
  by_cases hd_eq4 : d = 4
  · subst hd_eq4
    obtain ⟨u, v, huv⟩ := multiset_eq_pair_of_card_two hcc
    have hu : 0 < u := hc.1 u (by rw [huv]; simp)
    have hv : 0 < v := hc.1 v (by rw [huv]; simp)
    have hsum : u + v = 4 := by have := hc.2.1; rw [huv] at this; simpa using this
    have hcop : Nat.Coprime u v := pair_gcd_eq_one_iff.mp (huv ▸ hc.2.2.2)
    have hne2 : ¬ (u = 2 ∧ v = 2) := by
      rintro ⟨rfl, rfl⟩; norm_num at hcop
    have hc31 : c = {3, 1} := by
      rw [huv]
      have : (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Multiset.pair_comm 1 3
    exact realizable_of_c_eq_almost_full hd ha hb hc hrh hc31
  · have hd5 : 5 ≤ d := by omega
    have ha2 := two_le_card_of_branch hd ha
    have hb2 := two_le_card_of_branch hd hb
    have ha_lt := card_lt_of_branch ha
    have hb_lt := card_lt_of_branch hb
    rcases hrh with ⟨h, hh⟩
    have hac : a.card = 2 := by omega
    have hbc : b.card = 2 := by omega
    -- Extract `p` from `a = {p, d - p}` with `2 * p > d` and `q` from `b = {q, d - q}` with `2 * q < d`.
    obtain ⟨p₁, p₂, ha_pair⟩ := multiset_eq_pair_of_card_two hac
    have hp1 : 0 < p₁ := ha.1 p₁ (by rw [ha_pair]; simp)
    have hp2 : 0 < p₂ := ha.1 p₂ (by rw [ha_pair]; simp)
    have hp_sum : p₁ + p₂ = d := by have := ha.2.1; rw [ha_pair] at this; simpa using this
    have hp_cop : Nat.Coprime p₁ p₂ := pair_gcd_eq_one_iff.mp (ha_pair ▸ ha.2.2.2)
    have hp_ne : p₁ ≠ p₂ := by
      intro heq; subst heq; simp only [Nat.coprime_self] at hp_cop; omega
    set p := max p₁ p₂
    have ha_eq : a = {p, d - p} := by
      rw [ha_pair]
      dsimp only [p]
      rcases le_total p₁ p₂ with hle | hle
      · rw [max_eq_right hle, show d - p₂ = p₁ by omega]; exact Multiset.pair_comm p₁ p₂
      · rw [max_eq_left hle, show d - p₁ = p₂ by omega]
    have hp_gt : d < 2 * p := by omega
    have hp_lt : p < d := by omega
    have hp_pos : 0 < p := by omega
    obtain ⟨q₁, q₂, hb_pair⟩ := multiset_eq_pair_of_card_two hbc
    have hq1 : 0 < q₁ := hb.1 q₁ (by rw [hb_pair]; simp)
    have hq2 : 0 < q₂ := hb.1 q₂ (by rw [hb_pair]; simp)
    have hq_sum : q₁ + q₂ = d := by have := hb.2.1; rw [hb_pair] at this; simpa using this
    have hq_cop : Nat.Coprime q₁ q₂ := pair_gcd_eq_one_iff.mp (hb_pair ▸ hb.2.2.2)
    have hq_ne : q₁ ≠ q₂ := by
      intro heq; subst heq; simp only [Nat.coprime_self] at hq_cop; omega
    set q := min q₁ q₂
    have hb_eq : b = {q, d - q} := by
      rw [hb_pair]
      dsimp only [q]
      rcases le_total q₁ q₂ with hle | hle
      · rw [min_eq_left hle, show d - q₁ = q₂ by omega]
      · rw [min_eq_right hle, show d - q₂ = q₁ by omega]; exact Multiset.pair_comm q₁ q₂
    have hq_lt2 : 2 * q < d := by omega
    have hq_pos : 0 < q := by omega
    have hqp : q < p := by omega
    have hq_lt : q < d := by omega
    -- Split `c` into `{3, 1, ...}` or `{2, 2, 1, ...}`.
    rcases classify_card_sub_two hd4 hc.1 hc.2.1 hcc with hc3 | hc22
    · -- Case 1: `c = {3} + replicate (d - 3) 1`.
      set x := twoCycle d p hp_pos hp_lt
      set σ : Perm (Fin d) := Equiv.swap ⟨0, by omega⟩ ⟨q, hq_lt⟩ *
        Equiv.swap ⟨0, by omega⟩ ⟨p, hp_lt⟩
      set y := (σ * x)⁻¹
      have hσx : σ * x = twoCycle d q hq_pos hq_lt := by
        have h1 : σ * x = Equiv.swap ⟨0, by omega⟩ ⟨q, hq_lt⟩ *
            (Equiv.swap ⟨0, by omega⟩ ⟨p, hp_lt⟩ * x) := by simp [σ, mul_assoc]
        rw [h1, swap_zero_p_mul_twoCycle hp_pos hp_lt]
        have h2 := swap_zero_p_mul_twoCycle hq_pos hq_lt
        rw [← h2, ← mul_assoc, Equiv.swap_mul_self, one_mul]
      refine ⟨x, y, σ, ?_, ?_, ?_, ?_, ?_⟩
      · rw [fullCycleType_twoCycle, ha_eq]
      · rw [fullCycleType_inv, hσx, fullCycleType_twoCycle, hb_eq]
      · have h3 : σ.IsThreeCycle := isThreeCycle_swap_mul_swap_same
          (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)
        simp only [fullCycleType, h3.cycleType, Multiset.sum_singleton, hc3]
      · simp [y]
      · apply transitive_of_twoCycle_and_bridge hp_pos hp_lt
        simp only [σ, mul_apply, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)
    · -- Case 2: `c = {2, 2} + replicate (d - 4) 1`.
      -- Choose `u, v` with `0 < u < v < d`, `u ≠ p`, `v ≠ p`, `v - u = q`.
      have huv_exists : ∃ u v : ℕ, 0 < u ∧ u < v ∧ v < d ∧ u ≠ p ∧ v ≠ p ∧ v - u = q := by
        by_cases h1 : 1 + q < p
        · exact ⟨1, 1 + q, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨2, p + 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
      rcases huv_exists with ⟨u, v, hu0, huv, hvd, hup, hvp, hvuq⟩
      set x := twoCycle d p hp_pos hp_lt
      set σ : Perm (Fin d) := Equiv.swap ⟨u, by omega⟩ ⟨v, hvd⟩ *
        Equiv.swap ⟨0, by omega⟩ ⟨p, hp_lt⟩
      set y := (σ * x)⁻¹
      have hσx : σ * x =
          (stdCycle d ^ u) * twoCycle d (v - u) (by omega) (by omega) * (stdCycle d ^ u)⁻¹ := by
        have h1 : σ * x = Equiv.swap ⟨u, by omega⟩ ⟨v, hvd⟩ *
            (Equiv.swap ⟨0, by omega⟩ ⟨p, hp_lt⟩ * x) := by simp [σ, mul_assoc]
        rw [h1, swap_zero_p_mul_twoCycle hp_pos hp_lt]
        exact swap_mul_stdCycle_conj hu0 huv hvd
      refine ⟨x, y, σ, ?_, ?_, ?_, ?_, ?_⟩
      · rw [fullCycleType_twoCycle, ha_eq]
      · rw [fullCycleType_inv, hσx, fullCycleType_conj, fullCycleType_twoCycle, hvuq, hb_eq]
      · have hnodup : ([⟨u, by omega⟩, ⟨v, hvd⟩, ⟨0, by omega⟩, ⟨p, hp_lt⟩] : List (Fin d)).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true, Fin.ext_iff]
          exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
        have h22 : σ.cycleType = {2, 2} := cycleType_swap_mul_swap_of_nodup hnodup
        simp only [fullCycleType, h22, hc22]
        norm_num
      · simp [y]
      · apply transitive_of_twoCycle_and_bridge hp_pos hp_lt
        simp only [σ, mul_apply, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)

/-! ### Section 6: Small degrees `d ≤ 6` and final assembly -/

private lemma branch_pair_eq_almost_full_of_four_or_six {d : ℕ} {l : Multiset ℕ}
    (hd : d = 4 ∨ d = 6) (hl : Branch d l) (hcard : l.card = 2) :
    l = {d - 1, 1} := by
  obtain ⟨u, v, huv⟩ := multiset_eq_pair_of_card_two hcard
  have hu : 0 < u := hl.1 u (by rw [huv]; simp)
  have hv : 0 < v := hl.1 v (by rw [huv]; simp)
  have hsum : u + v = d := by have := hl.2.1; rw [huv] at this; simpa using this
  have hcop : Nat.Coprime u v := pair_gcd_eq_one_iff.mp (huv ▸ hl.2.2.2)
  rw [huv]
  rcases hd with rfl | rfl
  · have hne22 : ¬ (u = 2 ∧ v = 2) := by rintro ⟨rfl, rfl⟩; norm_num at hcop
    have : (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Multiset.pair_comm 1 3
  · have hne24 : ¬ (u = 2 ∧ v = 4) := by rintro ⟨rfl, rfl⟩; norm_num at hcop
    have hne33 : ¬ (u = 3 ∧ v = 3) := by rintro ⟨rfl, rfl⟩; norm_num at hcop
    have hne42 : ¬ (u = 4 ∧ v = 2) := by rintro ⟨rfl, rfl⟩; norm_num at hcop
    have : (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Multiset.pair_comm 1 5

private lemma realizable_of_deg_le_six {d : ℕ} (hd : 2 ≤ d) (hd6 : d ≤ 6)
    {a b c : Multiset ℕ} (ha : Branch d a) (hb : Branch d b) (hc : Branch d c)
    (hrh : ∃ h : ℕ, (d - a.card) + (d - b.card) + (d - c.card) = 2 * (d + h - 1)) :
    Realizable d a b c := by
  have ha2 := two_le_card_of_branch hd ha
  have hb2 := two_le_card_of_branch hd hb
  have hc2 := two_le_card_of_branch hd hc
  have ha_lt := card_lt_of_branch ha
  have hb_lt := card_lt_of_branch hb
  have hc_lt := card_lt_of_branch hc
  rcases hrh with ⟨h, hh⟩
  interval_cases d
  · omega
  · omega
  · have hac : a.card = 2 := by omega
    have ha31 : a = {4 - 1, 1} :=
      branch_pair_eq_almost_full_of_four_or_six (Or.inl rfl) ha hac
    exact (realizable_of_c_eq_almost_full (by omega) hb hc ha ⟨h, by omega⟩ ha31).rotate.rotate
  · have h5 : a.card = 3 ∨ b.card = 3 ∨ c.card = 3 := by omega
    rcases h5 with hac | hbc | hcc
    · exact (realizable_of_c_card_sub_two (by omega) hb hc ha ⟨h, by omega⟩ hac).rotate.rotate
    · exact (realizable_of_c_card_sub_two (by omega) hc ha hb ⟨h, by omega⟩ hbc).rotate
    · exact realizable_of_c_card_sub_two (by omega) ha hb hc ⟨h, by omega⟩ hcc
  · have h6 : a.card = 2 ∨ b.card = 2 ∨ c.card = 2 := by omega
    rcases h6 with hac | hbc | hcc
    · have ha51 := branch_pair_eq_almost_full_of_four_or_six (Or.inr rfl) ha hac
      exact (realizable_of_c_eq_almost_full (by omega) hb hc ha ⟨h, by omega⟩ ha51).rotate.rotate
    · have hb51 := branch_pair_eq_almost_full_of_four_or_six (Or.inr rfl) hb hbc
      exact (realizable_of_c_eq_almost_full (by omega) hc ha hb ⟨h, by omega⟩ hb51).rotate
    · have hc51 := branch_pair_eq_almost_full_of_four_or_six (Or.inr rfl) hc hcc
      exact realizable_of_c_eq_almost_full (by omega) ha hb hc ⟨h, by omega⟩ hc51

private lemma main_H1 : OMA.R_aist_zieve_conjecture_three_branch_points_R1.H1 := by
  intro d hd a b c ha hb hc hrh _ hcase
  rcases hcase with hd6 | ha_af | hb_af | hc_af | hac | hbc | hcc
  · exact realizable_of_deg_le_six hd hd6 ha hb hc hrh
  · rcases hrh with ⟨h, hh⟩
    exact (realizable_of_c_eq_almost_full hd hb hc ha ⟨h, by omega⟩ ha_af).rotate.rotate
  · rcases hrh with ⟨h, hh⟩
    exact (realizable_of_c_eq_almost_full hd hc ha hb ⟨h, by omega⟩ hb_af).rotate
  · exact realizable_of_c_eq_almost_full hd ha hb hc hrh hc_af
  · rcases hrh with ⟨h, hh⟩
    exact (realizable_of_c_card_sub_two hd hb hc ha ⟨h, by omega⟩ hac).rotate.rotate
  · rcases hrh with ⟨h, hh⟩
    exact (realizable_of_c_card_sub_two hd hc ha hb ⟨h, by omega⟩ hbc).rotate
  · exact realizable_of_c_card_sub_two hd ha hb hc hrh hcc

end OMAProof.ZieveHurwitz

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1.H1 :=
  OMAProof.ZieveHurwitz.main_H1
