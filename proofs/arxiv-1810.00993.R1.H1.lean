-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_1810_00993_R1

namespace OMA.P_arxiv_1810_00993_R1_H1

open OMA.S_arxiv_1810_00993

/-! ### Section 1: Basic properties of words, ascents, descents, and ballot permutations -/

private lemma card_filter_add_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

private lemma fin_val_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) : ((1 : Fin m) : ℕ) = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_add_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) (j : Fin m) :
    ((j + 1 : Fin m) : ℕ) = (j.val + 1) % m := by
  rw [Fin.val_add, fin_val_one hm]

private lemma fin_add_one_eq_succ {m : ℕ} [NeZero m] (hm : 2 ≤ m) {j : Fin m}
    (hlt : j.val + 1 < m) : j + 1 = ⟨j.val + 1, hlt⟩ :=
  Fin.ext (by rw [fin_add_one_val hm, Nat.mod_eq_of_lt hlt])

private lemma fin_add_one_last {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (⟨m - 1, by omega⟩ : Fin m) + 1 = ⟨0, by omega⟩ :=
  Fin.ext (by
    rw [fin_add_one_val hm]
    dsimp
    have : m - 1 + 1 = m := by omega
    rw [this, Nat.mod_self])

private lemma fin_ofNat_succ {m : ℕ} [NeZero m] (k : ℕ) :
    Fin.ofNat m (k + 1) = Fin.ofNat m k + 1 := by
  ext
  rw [Fin.val_ofNat, Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.add_mod]

private lemma fin_ofNat_val_self {m : ℕ} [NeZero m] (j : Fin m) :
    Fin.ofNat m j.val = j := by
  ext
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt j.isLt]

private lemma word_of_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    word π i = (π ⟨i, hi⟩).val :=
  dif_pos hi

private lemma word_ne_succ {n : ℕ} (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i + 1 < n) :
    word π i ≠ word π (i + 1) := by
  rw [word_of_lt π (by omega), word_of_lt π hi]
  intro h
  have hEq : π ⟨i, by omega⟩ = π ⟨i + 1, hi⟩ := Fin.ext h
  have hIdx := π.injective hEq
  have hVal : i = i + 1 := congrArg Fin.val hIdx
  omega

private lemma descCount_add_ascCount {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ}
    (hk : k = 0 ∨ k + 1 ≤ n) :
    descCount π k + ascCount π k = k := by
  rcases hk with rfl | hkn
  · simp [descCount, ascCount]
  · unfold descCount ascCount
    have hEq :
        (Finset.range k).filter (fun i => word π i < word π (i + 1)) =
          (Finset.range k).filter (fun i => ¬ (word π (i + 1) < word π i)) := by
      refine Finset.filter_congr fun i hi => ?_
      have hi' : i + 1 < n := by
        rw [Finset.mem_range] at hi
        omega
      have hne := word_ne_succ π hi'
      omega
    rw [hEq, card_filter_add_not, Finset.card_range]

private lemma isBallot_iff_two_mul_descCount {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsBallot π ↔ ∀ k : ℕ, k + 1 ≤ n → 2 * descCount π k ≤ k := by
  constructor
  · intro h k hk
    have hle := h k hk
    have hsum := descCount_add_ascCount π (Or.inr hk)
    omega
  · intro h k hk
    have hle := h k hk
    have hsum := descCount_add_ascCount π (Or.inr hk)
    omega

private lemma strictMono_fin_eq_id {n : ℕ} (f : Fin n → Fin n) (hf : StrictMono f) :
    ∀ i : Fin n, f i = i := by
  have hge : ∀ (m : ℕ) (hm : m < n), m ≤ (f ⟨m, hm⟩).val := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hlt : (f ⟨m, by omega⟩).val < (f ⟨m + 1, hm⟩).val :=
        hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have hmle := ih (by omega)
      omega
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hf.injective
  let e : Fin n ≃ Fin n := Equiv.ofBijective f hbij
  have hsum : ∑ i : Fin n, (f i).val = ∑ i : Fin n, i.val := by
    simpa [e] using Equiv.sum_comp e (fun x : Fin n => x.val)
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), i.val = (f i).val :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hge i.val i.isLt)).mp hsum.symm
  intro i
  exact Fin.ext (hall i (Finset.mem_univ i)).symm

private lemma strictMono_eq_orderEmbOfFin {n k : ℕ} {S : Finset (Fin n)} (hk : S.card = k)
    (f : Fin k → Fin n) (hf_mono : StrictMono f) (hf_mem : ∀ i, f i ∈ S) :
    ∀ i : Fin k, f i = S.orderEmbOfFin hk i := by
  let g : Fin k → Fin k := fun i => (S.orderIsoOfFin hk).symm ⟨f i, hf_mem i⟩
  have hg_mono : StrictMono g := by
    intro a b hab
    exact (S.orderIsoOfFin hk).symm.strictMono (Subtype.mk_lt_mk.mpr (hf_mono hab))
  have hg_id := strictMono_fin_eq_id g hg_mono
  intro i
  have hi := congrArg (fun x => ((S.orderIsoOfFin hk x : {y : Fin n // y ∈ S}) : Fin n)) (hg_id i)
  change ((S.orderIsoOfFin hk ((S.orderIsoOfFin hk).symm ⟨f i, hf_mem i⟩) : {y : Fin n // y ∈ S}) : Fin n) =
    S.orderEmbOfFin hk i at hi
  rw [OrderIso.apply_symm_apply] at hi
  exact hi

/-! ### Section 2: Basic properties of cycle factors, odd order, and `M` -/

private def cAsc {n : ℕ} (c : Equiv.Perm (Fin n)) : ℕ :=
  (c.support.filter (fun x => x < c x)).card

private def cDes {n : ℕ} (c : Equiv.Perm (Fin n)) : ℕ :=
  (c.support.filter (fun x => c x < x)).card

private lemma M_eq_sum {n : ℕ} (π : Equiv.Perm (Fin n)) :
    M π = ∑ c ∈ π.cycleFactorsFinset, min (cAsc c) (cDes c) :=
  rfl

private lemma apply_mem_support_of_mem {n : ℕ} {c : Equiv.Perm (Fin n)} {x : Fin n}
    (hx : x ∈ c.support) : c x ∈ c.support := by
  rw [Equiv.Perm.mem_support] at hx ⊢
  intro h
  exact hx (c.injective h)

private lemma cAsc_add_cDes {n : ℕ} (c : Equiv.Perm (Fin n)) :
    cAsc c + cDes c = c.support.card := by
  unfold cAsc cDes
  have hEq :
      c.support.filter (fun x => c x < x) = c.support.filter (fun x => ¬ (x < c x)) := by
    refine Finset.filter_congr fun x hx => ?_
    have hne : c x ≠ x := Equiv.Perm.mem_support.mp hx
    constructor
    · intro hlt; exact not_lt.mpr (le_of_lt hlt)
    · intro hnot
      exact lt_of_le_of_ne (not_lt.mp hnot) hne
  rw [hEq, card_filter_add_not]

private lemma cAsc_inv {n : ℕ} (c : Equiv.Perm (Fin n)) : cAsc c⁻¹ = cDes c := by
  unfold cAsc cDes
  refine Finset.card_bij (fun x _ => c⁻¹ x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Equiv.Perm.support_inv] at hx
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Equiv.Perm.mem_support] at hx ⊢
      intro h
      have h' := congrArg c h
      simp at h'
      exact hx.1 h'
    · simpa using hx.2
  · intro x₁ _ x₂ _ h
    exact c⁻¹.injective h
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨c y, ?_, by simp⟩
    rw [Finset.mem_filter, Equiv.Perm.support_inv]
    exact ⟨apply_mem_support_of_mem hy.1, by simpa using hy.2⟩

private lemma cDes_inv {n : ℕ} (c : Equiv.Perm (Fin n)) : cDes c⁻¹ = cAsc c := by
  simpa using (cAsc_inv c⁻¹).symm

private lemma support_nonempty_of_isCycle {n : ℕ} {c : Equiv.Perm (Fin n)} (hc : c.IsCycle) :
    c.support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  exact hc.ne_one (Equiv.Perm.support_eq_empty_iff.mp h)

private lemma one_le_cAsc_of_isCycle {n : ℕ} {c : Equiv.Perm (Fin n)} (hc : c.IsCycle) :
    1 ≤ cAsc c := by
  have hne := support_nonempty_of_isCycle hc
  let m := c.support.min' hne
  have hm : m ∈ c.support := Finset.min'_mem c.support hne
  have hcm : c m ∈ c.support := apply_mem_support_of_mem hm
  have hle : m ≤ c m := Finset.min'_le c.support (c m) hcm
  have hne' : c m ≠ m := Equiv.Perm.mem_support.mp hm
  have hlt : m < c m := lt_of_le_of_ne hle (Ne.symm hne')
  exact Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hlt⟩⟩

private lemma one_le_cDes_of_isCycle {n : ℕ} {c : Equiv.Perm (Fin n)} (hc : c.IsCycle) :
    1 ≤ cDes c := by
  have hne := support_nonempty_of_isCycle hc
  let m := c.support.max' hne
  have hm : m ∈ c.support := Finset.max'_mem c.support hne
  have hcm : c m ∈ c.support := apply_mem_support_of_mem hm
  have hle : c m ≤ m := Finset.le_max' c.support (c m) hcm
  have hne' : c m ≠ m := Equiv.Perm.mem_support.mp hm
  have hlt : c m < m := lt_of_le_of_ne hle hne'
  exact Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hlt⟩⟩

private lemma one_le_min_cAsc_cDes_of_isCycle {n : ℕ} {c : Equiv.Perm (Fin n)} (hc : c.IsCycle) :
    1 ≤ min (cAsc c) (cDes c) :=
  le_min (one_le_cAsc_of_isCycle hc) (one_le_cDes_of_isCycle hc)

private lemma pow_apply_of_mem_cycleFactorsFinset {n : ℕ} {π c : Equiv.Perm (Fin n)}
    (hc : c ∈ π.cycleFactorsFinset) :
    ∀ (m : ℕ) (x : Fin n), x ∈ c.support → (π ^ m) x = (c ^ m) x := by
  have hagree : ∀ a ∈ c.support, c a = π a :=
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
  intro m
  induction m with
  | zero => intro x _; rfl
  | succ m ih =>
    intro x hx
    rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hagree x hx]
    exact ih (c x) (apply_mem_support_of_mem hx)

private lemma pow_apply_of_not_mem_support {n : ℕ} {c : Equiv.Perm (Fin n)} {x : Fin n}
    (hx : x ∉ c.support) : ∀ m : ℕ, (c ^ m) x = x := by
  have hfix : c x = x := by
    by_contra h
    exact hx (Equiv.Perm.mem_support.mpr h)
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, hfix, ih]

private lemma orderOf_dvd_of_mem_cycleFactorsFinset {n : ℕ} {π c : Equiv.Perm (Fin n)}
    (hc : c ∈ π.cycleFactorsFinset) : orderOf c ∣ orderOf π := by
  apply orderOf_dvd_of_pow_eq_one
  ext x
  by_cases hx : x ∈ c.support
  · rw [← pow_apply_of_mem_cycleFactorsFinset hc (orderOf π) x hx, pow_orderOf_eq_one]
  · rw [pow_apply_of_not_mem_support hx]
    rfl

private lemma odd_card_support_of_odd_orderOf {n : ℕ} {π c : Equiv.Perm (Fin n)}
    (hodd : Odd (orderOf π)) (hc : c ∈ π.cycleFactorsFinset) :
    Odd c.support.card := by
  have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  rw [← hcyc.orderOf]
  exact hodd.of_dvd_nat (orderOf_dvd_of_mem_cycleFactorsFinset hc)

private lemma sum_card_support_cycleFactorsFinset_le {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∑ c ∈ π.cycleFactorsFinset, c.support.card ≤ n := by
  have hdisj :
      (π.cycleFactorsFinset : Set (Equiv.Perm (Fin n))).PairwiseDisjoint Equiv.Perm.support := by
    intro c₁ hc₁ c₂ hc₂ hne
    have hd : Equiv.Perm.Disjoint c₁ c₂ := π.cycleFactorsFinset_pairwise_disjoint hc₁ hc₂ hne
    change Disjoint c₁.support c₂.support
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 : c₁ x ≠ x := Equiv.Perm.mem_support.mp hx₁
    have h2 : c₂ x ≠ x := Equiv.Perm.mem_support.mp hx₂
    rcases hd x with h | h
    · exact h1 h
    · exact h2 h
  calc
    ∑ c ∈ π.cycleFactorsFinset, c.support.card
        = (π.cycleFactorsFinset.biUnion Equiv.Perm.support).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

private lemma two_mul_M_add_card_le {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hodd : Odd (orderOf π)) :
    2 * M π + π.cycleFactorsFinset.card ≤ n := by
  calc
    2 * M π + π.cycleFactorsFinset.card
        = ∑ c ∈ π.cycleFactorsFinset, (2 * min (cAsc c) (cDes c) + 1) := by
          rw [M_eq_sum, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
            mul_one]
    _ ≤ ∑ c ∈ π.cycleFactorsFinset, c.support.card := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hodd_c := odd_card_support_of_odd_orderOf hodd hc
          have hsum := cAsc_add_cDes c
          rcases hodd_c with ⟨k, hk⟩
          omega
    _ ≤ n := sum_card_support_cycleFactorsFinset_le π

private lemma eq_of_cycleFactorsFinset_eq_singleton {n : ℕ} {π c : Equiv.Perm (Fin n)}
    (h : π.cycleFactorsFinset = {c}) : π = c := by
  have hc : c ∈ π.cycleFactorsFinset := by rw [h]; exact Finset.mem_singleton_self c
  have hagree : ∀ a ∈ c.support, c a = π a :=
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
  ext x
  by_cases hx : x ∈ c.support
  · exact congrArg Fin.val (hagree x hx).symm
  · have hcx : c x = x := by
      by_contra hne
      exact hx (Equiv.Perm.mem_support.mpr hne)
    have hπx : π x = x := by
      by_contra hne
      have hmem : π.cycleOf x ∈ π.cycleFactorsFinset :=
        Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hne)
      rw [h, Finset.mem_singleton] at hmem
      have hx' : x ∈ (π.cycleOf x).support := by
        rw [Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self]
        exact hne
      rw [hmem] at hx'
      exact hx hx'
    rw [hπx, hcx]

/-! ### Section 3: Case `d = 0` -/

private lemma eq_one_of_des_eq_zero {n : ℕ} {π : Equiv.Perm (Fin n)} (h : des π = 0) :
    π = 1 := by
  have hstep : ∀ (i : ℕ) (hi : i + 1 < n), π ⟨i, by omega⟩ < π ⟨i + 1, hi⟩ := by
    intro i hi
    have hnot : ¬ (word π (i + 1) < word π i) := by
      intro hlt
      have hpos : 0 < des π := by
        unfold des descCount
        refine Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨?_, hlt⟩⟩
        rw [Finset.mem_range]
        omega
      omega
    have hne := word_ne_succ π hi
    have hlt : word π i < word π (i + 1) := by omega
    rw [word_of_lt π (by omega), word_of_lt π hi] at hlt
    exact hlt
  have hmono : StrictMono π := by
    intro a b hab
    have haux : ∀ (k : ℕ) (hk : a.val + k < n), 0 < k → π a < π ⟨a.val + k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _ h0; omega
      | succ k ih =>
        intro hk _
        by_cases hk0 : k = 0
        · subst hk0
          exact hstep a.val hk
        · have h1 := ih (by omega) (by omega)
          have h2 := hstep (a.val + k) hk
          exact lt_trans h1 h2
    have hlt := haux (b.val - a.val) (by omega) (by omega)
    have hb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin n) = b :=
      Fin.ext (by dsimp; omega)
    rwa [hb] at hlt
  ext i
  exact congrArg Fin.val (strictMono_fin_eq_id π hmono i)

private lemma lhs_d0 (n : ℕ) :
    {π : Equiv.Perm (Fin n) | IsBallot π ∧ des π = 0} = {1} := by
  ext π
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro ⟨_, hdes⟩
    exact eq_one_of_des_eq_zero hdes
  · rintro rfl
    have hdesc0 : ∀ k : ℕ, k = 0 ∨ k + 1 ≤ n → descCount (1 : Equiv.Perm (Fin n)) k = 0 := by
      intro k hk
      unfold descCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi
      rw [Finset.mem_range] at hi
      have hi' : i + 1 < n := by rcases hk with rfl | hkn <;> omega
      rw [word_of_lt 1 hi', word_of_lt 1 (by omega)]
      simp
    refine ⟨?_, ?_⟩
    · intro k hk
      rw [hdesc0 k (Or.inr hk)]
      exact Nat.zero_le _
    · unfold des
      apply hdesc0
      by_cases hn : n = 0
      · left; omega
      · right; omega

private lemma rhs_d0 (n : ℕ) :
    {π : Equiv.Perm (Fin n) | Odd (orderOf π) ∧ M π = 0} = {1} := by
  ext π
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro ⟨_, hM⟩
    rw [M_eq_sum, Finset.sum_eq_zero_iff] at hM
    have hemp : π.cycleFactorsFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      have h1 := one_le_min_cAsc_cDes_of_isCycle hcyc
      have h0 := hM c hc
      omega
    exact Equiv.Perm.cycleFactorsFinset_eq_empty_iff.mp hemp
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [orderOf_one]
      exact odd_one
    · rw [M_eq_sum, Equiv.Perm.cycleFactorsFinset_one, Finset.sum_empty]

private lemma case_d0 (n : ℕ) :
    Set.ncard {π : Equiv.Perm (Fin n) | IsBallot π ∧ des π = 0} =
      Set.ncard {π : Equiv.Perm (Fin n) | Odd (orderOf π) ∧ M π = 0} := by
  rw [lhs_d0, rhs_d0]

/-! ### Section 4: Case `n ≤ 2 * d` with `d ≥ 1` -/

private lemma lhs_le_two_mul {n d : ℕ} (hd : 1 ≤ d) (hn : n ≤ 2 * d) :
    {π : Equiv.Perm (Fin n) | IsBallot π ∧ des π = d} = ∅ := by
  ext π
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hbal hdes
  by_cases hn0 : n = 0
  · subst hn0
    have : des π = 0 := by simp [des, descCount]
    omega
  · have hle := (isBallot_iff_two_mul_descCount π).mp hbal (n - 1) (by omega)
    change 2 * des π ≤ n - 1 at hle
    omega

private lemma rhs_le_two_mul {n d : ℕ} (hd : 1 ≤ d) (hn : n ≤ 2 * d) :
    {π : Equiv.Perm (Fin n) | Odd (orderOf π) ∧ M π = d} = ∅ := by
  ext π
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hodd hM
  have hne : π.cycleFactorsFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [M_eq_sum, hemp, Finset.sum_empty] at hM
    omega
  have hcard : 1 ≤ π.cycleFactorsFinset.card := Finset.card_pos.mpr hne
  have hle := two_mul_M_add_card_le hodd
  omega

private lemma case_le_two_mul {n d : ℕ} (hd : 1 ≤ d) (hn : n ≤ 2 * d) :
    Set.ncard {π : Equiv.Perm (Fin n) | IsBallot π ∧ des π = d} =
      Set.ncard {π : Equiv.Perm (Fin n) | Odd (orderOf π) ∧ M π = d} := by
  rw [lhs_le_two_mul hd hn, rhs_le_two_mul hd hn]

/-! ### Section 5: Case `d = 1` (for `n ≥ 3`) -/

private def initSeg (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => x.val < k)

private lemma card_initSeg {n k : ℕ} (hk : k ≤ n) : (initSeg n k).card = k := by
  unfold initSeg
  have h :
      (Finset.univ.filter (fun x : Fin n => x.val < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_range.mpr hx.2
    · intro x₁ _ x₂ _ hEq
      exact Fin.ext hEq
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  rw [h, Finset.card_range]

private lemma card_add_card_compl {n : ℕ} (S : Finset (Fin n)) :
    n = S.card + Sᶜ.card := by
  have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
  rw [Finset.card_compl, Fintype.card_fin]
  omega

private noncomputable def permOfSubset {n : ℕ} (S : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  let e1 : Fin n ≃ Fin (S.card + Sᶜ.card) := finCongr (card_add_card_compl S)
  let e2 : Fin (S.card + Sᶜ.card) ≃ Fin S.card ⊕ Fin Sᶜ.card := finSumFinEquiv.symm
  let e3 : Fin S.card ⊕ Fin Sᶜ.card ≃ {x : Fin n // x ∈ S} ⊕ {x : Fin n // x ∉ S} :=
    Equiv.sumCongr (S.orderIsoOfFin rfl).toEquiv
      ((Sᶜ.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight (fun x => by simp)))
  let e4 : {x : Fin n // x ∈ S} ⊕ {x : Fin n // x ∉ S} ≃ Fin n :=
    Equiv.sumCompl (fun x : Fin n => x ∈ S)
  (e1.trans e2).trans (e3.trans e4)

private lemma permOfSubset_lt {n : ℕ} (S : Finset (Fin n)) {i : Fin n} (hi : i.val < S.card) :
    permOfSubset S i = S.orderEmbOfFin rfl ⟨i.val, hi⟩ := by
  unfold permOfSubset
  have h1 :
      finSumFinEquiv.symm (finCongr (card_add_card_compl S) i) = Sum.inl ⟨i.val, hi⟩ := by
    rw [Equiv.symm_apply_eq]
    ext
    simp [finSumFinEquiv_apply_left]
  simp only [Equiv.trans_apply]
  rw [h1]
  rfl

private lemma permOfSubset_ge {n : ℕ} (S : Finset (Fin n)) {i : Fin n} (hi : S.card ≤ i.val) :
    permOfSubset S i =
      Sᶜ.orderEmbOfFin rfl
        ⟨i.val - S.card, by
          rw [Finset.card_compl, Fintype.card_fin]
          omega⟩ := by
  unfold permOfSubset
  have hlt : i.val - S.card < Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have h1 :
      finSumFinEquiv.symm (finCongr (card_add_card_compl S) i) =
        Sum.inr ⟨i.val - S.card, hlt⟩ := by
    rw [Equiv.symm_apply_eq]
    ext
    simp [finSumFinEquiv_apply_right]
    omega
  simp only [Equiv.trans_apply]
  rw [h1]
  rfl

private lemma permOfSubset_descent {n : ℕ} {S : Finset (Fin n)} (h2 : 2 ≤ S.card)
    (hn : S.card < n) (hne : S ≠ initSeg n S.card) :
    permOfSubset S ⟨S.card, hn⟩ < permOfSubset S ⟨S.card - 1, by omega⟩ := by
  have hy : ∃ y ∈ Sᶜ, y.val < S.card := by
    by_contra hall
    push Not at hall
    have hsub : initSeg n S.card ⊆ S := by
      intro y hy
      rw [initSeg, Finset.mem_filter] at hy
      by_contra hny
      have := hall y (Finset.mem_compl.mpr hny)
      omega
    have heq : initSeg n S.card = S :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_initSeg (by omega)])
    exact hne heq.symm
  have hx : ∃ x ∈ S, S.card ≤ x.val := by
    by_contra hall
    push Not at hall
    have hsub : S ⊆ initSeg n S.card := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall x hx⟩
    have heq : S = initSeg n S.card :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_initSeg (by omega)])
    exact hne heq
  rcases hy with ⟨y, hyS, hylt⟩
  rcases hx with ⟨x, hxS, hxge⟩
  rw [permOfSubset_ge S (le_refl S.card), permOfSubset_lt S (by dsimp; omega)]
  have hyle : Sᶜ.orderEmbOfFin rfl ⟨S.card - S.card, by
      rw [Finset.card_compl, Fintype.card_fin]; omega⟩ ≤ y := by
    let j : Fin Sᶜ.card := (Sᶜ.orderIsoOfFin rfl).symm ⟨y, hyS⟩
    have hj : Sᶜ.orderEmbOfFin rfl j = y := by
      change ((Sᶜ.orderIsoOfFin rfl ((Sᶜ.orderIsoOfFin rfl).symm ⟨y, hyS⟩) : {z // z ∈ Sᶜ}) : Fin n) = y
      simp
    rw [← hj]
    exact (Sᶜ.orderEmbOfFin rfl).monotone (by simp [Fin.le_def])
  have hxle : x ≤ S.orderEmbOfFin rfl ⟨S.card - 1, by omega⟩ := by
    let j : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨x, hxS⟩
    have hjlt : j.val < S.card := j.isLt
    have hj : S.orderEmbOfFin rfl j = x := by
      change ((S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨x, hxS⟩) : {z // z ∈ S}) : Fin n) = x
      simp
    rw [← hj]
    exact (S.orderEmbOfFin rfl).monotone (Fin.le_def.mpr (by dsimp; omega))
  have hyx : y < x := Fin.lt_def.mpr (by omega)
  exact lt_of_le_of_lt hyle (lt_of_lt_of_le hyx hxle)

private lemma permOfSubset_descent_filter {n : ℕ} {S : Finset (Fin n)} (h2 : 2 ≤ S.card)
    (hn : S.card < n) (hne : S ≠ initSeg n S.card) :
    (Finset.range (n - 1)).filter
        (fun i => word (permOfSubset S) (i + 1) < word (permOfSubset S) i) =
      {S.card - 1} := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · intro ⟨hi, hlt⟩
    rw [word_of_lt _ (by omega), word_of_lt _ (by omega)] at hlt
    by_contra hne_i
    by_cases hlt_i : i + 1 < S.card
    · rw [permOfSubset_lt S hlt_i, permOfSubset_lt S (by dsimp; omega)] at hlt
      have hinc : S.orderEmbOfFin rfl ⟨i, by omega⟩ < S.orderEmbOfFin rfl ⟨i + 1, hlt_i⟩ :=
        (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      exact not_lt.mpr (le_of_lt hinc) hlt
    · have hge_i : S.card ≤ i := by omega
      rw [permOfSubset_ge S (by dsimp; omega), permOfSubset_ge S hge_i] at hlt
      have hinc :
          Sᶜ.orderEmbOfFin rfl ⟨i - S.card, by
              rw [Finset.card_compl, Fintype.card_fin]; omega⟩ <
            Sᶜ.orderEmbOfFin rfl ⟨i + 1 - S.card, by
              rw [Finset.card_compl, Fintype.card_fin]; omega⟩ :=
        (Sᶜ.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
      exact not_lt.mpr (le_of_lt hinc) hlt
  · rintro rfl
    refine ⟨by omega, ?_⟩
    rw [word_of_lt _ (by omega), word_of_lt _ (by omega)]
    have hsub : S.card - 1 + 1 = S.card := by omega
    have hlt := permOfSubset_descent h2 hn hne
    simpa [hsub] using Fin.lt_def.mp hlt

private def goodLHS (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => 2 ≤ S.card ∧ S.card < n ∧ S ≠ initSeg n S.card)

private lemma card_goodLHS {n : ℕ} (hn : 3 ≤ n) :
    (goodLHS n).card = 2 ^ n - 2 * n := by
  let A : Finset (Finset (Fin n)) := (Finset.range (n + 1)).image (initSeg n)
  let B : Finset (Finset (Fin n)) := Finset.univ.image (fun x : Fin n => ({x} : Finset (Fin n)))
  have hA : A.card = n + 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range (n + 1)
    · intro k₁ hk₁ k₂ hk₂ hEq
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      have := congrArg Finset.card hEq
      rwa [card_initSeg (by omega), card_initSeg (by omega)] at this
  have hB : B.card = n := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective]
    simp
  have hAB : A ∩ B = {({⟨0, by omega⟩} : Finset (Fin n))} := by
    ext S
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_range, Finset.mem_univ,
      true_and, Finset.mem_singleton, A, B]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, ⟨x, hEq⟩⟩
      have hcard : k = 1 := by
        have := congrArg Finset.card hEq
        rw [Finset.card_singleton, card_initSeg (by omega)] at this
        exact this.symm
      subst hcard
      have hx : x ∈ initSeg n 1 := by rw [← hEq]; exact Finset.mem_singleton_self x
      rw [initSeg, Finset.mem_filter] at hx
      have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hEq, hx0]
    · rintro rfl
      refine ⟨⟨1, by omega, ?_⟩, ⟨⟨0, by omega⟩, rfl⟩⟩
      ext x
      simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; exact Fin.ext (by dsimp; omega)
      · rintro rfl; simp
  have hUnion : (A ∪ B).card = 2 * n := by
    have h := Finset.card_union_add_card_inter A B
    rw [hA, hB, hAB, Finset.card_singleton] at h
    omega
  have hEq : goodLHS n = Finset.univ \ (A ∪ B) := by
    ext S
    simp only [goodLHS, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Finset.mem_range, A, B]
    constructor
    · rintro ⟨h2, hlt, hne⟩
      push Not
      refine ⟨fun k hk => ?_, fun x hEq => ?_⟩
      · intro hEq
        have hk' : k = S.card := by
          have := congrArg Finset.card hEq
          rwa [card_initSeg (by omega)] at this
        subst hk'
        exact hne hEq.symm
      · have := congrArg Finset.card hEq
        rw [Finset.card_singleton] at this
        omega
    · intro hnot
      push Not at hnot
      rcases hnot with ⟨hnotA, hnotB⟩
      have hne0 : S.card ≠ 0 := by
        intro h0
        apply hnotA 0 (by omega)
        rw [Finset.card_eq_zero.mp h0]
        ext x
        simp [initSeg]
      have hne1 : S.card ≠ 1 := by
        intro h1
        rcases Finset.card_eq_one.mp h1 with ⟨x, rfl⟩
        exact hnotB x rfl
      have hnen : S.card ≠ n := by
        intro hcn
        apply hnotA n (by omega)
        have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hcn])
        rw [hSu]
        ext x
        simp [initSeg]
      have hle : S.card ≤ n := by
        simpa using Finset.card_le_univ S
      refine ⟨by omega, by omega, fun hEq => hnotA S.card (by omega) hEq.symm⟩
  rw [hEq, Finset.card_sdiff]
  simp [hUnion]

private lemma lhs_d1_ncard {n : ℕ} (hn : 3 ≤ n) :
    Set.ncard {π : Equiv.Perm (Fin n) | IsBallot π ∧ des π = 1} = 2 ^ n - 2 * n := by
  rw [← card_goodLHS hn, ← Set.ncard_coe_finset (goodLHS n)]
  refine (Set.ncard_congr (fun S _ => permOfSubset S) ?_ ?_ ?_).symm
  · intro S hS
    rw [Finset.mem_coe, goodLHS, Finset.mem_filter] at hS
    rcases hS with ⟨_, h2, hlt, hne⟩
    have hfilt := permOfSubset_descent_filter h2 hlt hne
    refine ⟨?_, ?_⟩
    · rw [isBallot_iff_two_mul_descCount]
      intro k hk
      by_cases hkS : k ≤ S.card - 1
      · have h0 : descCount (permOfSubset S) k = 0 := by
          unfold descCount
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i hi hlti
          rw [Finset.mem_range] at hi
          have hmem :
              i ∈ (Finset.range (n - 1)).filter
                (fun j => word (permOfSubset S) (j + 1) < word (permOfSubset S) j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlti⟩
          rw [hfilt, Finset.mem_singleton] at hmem
          omega
        omega
      · have hle1 : descCount (permOfSubset S) k ≤ 1 := by
          calc
            descCount (permOfSubset S) k
                ≤ des (permOfSubset S) := by
                  unfold des descCount
                  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
                  exact Finset.range_mono (by omega)
            _ = 1 := by simp [des, descCount, hfilt]
        omega
    · simp [des, descCount, hfilt]
  · intro S₁ S₂ hS₁ hS₂ hEq
    rw [Finset.mem_coe, goodLHS, Finset.mem_filter] at hS₁ hS₂
    have hf1 := permOfSubset_descent_filter hS₁.2.1 hS₁.2.2.1 hS₁.2.2.2
    have hf2 := permOfSubset_descent_filter hS₂.2.1 hS₂.2.2.1 hS₂.2.2.2
    rw [hEq] at hf1
    have hsing : ({S₁.card - 1} : Finset ℕ) = {S₂.card - 1} := hf1.symm.trans hf2
    have hcard : S₁.card = S₂.card := by
      have h1 : S₁.card - 1 = S₂.card - 1 := Finset.singleton_injective hsing
      omega
    ext x
    constructor
    · intro hx
      let j : Fin S₁.card := (S₁.orderIsoOfFin rfl).symm ⟨x, hx⟩
      have hj : S₁.orderEmbOfFin rfl j = x := by
        change ((S₁.orderIsoOfFin rfl ((S₁.orderIsoOfFin rfl).symm ⟨x, hx⟩) : {z // z ∈ S₁}) : Fin n) = x
        simp
      have hlt1 : j.val < S₁.card := j.isLt
      have hlt2 : j.val < S₂.card := by omega
      have h1 := permOfSubset_lt S₁ (i := ⟨j.val, by omega⟩) hlt1
      have h2 := permOfSubset_lt S₂ (i := ⟨j.val, by omega⟩) hlt2
      rw [hEq] at h1
      have hx2 : x = S₂.orderEmbOfFin rfl ⟨j.val, hlt2⟩ := by
        rw [← hj, ← h1, h2]
      rw [hx2]
      exact Finset.orderEmbOfFin_mem S₂ rfl ⟨j.val, hlt2⟩
    · intro hx
      let j : Fin S₂.card := (S₂.orderIsoOfFin rfl).symm ⟨x, hx⟩
      have hj : S₂.orderEmbOfFin rfl j = x := by
        change ((S₂.orderIsoOfFin rfl ((S₂.orderIsoOfFin rfl).symm ⟨x, hx⟩) : {z // z ∈ S₂}) : Fin n) = x
        simp
      have hlt2 : j.val < S₂.card := j.isLt
      have hlt1 : j.val < S₁.card := by omega
      have h1 := permOfSubset_lt S₁ (i := ⟨j.val, by omega⟩) hlt1
      have h2 := permOfSubset_lt S₂ (i := ⟨j.val, by omega⟩) hlt2
      rw [hEq] at h1
      have hx1 : x = S₁.orderEmbOfFin rfl ⟨j.val, hlt1⟩ := by
        rw [← hj, ← h2, h1]
      rw [hx1]
      exact Finset.orderEmbOfFin_mem S₁ rfl ⟨j.val, hlt1⟩
  · intro π hπ
    rcases hπ with ⟨hbal, hdes⟩
    unfold des descCount at hdes
    rcases Finset.card_eq_one.mp hdes with ⟨i₀, hi₀⟩
    have hi₀_mem :
        i₀ ∈ (Finset.range (n - 1)).filter (fun i => word π (i + 1) < word π i) := by
      rw [hi₀]; exact Finset.mem_singleton_self i₀
    rw [Finset.mem_filter, Finset.mem_range] at hi₀_mem
    rcases hi₀_mem with ⟨hi₀_lt, hi₀_desc⟩
    have hi₀_pos : 1 ≤ i₀ := by
      by_contra h0
      have h0' : i₀ = 0 := by omega
      subst h0'
      have hle := (isBallot_iff_two_mul_descCount π).mp hbal 1 (by omega)
      have hpos : 1 ≤ descCount π 1 :=
        Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi₀_desc⟩⟩
      omega
    let S : Finset (Fin n) := (initSeg n (i₀ + 1)).image π
    have hScard : S.card = i₀ + 1 := by
      rw [Finset.card_image_of_injective _ π.injective, card_initSeg (by omega)]
    have hstep : ∀ (j : ℕ) (hj : j + 1 < n), j ≠ i₀ → π ⟨j, by omega⟩ < π ⟨j + 1, hj⟩ := by
      intro j hj hne
      have hnot : ¬ (word π (j + 1) < word π j) := by
        intro hlt
        have hmem : j ∈ (Finset.range (n - 1)).filter (fun i => word π (i + 1) < word π i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩
        rw [hi₀, Finset.mem_singleton] at hmem
        exact hne hmem
      have hne' := word_ne_succ π hj
      have hlt : word π j < word π (j + 1) := by omega
      rw [word_of_lt π (by omega), word_of_lt π hj] at hlt
      exact hlt
    have hmono1 : StrictMono (fun j : Fin S.card => π ⟨j.val, by omega⟩) := by
      intro a b hab
      have haux : ∀ (k : ℕ) (hk : a.val + k < S.card), 0 < k →
          π ⟨a.val, by omega⟩ < π ⟨a.val + k, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _ h0; omega
        | succ k ih =>
          intro hk _
          by_cases hk0 : k = 0
          · subst hk0
            exact hstep a.val (by omega) (by omega)
          · exact lt_trans (ih (by omega) (by omega)) (hstep (a.val + k) (by omega) (by omega))
      have hlt := haux (b.val - a.val) (by omega) (by omega)
      have hb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin n) = ⟨b.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hb] at hlt
    have hmem1 : ∀ j : Fin S.card, π ⟨j.val, by omega⟩ ∈ S := by
      intro j
      exact Finset.mem_image_of_mem π (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    have heq1 := strictMono_eq_orderEmbOfFin rfl (fun j : Fin S.card => π ⟨j.val, by omega⟩)
      hmono1 hmem1
    have hcompl_card : Sᶜ.card = n - S.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hmono2 : StrictMono (fun j : Fin Sᶜ.card => π ⟨S.card + j.val, by omega⟩) := by
      intro a b hab
      have haux : ∀ (k : ℕ) (hk : a.val + k < Sᶜ.card), 0 < k →
          π ⟨S.card + a.val, by omega⟩ < π ⟨S.card + (a.val + k), by omega⟩ := by
        intro k
        induction k with
        | zero => intro _ h0; omega
        | succ k ih =>
          intro hk _
          by_cases hk0 : k = 0
          · subst hk0
            exact hstep (S.card + a.val) (by omega) (by omega)
          · have h1 := ih (by omega) (by omega)
            have h2 := hstep (S.card + a.val + k) (by omega) (by omega)
            have hidx : (⟨S.card + (a.val + (k + 1)), by omega⟩ : Fin n) =
                ⟨S.card + a.val + k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hidx2 : (⟨S.card + (a.val + k), by omega⟩ : Fin n) =
                ⟨S.card + a.val + k, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]; rw [hidx2] at h1
            exact lt_trans h1 h2
      have hlt := haux (b.val - a.val) (by omega) (by omega)
      have hb : (⟨S.card + (a.val + (b.val - a.val)), by omega⟩ : Fin n) =
          ⟨S.card + b.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hb] at hlt
    have hmem2 : ∀ j : Fin Sᶜ.card, π ⟨S.card + j.val, by omega⟩ ∈ Sᶜ := by
      intro j
      rw [Finset.mem_compl]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hEq⟩
      rw [initSeg, Finset.mem_filter] at hx
      have hEq' : x = ⟨S.card + j.val, by omega⟩ := π.injective hEq
      have hval : x.val = S.card + j.val := congrArg Fin.val hEq'
      omega
    have heq2 := strictMono_eq_orderEmbOfFin rfl
      (fun j : Fin Sᶜ.card => π ⟨S.card + j.val, by omega⟩) hmono2 hmem2
    have hpermEq : permOfSubset S = π := by
      ext i
      by_cases hi : i.val < S.card
      · rw [permOfSubset_lt S hi]
        have := heq1 ⟨i.val, hi⟩
        exact congrArg Fin.val this.symm
      · rw [permOfSubset_ge S (by omega)]
        have := heq2 ⟨i.val - S.card, by omega⟩
        have hidx : (⟨S.card + (i.val - S.card), by omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at this
        exact congrArg Fin.val this.symm
    have hneInit : S ≠ initSeg n S.card := by
      intro hEq
      have h1 : (π ⟨i₀, by omega⟩).val < S.card := by
        have hmem : π ⟨i₀, by omega⟩ ∈ initSeg n S.card := by
          rw [← hEq]
          exact hmem1 ⟨i₀, by omega⟩
        rw [initSeg, Finset.mem_filter] at hmem
        exact hmem.2
      have h2 : S.card ≤ (π ⟨i₀ + 1, by omega⟩).val := by
        have hmem : π ⟨i₀ + 1, by omega⟩ ∈ (initSeg n S.card)ᶜ := by
          rw [← hEq]
          have := hmem2 ⟨0, by omega⟩
          have hidx : (⟨S.card + 0, by omega⟩ : Fin n) = ⟨i₀ + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hidx] at this
        rw [Finset.mem_compl, initSeg, Finset.mem_filter] at hmem
        push Not at hmem
        exact hmem (Finset.mem_univ _)
      rw [word_of_lt π (by omega), word_of_lt π (by omega)] at hi₀_desc
      omega
    refine ⟨S, ?_, hpermEq⟩
    rw [Finset.mem_coe, goodLHS, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by omega, by omega, hneInit⟩

/-! ### Section 5B: Case `d = 1` RHS (`n ≥ 3`) -/

private noncomputable def upCycle {n : ℕ} (S : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  if h : S.card = 0 then 1 else
  haveI : NeZero S.card := ⟨h⟩
  let rot : Equiv.Perm (Fin S.card) := Equiv.addRight (1 : Fin S.card)
  let onS : Equiv.Perm {x : Fin n // x ∈ S} :=
    (S.orderIsoOfFin rfl).toEquiv.symm.trans (rot.trans (S.orderIsoOfFin rfl).toEquiv)
  (Equiv.sumCompl (fun x : Fin n => x ∈ S)).symm.trans
    ((Equiv.sumCongr onS (Equiv.refl _)).trans
      (Equiv.sumCompl (fun x : Fin n => x ∈ S)))

private lemma upCycle_apply_of_not_mem {n : ℕ} {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S) :
    upCycle S x = x := by
  unfold upCycle
  split_ifs with h
  · rfl
  · simp only [Equiv.trans_apply]
    have hs : (Equiv.sumCompl (fun y : Fin n => y ∈ S)).symm x = Sum.inr ⟨x, hx⟩ := by
      rw [Equiv.symm_apply_eq]
      rfl
    rw [hs]
    rfl

private lemma upCycle_apply_orderEmb {n : ℕ} {S : Finset (Fin n)} (h0 : S.card ≠ 0)
    (j : Fin S.card) :
    haveI : NeZero S.card := ⟨h0⟩
    upCycle S (S.orderEmbOfFin rfl j) = S.orderEmbOfFin rfl (j + 1) := by
  have : NeZero S.card := ⟨h0⟩
  unfold upCycle
  rw [dif_neg h0]
  simp only [Equiv.trans_apply]
  have hmem : S.orderEmbOfFin rfl j ∈ S := Finset.orderEmbOfFin_mem S rfl j
  have hs :
      (Equiv.sumCompl (fun y : Fin n => y ∈ S)).symm (S.orderEmbOfFin rfl j) =
        Sum.inl ⟨S.orderEmbOfFin rfl j, hmem⟩ := by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [hs]
  have hsymm : (S.orderIsoOfFin rfl).toEquiv.symm ⟨S.orderEmbOfFin rfl j, hmem⟩ = j := by
    rw [Equiv.symm_apply_eq]
    rfl
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, hsymm, Equiv.sumCompl_apply_inl]
  rfl

private lemma upCycle_pow_orderEmb {n : ℕ} {S : Finset (Fin n)} (h0 : S.card ≠ 0) :
    haveI : NeZero S.card := ⟨h0⟩
    ∀ (m : ℕ) (j : Fin S.card),
      (upCycle S ^ m) (S.orderEmbOfFin rfl j) =
        S.orderEmbOfFin rfl (j + Fin.ofNat S.card m) := by
  have : NeZero S.card := ⟨h0⟩
  intro m
  induction m with
  | zero => intro j; simp
  | succ m ih =>
    intro j
    rw [pow_succ, Equiv.Perm.mul_apply, upCycle_apply_orderEmb h0 j, ih, fin_ofNat_succ]
    congr 1
    abel

private lemma upCycle_support {n : ℕ} {S : Finset (Fin n)} (h2 : 2 ≤ S.card) :
    (upCycle S).support = S := by
  have h0 : S.card ≠ 0 := by omega
  have : NeZero S.card := ⟨h0⟩
  ext x
  rw [Equiv.Perm.mem_support]
  constructor
  · intro hne
    by_contra hx
    exact hne (upCycle_apply_of_not_mem hx)
  · intro hx
    let j : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨x, hx⟩
    have hj : S.orderEmbOfFin rfl j = x := by
      change ((S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩) : {z // z ∈ S}) : Fin n) = x
      simp
    rw [← hj, upCycle_apply_orderEmb h0 j]
    intro hEq
    have hjEq : j + 1 = j := (S.orderEmbOfFin rfl).injective hEq
    have h10 : (1 : Fin S.card) = 0 := by
      have := congrArg (fun z => z - j) hjEq
      simpa using this
    have hval := congrArg Fin.val h10
    rw [fin_val_one h2] at hval
    simp at hval

private lemma upCycle_isCycle {n : ℕ} {S : Finset (Fin n)} (h2 : 2 ≤ S.card) :
    (upCycle S).IsCycle := by
  have h0 : S.card ≠ 0 := by omega
  have : NeZero S.card := ⟨h0⟩
  refine ⟨S.orderEmbOfFin rfl ⟨0, by omega⟩, ?_, ?_⟩
  · rw [← Equiv.Perm.mem_support, upCycle_support h2]
    exact Finset.orderEmbOfFin_mem S rfl ⟨0, by omega⟩
  · intro y hy
    rw [← Equiv.Perm.mem_support, upCycle_support h2] at hy
    let j : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨y, hy⟩
    have hj : S.orderEmbOfFin rfl j = y := by
      change ((S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨y, hy⟩) : {z // z ∈ S}) : Fin n) = y
      simp
    refine ⟨(j.val : ℤ), ?_⟩
    have h0j : (⟨0, by omega⟩ : Fin S.card) + Fin.ofNat S.card j.val = j := by
      have h0' : (⟨0, by omega⟩ : Fin S.card) = 0 := rfl
      rw [h0', zero_add, fin_ofNat_val_self]
    rw [zpow_natCast, upCycle_pow_orderEmb h0 j.val ⟨0, by omega⟩, h0j, hj]

private lemma upCycle_cDes {n : ℕ} {S : Finset (Fin n)} (h2 : 2 ≤ S.card) :
    cDes (upCycle S) = 1 := by
  have h0 : S.card ≠ 0 := by omega
  have : NeZero S.card := ⟨h0⟩
  unfold cDes
  rw [upCycle_support h2]
  have hfilt :
      S.filter (fun x => upCycle S x < x) = {S.orderEmbOfFin rfl ⟨S.card - 1, by omega⟩} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ⟨hx, hlt⟩
      let j : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨x, hx⟩
      have hjlt_card : j.val < S.card := j.isLt
      have hj : S.orderEmbOfFin rfl j = x := by
        change ((S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩) : {z // z ∈ S}) : Fin n) = x
        simp
      rw [← hj, upCycle_apply_orderEmb h0 j] at hlt
      have hjlt : j + 1 < j := (S.orderEmbOfFin rfl).lt_iff_lt.mp hlt
      have hjval : j.val = S.card - 1 := by
        by_contra hne
        have hlt1 : j.val + 1 < S.card := by omega
        have hval : (j + 1).val = j.val + 1 := by
          rw [fin_add_one_val h2, Nat.mod_eq_of_lt hlt1]
        have hlt' : (j + 1).val < j.val := hjlt
        omega
      rw [← hj]
      congr 1
      exact Fin.ext hjval
    · rintro rfl
      refine ⟨Finset.orderEmbOfFin_mem S rfl _, ?_⟩
      rw [upCycle_apply_orderEmb h0, fin_add_one_last h2]
      apply (S.orderEmbOfFin rfl).strictMono
      exact Fin.mk_lt_mk.mpr (by omega)
  rw [hfilt, Finset.card_singleton]

private lemma eq_upCycle_of_cDes_eq_one {n : ℕ} {c : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (hsupp : c.support = S) (h2 : 2 ≤ S.card) (hdes : cDes c = 1) :
    c = upCycle S := by
  have h0 : S.card ≠ 0 := by omega
  have : NeZero S.card := ⟨h0⟩
  let e : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  let xmax : Fin n := e ⟨S.card - 1, by omega⟩
  have hxmax_mem : xmax ∈ c.support := by
    rw [hsupp]; exact Finset.orderEmbOfFin_mem S rfl _
  have hxmax_des : c xmax < xmax := by
    have hcmem : c xmax ∈ S := by
      rw [← hsupp]; exact apply_mem_support_of_mem hxmax_mem
    let j : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨c xmax, hcmem⟩
    have hjlt_card : j.val < S.card := j.isLt
    have hj : e j = c xmax := by
      change ((S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨c xmax, hcmem⟩) : {z // z ∈ S}) : Fin n) = c xmax
      simp
    have hle : c xmax ≤ xmax := by
      rw [← hj]
      exact e.monotone (Fin.le_def.mpr (by dsimp; omega))
    exact lt_of_le_of_ne hle (Equiv.Perm.mem_support.mp hxmax_mem)
  have hdes_eq : c.support.filter (fun x => c x < x) = {xmax} := by
    rcases Finset.card_eq_one.mp hdes with ⟨z, hz⟩
    have hmem : xmax ∈ c.support.filter (fun x => c x < x) :=
      Finset.mem_filter.mpr ⟨hxmax_mem, hxmax_des⟩
    rw [hz, Finset.mem_singleton] at hmem
    subst hmem
    exact hz
  have honly : ∀ x ∈ S, c x < x ↔ x = xmax := by
    intro x hx
    have hx' : x ∈ c.support := by rwa [hsupp]
    have h1 : x ∈ c.support.filter (fun y => c y < y) ↔ x ∈ ({xmax} : Finset (Fin n)) := by
      rw [hdes_eq]
    simpa [hx'] using h1
  have hlast : c xmax = e ⟨0, by omega⟩ := by
    let y := c⁻¹ (e ⟨0, by omega⟩)
    have h0mem : e ⟨0, by omega⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl _
    have hyS : y ∈ S := by
      rw [← hsupp, ← Equiv.Perm.support_inv]
      exact apply_mem_support_of_mem (by rwa [Equiv.Perm.support_inv, hsupp])
    have hyne : c y ≠ y := Equiv.Perm.mem_support.mp (by rwa [hsupp])
    have hcy : c y = e ⟨0, by omega⟩ := c.apply_symm_apply _
    have hle : e ⟨0, by omega⟩ ≤ y := by
      let j : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨y, hyS⟩
      have hj : e j = y := by
        change ((S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨y, hyS⟩) : {z // z ∈ S}) : Fin n) = y
        simp
      rw [← hj]
      exact e.monotone (by simp)
    have hlt : c y < y := by
      rw [hcy]
      exact lt_of_le_of_ne hle (by rwa [hcy] at hyne)
    have hy_eq : y = xmax := (honly y hyS).mp hlt
    rw [← hy_eq, hcy]
  have hstep : ∀ (j : ℕ) (hj : j + 1 < S.card), c (e ⟨j, by omega⟩) = e ⟨j + 1, hj⟩ := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      let z := c⁻¹ (e ⟨j + 1, hj⟩)
      have hzS : z ∈ S := by
        rw [← hsupp, ← Equiv.Perm.support_inv]
        apply apply_mem_support_of_mem
        rw [Equiv.Perm.support_inv, hsupp]
        exact Finset.orderEmbOfFin_mem S rfl _
      have hcz : c z = e ⟨j + 1, hj⟩ := c.apply_symm_apply _
      have hzne_max : z ≠ xmax := by
        intro hEq
        rw [hEq, hlast] at hcz
        have := e.injective hcz
        have hval := congrArg Fin.val this
        simp at hval
      have hnotdes : ¬ (c z < z) := fun h => hzne_max ((honly z hzS).mp h)
      have hzne : c z ≠ z := Equiv.Perm.mem_support.mp (by rwa [hsupp])
      have hzlt : z < e ⟨j + 1, hj⟩ := by
        rw [← hcz]
        exact lt_of_le_of_ne (not_lt.mp hnotdes) (Ne.symm hzne)
      let r : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨z, hzS⟩
      have hr : e r = z := by
        change ((S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨z, hzS⟩) : {w // w ∈ S}) : Fin n) = z
        simp
      rw [← hr] at hzlt
      have hrlt : r.val < j + 1 := e.lt_iff_lt.mp hzlt
      have hr_eq : r.val = j := by
        by_contra hne
        have hrlt' : r.val < j := by omega
        have hprev := ih r.val hrlt' (by omega)
        have hEq1 : e ⟨r.val + 1, by omega⟩ = e ⟨j + 1, hj⟩ := by
          have : c (e r) = e ⟨r.val + 1, by omega⟩ := hprev
          rw [hr, hcz] at this
          exact this.symm
        have := congrArg Fin.val (e.injective hEq1)
        simp at this
        omega
      have hz_eq : z = e ⟨j, by omega⟩ := by
        rw [← hr]
        congr 1
        exact Fin.ext hr_eq
      rw [← hz_eq, hcz]
  ext x
  by_cases hx : x ∈ S
  · let j : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨x, hx⟩
    have hjlt_card : j.val < S.card := j.isLt
    have hj : e j = x := by
      change ((S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩) : {w // w ∈ S}) : Fin n) = x
      simp
    rw [← hj, upCycle_apply_orderEmb h0 j]
    by_cases hlt : j.val + 1 < S.card
    · have h1 : c (e j) = e ⟨j.val + 1, hlt⟩ := hstep j.val hlt
      rw [h1, fin_add_one_eq_succ h2 hlt]
    · have hjeq : j = ⟨S.card - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hjeq, fin_add_one_last h2]
      exact congrArg Fin.val hlast
  · have hcx : c x = x := by
      by_contra hne
      exact hx (hsupp ▸ Equiv.Perm.mem_support.mpr hne)
    rw [hcx, upCycle_apply_of_not_mem hx]

private lemma eq_upCycle_inv_of_cAsc_eq_one {n : ℕ} {c : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (hsupp : c.support = S) (h2 : 2 ≤ S.card) (hasc : cAsc c = 1) :
    c = (upCycle S)⁻¹ := by
  have h1 : c⁻¹ = upCycle S :=
    eq_upCycle_of_cDes_eq_one (by rwa [Equiv.Perm.support_inv]) h2 (by rwa [cDes_inv])
  rw [← inv_inv c, h1]

private def goodRHS (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => Odd S.card ∧ 3 ≤ S.card)

private lemma two_mul_card_goodRHS {n : ℕ} (hn : 1 ≤ n) :
    2 * (goodRHS n).card = 2 ^ n - 2 * n := by
  let oddSets : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => Odd S.card)
  let evenSets : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => ¬ Odd S.card)
  let x0 : Fin n := ⟨0, by omega⟩
  let toggle : Finset (Fin n) → Finset (Fin n) :=
    fun S => if x0 ∈ S then S.erase x0 else insert x0 S
  have htoggle_invol : ∀ S, toggle (toggle S) = S := by
    intro S
    by_cases hx : x0 ∈ S
    · simp only [toggle, hx, ↓reduceIte, Finset.notMem_erase, Finset.insert_erase hx]
    · simp only [toggle, hx, ↓reduceIte, Finset.mem_insert_self, Finset.erase_insert hx]
  have htoggle_odd : ∀ S, Odd (toggle S).card ↔ ¬ Odd S.card := by
    intro S
    by_cases hx : x0 ∈ S
    · simp only [toggle, hx, ↓reduceIte, Finset.card_erase_of_mem hx]
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x0, hx⟩
      rw [Nat.not_odd_iff_even]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    · simp only [toggle, hx, ↓reduceIte, Finset.card_insert_of_notMem hx]
      rw [Nat.not_odd_iff_even]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
      · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hcardEq : oddSets.card = evenSets.card := by
    refine Finset.card_bij (fun S _ => toggle S) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS ⊢
      exact ⟨Finset.mem_univ _, fun h => (htoggle_odd S).mp h hS.2⟩
    · intro S₁ _ S₂ _ hEq
      have := congrArg toggle hEq
      rwa [htoggle_invol, htoggle_invol] at this
    · intro S hS
      rw [Finset.mem_filter] at hS
      refine ⟨toggle S, ?_, htoggle_invol S⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (htoggle_odd S).mpr hS.2⟩
  have htotal : oddSets.card + evenSets.card = 2 ^ n := by
    have h := card_filter_add_not (Finset.univ : Finset (Finset (Fin n))) (fun S => Odd S.card)
    simpa [oddSets, evenSets] using h
  let sings : Finset (Finset (Fin n)) := Finset.univ.image (fun x : Fin n => ({x} : Finset (Fin n)))
  have hsings_card : sings.card = n := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective]
    simp
  have hdisj : Disjoint (goodRHS n) sings := by
    rw [Finset.disjoint_left]
    intro S hS hs
    rw [goodRHS, Finset.mem_filter] at hS
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    rw [Finset.card_singleton] at hS
    omega
  have hunion : goodRHS n ∪ sings = oddSets := by
    ext S
    simp only [Finset.mem_union, goodRHS, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, oddSets, sings]
    constructor
    · rintro (⟨hodd, _⟩ | ⟨x, rfl⟩)
      · exact hodd
      · rw [Finset.card_singleton]; exact odd_one
    · intro hodd
      by_cases h3 : 3 ≤ S.card
      · exact Or.inl ⟨hodd, h3⟩
      · right
        rcases hodd with ⟨k, hk⟩
        have h1 : S.card = 1 := by omega
        rcases Finset.card_eq_one.mp h1 with ⟨x, rfl⟩
        exact ⟨x, rfl⟩
  have hsplit : (goodRHS n).card + sings.card = oddSets.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

private lemma rhs_d1_ncard {n : ℕ} (hn : 3 ≤ n) :
    Set.ncard {π : Equiv.Perm (Fin n) | Odd (orderOf π) ∧ M π = 1} = 2 ^ n - 2 * n := by
  rw [← two_mul_card_goodRHS (by omega)]
  have hprod : ((Finset.univ : Finset Bool) ×ˢ goodRHS n).card = 2 * (goodRHS n).card := by
    rw [Finset.card_product]
    simp
  rw [← hprod, ← Set.ncard_coe_finset ((Finset.univ : Finset Bool) ×ˢ goodRHS n)]
  refine (Set.ncard_congr
      (fun p _ => if p.1 then upCycle p.2 else (upCycle p.2)⁻¹) ?_ ?_ ?_).symm
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_product, goodRHS, Finset.mem_filter] at hp
    rcases hp with ⟨_, _, hodd, h3⟩
    have h2 : 2 ≤ p.2.card := by omega
    have hcyc : (upCycle p.2).IsCycle := upCycle_isCycle h2
    have hsupp : (upCycle p.2).support = p.2 := upCycle_support h2
    have hdes : cDes (upCycle p.2) = 1 := upCycle_cDes h2
    have hasc : cAsc (upCycle p.2) = p.2.card - 1 := by
      have := cAsc_add_cDes (upCycle p.2)
      rw [hsupp, hdes] at this
      omega
    cases hb : p.1
    · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
      have hcyc' : (upCycle p.2)⁻¹.IsCycle := hcyc.inv
      refine ⟨?_, ?_⟩
      · rw [orderOf_inv, hcyc.orderOf, hsupp]
        exact hodd
      · rw [M_eq_sum, hcyc'.cycleFactorsFinset_eq_singleton, Finset.sum_singleton,
          cAsc_inv, cDes_inv, hdes, hasc]
        omega
    · simp only [↓reduceIte, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rw [hcyc.orderOf, hsupp]
        exact hodd
      · rw [M_eq_sum, hcyc.cycleFactorsFinset_eq_singleton, Finset.sum_singleton,
          hdes, hasc]
        omega
  · intro p₁ p₂ hp₁ hp₂ hEq
    rw [Finset.mem_coe, Finset.mem_product, goodRHS, Finset.mem_filter] at hp₁ hp₂
    have hsupp1 : (if p₁.1 then upCycle p₁.2 else (upCycle p₁.2)⁻¹).support = p₁.2 := by
      cases p₁.1 <;> simp [Equiv.Perm.support_inv, upCycle_support (by omega : 2 ≤ p₁.2.card)]
    have hsupp2 : (if p₂.1 then upCycle p₂.2 else (upCycle p₂.2)⁻¹).support = p₂.2 := by
      cases p₂.1 <;> simp [Equiv.Perm.support_inv, upCycle_support (by omega : 2 ≤ p₂.2.card)]
    have hS : p₁.2 = p₂.2 := by
      rw [← hsupp1, ← hsupp2, hEq]
    have hdes_t : cDes (upCycle p₁.2) = 1 := upCycle_cDes (by omega)
    have hdes_f : cDes (upCycle p₁.2)⁻¹ = p₁.2.card - 1 := by
      rw [cDes_inv]
      have := cAsc_add_cDes (upCycle p₁.2)
      rw [upCycle_support (by omega), hdes_t] at this
      omega
    have hb : p₁.1 = p₂.1 := by
      rcases p₁ with ⟨b₁, S₁⟩
      rcases p₂ with ⟨b₂, S₂⟩
      dsimp at hS hEq
      subst hS
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have h := congrArg cDes hEq
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [hdes_f, hdes_t] at h
        omega
      · exfalso
        have h := congrArg cDes hEq
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [hdes_t, hdes_f] at h
        omega
      · rfl
    exact Prod.ext hb hS
  · intro π hπ
    rcases hπ with ⟨hodd, hM⟩
    have hcard_le : π.cycleFactorsFinset.card ≤ 1 := by
      have hle : π.cycleFactorsFinset.card ≤ M π := by
        rw [M_eq_sum]
        calc
          π.cycleFactorsFinset.card = ∑ _c ∈ π.cycleFactorsFinset, 1 := by simp
          _ ≤ ∑ c ∈ π.cycleFactorsFinset, min (cAsc c) (cDes c) :=
            Finset.sum_le_sum fun c hc =>
              one_le_min_cAsc_cDes_of_isCycle (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      omega
    have hcard_pos : 1 ≤ π.cycleFactorsFinset.card := by
      by_contra h0
      have hemp : π.cycleFactorsFinset = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [M_eq_sum, hemp, Finset.sum_empty] at hM
      omega
    have hcard1 : π.cycleFactorsFinset.card = 1 := by omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨c, hc_eq⟩
    have hπc : π = c := eq_of_cycleFactorsFinset_eq_singleton hc_eq
    subst π
    have hc_mem : c ∈ c.cycleFactorsFinset := by rw [hc_eq]; exact Finset.mem_singleton_self c
    have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1
    have hodd_c : Odd c.support.card := odd_card_support_of_odd_orderOf hodd hc_mem
    have h2 : 2 ≤ c.support.card := hcyc.two_le_card_support
    have h3 : 3 ≤ c.support.card := by
      rcases hodd_c with ⟨k, hk⟩
      omega
    have hmin1 : min (cAsc c) (cDes c) = 1 := by
      rw [M_eq_sum, hc_eq, Finset.sum_singleton] at hM
      exact hM
    have hmem_good : c.support ∈ goodRHS n :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd_c, h3⟩
    by_cases hdes1 : cDes c = 1
    · refine ⟨(true, c.support), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_product]
        exact ⟨Finset.mem_univ _, hmem_good⟩
      · simp only [↓reduceIte]
        exact (eq_upCycle_of_cDes_eq_one rfl h2 hdes1).symm
    · have hasc1 : cAsc c = 1 := by omega
      refine ⟨(false, c.support), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_product]
        exact ⟨Finset.mem_univ _, hmem_good⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (eq_upCycle_inv_of_cAsc_eq_one rfl h2 hasc1).symm

private lemma case_d1 {n : ℕ} (hn : 3 ≤ n) :
    Set.ncard {π : Equiv.Perm (Fin n) | IsBallot π ∧ des π = 1} =
      Set.ncard {π : Equiv.Perm (Fin n) | Odd (orderOf π) ∧ M π = 1} := by
  rw [lhs_d1_ncard hn, rhs_d1_ncard hn]

/-! ### Section 6: Case `n = 2 * d + 1` with `d ≥ 1` (Raney Cycle Lemma Bijection) -/

private lemma raney_cycle_lemma {n d : ℕ} (hn : n = 2 * d + 1) (s : ℕ → ℤ)
    (hper : ∀ j, s (j + n) = s j)
    (hpm : ∀ j, s j = 1 ∨ s j = -1)
    (htot : (∑ j ∈ Finset.range n, s j) = 1 ∨
            (∑ j ∈ Finset.range n, s j) = -1) :
    let Q : ℕ → ℤ := fun m => ∑ j ∈ Finset.range m, s j
    ∃! r : Fin n,
      (∀ k ≤ 2 * d, Q r.val ≤ Q (r.val + k)) ∧ Q (r.val + 2 * d) = Q r.val := by
  intro Q
  set S := Q n with hS_def
  have hQ_per : ∀ m, Q (m + n) = Q m + S := by
    intro m
    induction m with
    | zero => simp [Q, S]
    | succ m ih =>
      have h1 : m + 1 + n = (m + n) + 1 := by omega
      rw [h1]
      change ∑ j ∈ Finset.range ((m + n) + 1), s j = (∑ j ∈ Finset.range (m + 1), s j) + S
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      change Q (m + n) + s (m + n) = Q m + s m + S
      rw [ih, hper m]
      ring
  let U : Finset ℕ := Finset.range n
  have hU : U.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let Mmin : ℤ := (U.image Q).min' (hU.image Q)
  have hM_le : ∀ j < n, Mmin ≤ Q j := fun j hj =>
    Finset.min'_le (U.image Q) (Q j) (Finset.mem_image_of_mem Q (Finset.mem_range.mpr hj))
  let mins : Finset ℕ := U.filter (fun j => Q j = Mmin)
  have hmins_ne : mins.Nonempty := by
    have hmem : Mmin ∈ U.image Q := Finset.min'_mem (U.image Q) (hU.image Q)
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hQj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hQj⟩⟩
  rcases htot with hS1 | hSm1
  · -- Subcase S = +1: unique valid start is (m0 + 1) % n where m0 is last minimizer in [0, 2d]
    have hS : S = 1 := hS1
    let m0 : ℕ := mins.max' hmins_ne
    have hm0_mem : m0 ∈ mins := Finset.max'_mem mins hmins_ne
    have hm0_lt : m0 < n := Finset.mem_range.mp (Finset.mem_filter.mp hm0_mem).1
    have hQm0 : Q m0 = Mmin := (Finset.mem_filter.mp hm0_mem).2
    have hm0_last : ∀ j < n, m0 < j → Mmin < Q j := by
      intro j hj hgt
      have hle := hM_le j hj
      by_contra hnot
      have heq : Q j = Mmin := by omega
      have hmem : j ∈ mins := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, heq⟩
      have := Finset.le_max' mins j hmem
      omega
    let r0 : Fin n := ⟨(m0 + 1) % n, Nat.mod_lt _ (by omega)⟩
    refine ⟨r0, ?_, ?_⟩
    · by_cases hm0_end : m0 < 2 * d
      · have hr0_val : r0.val = m0 + 1 := Nat.mod_eq_of_lt (by omega)
        have hQr0 : Q r0.val = Mmin + 1 := by
          rw [hr0_val]
          have hgt := hm0_last (m0 + 1) (by omega) (by omega)
          have hstep : Q (m0 + 1) = Q m0 + s m0 := Finset.sum_range_succ s m0
          rcases hpm m0 with h1 | h1 <;> omega
        refine ⟨?_, ?_⟩
        · intro k hk
          rw [hr0_val] at hQr0 ⊢
          by_cases hlt : m0 + 1 + k < n
          · have hgt := hm0_last (m0 + 1 + k) hlt (by omega)
            omega
          · have hj : m0 + 1 + k - n < n := by omega
            have heq : m0 + 1 + k = (m0 + 1 + k - n) + n := by omega
            rw [heq, hQ_per, hS]
            have := hM_le (m0 + 1 + k - n) hj
            omega
        · rw [hr0_val] at hQr0 ⊢
          have heq : m0 + 1 + 2 * d = m0 + n := by omega
          rw [heq, hQ_per, hS, hQm0, hQr0]
      · have hm0_eq : m0 = 2 * d := by omega
        have hr0_val : r0.val = 0 := by
          show (m0 + 1) % n = 0
          rw [hm0_eq, ← hn]
          exact Nat.mod_self n
        have hQ0 : Q 0 = Mmin := by
          have h1 : Q (0 + n) = Q 0 + 1 := by rw [hQ_per, hS]
          have h2 : Q (0 + n) = Q m0 + s m0 := by
            have : 0 + n = m0 + 1 := by omega
            rw [this]
            exact Finset.sum_range_succ s m0
          have h3 := hM_le 0 (by omega)
          rcases hpm m0 with hp | hp <;> omega
        refine ⟨?_, ?_⟩
        · intro k hk
          rw [hr0_val, Nat.zero_add, hQ0]
          exact hM_le k (by omega)
        · rw [hr0_val, Nat.zero_add, hQ0, ← hm0_eq, hQm0]
    · intro r ⟨h1, h2⟩
      by_cases hr0 : r.val = 0
      · have hQ0_le : ∀ j < n, Q 0 ≤ Q j := by
          intro j hj
          have := h1 j (by omega)
          rwa [hr0, Nat.zero_add] at this
        have hQ0_eq : Q 0 = Mmin := le_antisymm (hQm0 ▸ hQ0_le m0 hm0_lt) (hM_le 0 (by omega))
        have h2d_mem : 2 * d ∈ mins := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          have h2' := h2
          rw [hr0, Nat.zero_add] at h2'
          omega
        have hle_m0 : 2 * d ≤ m0 := Finset.le_max' mins (2 * d) h2d_mem
        have hm0_eq : m0 = 2 * d := by omega
        ext
        rw [hr0]
        show 0 = (m0 + 1) % n
        rw [hm0_eq, ← hn, Nat.mod_self]
      · have hprev : Q (r.val - 1) = Q r.val - 1 := by
          have heq : (r.val - 1) + n = r.val + 2 * d := by omega
          have h := hQ_per (r.val - 1)
          rw [heq, h2, hS] at h
          omega
        have hall : ∀ j < n, Q r.val - 1 ≤ Q j := by
          intro j hj
          by_cases hle : r.val ≤ j
          · have := h1 (j - r.val) (by omega)
            have heq : r.val + (j - r.val) = j := by omega
            rw [heq] at this
            omega
          · have := h1 (n - r.val + j) (by omega)
            have heq : r.val + (n - r.val + j) = j + n := by omega
            rw [heq, hQ_per, hS] at this
            omega
        have hM_eq : Mmin = Q r.val - 1 :=
          le_antisymm (hprev ▸ hM_le (r.val - 1) (by omega)) (hQm0 ▸ hall m0 hm0_lt)
        have hmem_prev : r.val - 1 ∈ mins :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        have hm0_ge : r.val - 1 ≤ m0 := Finset.le_max' mins (r.val - 1) hmem_prev
        have hm0_lt_r : m0 < r.val := by
          by_contra hnot
          have := h1 (m0 - r.val) (by omega)
          have heq : r.val + (m0 - r.val) = m0 := by omega
          rw [heq, hQm0] at this
          omega
        have hm0_eq : m0 = r.val - 1 := by omega
        ext
        show r.val = (m0 + 1) % n
        have : m0 + 1 = r.val := by omega
        rw [this, Nat.mod_eq_of_lt r.isLt]
  · -- Subcase S = -1: unique valid start is m0, the first minimizer in [0, 2d]
    have hS : S = -1 := hSm1
    let m0 : ℕ := mins.min' hmins_ne
    have hm0_mem : m0 ∈ mins := Finset.min'_mem mins hmins_ne
    have hm0_lt : m0 < n := Finset.mem_range.mp (Finset.mem_filter.mp hm0_mem).1
    have hQm0 : Q m0 = Mmin := (Finset.mem_filter.mp hm0_mem).2
    have hm0_first : ∀ j < m0, Mmin < Q j := by
      intro j hlt
      have hle := hM_le j (by omega)
      by_contra hnot
      have heq : Q j = Mmin := by omega
      have hmem : j ∈ mins := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩
      have := Finset.min'_le mins j hmem
      omega
    let r0 : Fin n := ⟨m0, hm0_lt⟩
    refine ⟨r0, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro k hk
        show Q m0 ≤ Q (m0 + k)
        rw [hQm0]
        by_cases hlt : m0 + k < n
        · exact hM_le (m0 + k) hlt
        · have hj : m0 + k - n < m0 := by omega
          have heq : m0 + k = (m0 + k - n) + n := by omega
          rw [heq, hQ_per, hS]
          have := hm0_first (m0 + k - n) hj
          omega
      · show Q (m0 + 2 * d) = Q m0
        by_cases hm0_0 : m0 = 0
        · rw [hm0_0, Nat.zero_add]
          have h1 : Q n = Q 0 - 1 := by
            have h0 := hQ_per 0
            rw [Nat.zero_add, hS] at h0
            omega
          have h2 : Q n = Q (2 * d) + s (2 * d) := by
            rw [hn]
            exact Finset.sum_range_succ s (2 * d)
          have h3 : Mmin ≤ Q (2 * d) := hM_le (2 * d) (by omega)
          have hQ0 : Q 0 = Mmin := by rw [← hm0_0]; exact hQm0
          rcases hpm (2 * d) with hp | hp <;> omega
        · have hprev_gt : Mmin < Q (m0 - 1) := hm0_first (m0 - 1) (by omega)
          have hstep : Q m0 = Q (m0 - 1) + s (m0 - 1) := by
            have : m0 = (m0 - 1) + 1 := by omega
            conv_lhs => rw [this]
            exact Finset.sum_range_succ s (m0 - 1)
          have hprev : Q (m0 - 1) = Mmin + 1 := by
            rcases hpm (m0 - 1) with hp | hp <;> omega
          have heq : m0 + 2 * d = (m0 - 1) + n := by omega
          rw [heq, hQ_per, hS, hprev, hQm0]
          omega
    · intro r ⟨h1, _⟩
      have hall_ge : ∀ j < n, Q r.val ≤ Q j := by
        intro j hj
        by_cases hle : r.val ≤ j
        · have := h1 (j - r.val) (by omega)
          have heq : r.val + (j - r.val) = j := by omega
          rwa [heq] at this
        · have := h1 (n - r.val + j) (by omega)
          have heq : r.val + (n - r.val + j) = j + n := by omega
          rw [heq, hQ_per, hS] at this
          omega
      have hall_gt : ∀ j < r.val, Q r.val < Q j := by
        intro j hj
        have := h1 (n - r.val + j) (by omega)
        have heq : r.val + (n - r.val + j) = j + n := by omega
        rw [heq, hQ_per, hS] at this
        omega
      have hM_eq : Mmin = Q r.val :=
        le_antisymm (hM_le r.val r.isLt) (hQm0 ▸ hall_ge m0 hm0_lt)
      have hr_mem : r.val ∈ mins :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.isLt, hM_eq.symm⟩
      have hm0_le : m0 ≤ r.val := Finset.min'_le mins r.val hr_mem
      have hr_le : r.val ≤ m0 := by
        by_contra hlt
        have := hall_gt m0 (by omega)
        omega
      apply Fin.ext
      change r.val = m0
      omega

private def rotStep (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) :=
  Equiv.addRight (1 : Fin n)

private lemma rotStep_pow_apply {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n) :
    (rotStep n ^ k) x = x + Fin.ofNat n k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply]
    change (rotStep n ^ k) (x + 1) = x + Fin.ofNat n (k + 1)
    rw [ih, fin_ofNat_succ]
    abel

private lemma orderOf_rotStep {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    orderOf (rotStep n) = n := by
  rw [orderOf_eq_iff (by omega)]
  refine ⟨?_, ?_⟩
  · ext x
    rw [rotStep_pow_apply, Fin.val_add, Fin.val_ofNat, Nat.mod_self, add_zero,
      Nat.mod_eq_of_lt x.isLt]
    rfl
  · intro m hmn hm0 hpow
    have h0 : (rotStep n ^ m) (0 : Fin n) = (0 : Fin n) := by
      rw [hpow]; rfl
    rw [rotStep_pow_apply, zero_add] at h0
    have hval := congrArg Fin.val h0
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt hmn] at hval
    simp at hval
    omega

private def cycleOfPerm {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  π * rotStep n * π⁻¹

private lemma cycleOfPerm_apply {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) (i : Fin n) :
    cycleOfPerm π (π i) = π (i + 1) := by
  simp [cycleOfPerm, rotStep]

private lemma cycleOfPerm_pow {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) (k : ℕ) :
    cycleOfPerm π ^ k = π * rotStep n ^ k * π⁻¹ := by
  induction k with
  | zero => simp [cycleOfPerm]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp [cycleOfPerm, mul_assoc]

private lemma orderOf_cycleOfPerm {n : ℕ} [NeZero n] (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    orderOf (cycleOfPerm π) = n := by
  have h1 : ∀ k : ℕ, cycleOfPerm π ^ k = 1 ↔ rotStep n ^ k = 1 := by
    intro k
    rw [cycleOfPerm_pow]
    constructor
    · intro h
      have h' := congrArg (fun g => π⁻¹ * g * π) h
      simpa [mul_assoc] using h'
    · intro h
      rw [h, mul_one, mul_inv_cancel]
  rw [orderOf_eq_iff (by omega)]
  have hord := (orderOf_eq_iff (by omega : 0 < n)).mp (orderOf_rotStep hn)
  exact ⟨(h1 n).mpr hord.1, fun m hmn hm0 hpow => hord.2 m hmn hm0 ((h1 m).mp hpow)⟩

private lemma cycleOfPerm_isCycle {n : ℕ} [NeZero n] (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    (cycleOfPerm π).IsCycle := by
  refine ⟨π 0, ?_, ?_⟩
  · rw [cycleOfPerm_apply]
    intro h
    have h1 := π.injective h
    have hval := congrArg Fin.val h1
    rw [zero_add, fin_val_one hn] at hval
    simp at hval
  · intro y _
    let j : Fin n := π⁻¹ y
    refine ⟨(j.val : ℤ), ?_⟩
    rw [zpow_natCast, cycleOfPerm_pow]
    simp only [Equiv.Perm.mul_apply]
    have hinv0 : π⁻¹ (π 0) = 0 := π.symm_apply_apply 0
    rw [hinv0, rotStep_pow_apply, zero_add, fin_ofNat_val_self]
    exact π.apply_symm_apply y

private lemma cycleOfPerm_support {n : ℕ} [NeZero n] (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    (cycleOfPerm π).support = Finset.univ := by
  ext x
  simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
  let i := π⁻¹ x
  have hi : π i = x := π.apply_symm_apply x
  rw [← hi, cycleOfPerm_apply]
  intro h
  have h1 := π.injective h
  have h10 : (1 : Fin n) = 0 := by
    have := congrArg (fun z => z - i) h1
    simpa using this
  have hval := congrArg Fin.val h10
  rw [fin_val_one hn] at hval
  simp at hval

private lemma cycleOfPerm_mem_rhs {n d : ℕ} [NeZero n] (hd : 1 ≤ d) (hn : n = 2 * d + 1)
    {π : Equiv.Perm (Fin n)} (hπ : IsBallot π ∧ des π = d) :
    Odd (orderOf (cycleOfPerm π)) ∧ M (cycleOfPerm π) = d := by
  have hn2 : 2 ≤ n := by omega
  have hcyc : (cycleOfPerm π).IsCycle := cycleOfPerm_isCycle hn2 π
  refine ⟨?_, ?_⟩
  · rw [orderOf_cycleOfPerm hn2 π]
    exact ⟨d, by omega⟩
  · rw [M_eq_sum, hcyc.cycleFactorsFinset_eq_singleton, Finset.sum_singleton]
    have hsupp := cycleOfPerm_support hn2 π
    have hdes_eq : descCount π (n - 1) = d := hπ.2
    have hasc_eq : ascCount π (n - 1) = d := by
      have hsum := descCount_add_ascCount π (Or.inr (by omega : (n - 1) + 1 ≤ n))
      omega
    have hcAsc :
        cAsc (cycleOfPerm π) =
          ascCount π (n - 1) + if π ⟨n - 1, by omega⟩ < π ⟨0, by omega⟩ then 1 else 0 := by
      unfold cAsc ascCount
      rw [hsupp]
      have hbij :
          (Finset.univ.filter (fun x : Fin n => x < cycleOfPerm π x)).card =
            (Finset.univ.filter (fun i : Fin n => π i < π (i + 1))).card := by
        refine Finset.card_bij (fun x _ => π⁻¹ x) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have h1 : cycleOfPerm π x = π (π⁻¹ x + 1) := by
            conv_lhs => rw [← π.apply_symm_apply x]
            exact cycleOfPerm_apply π (π⁻¹ x)
          rw [← h1]
          simpa using hx.2
        · intro x₁ _ x₂ _ h
          exact π⁻¹.injective h
        · intro i hi
          rw [Finset.mem_filter] at hi
          refine ⟨π i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.symm_apply_apply i⟩
          rw [cycleOfPerm_apply]
          exact hi.2
      rw [hbij]
      let last : Fin n := ⟨n - 1, by omega⟩
      have huniv :
          (Finset.univ : Finset (Fin n)) = insert last (Finset.univ.erase last) :=
        (Finset.insert_erase (Finset.mem_univ last)).symm
      have hfilt :
          (Finset.univ.filter (fun i : Fin n => π i < π (i + 1))).card =
            ((Finset.univ.erase last).filter (fun i : Fin n => π i < π (i + 1))).card +
              if π last < π (last + 1) then 1 else 0 := by
        conv_lhs => rw [huniv]
        rw [Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem]
          intro hmem
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).1 rfl
        · simp
      rw [hfilt, fin_add_one_last hn2]
      congr 1
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_erase] at hi
        rcases hi with ⟨⟨hne, _⟩, hlt⟩
        have hilt : i.val < n - 1 := by
          have : i.val ≠ n - 1 := fun h => hne (Fin.ext h)
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hilt, ?_⟩
        rw [word_of_lt π (by omega), word_of_lt π (by omega)]
        rw [fin_add_one_eq_succ hn2 (by omega)] at hlt
        exact Fin.lt_def.mp hlt
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_range] at hm
        refine ⟨⟨m, by omega⟩, ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_erase]
        refine ⟨⟨fun h => by have := congrArg Fin.val h; simp [last] at this; omega,
          Finset.mem_univ _⟩, ?_⟩
        rw [word_of_lt π (by omega), word_of_lt π (by omega)] at hm
        rw [fin_add_one_eq_succ hn2 (by dsimp; omega)]
        exact Fin.lt_def.mpr hm.2
    have hsum : cAsc (cycleOfPerm π) + cDes (cycleOfPerm π) = n := by
      rw [cAsc_add_cDes, hsupp, Finset.card_univ, Fintype.card_fin]
    split_ifs at hcAsc <;> omega

private lemma case_two_mul_add_one {n d : ℕ} [NeZero n] (hd : 1 ≤ d) (hn : n = 2 * d + 1) :
    Set.ncard {π : Equiv.Perm (Fin n) | IsBallot π ∧ des π = d} =
      Set.ncard {π : Equiv.Perm (Fin n) | Odd (orderOf π) ∧ M π = d} := by
  have hn2 : 2 ≤ n := by omega
  have hfiber :
      ∀ σ : Equiv.Perm (Fin n), Odd (orderOf σ) ∧ M σ = d →
        ∃! π : Equiv.Perm (Fin n), (IsBallot π ∧ des π = d) ∧ cycleOfPerm π = σ := by
    intro σ ⟨hodd, hM⟩
    have hcard_pos : 1 ≤ σ.cycleFactorsFinset.card := by
      by_contra h0
      have hemp : σ.cycleFactorsFinset = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [M_eq_sum, hemp, Finset.sum_empty] at hM
      omega
    have hle := two_mul_M_add_card_le hodd
    have hcard1 : σ.cycleFactorsFinset.card = 1 := by omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨c, hc_eq⟩
    have hσc : σ = c := eq_of_cycleFactorsFinset_eq_singleton hc_eq
    subst σ
    have hc_mem : c ∈ c.cycleFactorsFinset := by rw [hc_eq]; exact Finset.mem_singleton_self c
    have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1
    have hmin_d : min (cAsc c) (cDes c) = d := by
      rw [M_eq_sum, hc_eq, Finset.sum_singleton] at hM
      exact hM
    have hodd_c : Odd c.support.card := odd_card_support_of_odd_orderOf hodd hc_mem
    have hsum_c : cAsc c + cDes c = c.support.card := cAsc_add_cDes c
    have hcard_le : c.support.card ≤ n := by
      simpa using Finset.card_le_univ c.support
    have hcard_n : c.support.card = n := by
      rcases hodd_c with ⟨k, hk⟩
      omega
    have hsupp_univ : c.support = Finset.univ := Finset.eq_univ_of_card c.support (by simp [hcard_n])
    have hord_c : orderOf c = n := by rw [hcyc.orderOf, hcard_n]
    have hpow_n : c ^ n = 1 := by
      have h := pow_orderOf_eq_one c
      rwa [hord_c] at h
    have hpow_add_n : ∀ m : ℕ, c ^ (m + n) = c ^ m := by
      intro m
      rw [pow_add, hpow_n, mul_one]
    let x : ℕ → Fin n := fun j => (c ^ j) 0
    have hx_per : ∀ j, x (j + n) = x j := by
      intro j
      simp only [x, hpow_add_n]
    have hx_step : ∀ j, c (x j) = x (j + 1) := by
      intro j
      simp only [x, pow_succ', Equiv.Perm.mul_apply]
    have hx_inj : Function.Injective (fun j : Fin n => x j.val) := by
      intro a b hEq
      by_contra hne
      have hlt_or : a.val < b.val ∨ b.val < a.val := by
        have : a.val ≠ b.val := fun h => hne (Fin.ext h)
        omega
      have hfix0 : ∀ u v : Fin n, u.val < v.val → x u.val = x v.val → False := by
        intro u v huv hEq'
        have h1 : (c ^ u.val) ((c ^ (v.val - u.val)) 0) = (c ^ u.val) 0 := by
          rw [← Equiv.Perm.mul_apply, ← pow_add]
          have : u.val + (v.val - u.val) = v.val := by omega
          rw [this]
          exact hEq'.symm
        have h0fix : (c ^ (v.val - u.val)) 0 = 0 := (c ^ u.val).injective h1
        have hpow1 : c ^ (v.val - u.val) = 1 := by
          ext y
          have h0mem : (0 : Fin n) ∈ c.support := by rw [hsupp_univ]; exact Finset.mem_univ _
          have hymem : y ∈ c.support := by rw [hsupp_univ]; exact Finset.mem_univ _
          have hsc : c.SameCycle 0 y :=
            hcyc.sameCycle (Equiv.Perm.mem_support.mp h0mem) (Equiv.Perm.mem_support.mp hymem)
          rcases hsc with ⟨m, rfl⟩
          have hcomm : c ^ (v.val - u.val) * c ^ m = c ^ m * c ^ (v.val - u.val) := by
            rw [← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
          have h2 : (c ^ (v.val - u.val)) ((c ^ m) 0) = (c ^ m) ((c ^ (v.val - u.val)) 0) := by
            simpa [Equiv.Perm.mul_apply] using congrArg (fun p : Equiv.Perm (Fin n) => p 0) hcomm
          rw [h2, h0fix]
          rfl
        have hdvd : n ∣ (v.val - u.val) := by
          have h := orderOf_dvd_of_pow_eq_one hpow1
          rwa [hord_c] at h
        have hle' : n ≤ v.val - u.val := Nat.le_of_dvd (by omega) hdvd
        omega
      rcases hlt_or with h | h
      · exact hfix0 a b h hEq
      · exact hfix0 b a h hEq.symm
    let orbitEquiv : Equiv.Perm (Fin n) :=
      Equiv.ofBijective (fun j : Fin n => x j.val) (Finite.injective_iff_bijective.mp hx_inj)
    have horbit_apply : ∀ j : Fin n, orbitEquiv j = x j.val := fun _ => rfl
    have horbit_cycle : cycleOfPerm orbitEquiv = c := by
      ext y
      let j := orbitEquiv⁻¹ y
      have hj : orbitEquiv j = y := orbitEquiv.apply_symm_apply y
      rw [← hj, cycleOfPerm_apply, horbit_apply, horbit_apply, hx_step]
      by_cases hlt : j.val + 1 < n
      · rw [fin_add_one_eq_succ hn2 hlt]
      · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj_eq, fin_add_one_last hn2]
        have h1 : (⟨n - 1, by omega⟩ : Fin n).val + 1 = 0 + n := by dsimp; omega
        rw [h1, hx_per]
    let rotPerm : Fin n → Equiv.Perm (Fin n) := fun r => orbitEquiv * rotStep n ^ r.val
    have hrot_apply : ∀ (r j : Fin n), rotPerm r j = x (r.val + j.val) := by
      intro r j
      simp only [rotPerm, Equiv.Perm.mul_apply, rotStep_pow_apply, horbit_apply]
      have hmod : ((j + Fin.ofNat n r.val : Fin n) : ℕ) = (r.val + j.val) % n := by
        rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt r.isLt, add_comm]
      rw [hmod]
      have hdiv : r.val + j.val = (r.val + j.val) % n + n * ((r.val + j.val) / n) :=
        (Nat.mod_add_div (r.val + j.val) n).symm
      conv_rhs => rw [hdiv]
      simp only [x, pow_add, pow_mul, hpow_n, one_pow, mul_one]
    have hrot_cycle : ∀ r : Fin n, cycleOfPerm (rotPerm r) = c := by
      intro r
      have hcomm : rotStep n ^ r.val * rotStep n * (rotStep n ^ r.val)⁻¹ = rotStep n := by
        rw [← pow_succ, pow_succ', mul_assoc, mul_inv_cancel, mul_one]
      calc
        cycleOfPerm (rotPerm r)
            = orbitEquiv * (rotStep n ^ r.val * rotStep n * (rotStep n ^ r.val)⁻¹) *
                orbitEquiv⁻¹ := by
              simp [cycleOfPerm, rotPerm, mul_assoc]
        _ = cycleOfPerm orbitEquiv := by rw [hcomm]; rfl
        _ = c := horbit_cycle
    have hrot_surj : ∀ π : Equiv.Perm (Fin n), cycleOfPerm π = c → ∃ r : Fin n, rotPerm r = π := by
      intro π hπ
      let r : Fin n := orbitEquiv⁻¹ (π 0)
      have hr : x r.val = π 0 := by
        rw [← horbit_apply]
        exact orbitEquiv.apply_symm_apply (π 0)
      refine ⟨r, ?_⟩
      have hstepπ : ∀ j : Fin n, c (π j) = π (j + 1) := by
        intro j
        rw [← hπ, cycleOfPerm_apply]
      have hind : ∀ (m : ℕ) (hm : m < n), x (r.val + m) = π ⟨m, hm⟩ := by
        intro m
        induction m with
        | zero => intro _; simpa using hr
        | succ m ih =>
          intro hm
          have h1 : x (r.val + (m + 1)) = c (x (r.val + m)) := by
            rw [← add_assoc, hx_step]
          rw [h1, ih (by omega), hstepπ, fin_add_one_eq_succ hn2 (by dsimp; omega)]
      ext j
      rw [hrot_apply]
      exact congrArg Fin.val (hind j.val j.isLt)
    let s : ℕ → ℤ := fun j => if x j < x (j + 1) then 1 else -1
    let Q : ℕ → ℤ := fun m => ∑ j ∈ Finset.range m, s j
    have hs_per : ∀ j, s (j + n) = s j := by
      intro j
      simp only [s]
      have h1 : j + n + 1 = j + 1 + n := by omega
      rw [hx_per j, h1, hx_per (j + 1)]
    have hs_pm : ∀ j, s j = 1 ∨ s j = -1 := by
      intro j
      simp only [s]
      split_ifs <;> simp
    have hQn_eq : Q n = (cAsc c : ℤ) - (cDes c : ℤ) := by
      have hsum_fin :
          Q n = ∑ j : Fin n, s j.val := by
        unfold Q
        rw [Fin.sum_univ_eq_sum_range s n]
      rw [hsum_fin]
      have hsum_x :
          ∑ j : Fin n, s j.val = ∑ y : Fin n, (if y < c y then (1 : ℤ) else -1) := by
        rw [← Equiv.sum_comp orbitEquiv (fun y : Fin n => if y < c y then (1 : ℤ) else -1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [s, horbit_apply, hx_step]
      rw [hsum_x]
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun y : Fin n => y < c y) (fun y : Fin n => if y < c y then (1 : ℤ) else -1)
      have hpos :
          ∑ y ∈ Finset.univ.filter (fun y : Fin n => y < c y),
              (if y < c y then (1 : ℤ) else -1) = (cAsc c : ℤ) := by
        have h1 :
            ∑ y ∈ Finset.univ.filter (fun y : Fin n => y < c y),
                (if y < c y then (1 : ℤ) else -1) =
              ∑ _y ∈ Finset.univ.filter (fun y : Fin n => y < c y), (1 : ℤ) :=
          Finset.sum_congr rfl fun y hy => if_pos (Finset.mem_filter.mp hy).2
        rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, cAsc, hsupp_univ]
      have hneg :
          ∑ y ∈ Finset.univ.filter (fun y : Fin n => ¬ y < c y),
              (if y < c y then (1 : ℤ) else -1) = -(cDes c : ℤ) := by
        have h1 :
            ∑ y ∈ Finset.univ.filter (fun y : Fin n => ¬ y < c y),
                (if y < c y then (1 : ℤ) else -1) =
              ∑ _y ∈ Finset.univ.filter (fun y : Fin n => ¬ y < c y), (-1 : ℤ) :=
          Finset.sum_congr rfl fun y hy => if_neg (Finset.mem_filter.mp hy).2
        have hfilt_eq :
            Finset.univ.filter (fun y : Fin n => ¬ y < c y) =
              c.support.filter (fun y : Fin n => c y < y) := by
          rw [hsupp_univ]
          refine Finset.filter_congr fun y _ => ?_
          have hne : c y ≠ y := Equiv.Perm.mem_support.mp (by rw [hsupp_univ]; exact Finset.mem_univ _)
          constructor
          · intro hnot; exact lt_of_le_of_ne (not_lt.mp hnot) hne
          · intro hlt; exact not_lt.mpr (le_of_lt hlt)
        rw [h1, hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_neg_one, cDes]
      rw [← hsplit, hpos, hneg]
      ring
    have htot : Q n = 1 ∨ Q n = -1 := by
      rw [hQn_eq]
      omega
    have hQ_bridge :
        ∀ (r : Fin n) (k : ℕ), k ≤ 2 * d →
          Q (r.val + k) - Q r.val =
            (ascCount (rotPerm r) k : ℤ) - (descCount (rotPerm r) k : ℤ) := by
      intro r k
      induction k with
      | zero => intro _; simp [ascCount, descCount]
      | succ k ih =>
        intro hk
        have hQsucc : Q (r.val + (k + 1)) - Q r.val = (Q (r.val + k) - Q r.val) + s (r.val + k) := by
          have : r.val + (k + 1) = (r.val + k) + 1 := by omega
          rw [this]
          change (∑ j ∈ Finset.range ((r.val + k) + 1), s j) - Q r.val =
            (Q (r.val + k) - Q r.val) + s (r.val + k)
          rw [Finset.sum_range_succ]
          change (Q (r.val + k) + s (r.val + k)) - Q r.val = _
          ring
        have hword_k : word (rotPerm r) k = (x (r.val + k)).val := by
          rw [word_of_lt _ (by omega), hrot_apply]
        have hword_k1 : word (rotPerm r) (k + 1) = (x (r.val + k + 1)).val := by
          rw [word_of_lt _ (by omega), hrot_apply]
          have : r.val + (k + 1) = r.val + k + 1 := by omega
          rw [this]
        have hasc_succ :
            ascCount (rotPerm r) (k + 1) =
              ascCount (rotPerm r) k + if x (r.val + k) < x (r.val + k + 1) then 1 else 0 := by
          unfold ascCount
          rw [Finset.range_add_one, Finset.filter_insert]
          have hlt_iff :
              word (rotPerm r) k < word (rotPerm r) (k + 1) ↔
                x (r.val + k) < x (r.val + k + 1) := by
            rw [hword_k, hword_k1]
            rfl
          by_cases h : x (r.val + k) < x (r.val + k + 1)
          · rw [if_pos (hlt_iff.mpr h), if_pos h, Finset.card_insert_of_notMem]
            intro hmem
            have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
            omega
          · rw [if_neg (mt hlt_iff.mp h), if_neg h, add_zero]
        have hdesc_succ :
            descCount (rotPerm r) (k + 1) =
              descCount (rotPerm r) k + if x (r.val + k) < x (r.val + k + 1) then 0 else 1 := by
          unfold descCount
          rw [Finset.range_add_one, Finset.filter_insert]
          have hne : word (rotPerm r) k ≠ word (rotPerm r) (k + 1) := word_ne_succ _ (by omega)
          have hlt_iff :
              word (rotPerm r) (k + 1) < word (rotPerm r) k ↔
                ¬ (x (r.val + k) < x (r.val + k + 1)) := by
            rw [hword_k, hword_k1] at hne ⊢
            change (x (r.val + k + 1)).val < (x (r.val + k)).val ↔
              ¬ ((x (r.val + k)).val < (x (r.val + k + 1)).val)
            omega
          by_cases h : x (r.val + k) < x (r.val + k + 1)
          · rw [if_neg (mt hlt_iff.mp (not_not.mpr h)), if_pos h, add_zero]
          · rw [if_pos (hlt_iff.mpr h), if_neg h, Finset.card_insert_of_notMem]
            intro hmem
            have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
            omega
        rw [hQsucc, ih (by omega), hasc_succ, hdesc_succ]
        simp only [s]
        split_ifs <;> push_cast <;> ring
    have hrot_good_iff :
        ∀ r : Fin n,
          (IsBallot (rotPerm r) ∧ des (rotPerm r) = d) ↔
            ((∀ k ≤ 2 * d, Q r.val ≤ Q (r.val + k)) ∧ Q (r.val + 2 * d) = Q r.val) := by
      intro r
      constructor
      · rintro ⟨hbal, hdes⟩
        refine ⟨?_, ?_⟩
        · intro k hk
          have hle := hbal k (by omega)
          have hbr := hQ_bridge r k hk
          omega
        · have hbr := hQ_bridge r (2 * d) (le_refl _)
          have hsum := descCount_add_ascCount (rotPerm r) (Or.inr (by omega : 2 * d + 1 ≤ n))
          have hdes' : descCount (rotPerm r) (2 * d) = d := by
            have hn1 : n - 1 = 2 * d := by omega
            simpa [des, hn1] using hdes
          omega
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · intro k hk
          have hbr := hQ_bridge r k (by omega)
          have hle := h1 k (by omega)
          omega
        · have hbr := hQ_bridge r (2 * d) (le_refl _)
          have hsum := descCount_add_ascCount (rotPerm r) (Or.inr (by omega : 2 * d + 1 ≤ n))
          have hdes' : descCount (rotPerm r) (2 * d) = d := by omega
          have hn1 : n - 1 = 2 * d := by omega
          simpa [des, hn1] using hdes'
    rcases raney_cycle_lemma hn s hs_per hs_pm htot with ⟨r0, hr0, hr0_uniq⟩
    refine ⟨rotPerm r0, ⟨(hrot_good_iff r0).mpr hr0, hrot_cycle r0⟩, ?_⟩
    rintro π ⟨hπ_good, hπ_cyc⟩
    rcases hrot_surj π hπ_cyc with ⟨r, rfl⟩
    have hr := (hrot_good_iff r).mp hπ_good
    rw [hr0_uniq r hr]
  refine Set.ncard_congr (fun π _ => cycleOfPerm π) ?_ ?_ ?_
  · intro π hπ
    exact cycleOfPerm_mem_rhs hd hn hπ
  · intro π₁ π₂ hπ₁ hπ₂ hEq
    have hσ := cycleOfPerm_mem_rhs hd hn hπ₁
    rcases hfiber (cycleOfPerm π₁) hσ with ⟨π₀, _, huniq⟩
    have h1 := huniq π₁ ⟨hπ₁, rfl⟩
    have h2 := huniq π₂ ⟨hπ₂, hEq.symm⟩
    exact h1.trans h2.symm
  · intro σ hσ
    rcases hfiber σ hσ with ⟨π, ⟨hπ_good, hπ_cyc⟩, _⟩
    exact ⟨π, hπ_good, hπ_cyc⟩

/-! ### Main boundary theorem -/

private theorem h1_proof : OMA.R_arxiv_1810_00993_R1.H1 := by
  intro n d hcond
  by_cases hd0 : d = 0
  · subst hd0
    exact case_d0 n
  · have hd1 : 1 ≤ d := by omega
    by_cases hle : n ≤ 2 * d
    · exact case_le_two_mul hd1 hle
    · rcases hcond with hd_le1 | hn_le
      · have hd_eq1 : d = 1 := by omega
        subst hd_eq1
        exact case_d1 (by omega)
      · have hn_eq : n = 2 * d + 1 := by omega
        have : NeZero n := ⟨by omega⟩
        exact case_two_mul_add_one hd1 hn_eq

end OMA.P_arxiv_1810_00993_R1_H1

theorem OMA.solution : OMA.R_arxiv_1810_00993_R1.H1 :=
  OMA.P_arxiv_1810_00993_R1_H1.h1_proof
