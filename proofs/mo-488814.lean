-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_488814
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Mo488814

open Finset OMA.S_mo_488814

abbrev Word := Fin 16 → Bool

def dist (a b : Word) : ℕ := weight (bxor a b)

lemma dist_eq_card_ne (a b : Word) :
    dist a b = (Finset.univ.filter fun i : Fin 16 => a i ≠ b i).card := by
  unfold dist weight bxor
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases a i <;> cases b i <;> decide

lemma dist_comm (a b : Word) : dist a b = dist b a := by
  rw [dist_eq_card_ne, dist_eq_card_ne]
  congr 1
  ext i
  simp [ne_comm]

lemma dist_self (a : Word) : dist a a = 0 := by
  rw [dist_eq_card_ne]
  simp

lemma dist_eq_zero_iff (a b : Word) : dist a b = 0 ↔ a = b := by
  rw [dist_eq_card_ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    by_contra hne
    exact h (Finset.mem_univ i) hne
  · intro h i _
    simp [h]

lemma dist_triangle (a b c : Word) : dist a c ≤ dist a b + dist b c := by
  rw [dist_eq_card_ne, dist_eq_card_ne, dist_eq_card_ne]
  calc (Finset.univ.filter fun i : Fin 16 => a i ≠ c i).card
      ≤ ((Finset.univ.filter fun i : Fin 16 => a i ≠ b i) ∪
          (Finset.univ.filter fun i : Fin 16 => b i ≠ c i)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        by_contra h
        push Not at h
        exact hi (h.1.trans h.2)
    _ ≤ _ := Finset.card_union_le _ _

lemma rot_zero (a : Word) : rot 0 a = a := by
  funext i
  simp only [rot, add_zero, Nat.mod_eq_of_lt i.isLt]

lemma rot_add (k₁ k₂ : ℕ) (a : Word) : rot k₁ (rot k₂ a) = rot (k₁ + k₂) a := by
  funext i
  simp only [rot]
  congr 1
  ext
  simp only [Nat.mod_add_mod, add_assoc]

lemma rot_mod (k : ℕ) (a : Word) : rot (k % 16) a = rot k a := by
  funext i
  simp only [rot]
  congr 1
  ext
  simp only [Nat.add_mod_mod]

lemma rot_sixteen (a : Word) : rot 16 a = a := by
  rw [← rot_mod]
  simpa using rot_zero a

def shiftEquiv (k : ℕ) : Fin 16 ≃ Fin 16 where
  toFun i := ⟨(i.val + k) % 16, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + (16 - k % 16)) % 16, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    ext
    have hi := i.isLt
    dsimp
    omega
  right_inv i := by
    ext
    have hi := i.isLt
    dsimp
    omega

lemma dist_rot (k : ℕ) (a b : Word) : dist (rot k a) (rot k b) = dist a b := by
  rw [dist_eq_card_ne, dist_eq_card_ne]
  refine Finset.card_bij (fun i _ => shiftEquiv k i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact (shiftEquiv k).injective h
  · intro j hj
    refine ⟨(shiftEquiv k).symm j, ?_, (shiftEquiv k).apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    change a (shiftEquiv k ((shiftEquiv k).symm j)) ≠ b (shiftEquiv k ((shiftEquiv k).symm j))
    rwa [(shiftEquiv k).apply_symm_apply]

lemma dist_rot_symm (k : ℕ) (a : Word) : dist a (rot (16 - k % 16) a) = dist a (rot k a) := by
  rw [← dist_rot (k % 16) a (rot (16 - k % 16) a), rot_add]
  have hk : k % 16 < 16 := Nat.mod_lt _ (by omega)
  rw [Nat.add_sub_of_le (le_of_lt hk), rot_sixteen, dist_comm, rot_mod]

lemma weight_rot (k : ℕ) (a : Word) : weight (rot k a) = weight a := by
  unfold weight
  refine Finset.card_bij (fun i _ => shiftEquiv k i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact (shiftEquiv k).injective h
  · intro j hj
    refine ⟨(shiftEquiv k).symm j, ?_, (shiftEquiv k).apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    change a (shiftEquiv k ((shiftEquiv k).symm j)) = true
    rwa [(shiftEquiv k).apply_symm_apply]

lemma weight_add_weight_eq_dist_add_two_mul {n : ℕ} (a b : Fin n → Bool) :
    weight a + weight b =
      weight (bxor a b) + 2 * (Finset.univ.filter fun i : Fin n => a i = true ∧ b i = true).card := by
  unfold weight bxor
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases a i <;> cases b i <;> decide

lemma dist_rot_mod_two (k : ℕ) (a : Word) : dist a (rot k a) % 2 = 0 := by
  have h := weight_add_weight_eq_dist_add_two_mul a (rot k a)
  rw [weight_rot] at h
  change weight a + weight a = dist a (rot k a) + 2 * _ at h
  omega

def flip (a : Word) (i : Fin 16) : Word := fun j => if j = i then !a i else a j

lemma dist_flip_self (a : Word) (i : Fin 16) : dist (flip a i) a = 1 := by
  rw [dist_eq_card_ne]
  have hset : (Finset.univ.filter fun j : Fin 16 => flip a i j ≠ a j) = {i} := by
    ext j
    simp only [Finset.mem_singleton, flip]
    by_cases hij : j = i
    · subst hij
      simp
    · simp [hij]
  rw [hset, Finset.card_singleton]

lemma flip_ne_self (a : Word) (i : Fin 16) : flip a i ≠ a := by
  intro h
  have := dist_flip_self a i
  rw [h, dist_self] at this
  omega

lemma flip_inj (a : Word) : Function.Injective (flip a) := by
  intro i j hij
  by_contra hne
  have hval := congrFun hij i
  simp [flip, hne] at hval

lemma dist_le_one_iff (v a : Word) : dist v a ≤ 1 ↔ v = a ∨ ∃ i : Fin 16, v = flip a i := by
  constructor
  · intro h
    rw [dist_eq_card_ne] at h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · left
      rw [← dist_eq_zero_iff, dist_eq_card_ne]
      exact h0
    · right
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      refine ⟨i, ?_⟩
      funext j
      simp only [flip]
      by_cases hji : j = i
      · subst hji
        have hmem : j ∈ Finset.univ.filter (fun k : Fin 16 => v k ≠ a k) := by
          rw [hi]; exact Finset.mem_singleton_self j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases hv : v j <;> cases ha : a j <;> simp_all
      · have hnot : j ∉ Finset.univ.filter (fun k : Fin 16 => v k ≠ a k) := by
          rw [hi]; simp [hji]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        simp [hji, hnot]
  · rintro (rfl | ⟨i, rfl⟩)
    · simp [dist_self]
    · simp [dist_flip_self]

def ball (a : Word) : Finset Word := insert a (Finset.univ.image (flip a))

lemma mem_ball_iff (a v : Word) : v ∈ ball a ↔ dist v a ≤ 1 := by
  simp only [ball, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, dist_le_one_iff]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩

lemma card_ball (a : Word) : (ball a).card = 17 := by
  rw [ball, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (flip_inj a)]
  · simp
  · intro ha
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
    obtain ⟨i, hi⟩ := ha
    exact flip_ne_self a i hi

lemma ball_disjoint_of_two_lt_dist (a b : Word) (h : 2 < dist a b) :
    Disjoint (ball a) (ball b) := by
  rw [Finset.disjoint_left]
  intro v hva hvb
  rw [mem_ball_iff] at hva hvb
  have htri := dist_triangle a v b
  rw [dist_comm a v] at htri
  omega

lemma card_ball_inter_le_two (a b : Word) (hab : dist a b = 2) :
    (ball a ∩ ball b).card ≤ 2 := by
  let D : Finset (Fin 16) := Finset.univ.filter fun i : Fin 16 => a i ≠ b i
  have hD : D.card = 2 := by
    rw [← dist_eq_card_ne]
    exact hab
  have hsub : ball a ∩ ball b ⊆ D.image (flip a) := by
    intro v hv
    simp only [Finset.mem_inter, mem_ball_iff] at hv
    rcases (dist_le_one_iff v a).mp hv.1 with rfl | ⟨i, rfl⟩
    · omega
    · refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra heq
      have hi_not : i ∉ D := by
        simp [D, heq]
      have hcard : (insert i D).card ≤ dist (flip a i) b := by
        rw [dist_eq_card_ne]
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_insert, D, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hj with rfl | hne
        · simp [flip, heq]
        · have hji : j ≠ i := fun h => hi_not (h ▸ by simp [D, hne])
          simpa [flip, hji] using hne
      rw [Finset.card_insert_of_notMem hi_not, hD] at hcard
      omega
  calc (ball a ∩ ball b).card ≤ (D.image (flip a)).card := Finset.card_le_card hsub
    _ ≤ D.card := Finset.card_image_le
    _ = 2 := hD

def U (a : Word) : Finset Word :=
  Finset.univ.biUnion fun k : Fin 16 => ball (rot k.val a)

lemma mem_U_iff (a v : Word) : v ∈ U a ↔ ∃ k : Fin 16, dist v (rot k.val a) ≤ 1 := by
  simp [U, mem_ball_iff]

lemma mem_U_of_dist_le_one (a v : Word) (h : dist v a ≤ 1) : v ∈ U a := by
  rw [mem_U_iff]
  exact ⟨0, by simpa [rot_zero] using h⟩

lemma rot_mem_U {a v : Word} (k : ℕ) (hv : v ∈ U a) : rot k v ∈ U a := by
  rw [mem_U_iff] at hv ⊢
  obtain ⟨j, hj⟩ := hv
  refine ⟨⟨(k + j.val) % 16, Nat.mod_lt _ (by omega)⟩, ?_⟩
  rw [rot_mod, ← rot_add, dist_rot]
  exact hj

lemma U_rot (k : ℕ) (a : Word) : U (rot k a) = U a := by
  ext v
  simp only [mem_U_iff]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨⟨(j.val + k) % 16, Nat.mod_lt _ (by omega)⟩, ?_⟩
    rwa [rot_mod, ← rot_add]
  · rintro ⟨j, hj⟩
    refine ⟨⟨(j.val + (16 - k % 16)) % 16, Nat.mod_lt _ (by omega)⟩, ?_⟩
    rw [rot_add, ← rot_mod]
    have hmod : ((j.val + (16 - k % 16)) % 16 + k) % 16 = j.val := by
      have hjlt := j.isLt
      omega
    rwa [hmod]

lemma U_disjoint (a b : Word) (h : 2 < circDist (by omega) a b) : Disjoint (U a) (U b) := by
  rw [Finset.disjoint_left]
  intro v hva hvb
  rw [mem_U_iff] at hva hvb
  obtain ⟨k₁, hk₁⟩ := hva
  obtain ⟨k₂, hk₂⟩ := hvb
  have htri : dist (rot k₁.val a) (rot k₂.val b) ≤ 2 := by
    have := dist_triangle (rot k₁.val a) v (rot k₂.val b)
    rw [dist_comm (rot k₁.val a) v] at this
    omega
  let k' : Fin 16 := ⟨(16 - k₁.val + k₂.val) % 16, Nat.mod_lt _ (by omega)⟩
  have hrot : dist a (rot k'.val b) ≤ 2 := by
    have h1 := dist_rot (16 - k₁.val) (rot k₁.val a) (rot k₂.val b)
    rw [rot_add, Nat.sub_add_cancel (le_of_lt k₁.isLt), rot_sixteen, rot_add, ← rot_mod] at h1
    rw [← h1] at htri
    exact htri
  have hle : circDist (by omega) a b ≤ dist a (rot k'.val b) := by
    unfold circDist dist
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨k', Finset.mem_univ _, rfl⟩)
  omega

def comp (a : Word) : Word := fun i => !a i

lemma comp_invol (a : Word) : comp (comp a) = a := by
  funext i
  simp [comp]

lemma comp_inj : Function.Injective comp :=
  Function.LeftInverse.injective comp_invol

lemma dist_comp (a b : Word) : dist (comp a) (comp b) = dist a b := by
  rw [dist_eq_card_ne, dist_eq_card_ne]
  congr 1
  ext i
  simp [comp]

lemma rot_comp (k : ℕ) (a : Word) : rot k (comp a) = comp (rot k a) := by
  funext i
  simp [rot, comp]

lemma U_comp (a : Word) : U (comp a) = (U a).image comp := by
  ext v
  simp only [mem_U_iff, Finset.mem_image]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨comp v, ⟨k, ?_⟩, comp_invol v⟩
    rw [← dist_comp, comp_invol, ← rot_comp]
    exact hk
  · rintro ⟨u, ⟨k, hk⟩, rfl⟩
    refine ⟨k, ?_⟩
    rw [rot_comp, dist_comp]
    exact hk

def perm (m : ℕ) (a : Word) : Word :=
  fun i => a ⟨(m * i.val) % 16, Nat.mod_lt _ (by omega)⟩

lemma perm_mul (m₁ m₂ : ℕ) (a : Word) : perm m₁ (perm m₂ a) = perm (m₂ * m₁) a := by
  funext i
  simp only [perm]
  congr 1
  ext
  simp only [Nat.mul_mod_mod, mul_assoc]

lemma perm_one (a : Word) : perm 1 a = a := by
  funext i
  simp only [perm, one_mul, Nat.mod_eq_of_lt i.isLt]

lemma perm_mod (m : ℕ) (a : Word) : perm (m % 16) a = perm m a := by
  funext i
  simp only [perm]
  congr 1
  ext
  simp only [Nat.mod_mul_mod]

lemma odd_pow_four_mod (m : ℕ) (hm : m % 2 = 1) : m ^ 4 % 16 = 1 := by
  have h1 : m ^ 4 % 16 = (m % 16) ^ 4 % 16 := by
    simp [Nat.pow_mod]
  rw [h1]
  have hr : m % 16 < 16 := Nat.mod_lt _ (by omega)
  have hro : (m % 16) % 2 = 1 := by omega
  generalize m % 16 = r at hr hro
  interval_cases r <;> omega

lemma perm_inv (m : ℕ) (hm : m % 2 = 1) (a : Word) : perm (m ^ 3) (perm m a) = a := by
  rw [perm_mul, ← perm_mod]
  have h4 : m * m ^ 3 = m ^ 4 := by ring
  rw [h4, odd_pow_four_mod m hm, perm_one]

lemma perm_inv' (m : ℕ) (hm : m % 2 = 1) (a : Word) : perm m (perm (m ^ 3) a) = a := by
  rw [perm_mul, ← perm_mod]
  have h4 : m ^ 3 * m = m ^ 4 := by ring
  rw [h4, odd_pow_four_mod m hm, perm_one]

lemma perm_inj (m : ℕ) (hm : m % 2 = 1) : Function.Injective (perm m) :=
  Function.LeftInverse.injective (perm_inv m hm)

def mulEquiv (m : ℕ) (hm : m % 2 = 1) : Fin 16 ≃ Fin 16 where
  toFun i := ⟨(m * i.val) % 16, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(m ^ 3 * i.val) % 16, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    ext
    dsimp
    rw [Nat.mul_mod_mod, ← mul_assoc]
    have h4 : m ^ 3 * m = m ^ 4 := by ring
    rw [h4, Nat.mul_mod, odd_pow_four_mod m hm, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    dsimp
    rw [Nat.mul_mod_mod, ← mul_assoc]
    have h4 : m * m ^ 3 = m ^ 4 := by ring
    rw [h4, Nat.mul_mod, odd_pow_four_mod m hm, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]

lemma dist_perm (m : ℕ) (hm : m % 2 = 1) (a b : Word) :
    dist (perm m a) (perm m b) = dist a b := by
  rw [dist_eq_card_ne, dist_eq_card_ne]
  refine Finset.card_bij (fun i _ => mulEquiv m hm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact (mulEquiv m hm).injective h
  · intro j hj
    refine ⟨(mulEquiv m hm).symm j, ?_, (mulEquiv m hm).apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    change a (mulEquiv m hm ((mulEquiv m hm).symm j)) ≠ b (mulEquiv m hm ((mulEquiv m hm).symm j))
    rwa [(mulEquiv m hm).apply_symm_apply]

lemma rot_perm (m k : ℕ) (a : Word) : rot k (perm m a) = perm m (rot (m * k) a) := by
  funext i
  simp only [rot, perm]
  congr 1
  ext
  dsimp
  rw [Nat.mul_mod_mod, mul_add, ← Nat.mod_add_mod (m * i.val) 16 (m * k)]

lemma U_perm (m : ℕ) (hm : m % 2 = 1) (a : Word) :
    U (perm m a) = (U a).image (perm m) := by
  ext v
  simp only [mem_U_iff, Finset.mem_image]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨perm (m ^ 3) v, ⟨⟨(m * k.val) % 16, Nat.mod_lt _ (by omega)⟩, ?_⟩, perm_inv' m hm v⟩
    rw [rot_mod, ← dist_perm m hm, perm_inv' m hm, ← rot_perm]
    exact hk
  · rintro ⟨u, ⟨k, hk⟩, rfl⟩
    refine ⟨⟨(m ^ 3 * k.val) % 16, Nat.mod_lt _ (by omega)⟩, ?_⟩
    rw [rot_perm, dist_perm m hm, ← rot_mod (m * ((m ^ 3 * k.val) % 16))]
    have hmod : (m * ((m ^ 3 * k.val) % 16)) % 16 = k.val := by
      rw [Nat.mul_mod_mod, ← mul_assoc]
      have h4 : m * m ^ 3 = m ^ 4 := by ring
      rw [h4, Nat.mul_mod, odd_pow_four_mod m hm, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt k.isLt]
    rwa [hmod]

def oddU (u : Fin 4) : ℕ := 2 * u.val + 1

def oddR : Fin 4 → ℕ
  | 0 => 4
  | 1 => 7
  | 2 => 9
  | 3 => 12

def oddRunWord (u : Fin 4) (r : Fin 4) (s : Fin 16) : Word :=
  fun i => decide ((oddU u * i.val + s.val) % 16 < oddR r)

def OddRuns : Finset Word :=
  Finset.univ.image fun p : Fin 4 × Fin 4 × Fin 16 => oddRunWord p.1 p.2.1 p.2.2

def evenU (u : Fin 2) : ℕ := 2 * u.val + 1

def evenRunWord (u : Fin 2) (b : Bool) (p : Fin 2) (s : Fin 8) : Word :=
  fun i => if i.val % 2 = p.val then b else decide ((evenU u * (i.val / 2) + s.val) % 8 < 4)

def EvenRuns : Finset Word :=
  Finset.univ.image fun q : Fin 2 × Bool × Fin 2 × Fin 8 => evenRunWord q.1 q.2.1 q.2.2.1 q.2.2.2

lemma card_OddRuns_le : OddRuns.card ≤ 256 := by
  calc OddRuns.card ≤ (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 16)).card := Finset.card_image_le
    _ = 256 := by simp

lemma card_EvenRuns_le : EvenRuns.card ≤ 64 := by
  calc EvenRuns.card ≤ (Finset.univ : Finset (Fin 2 × Bool × Fin 2 × Fin 8)).card :=
        Finset.card_image_le
    _ = 64 := by simp

lemma rot_oddRunWord (k : ℕ) (u r : Fin 4) (s : Fin 16) :
    rot k (oddRunWord u r s) = oddRunWord u r ⟨(oddU u * k + s.val) % 16, Nat.mod_lt _ (by omega)⟩ := by
  funext i
  simp only [rot, oddRunWord]
  congr 1
  have h : (oddU u * ((i.val + k) % 16) + s.val) % 16 =
      (oddU u * i.val + (oddU u * k + s.val) % 16) % 16 := by
    rw [Nat.add_mod_mod, ← add_assoc, ← mul_add, Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]
  rw [h]

lemma oddRuns_rot (k : ℕ) {v : Word} (hv : v ∈ OddRuns) : rot k v ∈ OddRuns := by
  simp only [OddRuns, Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
  obtain ⟨⟨u, r, s⟩, rfl⟩ := hv
  exact ⟨⟨u, r, ⟨(oddU u * k + s.val) % 16, Nat.mod_lt _ (by omega)⟩⟩, (rot_oddRunWord k u r s).symm⟩

lemma comp_oddRunWord (u r : Fin 4) (s : Fin 16) :
    comp (oddRunWord u r s) =
      oddRunWord u ⟨3 - r.val, by omega⟩ ⟨(s.val + (16 - oddR r)) % 16, Nat.mod_lt _ (by omega)⟩ := by
  funext i
  simp only [comp, oddRunWord]
  have hr : oddR ⟨3 - r.val, by omega⟩ = 16 - oddR r ∧ oddR r < 16 := by
    fin_cases r <;> decide
  rw [hr.1]
  have hmod : (oddU u * i.val + (s.val + (16 - oddR r)) % 16) % 16 =
      ((oddU u * i.val + s.val) % 16 + (16 - oddR r)) % 16 := by
    rw [Nat.add_mod_mod, ← add_assoc, Nat.mod_add_mod]
  rw [hmod]
  have hx : (oddU u * i.val + s.val) % 16 < 16 := Nat.mod_lt _ (by omega)
  have hlt : oddR r < 16 := hr.2
  generalize (oddU u * i.val + s.val) % 16 = x at hx
  by_cases hxr : x < oddR r
  · have h1 : ¬ (x + (16 - oddR r)) % 16 < 16 - oddR r := by omega
    simp [hxr, h1]
  · have h1 : (x + (16 - oddR r)) % 16 < 16 - oddR r := by omega
    simp [hxr, h1]

lemma oddRuns_comp {v : Word} : comp v ∈ OddRuns ↔ v ∈ OddRuns := by
  have fwd : ∀ w, w ∈ OddRuns → comp w ∈ OddRuns := by
    intro w hw
    simp only [OddRuns, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨⟨u, r, s⟩, rfl⟩ := hw
    exact ⟨⟨u, ⟨3 - r.val, by omega⟩, ⟨(s.val + (16 - oddR r)) % 16, Nat.mod_lt _ (by omega)⟩⟩,
      (comp_oddRunWord u r s).symm⟩
  exact ⟨fun h => by simpa [comp_invol] using fwd _ h, fwd v⟩

lemma perm_oddRunWord (m : ℕ) (hm : m % 2 = 1) (u r : Fin 4) (s : Fin 16) :
    perm m (oddRunWord u r s) ∈ OddRuns := by
  let c := (oddU u * m) % 16
  have hc_lt : c < 16 := Nat.mod_lt _ (by omega)
  have hc_odd : c % 2 = 1 := by
    have hmod2 : (oddU u * m) % 16 % 2 = (oddU u * m) % 2 := by omega
    have hu : oddU u % 2 = 1 := by simp [oddU]
    dsimp only [c]
    rw [hmod2, Nat.mul_mod, hu, hm]
  simp only [OddRuns, Finset.mem_image, Finset.mem_univ, true_and]
  by_cases h8 : c < 8
  · refine ⟨(⟨c / 2, by omega⟩, r, s), ?_⟩
    funext i
    simp only [perm, oddRunWord, decide_eq_decide]
    have hcu : oddU ⟨c / 2, by omega⟩ = c := by simp only [oddU]; omega
    rw [hcu]
    have h1 : (c * i.val + s.val) % 16 = (oddU u * ((m * i.val) % 16) + s.val) % 16 := by
      dsimp only [c]
      rw [Nat.add_mod, Nat.mod_mul_mod, mul_assoc, ← Nat.mul_mod_mod (oddU u), ← Nat.add_mod]
    rw [h1]
  · let c' := 16 - c
    have hc'_lt : c' < 8 := by omega
    have hc'_odd : c' % 2 = 1 := by omega
    have hr_pos : 1 ≤ oddR r ∧ oddR r < 16 := by fin_cases r <;> decide
    let s' : Fin 16 := ⟨(16 + oddR r - 1 - s.val) % 16, Nat.mod_lt _ (by omega)⟩
    refine ⟨(⟨c' / 2, by omega⟩, r, s'), ?_⟩
    funext i
    simp only [perm, oddRunWord, decide_eq_decide]
    have hcu : oddU ⟨c' / 2, by omega⟩ = c' := by simp only [oddU]; omega
    rw [hcu]
    let x := (oddU u * ((m * i.val) % 16) + s.val) % 16
    have hx : x < 16 := Nat.mod_lt _ (by omega)
    have hsum : (c' * i.val + s'.val + x) % 16 = oddR r - 1 := by
      have hx2 : x = (c * i.val + s.val) % 16 := by
        dsimp only [x, c]
        rw [Nat.add_mod, Nat.mul_mod_mod, ← mul_assoc, ← Nat.mod_mul_mod (oddU u * m), ← Nat.add_mod]
      rw [hx2]
      dsimp only [s']
      have hs : s.val < 16 := s.isLt
      have hcc' : c' + c = 16 := by omega
      have h1 : (c' * i.val + (16 + oddR r - 1 - s.val) % 16 + (c * i.val + s.val) % 16) % 16 =
          (c' * i.val + (16 + oddR r - 1 - s.val) + (c * i.val + s.val)) % 16 := by
        omega
      rw [h1]
      have h2 : c' * i.val + (16 + oddR r - 1 - s.val) + (c * i.val + s.val) =
          (c' + c) * i.val + 16 + (oddR r - 1) := by
        have := Nat.add_mul c' c i.val
        omega
      rw [h2, hcc']
      omega
    change (c' * i.val + s'.val) % 16 < oddR r ↔ x < oddR r
    have hy : (c' * i.val + s'.val) % 16 < 16 := Nat.mod_lt _ (by omega)
    have hsum' : ((c' * i.val + s'.val) % 16 + x) % 16 = oddR r - 1 := by
      rwa [Nat.mod_add_mod]
    generalize (c' * i.val + s'.val) % 16 = y at hy hsum'
    omega

lemma oddRuns_perm (m : ℕ) (hm : m % 2 = 1) {v : Word} : perm m v ∈ OddRuns ↔ v ∈ OddRuns := by
  have fwd : ∀ k, k % 2 = 1 → ∀ w, w ∈ OddRuns → perm k w ∈ OddRuns := by
    intro k hk w hw
    simp only [OddRuns, Finset.mem_image, Finset.mem_univ, true_and] at hw
    obtain ⟨⟨u, r, s⟩, rfl⟩ := hw
    exact perm_oddRunWord k hk u r s
  refine ⟨fun h => ?_, fwd m hm v⟩
  have hm3 : m ^ 3 % 2 = 1 := by
    rw [Nat.pow_mod, hm]
  simpa [perm_inv m hm] using fwd (m ^ 3) hm3 (perm m v) h

lemma rot_one_evenRunWord (u : Fin 2) (b : Bool) (p : Fin 2) (s : Fin 8) :
    rot 1 (evenRunWord u b p s) =
      evenRunWord u b ⟨1 - p.val, by omega⟩
        (if p.val = 0 then s else ⟨(s.val + evenU u) % 8, Nat.mod_lt _ (by omega)⟩) := by
  funext i
  simp only [rot, evenRunWord]
  have hi := i.isLt
  have hp := p.isLt
  by_cases hpar : i.val % 2 = 1 - p.val
  · have hpar' : (i.val + 1) % 16 % 2 = p.val := by omega
    simp [hpar, hpar']
  · have hpar' : (i.val + 1) % 16 % 2 ≠ p.val := by omega
    simp only [hpar, hpar', ↓reduceIte]
    split_ifs with hp0
    · have hie : i.val % 2 = 0 := by omega
      have hdiv : (i.val + 1) % 16 / 2 = i.val / 2 := by omega
      rw [hdiv]
    · have hio : i.val % 2 = 1 := by omega
      have hdiv : (i.val + 1) % 16 / 2 = (i.val / 2 + 1) % 8 := by omega
      rw [hdiv]
      congr 1
      have h1 : (evenU u * ((i.val / 2 + 1) % 8) + s.val) % 8 =
          (evenU u * (i.val / 2) + (s.val + evenU u) % 8) % 8 := by
        rw [Nat.add_mod_mod, Nat.add_mod, Nat.mul_mod_mod, mul_add, mul_one, ← Nat.add_mod]
        ring_nf
      rw [h1]

lemma evenRuns_rot (k : ℕ) {v : Word} (hv : v ∈ EvenRuns) : rot k v ∈ EvenRuns := by
  induction k with
  | zero => rwa [rot_zero]
  | succ k ih =>
    rw [show k + 1 = 1 + k by omega, ← rot_add]
    simp only [EvenRuns, Finset.mem_image, Finset.mem_univ, true_and] at ih ⊢
    obtain ⟨⟨u, b, p, s⟩, hs⟩ := ih
    dsimp only at hs
    rw [← hs, rot_one_evenRunWord]
    exact ⟨(u, b, ⟨1 - p.val, by omega⟩,
      if p.val = 0 then s else ⟨(s.val + evenU u) % 8, Nat.mod_lt _ (by omega)⟩), rfl⟩

lemma comp_evenRunWord (u : Fin 2) (b : Bool) (p : Fin 2) (s : Fin 8) :
    comp (evenRunWord u b p s) =
      evenRunWord u (!b) p ⟨(s.val + 4) % 8, Nat.mod_lt _ (by omega)⟩ := by
  funext i
  simp only [comp, evenRunWord]
  split_ifs
  · rfl
  · have h1 : (evenU u * (i.val / 2) + (s.val + 4) % 8) % 8 =
        ((evenU u * (i.val / 2) + s.val) % 8 + 4) % 8 := by
      rw [Nat.add_mod_mod, ← add_assoc, Nat.mod_add_mod]
    rw [h1]
    have hx : (evenU u * (i.val / 2) + s.val) % 8 < 8 := Nat.mod_lt _ (by omega)
    generalize (evenU u * (i.val / 2) + s.val) % 8 = x at hx
    by_cases h4 : x < 4
    · have h4' : ¬ (x + 4) % 8 < 4 := by omega
      simp [h4, h4']
    · have h4' : (x + 4) % 8 < 4 := by omega
      simp [h4, h4']

lemma evenRuns_comp {v : Word} : comp v ∈ EvenRuns ↔ v ∈ EvenRuns := by
  have fwd : ∀ w, w ∈ EvenRuns → comp w ∈ EvenRuns := by
    intro w hw
    simp only [EvenRuns, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨⟨u, b, p, s⟩, rfl⟩ := hw
    exact ⟨(u, !b, p, ⟨(s.val + 4) % 8, Nat.mod_lt _ (by omega)⟩), (comp_evenRunWord u b p s).symm⟩
  exact ⟨fun h => by simpa [comp_invol] using fwd _ h, fwd v⟩

lemma perm_evenRunWord (m : ℕ) (hm : m % 2 = 1) (u : Fin 2) (b : Bool) (p : Fin 2) (s : Fin 8) :
    perm m (evenRunWord u b p s) ∈ EvenRuns := by
  let c := (evenU u * m) % 8
  have hc_lt : c < 8 := Nat.mod_lt _ (by omega)
  have hc_odd : c % 2 = 1 := by
    have hmod2 : (evenU u * m) % 8 % 2 = (evenU u * m) % 2 := by omega
    have hu : evenU u % 2 = 1 := by simp [evenU]
    dsimp only [c]
    rw [hmod2, Nat.mul_mod, hu, hm]
  let shift := if p.val = 0 then (evenU u * (m / 2) + s.val) % 8 else s.val
  have hshift_lt : shift < 8 := by
    dsimp [shift]
    split_ifs
    · exact Nat.mod_lt _ (by omega)
    · exact s.isLt
  have hbase : ∀ i : Fin 16, i.val % 2 ≠ p.val →
      (evenU u * ((m * i.val) % 16 / 2) + s.val) % 8 = (c * (i.val / 2) + shift) % 8 := by
    intro i hi
    have hp := p.isLt
    have hdiv : (m * i.val) % 16 / 2 =
        if p.val = 0 then (m * (i.val / 2) + m / 2) % 8 else (m * (i.val / 2)) % 8 := by
      have hm2 : m = 2 * (m / 2) + 1 := by omega
      split_ifs with hp0
      · have hio : i.val = 2 * (i.val / 2) + 1 := by omega
        have hmul : m * i.val = 2 * (m * (i.val / 2) + m / 2) + 1 := by nlinarith
        rw [hmul]; omega
      · have hie : i.val = 2 * (i.val / 2) := by omega
        have hmul : m * i.val = 2 * (m * (i.val / 2)) := by nlinarith
        rw [hmul]; omega
    rw [hdiv]
    dsimp [c, shift]
    split_ifs with hp0
    · rw [Nat.add_mod, Nat.mul_mod_mod, mul_add, ← Nat.add_mod]
      rw [Nat.add_mod_mod, add_assoc, Nat.add_mod, ← mul_assoc, ← Nat.mod_mul_mod (evenU u * m),
        ← Nat.add_mod]
    · rw [Nat.add_mod, Nat.mul_mod_mod, ← mul_assoc, ← Nat.mod_mul_mod (evenU u * m), ← Nat.add_mod]
  simp only [EvenRuns, Finset.mem_image, Finset.mem_univ, true_and]
  by_cases h4 : c < 4
  · refine ⟨(⟨c / 2, by omega⟩, b, p, ⟨shift, hshift_lt⟩), ?_⟩
    funext i
    simp only [perm, evenRunWord]
    have hpar : (m * i.val) % 16 % 2 = i.val % 2 := by
      have : (m * i.val) % 16 % 2 = (m * i.val) % 2 := by omega
      rw [this, Nat.mul_mod, hm, one_mul, Nat.mod_mod]
    rw [hpar]
    split_ifs with hpi
    · rfl
    · simp only [decide_eq_decide]
      have hcu : evenU ⟨c / 2, by omega⟩ = c := by simp only [evenU]; omega
      rw [hcu, hbase i hpi]
  · let c' := 8 - c
    let s' : Fin 8 := ⟨(11 - shift) % 8, Nat.mod_lt _ (by omega)⟩
    refine ⟨(⟨c' / 2, by omega⟩, b, p, s'), ?_⟩
    funext i
    simp only [perm, evenRunWord]
    have hpar : (m * i.val) % 16 % 2 = i.val % 2 := by
      have : (m * i.val) % 16 % 2 = (m * i.val) % 2 := by omega
      rw [this, Nat.mul_mod, hm, one_mul, Nat.mod_mod]
    rw [hpar]
    split_ifs with hpi
    · rfl
    · simp only [decide_eq_decide]
      have hcu : evenU ⟨c' / 2, by omega⟩ = c' := by simp only [evenU]; omega
      rw [hcu, hbase i hpi]
      let x := (c * (i.val / 2) + shift) % 8
      have hx : x < 8 := Nat.mod_lt _ (by omega)
      have hsum : ((c' * (i.val / 2) + s'.val) % 8 + x) % 8 = 3 := by
        rw [Nat.mod_add_mod]
        dsimp only [x, s']
        have hcc' : c' + c = 8 := by omega
        have h2 : c' * (i.val / 2) + (11 - shift) + (c * (i.val / 2) + shift) =
            (c' + c) * (i.val / 2) + 11 := by
          have := Nat.add_mul c' c (i.val / 2)
          omega
        have h1 : (c' * (i.val / 2) + (11 - shift) % 8 + (c * (i.val / 2) + shift) % 8) % 8 =
            (c' * (i.val / 2) + (11 - shift) + (c * (i.val / 2) + shift)) % 8 := by
          omega
        rw [h1, h2, hcc']
        omega
      have hy : (c' * (i.val / 2) + s'.val) % 8 < 8 := Nat.mod_lt _ (by omega)
      change (c' * (i.val / 2) + s'.val) % 8 < 4 ↔ x < 4
      generalize (c' * (i.val / 2) + s'.val) % 8 = y at hy hsum
      omega

lemma evenRuns_perm (m : ℕ) (hm : m % 2 = 1) {v : Word} : perm m v ∈ EvenRuns ↔ v ∈ EvenRuns := by
  have fwd : ∀ k, k % 2 = 1 → ∀ w, w ∈ EvenRuns → perm k w ∈ EvenRuns := by
    intro k hk w hw
    simp only [EvenRuns, Finset.mem_image, Finset.mem_univ, true_and] at hw
    obtain ⟨⟨u, b, p, s⟩, rfl⟩ := hw
    exact perm_evenRunWord k hk u b p s
  refine ⟨fun h => ?_, fwd m hm v⟩
  have hm3 : m ^ 3 % 2 = 1 := by rw [Nat.pow_mod, hm]
  simpa [perm_inv m hm] using fwd (m ^ 3) hm3 (perm m v) h

def bonus (v : Word) : ℕ :=
  (if dist v (rot 8 v) ≤ 2 then 1 else 0)
  + (if rot 1 v = v then 136 else 0)
  + (if rot 2 v = v then 68 else 0)
  + (if rot 4 v = v then 34 else 0)
  + (if v ∈ OddRuns then 2 else 0)
  + (if v ∈ EvenRuns then 2 else 0)

def w (v : Word) : ℕ := 1 + bonus v

lemma w_comp (v : Word) : w (comp v) = w v := by
  unfold w bonus
  have h8 : dist (comp v) (rot 8 (comp v)) = dist v (rot 8 v) := by
    rw [rot_comp, dist_comp]
  have h1 : rot 1 (comp v) = comp v ↔ rot 1 v = v := by
    rw [rot_comp]; exact comp_inj.eq_iff
  have h2 : rot 2 (comp v) = comp v ↔ rot 2 v = v := by
    rw [rot_comp]; exact comp_inj.eq_iff
  have h4 : rot 4 (comp v) = comp v ↔ rot 4 v = v := by
    rw [rot_comp]; exact comp_inj.eq_iff
  simp only [h8, h1, h2, h4, oddRuns_comp, evenRuns_comp]

lemma rot_eq_self_of_dvd {a : Word} {k : ℕ} (hk : rot k a = a) (m : ℕ) :
    rot (m * k) a = a := by
  induction m with
  | zero => simp [rot_zero]
  | succ m ih => rw [Nat.succ_mul, ← rot_add, hk, ih]

lemma rot_eq_self_perm (m k : ℕ) (hm : m % 2 = 1) (v : Word) :
    rot k (perm m v) = perm m v ↔ rot k v = v := by
  have fwd : ∀ n, ∀ x, rot k x = x → rot k (perm n x) = perm n x := by
    intro n x hx
    rw [rot_perm, rot_eq_self_of_dvd hx n]
  refine ⟨fun h => ?_, fwd m v⟩
  have h' := fwd (m ^ 3) (perm m v) h
  simpa [perm_inv m hm] using h'

lemma w_perm (m : ℕ) (hm : m % 2 = 1) (v : Word) : w (perm m v) = w v := by
  unfold w bonus
  have h8 : dist (perm m v) (rot 8 (perm m v)) = dist v (rot 8 v) := by
    rw [rot_perm, dist_perm m hm, ← rot_mod (m * 8)]
    have : (m * 8) % 16 = 8 := by omega
    rw [this]
  have h1 := rot_eq_self_perm m 1 hm v
  have h2 := rot_eq_self_perm m 2 hm v
  have h4 := rot_eq_self_perm m 4 hm v
  simp only [h8, h1, h2, h4, oddRuns_perm m hm, evenRuns_perm m hm]

lemma sum_U_rot (k : ℕ) (a : Word) : ∑ v ∈ U (rot k a), w v = ∑ v ∈ U a, w v := by
  rw [U_rot]

lemma sum_U_comp (a : Word) : ∑ v ∈ U (comp a), w v = ∑ v ∈ U a, w v := by
  rw [U_comp, Finset.sum_image (fun _ _ _ _ h => comp_inj h)]
  exact Finset.sum_congr rfl fun v _ => w_comp v

lemma sum_U_perm (m : ℕ) (hm : m % 2 = 1) (a : Word) :
    ∑ v ∈ U (perm m a), w v = ∑ v ∈ U a, w v := by
  rw [U_perm m hm, Finset.sum_image (fun _ _ _ _ h => perm_inj m hm h)]
  exact Finset.sum_congr rfl fun v _ => w_perm m hm v

lemma card_fin_bool (n : ℕ) : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

lemma sum_const_fin_bool (n c : ℕ) : (∑ _v : Fin n → Bool, c) = 2 ^ n * c := by
  rw [Finset.sum_const, smul_eq_mul, card_fin_bool]

lemma card_d8_dom (n : ℕ) :
    (Finset.univ : Finset ((Fin n → Bool) × Option (Fin n))).card = 2 ^ n * (n + 1) := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    Fintype.card_bool, Fintype.card_fin]

lemma card_d8_le (Uall : Finset Word) :
    (Uall.filter fun v : Word => dist v (rot 8 v) ≤ 2).card ≤ 2304 := by
  let mk : (Fin 8 → Bool) × Option (Fin 8) → Word := fun p i =>
    match p.2 with
    | none => p.1 ⟨i.val % 8, Nat.mod_lt _ (by omega)⟩
    | some j => if i.val = j.val + 8 then !p.1 j else p.1 ⟨i.val % 8, Nat.mod_lt _ (by omega)⟩
  have hsub : (Uall.filter fun v : Word => dist v (rot 8 v) ≤ 2) ⊆ Finset.univ.image mk := by
    intro v hv
    simp only [Finset.mem_filter] at hv
    have hv := hv.2
    let u : Fin 8 → Bool := fun j => v ⟨j.val, by omega⟩
    let D : Finset (Fin 8) := Finset.univ.filter fun j : Fin 8 => v ⟨j.val, by omega⟩ ≠ v ⟨j.val + 8, by omega⟩
    have h2D : 2 * D.card ≤ dist v (rot 8 v) := by
      rw [dist_eq_card_ne]
      let f0 : Fin 8 → Fin 16 := fun j => ⟨j.val, by omega⟩
      let f1 : Fin 8 → Fin 16 := fun j => ⟨j.val + 8, by omega⟩
      have hdisj : Disjoint (D.image f0) (D.image f1) := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        simp only [Finset.mem_image] at hx0 hx1
        obtain ⟨j0, _, rfl⟩ := hx0
        obtain ⟨j1, _, h1⟩ := hx1
        have := congrArg Fin.val h1
        dsimp [f0, f1] at this
        omega
      have hsubD : D.image f0 ∪ D.image f1 ⊆ Finset.univ.filter fun i : Fin 16 => v i ≠ rot 8 v i := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simpa [rot, f0, Nat.mod_eq_of_lt (show j.val + 8 < 16 by omega)] using hj
        · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hmod : (j.val + 8 + 8) % 16 = j.val := by omega
          simpa [rot, f1, hmod] using hj.symm
      have hc0 : (D.image f0).card = D.card :=
        Finset.card_image_of_injective _ fun j₁ j₂ h => Fin.ext (by simpa [f0] using congrArg Fin.val h)
      have hc1 : (D.image f1).card = D.card :=
        Finset.card_image_of_injective _ fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp [f1] at this; omega)
      calc 2 * D.card = (D.image f0).card + (D.image f1).card := by omega
        _ = (D.image f0 ∪ D.image f1).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ _ := Finset.card_le_card hsubD
    have hD1 : D.card ≤ 1 := by omega
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hD1 with h0 | h1
    · refine ⟨(u, none), ?_⟩
      funext i
      simp only [mk, u]
      have hnot : ⟨i.val % 8, Nat.mod_lt _ (by omega)⟩ ∉ D := by
        rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty _
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      by_cases hi8 : i.val < 8
      · have : i.val % 8 = i.val := Nat.mod_eq_of_lt hi8
        congr 1; ext; exact this
      · have hmod : i.val % 8 + 8 = i.val := by omega
        rw [hnot]
        congr 1; ext; exact hmod
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
      refine ⟨(u, some j), ?_⟩
      funext i
      simp only [mk, u]
      by_cases hij : i.val = j.val + 8
      · simp only [hij, ↓reduceIte]
        have hjmem : j ∈ D := by rw [hj]; exact Finset.mem_singleton_self j
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hjmem
        have hi_eq : i = ⟨j.val + 8, by omega⟩ := Fin.ext hij
        rw [hi_eq]
        cases h1 : v ⟨j.val, by omega⟩ <;> cases h2 : v ⟨j.val + 8, by omega⟩ <;> simp_all
      · simp only [hij, ↓reduceIte]
        by_cases hi8 : i.val < 8
        · congr 1; ext; exact Nat.mod_eq_of_lt hi8
        · let j' : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by omega)⟩
          have hj'ne : j' ≠ j := by
            intro h
            have := congrArg Fin.val h
            dsimp [j'] at this
            omega
          have hj'not : j' ∉ D := by rw [hj]; simp [hj'ne]
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj'not
          rw [hj'not]
          congr 1; ext; dsimp [j']; omega
  calc (Uall.filter fun v : Word => dist v (rot 8 v) ≤ 2).card
      ≤ (Finset.univ.image mk).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((Fin 8 → Bool) × Option (Fin 8))).card := Finset.card_image_le
    _ = 2304 := by
        rw [card_d8_dom]
        rfl

lemma card_rot_eq_self_le (Uall : Finset Word) {d : ℕ} (hd : 0 < d) (hd16 : d ∣ 16) :
    (Uall.filter fun v : Word => rot d v = v).card ≤ 2 ^ d := by
  let mk : (Fin d → Bool) → Word := fun f i => f ⟨i.val % d, Nat.mod_lt _ hd⟩
  have hsub : (Uall.filter fun v : Word => rot d v = v) ⊆ Finset.univ.image mk := by
    intro v hv
    simp only [Finset.mem_filter] at hv
    have hv := hv.2
    refine Finset.mem_image.mpr ⟨fun j => v ⟨j.val, by
      have hle : d ≤ 16 := Nat.le_of_dvd (by omega) hd16
      omega⟩, Finset.mem_univ _, ?_⟩
    funext i
    simp only [mk]
    have hstep : ∀ q : ℕ, ∀ r : ℕ, (hq : q * d + r < 16) →
        v ⟨q * d + r, hq⟩ = v ⟨r, by omega⟩ := by
      intro q
      induction q with
      | zero => intro r _; simp
      | succ q ih =>
        intro r hq
        have hprev : q * d + r < 16 := by nlinarith
        have hrot := congrFun hv ⟨q * d + r, hprev⟩
        simp only [rot] at hrot
        have hmod : (q * d + r + d) % 16 = (q + 1) * d + r := by
          rw [show q * d + r + d = (q + 1) * d + r by ring]
          exact Nat.mod_eq_of_lt hq
        have heq : v ⟨(q + 1) * d + r, hq⟩ = v ⟨q * d + r, hprev⟩ := by
          simpa [hmod] using hrot
        exact heq.trans (ih r hprev)
    have hq := hstep (i.val / d) (i.val % d) (by
      have := Nat.div_add_mod i.val d
      have := i.isLt
      nlinarith)
    have hi_eq : (⟨i.val / d * d + i.val % d, by
      have := Nat.div_add_mod i.val d
      have := i.isLt
      nlinarith⟩ : Fin 16) = i := by
      ext
      have := Nat.div_add_mod i.val d
      nlinarith
    rw [hi_eq] at hq
    exact hq.symm
  calc (Uall.filter fun v : Word => rot d v = v).card
      ≤ (Finset.univ.image mk).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_image_le
    _ = 2 ^ d := card_fin_bool d

lemma sum_ite_const_on {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] (c : ℕ) :
    (∑ v ∈ s, if P v then c else 0) = (s.filter P).card * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]

lemma sum_w_lt (Uall : Finset Word) (hcard : Uall.card ≤ 65536) :
    ∑ v ∈ Uall, w v < 256 * 272 := by
  have hsplit : ∑ v ∈ Uall, w v =
      (∑ _v ∈ Uall, 1)
      + ((∑ v ∈ Uall, if dist v (rot 8 v) ≤ 2 then 1 else 0)
      + (∑ v ∈ Uall, if rot 1 v = v then 136 else 0)
      + (∑ v ∈ Uall, if rot 2 v = v then 68 else 0)
      + (∑ v ∈ Uall, if rot 4 v = v then 34 else 0)
      + (∑ v ∈ Uall, if v ∈ OddRuns then 2 else 0)
      + (∑ v ∈ Uall, if v ∈ EvenRuns then 2 else 0)) := by
    simp only [w, bonus, Finset.sum_add_distrib]
  have h0 : (∑ _v ∈ Uall, (1 : ℕ)) ≤ 65536 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    exact hcard
  have h8 : (∑ v ∈ Uall, if dist v (rot 8 v) ≤ 2 then 1 else 0) ≤ 2304 := by
    rw [sum_ite_const_on, mul_one]; exact card_d8_le Uall
  have h1 : (∑ v ∈ Uall, if rot 1 v = v then 136 else 0) ≤ 272 := by
    rw [sum_ite_const_on]
    exact Nat.mul_le_mul_right 136 (card_rot_eq_self_le Uall (d := 1) (by omega) (by decide))
  have h2 : (∑ v ∈ Uall, if rot 2 v = v then 68 else 0) ≤ 272 := by
    rw [sum_ite_const_on]
    exact Nat.mul_le_mul_right 68 (card_rot_eq_self_le Uall (d := 2) (by omega) (by decide))
  have h4 : (∑ v ∈ Uall, if rot 4 v = v then 34 else 0) ≤ 544 := by
    rw [sum_ite_const_on]
    exact Nat.mul_le_mul_right 34 (card_rot_eq_self_le Uall (d := 4) (by omega) (by decide))
  have hodd : (∑ v ∈ Uall, if v ∈ OddRuns then 2 else 0) ≤ 512 := by
    rw [sum_ite_const_on]
    have hsub : (Uall.filter fun v : Word => v ∈ OddRuns) ⊆ OddRuns := fun v hv =>
      (Finset.mem_filter.mp hv).2
    exact Nat.mul_le_mul_right 2 ((Finset.card_le_card hsub).trans card_OddRuns_le)
  have heven : (∑ v ∈ Uall, if v ∈ EvenRuns then 2 else 0) ≤ 128 := by
    rw [sum_ite_const_on]
    have hsub : (Uall.filter fun v : Word => v ∈ EvenRuns) ⊆ EvenRuns := fun v hv =>
      (Finset.mem_filter.mp hv).2
    exact Nat.mul_le_mul_right 2 ((Finset.card_le_card hsub).trans card_EvenRuns_le)
  have hle : ∑ v ∈ Uall, w v ≤ 65536 + (2304 + 272 + 272 + 544 + 512 + 128) := by
    rw [hsplit]
    exact Nat.add_le_add h0
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add h8 h1) h2) h4) hodd) heven)
  exact lt_of_le_of_lt hle (by decide)

lemma rot_eight_eq_of_rot_eq {a : Word} {h : ℕ} (hh1 : 1 ≤ h) (hh2 : h < 16)
    (hrot : rot h a = a) : rot 8 a = a := by
  have hstep : ∀ k : ℕ, rot (k * h) a = a := rot_eq_self_of_dvd hrot
  interval_cases h
  · simpa using hstep 8
  · simpa using hstep 4
  · have := hstep 8; rw [← rot_mod] at this; simpa using this
  · simpa using hstep 2
  · have := hstep 8; rw [← rot_mod] at this; simpa using this
  · have := hstep 4; rw [← rot_mod] at this; simpa using this
  · have := hstep 8; rw [← rot_mod] at this; simpa using this
  · exact hrot
  · have := hstep 8; rw [← rot_mod] at this; simpa using this
  · have := hstep 4; rw [← rot_mod] at this; simpa using this
  · have := hstep 8; rw [← rot_mod] at this; simpa using this
  · have := hstep 2; rw [← rot_mod] at this; simpa using this
  · have := hstep 8; rw [← rot_mod] at this; simpa using this
  · have := hstep 4; rw [← rot_mod] at this; simpa using this
  · have := hstep 8; rw [← rot_mod] at this; simpa using this

lemma rot_ne_of_rot_eight_ne {a : Word} (ha : rot 8 a ≠ a) {h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h < 16) : rot h a ≠ a :=
  fun hrot => ha (rot_eight_eq_of_rot_eq hh1 hh2 hrot)

lemma rot_inj_of_rot_eight_ne {a : Word} (ha : rot 8 a ≠ a) :
    Function.Injective fun k : Fin 16 => rot k.val a := by
  intro k₁ k₂ h
  dsimp only at h
  by_contra hne
  have hval : k₁.val ≠ k₂.val := fun hv => hne (Fin.ext hv)
  have hdiff : rot ((k₂.val + (16 - k₁.val)) % 16) a = a := by
    rw [rot_mod, add_comm, ← rot_add, ← h, rot_add, Nat.sub_add_cancel (le_of_lt k₁.isLt), rot_sixteen]
  have h1 : 1 ≤ (k₂.val + (16 - k₁.val)) % 16 := by omega
  have h2 : (k₂.val + (16 - k₁.val)) % 16 < 16 := Nat.mod_lt _ (by omega)
  exact rot_ne_of_rot_eight_ne ha h1 h2 hdiff

lemma sum_w_eq_card_add_bonus (a : Word) :
    ∑ v ∈ U a, w v = (U a).card + ∑ v ∈ U a, bonus v := by
  simp only [w, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]

lemma card_biUnion_offDiag_bonferroni (s : Finset (Fin 16)) (B : Fin 16 → Finset Word) :
    2 * (∑ k ∈ s, (B k).card) ≤
      2 * (s.biUnion B).card + ∑ p ∈ s.offDiag, (B p.1 ∩ B p.2).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.biUnion_insert, Finset.offDiag_insert hx]
    have hunion : (B x ∪ s.biUnion B).card + (B x ∩ s.biUnion B).card =
        (B x).card + (s.biUnion B).card := Finset.card_union_add_card_inter _ _
    have hinter : (B x ∩ s.biUnion B).card ≤ ∑ k ∈ s, (B x ∩ B k).card := by
      have heq : B x ∩ s.biUnion B = s.biUnion fun k => B x ∩ B k := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_biUnion]
        exact ⟨fun ⟨hvx, k, hk, hvk⟩ => ⟨k, hk, hvx, hvk⟩,
          fun ⟨k, hk, hvx, hvk⟩ => ⟨hvx, k, hk, hvk⟩⟩
      rw [heq]
      exact Finset.card_biUnion_le
    have hdisj1 : Disjoint s.offDiag ({x} ×ˢ s) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_offDiag, Finset.mem_product, Finset.mem_singleton] at hp1 hp2
      exact hx (hp2.1 ▸ hp1.1)
    have hdisj2 : Disjoint (s.offDiag ∪ {x} ×ˢ s) (s ×ˢ {x}) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_offDiag, Finset.mem_product, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with h1 | h1
      · exact hx (hp2.2 ▸ h1.2.1)
      · exact hx (hp2.2 ▸ h1.2)
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hsum1 : ∑ p ∈ ({x} ×ˢ s), (B p.1 ∩ B p.2).card = ∑ k ∈ s, (B x ∩ B k).card := by
      rw [Finset.sum_product, Finset.sum_singleton]
    have hsum2 : ∑ p ∈ (s ×ˢ {x}), (B p.1 ∩ B p.2).card = ∑ k ∈ s, (B x ∩ B k).card := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_singleton, Finset.inter_comm]
    rw [hsum1, hsum2]
    omega

def H2 (a : Word) : Finset (Fin 16) :=
  Finset.univ.filter fun h : Fin 16 => h.val ≠ 0 ∧ dist a (rot h.val a) ≤ 2

def count16 (P : Fin 16 → Bool) : ℕ :=
  (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) + (if P 3 then 1 else 0) +
  (if P 4 then 1 else 0) + (if P 5 then 1 else 0) + (if P 6 then 1 else 0) + (if P 7 then 1 else 0) +
  (if P 8 then 1 else 0) + (if P 9 then 1 else 0) + (if P 10 then 1 else 0) + (if P 11 then 1 else 0) +
  (if P 12 then 1 else 0) + (if P 13 then 1 else 0) + (if P 14 then 1 else 0) + (if P 15 then 1 else 0)

lemma card_filter_fin16 (P : Fin 16 → Bool) :
    (Finset.univ.filter fun i : Fin 16 => P i = true).card = count16 P := by
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

lemma weight_eq_count16 (a : Word) : weight a = count16 a := card_filter_fin16 a

lemma dist_eq_count16 (a b : Word) : dist a b = count16 (fun i => xor (a i) (b i)) :=
  card_filter_fin16 _

lemma card_H2_eq_count16 (a : Word) :
    (H2 a).card = count16 (fun h => decide (h.val ≠ 0 ∧ count16 (fun i => xor (a i) (rot h.val a i)) ≤ 2)) := by
  rw [← card_filter_fin16]
  congr 1
  ext h
  simp only [H2, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, dist_eq_count16]

lemma card_U_bonferroni (a : Word) (ha : rot 8 a ≠ a) :
    272 ≤ (U a).card + 16 * (H2 a).card := by
  have hbonf := card_biUnion_offDiag_bonferroni Finset.univ (fun k : Fin 16 => ball (rot k.val a))
  have hlhs : ∑ k : Fin 16, (ball (rot k.val a)).card = 272 := by
    simp [card_ball]
  have hrhs : ∑ p ∈ (Finset.univ : Finset (Fin 16)).offDiag,
      (ball (rot p.1.val a) ∩ ball (rot p.2.val a)).card ≤ 32 * (H2 a).card := by
    have h1 : ∀ p ∈ (Finset.univ : Finset (Fin 16)).offDiag,
        (ball (rot p.1.val a) ∩ ball (rot p.2.val a)).card ≤
          if (⟨(p.2.val + (16 - p.1.val)) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) ∈ H2 a then 2 else 0 := by
      intro p hp
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
      let h : Fin 16 := ⟨(p.2.val + (16 - p.1.val)) % 16, Nat.mod_lt _ (by omega)⟩
      have hh0 : h.val ≠ 0 := by
        have hpne : p.1.val ≠ p.2.val := fun hv => hp (Fin.ext hv)
        dsimp [h]; omega
      have hdist : dist (rot p.1.val a) (rot p.2.val a) = dist a (rot h.val a) := by
        rw [← dist_rot (16 - p.1.val), rot_add, Nat.sub_add_cancel (le_of_lt p.1.isLt),
          rot_sixteen, rot_add, ← rot_mod]
        have hcomm : 16 - p.1.val + p.2.val = p.2.val + (16 - p.1.val) := by omega
        rw [hcomm]
      change (ball (rot p.1.val a) ∩ ball (rot p.2.val a)).card ≤ if h ∈ H2 a then 2 else 0
      by_cases hmem : h ∈ H2 a
      · simp only [hmem, ↓reduceIte]
        simp only [H2, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hne0 : dist a (rot h.val a) ≠ 0 := by
          intro hz
          rw [dist_eq_zero_iff] at hz
          exact rot_ne_of_rot_eight_ne ha (by omega) h.isLt hz.symm
        have heven := dist_rot_mod_two h.val a
        have heq2 : dist (rot p.1.val a) (rot p.2.val a) = 2 := by omega
        exact card_ball_inter_le_two _ _ heq2
      · simp only [hmem, ↓reduceIte]
        simp only [H2, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hmem
        have hgt : 2 < dist (rot p.1.val a) (rot p.2.val a) := by
          rw [hdist]; exact hmem hh0
        rw [Finset.disjoint_iff_inter_eq_empty.mp (ball_disjoint_of_two_lt_dist _ _ hgt)]
        simp
    calc ∑ p ∈ (Finset.univ : Finset (Fin 16)).offDiag,
          (ball (rot p.1.val a) ∩ ball (rot p.2.val a)).card
        ≤ ∑ p ∈ (Finset.univ : Finset (Fin 16)).offDiag,
            if (⟨(p.2.val + (16 - p.1.val)) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) ∈ H2 a then 2 else 0 :=
          Finset.sum_le_sum h1
      _ = ∑ k₁ : Fin 16, ∑ k₂ ∈ Finset.univ.filter (fun k₂ : Fin 16 => k₁ ≠ k₂),
            if (⟨(k₂.val + (16 - k₁.val)) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) ∈ H2 a then 2 else 0 := by
          have hoff : (Finset.univ : Finset (Fin 16)).offDiag =
              (Finset.univ ×ˢ Finset.univ).filter fun p : Fin 16 × Fin 16 => p.1 ≠ p.2 := by
            ext p; simp [Finset.mem_offDiag]
          rw [hoff, Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_filter]
      _ = ∑ k₁ : Fin 16, ∑ h ∈ Finset.univ.filter (fun h : Fin 16 => h.val ≠ 0),
            if h ∈ H2 a then 2 else 0 := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          refine Finset.sum_bij (fun k₂ _ => ⟨(k₂.val + (16 - k₁.val)) % 16, Nat.mod_lt _ (by omega)⟩)
            ?_ ?_ ?_ ?_
          · intro k₂ hk₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₂ ⊢
            have : k₁.val ≠ k₂.val := fun hv => hk₂ (Fin.ext hv)
            omega
          · intro x hx y hy hxy
            have hval := congrArg Fin.val hxy
            dsimp at hval
            ext; omega
          · intro h hh
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
            refine ⟨⟨(h.val + k₁.val) % 16, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro heq
              have := congrArg Fin.val heq
              dsimp at this; omega
            · ext; dsimp; omega
          · intro _ _; rfl
      _ = 16 * (2 * (H2 a).card) := by
          have hinner : ∀ k₁ : Fin 16,
              (∑ h ∈ Finset.univ.filter (fun h : Fin 16 => h.val ≠ 0), if h ∈ H2 a then 2 else 0) =
                2 * (H2 a).card := by
            intro _
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
            have hfilt : (Finset.univ.filter (fun h : Fin 16 => h.val ≠ 0)).filter (fun h => h ∈ H2 a) =
                H2 a := by
              ext h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, H2]
              exact ⟨fun h' => h'.2, fun h' => ⟨h'.1, h'⟩⟩
            rw [hfilt, mul_comm]
          rw [Finset.sum_congr rfl fun k₁ _ => hinner k₁, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
      _ = 32 * (H2 a).card := by ring
  rw [hlhs] at hbonf
  change 2 * 272 ≤ 2 * (U a).card + _ at hbonf
  omega

lemma dist_rot_eight_of_mem_U_periodic {a v : Word} (h8 : rot 8 a = a) (hv : v ∈ U a) :
    dist v (rot 8 v) ≤ 2 := by
  rw [mem_U_iff] at hv
  obtain ⟨k, hk⟩ := hv
  have hk8 : rot 8 (rot k.val a) = rot k.val a := by
    rw [rot_add, add_comm, ← rot_add, h8]
  have h1 : dist (rot k.val a) (rot 8 v) ≤ 1 := by
    rw [← hk8, dist_rot, dist_comm]
    exact hk
  have htri := dist_triangle v (rot k.val a) (rot 8 v)
  omega

lemma sum_U_periodic (a : Word) (h8 : rot 8 a = a) : 272 ≤ ∑ v ∈ U a, w v := by
  have hd8 : ∀ v ∈ U a, dist v (rot 8 v) ≤ 2 := fun v hv => dist_rot_eight_of_mem_U_periodic h8 hv
  let pbonus (v : Word) : ℕ :=
    (if rot 1 v = v then 136 else 0)
    + (if rot 2 v = v then 68 else 0)
    + (if rot 4 v = v then 34 else 0)
  have hbase : 2 * (U a).card + ∑ v ∈ U a, pbonus v ≤ ∑ v ∈ U a, w v := by
    have h2 : 2 * (U a).card = ∑ _v ∈ U a, 2 := by simp [mul_comm]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    simp only [w, bonus, pbonus, hd8 v hv, ↓reduceIte]
    omega
  by_cases h1 : rot 1 a = a
  · have h2 : rot 2 a = a := by simpa using rot_eq_self_of_dvd h1 2
    have h4 : rot 4 a = a := by simpa using rot_eq_self_of_dvd h1 4
    have hcard : 17 ≤ (U a).card := by
      have hsub : ball a ⊆ U a := fun v hv => mem_U_of_dist_le_one a v ((mem_ball_iff a v).mp hv)
      simpa [card_ball] using Finset.card_le_card hsub
    have haU : a ∈ U a := mem_U_of_dist_le_one a a (by simp [dist_self])
    have hpb : 238 ≤ ∑ v ∈ U a, pbonus v := by
      calc 238 = pbonus a := by simp [pbonus, h1, h2, h4]
        _ ≤ ∑ v ∈ U a, pbonus v := Finset.single_le_sum (fun _ _ => Nat.zero_le _) haU
    omega
  · by_cases h2 : rot 2 a = a
    · have h4 : rot 4 a = a := by simpa using rot_eq_self_of_dvd h2 2
      have hdist1 : 2 < dist a (rot 1 a) := by
        have hall : ∀ i : Fin 16, a i ≠ rot 1 a i := by
          intro i heq
          apply h1
          funext j
          have heven : ∀ k : ℕ, (hk : k < 16) → a ⟨k, hk⟩ = a ⟨k % 2, by omega⟩ := by
            intro k hk
            have hstep : ∀ q : ℕ, ∀ r : ℕ, (hqr : 2 * q + r < 16) →
                a ⟨2 * q + r, hqr⟩ = a ⟨r, by omega⟩ := by
              intro q
              induction q with
              | zero => intro r _; simp
              | succ q ih =>
                intro r hqr
                have hprev : 2 * q + r < 16 := by omega
                have hr2 := congrFun h2 ⟨2 * q + r, hprev⟩
                simp only [rot] at hr2
                have hm : (2 * q + r + 2) % 16 = 2 * (q + 1) + r := by omega
                have hstep1 : a ⟨2 * (q + 1) + r, hqr⟩ = a ⟨2 * q + r, hprev⟩ := by
                  simpa [hm] using hr2
                exact hstep1.trans (ih r hprev)
            have := hstep (k / 2) (k % 2) (by omega)
            have hk_eq : (⟨2 * (k / 2) + k % 2, by omega⟩ : Fin 16) = ⟨k, hk⟩ := by ext; dsimp; omega
            rw [hk_eq] at this
            exact this
          have h01 : a 0 = a 1 := by
            simp only [rot] at heq
            rw [heven i.val i.isLt, heven ((i.val + 1) % 16) (Nat.mod_lt _ (by omega))] at heq
            by_cases hi2 : i.val % 2 = 0
            · have hi2' : (i.val + 1) % 16 % 2 = 1 := by omega
              simpa [hi2, hi2'] using heq
            · have hi2' : i.val % 2 = 1 := by omega
              have hi2'' : (i.val + 1) % 16 % 2 = 0 := by omega
              simpa [hi2', hi2''] using heq.symm
          simp only [rot]
          rw [heven ((j.val + 1) % 16) (Nat.mod_lt _ (by omega)), heven j.val j.isLt]
          have h1' : (j.val + 1) % 16 % 2 = 0 ∨ (j.val + 1) % 16 % 2 = 1 := by omega
          have h2' : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
          rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
          · simp [h1', h2']
          · simp only [h1', h2']; exact h01
          · simp only [h1', h2']; exact h01.symm
          · simp [h1', h2']
        rw [dist_eq_card_ne]
        have : (Finset.univ.filter fun i : Fin 16 => a i ≠ rot 1 a i) = Finset.univ := by
          ext i; simp [hall i]
        rw [this]; simp
      have hcard : 34 ≤ (U a).card := by
        have hsub : ball a ∪ ball (rot 1 a) ⊆ U a := by
          intro v hv
          simp only [Finset.mem_union, mem_ball_iff] at hv
          rw [mem_U_iff]
          rcases hv with h0 | h1'
          · exact ⟨0, by simpa [rot_zero] using h0⟩
          · exact ⟨1, h1'⟩
        have hdisj := ball_disjoint_of_two_lt_dist a (rot 1 a) hdist1
        calc 34 = (ball a).card + (ball (rot 1 a)).card := by simp [card_ball]
          _ = (ball a ∪ ball (rot 1 a)).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (U a).card := Finset.card_le_card hsub
      have hpair : ({a, rot 1 a} : Finset Word) ⊆ U a := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv | hv
        · rw [hv]; exact mem_U_of_dist_le_one a a (by simp [dist_self])
        · rw [hv, mem_U_iff]; exact ⟨1, by simp [dist_self]⟩
      have hpb : 204 ≤ ∑ v ∈ U a, pbonus v := by
        calc 204 ≤ ∑ v ∈ ({a, rot 1 a} : Finset Word), pbonus v := by
              rw [Finset.sum_pair (Ne.symm h1)]
              have hr2 : rot 2 (rot 1 a) = rot 1 a := by rw [rot_add, add_comm, ← rot_add, h2]
              have hr4 : rot 4 (rot 1 a) = rot 1 a := by rw [rot_add, add_comm, ← rot_add, h4]
              simp only [pbonus, h2, h4, hr2, hr4, ↓reduceIte]
              omega
          _ ≤ ∑ v ∈ U a, pbonus v := Finset.sum_le_sum_of_subset hpair
      omega
    · by_cases h4 : rot 4 a = a
      · have hdist4 : ∀ h : Fin 4, h.val ≠ 0 → 2 < dist a (rot h.val a) := by
          intro h hh0
          have hne : rot h.val a ≠ a := by
            intro hrot
            apply h2
            have : h.val = 1 ∨ h.val = 2 ∨ h.val = 3 := by omega
            rcases this with hv | hv | hv
            · rw [hv] at hrot; simpa using rot_eq_self_of_dvd hrot 2
            · rwa [hv] at hrot
            · rw [hv] at hrot
              have h6 := rot_eq_self_of_dvd hrot 2
              have h4' : rot 6 a = rot 2 a := by
                rw [show 6 = 2 + 4 by omega, ← rot_add, h4]
              simpa [h4'] using h6
          have hex : ∃ i : Fin 4, a ⟨i.val, by omega⟩ ≠ rot h.val a ⟨i.val, by omega⟩ := by
            by_contra hall
            push Not at hall
            apply hne
            funext j
            have hper : ∀ x : Word, rot 4 x = x → ∀ k : Fin 16, x k = x ⟨k.val % 4, by omega⟩ := by
              intro x hx k
              have hstep : ∀ q : ℕ, ∀ r : ℕ, (hqr : 4 * q + r < 16) →
                  x ⟨4 * q + r, hqr⟩ = x ⟨r, by omega⟩ := by
                intro q
                induction q with
                | zero => intro r _; simp
                | succ q ih =>
                  intro r hqr
                  have hprev : 4 * q + r < 16 := by omega
                  have hr4 := congrFun hx ⟨4 * q + r, hprev⟩
                  simp only [rot] at hr4
                  have hm : (4 * q + r + 4) % 16 = 4 * (q + 1) + r := by omega
                  have hstep1 : x ⟨4 * (q + 1) + r, hqr⟩ = x ⟨4 * q + r, hprev⟩ := by
                    simpa [hm] using hr4
                  exact hstep1.trans (ih r hprev)
              have := hstep (k.val / 4) (k.val % 4) (by omega)
              have hk_eq : (⟨4 * (k.val / 4) + k.val % 4, by omega⟩ : Fin 16) = k := by ext; dsimp; omega
              rw [hk_eq] at this
              exact this
            have hr4' : rot 4 (rot h.val a) = rot h.val a := by rw [rot_add, add_comm, ← rot_add, h4]
            rw [hper (rot h.val a) hr4' j, hper a h4 j]
            exact (hall ⟨j.val % 4, Nat.mod_lt _ (by omega)⟩).symm
          obtain ⟨i, hi⟩ := hex
          have h4_le : 4 ≤ dist a (rot h.val a) := by
            rw [dist_eq_card_ne]
            let f : Fin 4 → Fin 16 := fun q => ⟨4 * q.val + i.val, by omega⟩
            have hsub : Finset.univ.image f ⊆ Finset.univ.filter fun j : Fin 16 => a j ≠ rot h.val a j := by
              intro j hj
              simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
              obtain ⟨q, rfl⟩ := hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hstep : ∀ x : Word, rot 4 x = x → x (f q) = x ⟨i.val, by omega⟩ := by
                intro x hx
                have hq := congrFun (rot_eq_self_of_dvd hx q.val) ⟨i.val, by omega⟩
                simp only [rot] at hq
                have hm : (i.val + q.val * 4) % 16 = 4 * q.val + i.val := by omega
                simpa [f, hm] using hq
              have hr4' : rot 4 (rot h.val a) = rot h.val a := by rw [rot_add, add_comm, ← rot_add, h4]
              rw [hstep a h4, hstep (rot h.val a) hr4']
              exact hi
            have hinj : Function.Injective f := fun q₁ q₂ hq => Fin.ext (by
              have := congrArg Fin.val hq; dsimp [f] at this; omega)
            calc 4 = (Finset.univ.image f).card := by
                  rw [Finset.card_image_of_injective _ hinj]; simp
              _ ≤ _ := Finset.card_le_card hsub
          omega
        have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4)))
            (fun k : Fin 4 => ball (rot k.val a)) := by
          intro k₁ _ k₂ _ hne
          apply ball_disjoint_of_two_lt_dist
          let d : Fin 4 := ⟨(k₂.val + (4 - k₁.val)) % 4, Nat.mod_lt _ (by omega)⟩
          have hd0 : d.val ≠ 0 := by
            have : k₁.val ≠ k₂.val := fun hv => hne (Fin.ext hv)
            dsimp [d]; omega
          have heq : dist (rot k₁.val a) (rot k₂.val a) = dist a (rot d.val a) := by
            rw [← dist_rot (4 - k₁.val), rot_add, Nat.sub_add_cancel (le_of_lt k₁.isLt), h4, rot_add]
            have hq : 4 - k₁.val + k₂.val = ((4 - k₁.val + k₂.val) / 4) * 4 + d.val := by
              dsimp [d]; omega
            rw [hq, add_comm, ← rot_add, rot_eq_self_of_dvd h4]
          rw [heq]
          exact hdist4 d hd0
        have hcard : 68 ≤ (U a).card := by
          have hsub : (Finset.univ : Finset (Fin 4)).biUnion (fun k => ball (rot k.val a)) ⊆ U a := by
            intro v hv
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_ball_iff] at hv
            obtain ⟨k, hk⟩ := hv
            rw [mem_U_iff]
            exact ⟨⟨k.val, by omega⟩, hk⟩
          calc 68 = ∑ k : Fin 4, (ball (rot k.val a)).card := by simp [card_ball]
            _ = ((Finset.univ : Finset (Fin 4)).biUnion fun k => ball (rot k.val a)).card :=
                  (Finset.card_biUnion hdisj).symm
            _ ≤ (U a).card := Finset.card_le_card hsub
        have hinj4 : Function.Injective (fun k : Fin 4 => rot k.val a) := by
          intro k₁ k₂ h
          by_contra hne
          have hd : Disjoint (ball (rot k₁.val a)) (ball (rot k₂.val a)) :=
            hdisj (Finset.mem_univ k₁) (Finset.mem_univ k₂) hne
          rw [Finset.disjoint_left] at hd
          dsimp only at h
          have hmem : rot k₁.val a ∈ ball (rot k₁.val a) := by simp [mem_ball_iff, dist_self]
          exact hd hmem (by rw [h]; simp [mem_ball_iff, dist_self])
        have hSsub : (Finset.univ.image fun k : Fin 4 => rot k.val a) ⊆ U a := by
          intro v hv
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
          obtain ⟨k, rfl⟩ := hv
          rw [mem_U_iff]
          exact ⟨⟨k.val, by omega⟩, by simp [dist_self]⟩
        have hpb : 136 ≤ ∑ v ∈ U a, pbonus v := by
          calc 136 = ∑ _k : Fin 4, 34 := by simp
            _ ≤ ∑ k : Fin 4, pbonus (rot k.val a) := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hr4 : rot 4 (rot k.val a) = rot k.val a := by
                  rw [rot_add, add_comm, ← rot_add, h4]
                simp only [pbonus, hr4, ↓reduceIte]
                omega
            _ = ∑ v ∈ Finset.univ.image (fun k : Fin 4 => rot k.val a), pbonus v :=
                (Finset.sum_image (fun _ _ _ _ h => hinj4 h)).symm
            _ ≤ ∑ v ∈ U a, pbonus v := Finset.sum_le_sum_of_subset hSsub
        omega
      · have hdist8 : ∀ h : Fin 8, h.val ≠ 0 → 2 < dist a (rot h.val a) := by
          intro h hh0
          have hne : rot h.val a ≠ a := by
            intro hrot
            apply h4
            have hstep := rot_eq_self_of_dvd hrot
            have hval : h.val = 1 ∨ h.val = 2 ∨ h.val = 3 ∨ h.val = 4 ∨ h.val = 5 ∨ h.val = 6 ∨ h.val = 7 := by
              omega
            rcases hval with hv | hv | hv | hv | hv | hv | hv
            · rw [hv] at hstep; simpa using hstep 4
            · rw [hv] at hstep; simpa using hstep 2
            · rw [hv] at hstep
              have h12 := hstep 4
              rw [show 4 * 3 = 4 + 8 by omega, ← rot_add, h8] at h12
              exact h12
            · rwa [hv] at hrot
            · rw [hv] at hstep
              have h20 := hstep 4
              rw [show 4 * 5 = 4 + 16 by omega, ← rot_add, rot_sixteen] at h20
              exact h20
            · rw [hv] at hstep
              have h12 := hstep 2
              rw [show 2 * 6 = 4 + 8 by omega, ← rot_add, h8] at h12
              exact h12
            · rw [hv] at hstep
              have h28 := hstep 4
              rw [show 4 * 7 = 4 + 3 * 8 by omega, ← rot_add, rot_eq_self_of_dvd h8 3] at h28
              exact h28
          let y : Fin 8 → Bool := fun j => a ⟨j.val, by omega⟩
          let z : Fin 8 → Bool := fun j => rot h.val a ⟨j.val, by omega⟩
          have hyz_dist : dist a (rot h.val a) = 2 * weight (bxor y z) := by
            rw [dist_eq_card_ne]
            have hwt : weight (bxor y z) = (Finset.univ.filter fun j : Fin 8 => y j ≠ z j).card := by
              unfold weight bxor
              congr 1; ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              cases y j <;> cases z j <;> decide
            rw [hwt]
            let S : Finset (Fin 8) := Finset.univ.filter fun j : Fin 8 => y j ≠ z j
            let f0 : Fin 8 → Fin 16 := fun j => ⟨j.val, by omega⟩
            let f1 : Fin 8 → Fin 16 := fun j => ⟨j.val + 8, by omega⟩
            have hdisj : Disjoint (S.image f0) (S.image f1) := by
              rw [Finset.disjoint_left]
              intro x hx0 hx1
              simp only [Finset.mem_image] at hx0 hx1
              obtain ⟨j0, _, rfl⟩ := hx0
              obtain ⟨j1, _, h1'⟩ := hx1
              have := congrArg Fin.val h1'; dsimp [f0, f1] at this; omega
            have h8_idx : ∀ x : Word, rot 8 x = x → ∀ j : Fin 8,
                x ⟨j.val + 8, by omega⟩ = x ⟨j.val, by omega⟩ := by
              intro x hx j
              have hxj := congrFun hx ⟨j.val, by omega⟩
              simp only [rot] at hxj
              have hm : (j.val + 8) % 16 = j.val + 8 := by omega
              have hfin : (⟨(j.val + 8) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = ⟨j.val + 8, by omega⟩ :=
                Fin.ext hm
              rwa [hfin] at hxj
            have heq : (Finset.univ.filter fun i : Fin 16 => a i ≠ rot h.val a i) =
                S.image f0 ∪ S.image f1 := by
              have hr8' : rot 8 (rot h.val a) = rot h.val a := by rw [rot_add, add_comm, ← rot_add, h8]
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_image, S, y, z, f0, f1]
              constructor
              · intro hi
                by_cases hi8 : i.val < 8
                · left
                  refine ⟨⟨i.val, hi8⟩, hi, by ext; rfl⟩
                · right
                  refine ⟨⟨i.val - 8, by omega⟩, ?_, by ext; dsimp; omega⟩
                  have ha8 := h8_idx a h8 ⟨i.val - 8, by omega⟩
                  have hb8 := h8_idx (rot h.val a) hr8' ⟨i.val - 8, by omega⟩
                  have hi_eq : (⟨i.val - 8 + 8, by omega⟩ : Fin 16) = i := by ext; dsimp; omega
                  rw [hi_eq] at ha8 hb8
                  rw [← ha8, ← hb8]
                  exact hi
              · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
                · exact hj
                · rw [h8_idx a h8 j, h8_idx (rot h.val a) hr8' j]
                  exact hj
            have hc0 : (S.image f0).card = S.card :=
              Finset.card_image_of_injective _ fun j₁ j₂ hj => Fin.ext (by simpa [f0] using congrArg Fin.val hj)
            have hc1 : (S.image f1).card = S.card :=
              Finset.card_image_of_injective _ fun j₁ j₂ hj => Fin.ext (by have := congrArg Fin.val hj; dsimp [f1] at this; omega)
            rw [heq, Finset.card_union_of_disjoint hdisj, hc0, hc1]
            dsimp only [S]
            omega
          have hwz : weight z = weight y := by
            unfold weight
            have h8_idx : ∀ j : Fin 8, a ⟨j.val + 8, by omega⟩ = a ⟨j.val, by omega⟩ := by
              intro j
              have hxj := congrFun h8 ⟨j.val, by omega⟩
              simp only [rot] at hxj
              have hfin : (⟨(j.val + 8) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = ⟨j.val + 8, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rwa [hfin] at hxj
            let e : Fin 8 ≃ Fin 8 :=
              { toFun := fun j => ⟨(j.val + h.val) % 8, Nat.mod_lt _ (by omega)⟩
                invFun := fun j => ⟨(j.val + (8 - h.val)) % 8, Nat.mod_lt _ (by omega)⟩
                left_inv := fun j => by ext; dsimp; omega
                right_inv := fun j => by ext; dsimp; omega }
            have hstep_e : ∀ j : Fin 8, z j = y (e j) := by
              intro j
              dsimp only [z, y, rot, e]
              by_cases hlt : j.val + h.val < 8
              · congr 1; ext; dsimp; omega
              · have hfin : (⟨(j.val + h.val) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) =
                    ⟨(j.val + h.val) % 8 + 8, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hfin]
                exact h8_idx ⟨(j.val + h.val) % 8, Nat.mod_lt _ (by omega)⟩
            refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              rwa [← hstep_e j]
            · intro j₁ _ j₂ _ hj; exact e.injective hj
            · intro j hj
              refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              rw [hstep_e (e.symm j), e.apply_symm_apply j]
              exact hj
          have heven := weight_add_weight_eq_dist_add_two_mul y z
          rw [hwz] at heven
          have hpos : 0 < dist a (rot h.val a) := by
            by_contra h0
            have hz : dist a (rot h.val a) = 0 := by omega
            exact hne ((dist_eq_zero_iff a (rot h.val a)).mp hz).symm
          omega
        have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 8)))
            (fun k : Fin 8 => ball (rot k.val a)) := by
          intro k₁ _ k₂ _ hne
          apply ball_disjoint_of_two_lt_dist
          let d : Fin 8 := ⟨(k₂.val + (8 - k₁.val)) % 8, Nat.mod_lt _ (by omega)⟩
          have hd0 : d.val ≠ 0 := by
            have : k₁.val ≠ k₂.val := fun hv => hne (Fin.ext hv)
            dsimp [d]; omega
          have heq : dist (rot k₁.val a) (rot k₂.val a) = dist a (rot d.val a) := by
            rw [← dist_rot (8 - k₁.val), rot_add, Nat.sub_add_cancel (le_of_lt k₁.isLt), h8, rot_add]
            have hq : 8 - k₁.val + k₂.val = ((8 - k₁.val + k₂.val) / 8) * 8 + d.val := by
              dsimp [d]; omega
            rw [hq, add_comm, ← rot_add, rot_eq_self_of_dvd h8]
          rw [heq]
          exact hdist8 d hd0
        have hcard : 136 ≤ (U a).card := by
          have hsub : (Finset.univ : Finset (Fin 8)).biUnion (fun k => ball (rot k.val a)) ⊆ U a := by
            intro v hv
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_ball_iff] at hv
            obtain ⟨k, hk⟩ := hv
            rw [mem_U_iff]
            exact ⟨⟨k.val, by omega⟩, hk⟩
          calc 136 = ∑ k : Fin 8, (ball (rot k.val a)).card := by simp [card_ball]
            _ = ((Finset.univ : Finset (Fin 8)).biUnion fun k => ball (rot k.val a)).card :=
                  (Finset.card_biUnion hdisj).symm
            _ ≤ (U a).card := Finset.card_le_card hsub
        omega

def trans {n : ℕ} (hn : 0 < n) (f : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => f j ≠ f ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩

lemma arc_const {n : ℕ} (hn : 0 < n) (f : Fin n → Bool) (a d : ℕ)
    (h : ∀ t < d, (⟨(a + t) % n, Nat.mod_lt _ hn⟩ : Fin n) ∉ trans hn f) :
    ∀ t ≤ d, f ⟨(a + t) % n, Nat.mod_lt _ hn⟩ = f ⟨a % n, Nat.mod_lt _ hn⟩ := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have hmem := h t (by omega)
    simp only [trans, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
    have hmod : ((a + t) % n + 1) % n = (a + (t + 1)) % n := by
      rw [Nat.mod_add_mod, add_assoc]
    have hstep : f ⟨(a + (t + 1)) % n, Nat.mod_lt _ hn⟩ = f ⟨(a + t) % n, Nat.mod_lt _ hn⟩ := by
      simpa [hmod] using hmem.symm
    exact hstep.trans (ih (by omega))

lemma card_trans_ne_one {n : ℕ} (hn : 0 < n) (f : Fin n → Bool) : (trans hn f).card ≠ 1 := by
  intro h1
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
  have hmem : p ∈ trans hn f := by rw [hp]; exact Finset.mem_singleton_self p
  have harc := arc_const hn f (p.val + 1) (n - 1) (by
    intro t ht hcontra
    rw [hp, Finset.mem_singleton] at hcontra
    have := congrArg Fin.val hcontra
    dsimp at this
    have hp_lt := p.isLt
    have h1' : (p.val + 1 + t) % n = p.val := this
    have : (1 + t) % n = 0 := by
      have hsub : (p.val + 1 + t) % n = (p.val + (1 + t)) % n := by rw [add_assoc]
      rw [hsub] at h1'
      have hlt : 1 + t < n := by omega
      by_cases hwrap : p.val + (1 + t) < n
      · rw [Nat.mod_eq_of_lt hwrap] at h1'; omega
      · have hmod : (p.val + (1 + t)) % n = p.val + (1 + t) - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h1'; omega
    have hlt : 1 + t < n := by omega
    rw [Nat.mod_eq_of_lt hlt] at this
    omega) (n - 1) (le_refl _)
  have hwrap : (p.val + 1 + (n - 1)) % n = p.val := by
    have : p.val + 1 + (n - 1) = p.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  have heq : f p = f ⟨(p.val + 1) % n, Nat.mod_lt _ hn⟩ := by
    simpa [hwrap] using harc
  simp only [trans, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem heq

lemma eq_run_of_card_trans_le_two {n : ℕ} (hn : 0 < n) (f : Fin n → Bool)
    (hcard : (trans hn f).card ≤ 2) :
    ∃ (s : Fin n) (r : Fin (n + 1)),
      ∀ j : Fin n, f ⟨(j.val + s.val) % n, Nat.mod_lt _ hn⟩ = decide (j.val < r.val) := by
  by_cases h0 : (trans hn f).card = 0
  · have hemp : trans hn f = ∅ := Finset.card_eq_zero.mp h0
    have hconst : ∀ j : Fin n, f j = f ⟨0, hn⟩ := by
      intro j
      have := arc_const hn f 0 j.val (fun t _ ht => by rw [hemp] at ht; exact Finset.notMem_empty _ ht)
        j.val (le_refl _)
      simpa [Nat.mod_eq_of_lt j.isLt] using this
    cases hf0 : f ⟨0, hn⟩
    · refine ⟨⟨0, hn⟩, ⟨0, by omega⟩, fun j => ?_⟩
      simp [Nat.mod_eq_of_lt j.isLt, hconst j, hf0]
    · refine ⟨⟨0, hn⟩, ⟨n, by omega⟩, fun j => ?_⟩
      simp [Nat.mod_eq_of_lt j.isLt, hconst j, hf0, j.isLt]
  · have h2 : (trans hn f).card = 2 := by
      have := card_trans_ne_one hn f
      omega
    obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp h2
    have hp_mem : p ∈ trans hn f := by rw [hset]; simp
    have hq_mem : q ∈ trans hn f := by rw [hset]; simp
    simp only [trans, Finset.mem_filter, Finset.mem_univ, true_and] at hp_mem hq_mem
    let d₁ : ℕ := (q.val + n - p.val - 1) % n
    have hd₁_lt : d₁ < n := Nat.mod_lt _ hn
    have hne_val : p.val ≠ q.val := fun hv => hpq (Fin.ext hv)
    have hp_lt := p.isLt
    have hq_lt := q.isLt
    have hd₁_spec : (p.val + 1 + d₁) % n = q.val := by
      dsimp [d₁]
      by_cases hlt : p.val < q.val
      · have : (q.val + n - p.val - 1) % n = q.val - p.val - 1 := by
          rw [show q.val + n - p.val - 1 = (q.val - p.val - 1) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this]
        rw [show p.val + 1 + (q.val - p.val - 1) = q.val by omega, Nat.mod_eq_of_lt hq_lt]
      · have : (q.val + n - p.val - 1) % n = q.val + n - p.val - 1 :=
          Nat.mod_eq_of_lt (by omega)
        rw [this]
        rw [show p.val + 1 + (q.val + n - p.val - 1) = q.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hq_lt]
    have hd₁_lt' : d₁ < n - 1 := by
      by_contra hge
      have heq : d₁ = n - 1 := by omega
      rw [heq] at hd₁_spec
      have : (p.val + 1 + (n - 1)) % n = p.val := by
        rw [show p.val + 1 + (n - 1) = p.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp_lt]
      omega
    let d₂ : ℕ := n - 2 - d₁
    have hd₂_spec : (q.val + 1 + d₂) % n = p.val := by
      have h1 : (q.val + 1 + d₂) % n = (p.val + 1 + d₁ + 1 + d₂) % n := by
        rw [← hd₁_spec, add_assoc ((p.val + 1 + d₁) % n), Nat.mod_add_mod, ← add_assoc]
      rw [h1]
      have h2' : p.val + 1 + d₁ + 1 + d₂ = p.val + n := by omega
      rw [h2', Nat.add_mod_right, Nat.mod_eq_of_lt hp_lt]
    have harc1 : ∀ t ≤ d₁, f ⟨(p.val + 1 + t) % n, Nat.mod_lt _ hn⟩ =
        f ⟨(p.val + 1) % n, Nat.mod_lt _ hn⟩ := by
      apply arc_const hn f (p.val + 1) d₁
      intro t ht hcontra
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hcontra
      rcases hcontra with hcp | hcq
      · have hval := congrArg Fin.val hcp; dsimp at hval
        have hlt : 1 + t < n := by omega
        by_cases hw : p.val + (1 + t) < n
        · rw [add_assoc, Nat.mod_eq_of_lt hw] at hval; omega
        · rw [add_assoc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
      · have hval := congrArg Fin.val hcq; dsimp at hval
        have h1 : (p.val + 1 + d₁) % n = (p.val + 1 + t) % n := hd₁_spec.trans hval.symm
        have hdiff : d₁ - t < n := by omega
        have h2' : ((p.val + 1 + t) + (d₁ - t)) % n = (p.val + 1 + t) % n := by
          rwa [show p.val + 1 + t + (d₁ - t) = p.val + 1 + d₁ by omega]
        let a0 := (p.val + 1 + t) % n
        have ha0 : a0 < n := Nat.mod_lt _ hn
        have h3 : (a0 + (d₁ - t)) % n = a0 := by rwa [Nat.mod_add_mod]
        by_cases hw : a0 + (d₁ - t) < n
        · rw [Nat.mod_eq_of_lt hw] at h3; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h3; omega
    have harc2 : ∀ t ≤ d₂, f ⟨(q.val + 1 + t) % n, Nat.mod_lt _ hn⟩ =
        f ⟨(q.val + 1) % n, Nat.mod_lt _ hn⟩ := by
      apply arc_const hn f (q.val + 1) d₂
      intro t ht hcontra
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hcontra
      rcases hcontra with hcp | hcq
      · have hval := congrArg Fin.val hcp; dsimp at hval
        have h1 : (q.val + 1 + d₂) % n = (q.val + 1 + t) % n := hd₂_spec.trans hval.symm
        have hdiff : d₂ - t < n := by omega
        let a0 := (q.val + 1 + t) % n
        have ha0 : a0 < n := Nat.mod_lt _ hn
        have h3 : (a0 + (d₂ - t)) % n = a0 := by
          rw [Nat.mod_add_mod, show q.val + 1 + t + (d₂ - t) = q.val + 1 + d₂ by omega]
          exact h1
        by_cases hw : a0 + (d₂ - t) < n
        · rw [Nat.mod_eq_of_lt hw] at h3; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h3; omega
      · have hval := congrArg Fin.val hcq; dsimp at hval
        have hlt : 1 + t < n := by omega
        by_cases hw : q.val + (1 + t) < n
        · rw [add_assoc, Nat.mod_eq_of_lt hw] at hval; omega
        · rw [add_assoc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hfq : f q = f ⟨(p.val + 1) % n, Nat.mod_lt _ hn⟩ := by
      simpa [hd₁_spec] using harc1 d₁ (le_refl _)
    have hneq : f ⟨(q.val + 1) % n, Nat.mod_lt _ hn⟩ ≠ f ⟨(p.val + 1) % n, Nat.mod_lt _ hn⟩ := by
      rw [← hfq]; exact hq_mem.symm
    cases hc : f ⟨(p.val + 1) % n, Nat.mod_lt _ hn⟩
    · have hc2 : f ⟨(q.val + 1) % n, Nat.mod_lt _ hn⟩ = true := by
        cases h' : f ⟨(q.val + 1) % n, Nat.mod_lt _ hn⟩ <;> simp_all
      refine ⟨⟨(q.val + 1) % n, Nat.mod_lt _ hn⟩, ⟨d₂ + 1, by omega⟩, fun j => ?_⟩
      by_cases hj : j.val < d₂ + 1
      · have hmod : (j.val + (q.val + 1) % n) % n = (q.val + 1 + j.val) % n := by
          rw [Nat.add_mod_mod, add_comm]
        have := harc2 j.val (by omega)
        simp [hmod, this, hc2, hj]
      · let t := j.val - (d₂ + 1)
        have ht : t ≤ d₁ := by omega
        have hmod : (j.val + (q.val + 1) % n) % n = (p.val + 1 + t) % n := by
          have h1 : (q.val + 1 + (d₂ + 1) + t) % n = (p.val + 1 + t) % n := by
            rw [show q.val + 1 + (d₂ + 1) + t = (q.val + 1 + d₂) + (1 + t) by omega]
            rw [Nat.add_mod, hd₂_spec, Nat.add_mod_mod, add_assoc]
          rw [Nat.add_mod_mod, add_comm, show q.val + 1 + j.val = q.val + 1 + (d₂ + 1) + t by omega]
          exact h1
        have := harc1 t ht
        simp [hmod, this, hc, hj]
    · have hc2 : f ⟨(q.val + 1) % n, Nat.mod_lt _ hn⟩ = false := by
        cases h' : f ⟨(q.val + 1) % n, Nat.mod_lt _ hn⟩ <;> simp_all
      refine ⟨⟨(p.val + 1) % n, Nat.mod_lt _ hn⟩, ⟨d₁ + 1, by omega⟩, fun j => ?_⟩
      by_cases hj : j.val < d₁ + 1
      · have hmod : (j.val + (p.val + 1) % n) % n = (p.val + 1 + j.val) % n := by
          rw [Nat.add_mod_mod, add_comm]
        have := harc1 j.val (by omega)
        simp [hmod, this, hc, hj]
      · let t := j.val - (d₁ + 1)
        have ht : t ≤ d₂ := by omega
        have hmod : (j.val + (p.val + 1) % n) % n = (q.val + 1 + t) % n := by
          have h1 : (p.val + 1 + (d₁ + 1) + t) % n = (q.val + 1 + t) % n := by
            rw [show p.val + 1 + (d₁ + 1) + t = (p.val + 1 + d₁) + (1 + t) by omega]
            rw [Nat.add_mod, hd₁_spec, Nat.add_mod_mod, add_assoc]
          rw [Nat.add_mod_mod, add_comm, show p.val + 1 + j.val = p.val + 1 + (d₁ + 1) + t by omega]
          exact h1
        have := harc2 t ht
        simp [hmod, this, hc2, hj]

def run1 (r : ℕ) : Word := fun i => decide (i.val < r)

def run2 (b : Bool) (r : ℕ) : Word :=
  fun i => if i.val % 2 = 1 then b else decide (i.val / 2 < r)

def run4 (b₁ b₂ b₃ : Bool) (r : ℕ) : Word :=
  fun i =>
    match i.val % 4 with
    | 0 => decide (i.val / 4 < r)
    | 1 => b₁
    | 2 => b₂
    | _ => b₃

lemma classify_h1 {a : Word} (h : dist a (rot 1 a) ≤ 2) :
    ∃ (s : Fin 16) (r : Fin 17), rot s.val a = run1 r.val := by
  have hcard : (trans (by omega) a).card ≤ 2 := by
    rw [dist_eq_card_ne] at h
    exact h
  obtain ⟨s, r, hs⟩ := eq_run_of_card_trans_le_two (by omega) a hcard
  refine ⟨s, r, ?_⟩
  funext i
  exact hs i

lemma classify_h2 {a : Word} (h : dist a (rot 2 a) ≤ 2) :
    ∃ (s : Fin 16) (b : Bool) (r : Fin 9), rot s.val a = run2 b r.val := by
  let f0 : Fin 8 → Bool := fun j => a ⟨2 * j.val, by omega⟩
  let f1 : Fin 8 → Bool := fun j => a ⟨2 * j.val + 1, by omega⟩
  have hsum : (trans (by omega) f0).card + (trans (by omega) f1).card = dist a (rot 2 a) := by
    rw [dist_eq_card_ne]
    let g0 : Fin 8 → Fin 16 := fun j => ⟨2 * j.val, by omega⟩
    let g1 : Fin 8 → Fin 16 := fun j => ⟨2 * j.val + 1, by omega⟩
    have hdisj : Disjoint ((trans (by omega) f0).image g0) ((trans (by omega) f1).image g1) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [Finset.mem_image] at hx0 hx1
      obtain ⟨j0, _, rfl⟩ := hx0
      obtain ⟨j1, _, h1⟩ := hx1
      have := congrArg Fin.val h1; dsimp [g0, g1] at this; omega
    have heq : (Finset.univ.filter fun i : Fin 16 => a i ≠ rot 2 a i) =
        (trans (by omega) f0).image g0 ∪ (trans (by omega) f1).image g1 := by
      ext i
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [trans, Finset.mem_filter, Finset.mem_univ, true_and, f0, f1, g0, g1, rot]
      constructor
      · intro hi
        by_cases hpar : i.val % 2 = 0
        · left
          refine ⟨⟨i.val / 2, by omega⟩, ?_, by ext; dsimp; omega⟩
          have h1 : 2 * (i.val / 2) = i.val := by omega
          have h2 : 2 * ((i.val / 2 + 1) % 8) = (i.val + 2) % 16 := by omega
          simpa [h1, h2] using hi
        · right
          refine ⟨⟨i.val / 2, by omega⟩, ?_, by ext; dsimp; omega⟩
          have h1 : 2 * (i.val / 2) + 1 = i.val := by omega
          have h2 : 2 * ((i.val / 2 + 1) % 8) + 1 = (i.val + 2) % 16 := by omega
          simpa [h1, h2] using hi
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · have h2 : (2 * j.val + 2) % 16 = 2 * ((j.val + 1) % 8) := by omega
          simpa [h2] using hj
        · have h2 : (2 * j.val + 1 + 2) % 16 = 2 * ((j.val + 1) % 8) + 1 := by omega
          simpa [h2] using hj
    have hc0 : ((trans (by omega) f0).image g0).card = (trans (by omega) f0).card :=
      Finset.card_image_of_injective _ fun j₁ j₂ hj => Fin.ext (by have := congrArg Fin.val hj; dsimp [g0] at this; omega)
    have hc1 : ((trans (by omega) f1).image g1).card = (trans (by omega) f1).card :=
      Finset.card_image_of_injective _ fun j₁ j₂ hj => Fin.ext (by have := congrArg Fin.val hj; dsimp [g1] at this; omega)
    rw [heq, Finset.card_union_of_disjoint hdisj, hc0, hc1]
  have hne0 := card_trans_ne_one (by omega) f0
  have hne1 := card_trans_ne_one (by omega) f1
  have hzero : (trans (by omega) f1).card = 0 ∨ (trans (by omega) f0).card = 0 := by omega
  rcases hzero with h1z | h0z
  · have h0le : (trans (by omega) f0).card ≤ 2 := by omega
    obtain ⟨s, r, hs⟩ := eq_run_of_card_trans_le_two (by omega) f0 h0le
    have hconst : ∀ j : Fin 8, f1 j = f1 0 := by
      intro j
      have hemp := Finset.card_eq_zero.mp h1z
      have := arc_const (by omega) f1 0 j.val (fun t _ ht => by rw [hemp] at ht; exact Finset.notMem_empty _ ht)
        j.val (le_refl _)
      simpa [Nat.mod_eq_of_lt j.isLt] using this
    refine ⟨⟨2 * s.val, by omega⟩, f1 0, r, ?_⟩
    funext i
    simp only [rot, run2]
    by_cases hpar : i.val % 2 = 1
    · simp only [hpar, ↓reduceIte]
      have hidx : (i.val + 2 * s.val) % 16 = 2 * ((i.val / 2 + s.val) % 8) + 1 := by omega
      have hval := hconst ⟨(i.val / 2 + s.val) % 8, Nat.mod_lt _ (by omega)⟩
      simpa [f1, hidx] using hval
    · simp only [hpar, ↓reduceIte]
      have hidx : (i.val + 2 * s.val) % 16 = 2 * ((i.val / 2 + s.val) % 8) := by omega
      have hval := hs ⟨i.val / 2, by omega⟩
      simpa [f0, hidx] using hval
  · have h1le : (trans (by omega) f1).card ≤ 2 := by omega
    obtain ⟨s, r, hs⟩ := eq_run_of_card_trans_le_two (by omega) f1 h1le
    have hconst : ∀ j : Fin 8, f0 j = f0 0 := by
      intro j
      have hemp := Finset.card_eq_zero.mp h0z
      have := arc_const (by omega) f0 0 j.val (fun t _ ht => by rw [hemp] at ht; exact Finset.notMem_empty _ ht)
        j.val (le_refl _)
      simpa [Nat.mod_eq_of_lt j.isLt] using this
    refine ⟨⟨2 * s.val + 1, by omega⟩, f0 0, r, ?_⟩
    funext i
    simp only [rot, run2]
    by_cases hpar : i.val % 2 = 1
    · simp only [hpar, ↓reduceIte]
      have hidx : (i.val + (2 * s.val + 1)) % 16 = 2 * ((i.val / 2 + s.val + 1) % 8) := by omega
      have hval := hconst ⟨(i.val / 2 + s.val + 1) % 8, Nat.mod_lt _ (by omega)⟩
      simpa [f0, hidx] using hval
    · simp only [hpar, ↓reduceIte]
      have hidx : (i.val + (2 * s.val + 1)) % 16 = 2 * ((i.val / 2 + s.val) % 8) + 1 := by omega
      have hval := hs ⟨i.val / 2, by omega⟩
      simpa [f1, hidx] using hval

lemma classify_h4 {a : Word} (h : dist a (rot 4 a) ≤ 2) :
    ∃ (s : Fin 16) (b₁ b₂ b₃ : Bool) (r : Fin 5), rot s.val a = run4 b₁ b₂ b₃ r.val := by
  let fc : Fin 4 → Fin 4 → Bool := fun c j => a ⟨4 * j.val + c.val, by omega⟩
  have hsum : (∑ c : Fin 4, (trans (by omega) (fc c)).card) = dist a (rot 4 a) := by
    rw [dist_eq_card_ne]
    let g : Fin 4 → Fin 4 → Fin 16 := fun c j => ⟨4 * j.val + c.val, by omega⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4)))
        (fun c => (trans (by omega) (fc c)).image (g c)) := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      obtain ⟨j1, _, rfl⟩ := hx1
      obtain ⟨j2, _, h2⟩ := hx2
      have := congrArg Fin.val h2; dsimp [g] at this
      exact hne (Fin.ext (by omega))
    have heq : (Finset.univ.filter fun i : Fin 16 => a i ≠ rot 4 a i) =
        Finset.univ.biUnion fun c : Fin 4 => (trans (by omega) (fc c)).image (g c) := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [trans, Finset.mem_filter, Finset.mem_univ, true_and, fc, g, rot]
      constructor
      · intro hi
        refine ⟨⟨i.val % 4, Nat.mod_lt _ (by omega)⟩, ⟨i.val / 4, by omega⟩, ?_, by ext; dsimp; omega⟩
        have h1 : 4 * (i.val / 4) + i.val % 4 = i.val := by omega
        have h2 : 4 * ((i.val / 4 + 1) % 4) + i.val % 4 = (i.val + 4) % 16 := by omega
        simpa [h1, h2] using hi
      · rintro ⟨c, j, hj, rfl⟩
        have h2 : (4 * j.val + c.val + 4) % 16 = 4 * ((j.val + 1) % 4) + c.val := by omega
        simpa [h2] using hj
    have hcard_c : ∀ c : Fin 4, ((trans (by omega) (fc c)).image (g c)).card =
        (trans (by omega) (fc c)).card := fun c =>
      Finset.card_image_of_injective _ fun j₁ j₂ hj => Fin.ext (by
        have := congrArg Fin.val hj; dsimp [g] at this; omega)
    rw [heq, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun c _ => (hcard_c c).symm
  have hne : ∀ c : Fin 4, (trans (by omega) (fc c)).card ≠ 1 := fun c => card_trans_ne_one (by omega) (fc c)
  have hex : ∃ c0 : Fin 4, ∀ c : Fin 4, c ≠ c0 → (trans (by omega) (fc c)).card = 0 := by
    have hsum4 : (trans (by omega) (fc 0)).card + (trans (by omega) (fc 1)).card +
        (trans (by omega) (fc 2)).card + (trans (by omega) (fc 3)).card ≤ 2 := by
      rw [Fin.sum_univ_four] at hsum; omega
    have h0 := hne 0; have h1 := hne 1; have h2 := hne 2; have h3 := hne 3
    have hfin4 : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := fun c => by fin_cases c <;> simp
    by_cases hc0 : (trans (by omega) (fc 0)).card ≠ 0
    · refine ⟨0, fun c hc => ?_⟩
      rcases hfin4 c with rfl | rfl | rfl | rfl <;> [exact absurd rfl hc; omega; omega; omega]
    · by_cases hc1 : (trans (by omega) (fc 1)).card ≠ 0
      · refine ⟨1, fun c hc => ?_⟩
        rcases hfin4 c with rfl | rfl | rfl | rfl <;> [omega; exact absurd rfl hc; omega; omega]
      · by_cases hc2 : (trans (by omega) (fc 2)).card ≠ 0
        · refine ⟨2, fun c hc => ?_⟩
          rcases hfin4 c with rfl | rfl | rfl | rfl <;> [omega; omega; exact absurd rfl hc; omega]
        · refine ⟨3, fun c hc => ?_⟩
          rcases hfin4 c with rfl | rfl | rfl | rfl <;> [omega; omega; omega; exact absurd rfl hc]
  obtain ⟨c0, hc0⟩ := hex
  have hc0_le : (trans (by omega) (fc c0)).card ≤ 2 := by
    have hle : (trans (by omega) (fc c0)).card ≤ ∑ c : Fin 4, (trans (by omega) (fc c)).card :=
      Finset.single_le_sum (f := fun c : Fin 4 => (trans (by omega) (fc c)).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c0)
    omega
  obtain ⟨s, r, hs⟩ := eq_run_of_card_trans_le_two (by omega) (fc c0) hc0_le
  have hconst : ∀ c : Fin 4, c ≠ c0 → ∀ j : Fin 4, fc c j = fc c 0 := by
    intro c hc j
    have hemp := Finset.card_eq_zero.mp (hc0 c hc)
    have := arc_const (by omega) (fc c) 0 j.val (fun t _ ht => by rw [hemp] at ht; exact Finset.notMem_empty _ ht)
      j.val (le_refl _)
    simpa [Nat.mod_eq_of_lt j.isLt] using this
  let c1 : Fin 4 := ⟨(c0.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
  let c2 : Fin 4 := ⟨(c0.val + 2) % 4, Nat.mod_lt _ (by omega)⟩
  let c3 : Fin 4 := ⟨(c0.val + 3) % 4, Nat.mod_lt _ (by omega)⟩
  refine ⟨⟨(4 * s.val + c0.val) % 16, Nat.mod_lt _ (by omega)⟩, fc c1 0, fc c2 0, fc c3 0, r, ?_⟩
  funext i
  simp only [rot, run4]
  have hc0_lt := c0.isLt
  have hs_lt := s.isLt
  have hi_lt := i.isLt
  have hmod16 : (i.val + (4 * s.val + c0.val) % 16) % 16 = (i.val + 4 * s.val + c0.val) % 16 := by
    rw [Nat.add_mod_mod, add_assoc]
  have hfin_eq : (⟨(i.val + (4 * s.val + c0.val) % 16) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) =
      ⟨(i.val + 4 * s.val + c0.val) % 16, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod16
  rw [hfin_eq]
  have hcases : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · simp only [h0]
    have hidx : (i.val + 4 * s.val + c0.val) % 16 = 4 * ((i.val / 4 + s.val) % 4) + c0.val := by omega
    have hval := hs ⟨i.val / 4, by omega⟩
    simpa [fc, hidx] using hval
  · simp only [h1]
    have hne1 : c1 ≠ c0 := fun h => by have := congrArg Fin.val h; dsimp [c1] at this; omega
    let q : Fin 4 := ⟨((i.val + 4 * s.val + c0.val) % 16) / 4, by omega⟩
    have hidx : (i.val + 4 * s.val + c0.val) % 16 = 4 * q.val + c1.val := by dsimp [q, c1]; omega
    have hval := hconst c1 hne1 q
    simpa [fc, hidx] using hval
  · simp only [h2]
    have hne2 : c2 ≠ c0 := fun h => by have := congrArg Fin.val h; dsimp [c2] at this; omega
    let q : Fin 4 := ⟨((i.val + 4 * s.val + c0.val) % 16) / 4, by omega⟩
    have hidx : (i.val + 4 * s.val + c0.val) % 16 = 4 * q.val + c2.val := by dsimp [q, c2]; omega
    have hval := hconst c2 hne2 q
    simpa [fc, hidx] using hval
  · simp only [h3]
    have hne3 : c3 ≠ c0 := fun h => by have := congrArg Fin.val h; dsimp [c3] at this; omega
    let q : Fin 4 := ⟨((i.val + 4 * s.val + c0.val) % 16) / 4, by omega⟩
    have hidx : (i.val + 4 * s.val + c0.val) % 16 = 4 * q.val + c3.val := by dsimp [q, c3]; omega
    have hval := hconst c3 hne3 q
    simpa [fc, hidx] using hval

def orbit (y : Word) : Finset Word :=
  Finset.univ.image fun k : Fin 16 => rot k.val y

lemma orbit_subset_U {a y : Word} (h : dist y a ≤ 1) : orbit y ⊆ U a := by
  intro v hv
  simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and] at hv
  obtain ⟨k, rfl⟩ := hv
  exact rot_mem_U k.val (mem_U_of_dist_le_one a y h)

lemma card_orbit_of_aperiodic {y : Word} (hy : rot 8 y ≠ y) : (orbit y).card = 16 := by
  rw [orbit, Finset.card_image_of_injective _ (rot_inj_of_rot_eight_ne hy)]
  simp

lemma disjoint_orbit_of_weight_ne {y₁ y₂ : Word} (hw : weight y₁ ≠ weight y₂) :
    Disjoint (orbit y₁) (orbit y₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and] at hv1 hv2
  obtain ⟨k₁, rfl⟩ := hv1
  obtain ⟨k₂, hk2⟩ := hv2
  have := congrArg weight hk2
  rw [weight_rot, weight_rot] at this
  exact hw this.symm

lemma sum_bonus_orbit_ge {a y : Word} (h : dist y a ≤ 1) (hy : rot 8 y ≠ y) (c : ℕ)
    (hc : ∀ k : Fin 16, c ≤ bonus (rot k.val y)) :
    16 * c ≤ ∑ v ∈ U a, bonus v := by
  calc 16 * c = ∑ _v ∈ orbit y, c := by simp [card_orbit_of_aperiodic hy]
    _ ≤ ∑ v ∈ orbit y, bonus v := by
        refine Finset.sum_le_sum fun v hv => ?_
        simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and] at hv
        obtain ⟨k, rfl⟩ := hv
        exact hc k
    _ ≤ ∑ v ∈ U a, bonus v := Finset.sum_le_sum_of_subset (orbit_subset_U h)

lemma sum_bonus_two_orbits_ge {a y₁ y₂ : Word}
    (h1 : dist y₁ a ≤ 1) (h2 : dist y₂ a ≤ 1)
    (hy1 : rot 8 y₁ ≠ y₁) (hy2 : rot 8 y₂ ≠ y₂)
    (hw : weight y₁ ≠ weight y₂)
    (hd1 : dist y₁ (rot 8 y₁) ≤ 2) (hd2 : dist y₂ (rot 8 y₂) ≤ 2) :
    32 ≤ ∑ v ∈ U a, bonus v := by
  have hsub : orbit y₁ ∪ orbit y₂ ⊆ U a :=
    Finset.union_subset (orbit_subset_U h1) (orbit_subset_U h2)
  have hdisj := disjoint_orbit_of_weight_ne hw
  have hcard : (orbit y₁ ∪ orbit y₂).card = 32 := by
    rw [Finset.card_union_of_disjoint hdisj, card_orbit_of_aperiodic hy1,
      card_orbit_of_aperiodic hy2]
  calc 32 = ∑ _v ∈ orbit y₁ ∪ orbit y₂, 1 := by simp [hcard]
    _ ≤ ∑ v ∈ orbit y₁ ∪ orbit y₂, bonus v := by
        refine Finset.sum_le_sum fun v hv => ?_
        simp only [Finset.mem_union, orbit, Finset.mem_image, Finset.mem_univ, true_and] at hv
        rcases hv with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have : dist (rot k.val y₁) (rot 8 (rot k.val y₁)) ≤ 2 := by
            rw [rot_add, add_comm, ← rot_add, dist_rot]; exact hd1
          simp only [bonus, this, ↓reduceIte]; omega
        · have : dist (rot k.val y₂) (rot 8 (rot k.val y₂)) ≤ 2 := by
            rw [rot_add, add_comm, ← rot_add, dist_rot]; exact hd2
          simp only [bonus, this, ↓reduceIte]; omega
    _ ≤ ∑ v ∈ U a, bonus v := Finset.sum_le_sum_of_subset hsub

lemma sum_U_run1_one : 272 ≤ ∑ v ∈ U (run1 1), w v := by
  let z : Word := fun _ => false
  have hzU : z ∈ U (run1 1) := mem_U_of_dist_le_one (run1 1) z (by rw [dist_eq_count16]; decide)
  have horb : orbit (run1 1) ⊆ U (run1 1) := orbit_subset_U (by simp [dist_self])
  have hnot : z ∉ orbit (run1 1) := by
    intro hmem
    simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    obtain ⟨k, hk⟩ := hmem
    have := congrArg weight hk
    rw [weight_rot] at this
    have h1 : weight (run1 1) = 1 := by rw [weight_eq_count16]; rfl
    have h0 : weight z = 0 := by rw [weight_eq_count16]; rfl
    omega
  have hsub : insert z (orbit (run1 1)) ⊆ U (run1 1) := Finset.insert_subset hzU horb
  have hwz : 240 ≤ w z := by
    have h8 : dist z (rot 8 z) ≤ 2 := by rw [dist_eq_count16]; decide
    have h1 : rot 1 z = z := by funext i; rfl
    have h2 : rot 2 z = z := by funext i; rfl
    have h4 : rot 4 z = z := by funext i; rfl
    simp only [w, bonus, h8, h1, h2, h4, ↓reduceIte]
    omega
  have hcard : (orbit (run1 1)).card = 16 := card_orbit_of_aperiodic (by
    intro h; have := congrFun h 0; simp [rot, run1] at this)
  have hw_orb : ∀ v ∈ orbit (run1 1), 2 ≤ w v := by
    intro v hv
    simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨k, rfl⟩ := hv
    have hd : dist (rot k.val (run1 1)) (rot 8 (rot k.val (run1 1))) ≤ 2 := by
      rw [rot_add, add_comm, ← rot_add, dist_rot, dist_eq_count16]; decide
    simp only [w, bonus, hd, ↓reduceIte]; omega
  calc 272 = 240 + 16 * 2 := by decide
    _ ≤ w z + ∑ v ∈ orbit (run1 1), w v := by
        have hsum : 16 * 2 ≤ ∑ v ∈ orbit (run1 1), w v := by
          calc 16 * 2 = ∑ _v ∈ orbit (run1 1), 2 := by simp [hcard]
            _ ≤ _ := Finset.sum_le_sum hw_orb
        omega
    _ = ∑ v ∈ insert z (orbit (run1 1)), w v := (Finset.sum_insert hnot).symm
    _ ≤ ∑ v ∈ U (run1 1), w v := Finset.sum_le_sum_of_subset hsub

lemma sum_U_run1_le_eight (r : Fin 17) (hr : r.val ≤ 8) : 272 ≤ ∑ v ∈ U (run1 r.val), w v := by
  have hr_cases : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨
      r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨ r.val = 8 := by omega
  rcases hr_cases with hv | hv | hv | hv | hv | hv | hv | hv | hv <;> rw [hv]
  · exact sum_U_periodic (run1 0) (by funext i; simp [rot, run1])
  · exact sum_U_run1_one
  · have ha : rot 8 (run1 2) ≠ run1 2 := by intro h; have := congrFun h 0; simp [rot, run1] at this
    have hH2 : (H2 (run1 2)).card = 2 := by rw [card_H2_eq_count16]; rfl
    have hbonf := card_U_bonferroni (run1 2) ha
    rw [hH2] at hbonf
    have hbon : 32 ≤ ∑ v ∈ U (run1 2), bonus v :=
      sum_bonus_two_orbits_ge (y₁ := run1 1) (y₂ := flip (run1 2) 8)
        (by rw [dist_eq_count16]; decide) (by rw [dist_eq_count16]; decide)
        (by intro h; have := congrFun h 0; simp [rot, run1] at this)
        (by intro h; have := congrFun h 1; simp [rot, flip, run1] at this)
        (by rw [weight_eq_count16, weight_eq_count16]; decide)
        (by rw [dist_eq_count16]; decide) (by rw [dist_eq_count16]; decide)
    rw [sum_w_eq_card_add_bonus]; omega
  · have ha : rot 8 (run1 3) ≠ run1 3 := by intro h; have := congrFun h 0; simp [rot, run1] at this
    have hH2 : (H2 (run1 3)).card = 2 := by rw [card_H2_eq_count16]; rfl
    have hbonf := card_U_bonferroni (run1 3) ha
    rw [hH2] at hbonf
    have h4in : run1 4 ∈ OddRuns := by
      simp only [OddRuns, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨(0, 0, 0), ?_⟩
      funext i; simp [oddRunWord, oddU, oddR, run1, Nat.mod_eq_of_lt i.isLt]
    have hbon : 32 ≤ ∑ v ∈ U (run1 3), bonus v :=
      sum_bonus_orbit_ge (y := run1 4) (by rw [dist_eq_count16]; decide)
        (by intro h; have := congrFun h 0; simp [rot, run1] at this) 2 (fun k => by
          have hk : rot k.val (run1 4) ∈ OddRuns := oddRuns_rot k.val h4in
          simp only [bonus, hk, ↓reduceIte]; omega)
    rw [sum_w_eq_card_add_bonus]; omega
  · have ha : rot 8 (run1 4) ≠ run1 4 := by intro h; have := congrFun h 0; simp [rot, run1] at this
    have hH2 : (H2 (run1 4)).card = 2 := by rw [card_H2_eq_count16]; rfl
    have hbonf := card_U_bonferroni (run1 4) ha
    rw [hH2] at hbonf
    have h4in : run1 4 ∈ OddRuns := by
      simp only [OddRuns, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨(0, 0, 0), ?_⟩
      funext i; simp [oddRunWord, oddU, oddR, run1, Nat.mod_eq_of_lt i.isLt]
    have hbon : 32 ≤ ∑ v ∈ U (run1 4), bonus v :=
      sum_bonus_orbit_ge (y := run1 4) (by simp [dist_self]) ha 2 (fun k => by
        have hk : rot k.val (run1 4) ∈ OddRuns := oddRuns_rot k.val h4in
        simp only [bonus, hk, ↓reduceIte]; omega)
    rw [sum_w_eq_card_add_bonus]; omega
  · have ha : rot 8 (run1 5) ≠ run1 5 := by intro h; have := congrFun h 0; simp [rot, run1] at this
    have hH2 : (H2 (run1 5)).card = 2 := by rw [card_H2_eq_count16]; rfl
    have hbonf := card_U_bonferroni (run1 5) ha
    rw [hH2] at hbonf
    have h4in : run1 4 ∈ OddRuns := by
      simp only [OddRuns, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨(0, 0, 0), ?_⟩
      funext i; simp [oddRunWord, oddU, oddR, run1, Nat.mod_eq_of_lt i.isLt]
    have hbon : 32 ≤ ∑ v ∈ U (run1 5), bonus v :=
      sum_bonus_orbit_ge (y := run1 4) (by rw [dist_eq_count16]; decide)
        (by intro h; have := congrFun h 0; simp [rot, run1] at this) 2 (fun k => by
          have hk : rot k.val (run1 4) ∈ OddRuns := oddRuns_rot k.val h4in
          simp only [bonus, hk, ↓reduceIte]; omega)
    rw [sum_w_eq_card_add_bonus]; omega
  · have ha : rot 8 (run1 6) ≠ run1 6 := by intro h; have := congrFun h 0; simp [rot, run1] at this
    have hH2 : (H2 (run1 6)).card = 2 := by rw [card_H2_eq_count16]; rfl
    have hbonf := card_U_bonferroni (run1 6) ha
    rw [hH2] at hbonf
    have h7in : run1 7 ∈ OddRuns := by
      simp only [OddRuns, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨(0, 1, 0), ?_⟩
      funext i; simp [oddRunWord, oddU, oddR, run1, Nat.mod_eq_of_lt i.isLt]
    have hbon : 32 ≤ ∑ v ∈ U (run1 6), bonus v :=
      sum_bonus_orbit_ge (y := run1 7) (by rw [dist_eq_count16]; decide)
        (by intro h; have := congrFun h 0; simp [rot, run1] at this) 2 (fun k => by
          have hk : rot k.val (run1 7) ∈ OddRuns := oddRuns_rot k.val h7in
          simp only [bonus, hk, ↓reduceIte]; omega)
    rw [sum_w_eq_card_add_bonus]; omega
  · have ha : rot 8 (run1 7) ≠ run1 7 := by intro h; have := congrFun h 0; simp [rot, run1] at this
    have hH2 : (H2 (run1 7)).card = 2 := by rw [card_H2_eq_count16]; rfl
    have hbonf := card_U_bonferroni (run1 7) ha
    rw [hH2] at hbonf
    have h7in : run1 7 ∈ OddRuns := by
      simp only [OddRuns, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨(0, 1, 0), ?_⟩
      funext i; simp [oddRunWord, oddU, oddR, run1, Nat.mod_eq_of_lt i.isLt]
    have hbon : 32 ≤ ∑ v ∈ U (run1 7), bonus v :=
      sum_bonus_orbit_ge (y := run1 7) (by simp [dist_self]) ha 2 (fun k => by
        have hk : rot k.val (run1 7) ∈ OddRuns := oddRuns_rot k.val h7in
        simp only [bonus, hk, ↓reduceIte]; omega)
    rw [sum_w_eq_card_add_bonus]; omega
  · have ha : rot 8 (run1 8) ≠ run1 8 := by intro h; have := congrFun h 0; simp [rot, run1] at this
    have hH2 : (H2 (run1 8)).card = 2 := by rw [card_H2_eq_count16]; rfl
    have hbonf := card_U_bonferroni (run1 8) ha
    rw [hH2] at hbonf
    have h7in : run1 7 ∈ OddRuns := by
      simp only [OddRuns, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨(0, 1, 0), ?_⟩
      funext i; simp [oddRunWord, oddU, oddR, run1, Nat.mod_eq_of_lt i.isLt]
    have hbon : 32 ≤ ∑ v ∈ U (run1 8), bonus v :=
      sum_bonus_orbit_ge (y := run1 7) (by rw [dist_eq_count16]; decide)
        (by intro h; have := congrFun h 0; simp [rot, run1] at this) 2 (fun k => by
          have hk : rot k.val (run1 7) ∈ OddRuns := oddRuns_rot k.val h7in
          simp only [bonus, hk, ↓reduceIte]; omega)
    rw [sum_w_eq_card_add_bonus]; omega

lemma sum_U_run1 (r : Fin 17) : 272 ≤ ∑ v ∈ U (run1 r.val), w v := by
  by_cases hle : r.val ≤ 8
  · exact sum_U_run1_le_eight r hle
  · have hcomp : comp (run1 r.val) = rot (16 - r.val) (run1 (16 - r.val)) := by
      funext i
      simp only [comp, rot, run1]
      have hi := i.isLt
      have hr := r.isLt
      by_cases hir : i.val < r.val
      · have h1 : ¬ (i.val + (16 - r.val)) % 16 < 16 - r.val := by omega
        simp [hir, h1]
      · have h1 : (i.val + (16 - r.val)) % 16 < 16 - r.val := by omega
        simp [hir, h1]
    rw [← sum_U_comp, hcomp, sum_U_rot]
    exact sum_U_run1_le_eight ⟨16 - r.val, by omega⟩ (by dsimp; omega)

lemma sum_U_near_period2 {a p : Word} (ha : rot 8 a ≠ a) (hH2 : (H2 a).card = 7)
    (hp2 : rot 2 p = p) (hp1 : rot 1 p ≠ p) (hd : dist p a ≤ 1) :
    272 ≤ ∑ v ∈ U a, w v := by
  have hbonf := card_U_bonferroni a ha
  rw [hH2] at hbonf
  have hpU : p ∈ U a := mem_U_of_dist_le_one a p hd
  have hp1U : rot 1 p ∈ U a := rot_mem_U 1 hpU
  have hsub : ({p, rot 1 p} : Finset Word) ⊆ U a := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hp4 : rot 4 p = p := by simpa using rot_eq_self_of_dvd hp2 2
  have hp2' : rot 2 (rot 1 p) = rot 1 p := by rw [rot_add, add_comm, ← rot_add, hp2]
  have hp4' : rot 4 (rot 1 p) = rot 1 p := by rw [rot_add, add_comm, ← rot_add, hp4]
  have hbon : 204 ≤ ∑ v ∈ U a, bonus v := by
    calc 204 ≤ ∑ v ∈ ({p, rot 1 p} : Finset Word), bonus v := by
          rw [Finset.sum_pair (Ne.symm hp1)]
          simp only [bonus, hp2, hp4, hp2', hp4', ↓reduceIte]
          omega
      _ ≤ ∑ v ∈ U a, bonus v := Finset.sum_le_sum_of_subset hsub
  rw [sum_w_eq_card_add_bonus]; omega

lemma sum_U_run2_false (r : Fin 9) : 272 ≤ ∑ v ∈ U (run2 false r.val), w v := by
  have hr : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨
      r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨ r.val = 8 := by omega
  have h4in : run2 false 4 ∈ EvenRuns := by
    simp only [EvenRuns, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨(0, false, 1, 0), ?_⟩
    funext i
    have hi := i.isLt
    simp only [evenRunWord, evenU, run2, Fin.val_zero, Fin.val_one, mul_zero, zero_add, one_mul, add_zero]
    split_ifs
    · rfl
    · rw [Nat.mod_eq_of_lt (by omega)]
  rcases hr with hv | hv | hv | hv | hv | hv | hv | hv | hv <;> rw [hv]
  · exact sum_U_periodic (run2 false 0) (by funext i; simp [rot, run2])
  · have heq : run2 false 1 = run1 1 := by
      funext i; have := i.isLt; simp only [run2, run1]
      split_ifs with h1
      · have : ¬ i.val < 1 := by omega
        simp [this]
      · have : (i.val / 2 < 1) ↔ (i.val < 1) := by omega
        simp [this]
    rw [heq]; exact sum_U_run1_one
  · have ha : rot 8 (run2 false 2) ≠ run2 false 2 := by
      intro h; have := congrFun h 0; simp [rot, run2] at this
    have hH2 : (H2 (run2 false 2)).card = 2 := by rw [card_H2_eq_count16]; rfl
    have hbonf := card_U_bonferroni (run2 false 2) ha
    rw [hH2] at hbonf
    have hbon : 32 ≤ ∑ v ∈ U (run2 false 2), bonus v :=
      sum_bonus_two_orbits_ge (y₁ := run2 false 1) (y₂ := flip (run2 false 2) 8)
        (by rw [dist_eq_count16]; decide) (by rw [dist_eq_count16]; decide)
        (by intro h; have := congrFun h 0; simp [rot, run2] at this)
        (by intro h; have := congrFun h 2; simp [rot, flip, run2] at this)
        (by rw [weight_eq_count16, weight_eq_count16]; decide)
        (by rw [dist_eq_count16]; decide) (by rw [dist_eq_count16]; decide)
    rw [sum_w_eq_card_add_bonus]; omega
  · have ha : rot 8 (run2 false 3) ≠ run2 false 3 := by
      intro h; have := congrFun h 0; simp [rot, run2] at this
    have hH2 : (H2 (run2 false 3)).card = 2 := by rw [card_H2_eq_count16]; rfl
    have hbonf := card_U_bonferroni (run2 false 3) ha
    rw [hH2] at hbonf
    have hbon : 32 ≤ ∑ v ∈ U (run2 false 3), bonus v :=
      sum_bonus_orbit_ge (y := run2 false 4) (by rw [dist_eq_count16]; decide)
        (by intro h; have := congrFun h 0; simp [rot, run2] at this) 2 (fun k => by
          have hk : rot k.val (run2 false 4) ∈ EvenRuns := evenRuns_rot k.val h4in
          simp only [bonus, hk, ↓reduceIte]; omega)
    rw [sum_w_eq_card_add_bonus]; omega
  · have ha : rot 8 (run2 false 4) ≠ run2 false 4 := by
      intro h; have := congrFun h 0; simp [rot, run2] at this
    have hH2 : (H2 (run2 false 4)).card = 2 := by rw [card_H2_eq_count16]; rfl
    have hbonf := card_U_bonferroni (run2 false 4) ha
    rw [hH2] at hbonf
    have hbon : 32 ≤ ∑ v ∈ U (run2 false 4), bonus v :=
      sum_bonus_orbit_ge (y := run2 false 4) (by simp [dist_self]) ha 2 (fun k => by
        have hk : rot k.val (run2 false 4) ∈ EvenRuns := evenRuns_rot k.val h4in
        simp only [bonus, hk, ↓reduceIte]; omega)
    rw [sum_w_eq_card_add_bonus]; omega
  · have ha : rot 8 (run2 false 5) ≠ run2 false 5 := by
      intro h; have := congrFun h 2; simp [rot, run2] at this
    have hH2 : (H2 (run2 false 5)).card = 2 := by rw [card_H2_eq_count16]; rfl
    have hbonf := card_U_bonferroni (run2 false 5) ha
    rw [hH2] at hbonf
    have hbon : 32 ≤ ∑ v ∈ U (run2 false 5), bonus v :=
      sum_bonus_orbit_ge (y := run2 false 4) (by rw [dist_eq_count16]; decide)
        (by intro h; have := congrFun h 0; simp [rot, run2] at this) 2 (fun k => by
          have hk : rot k.val (run2 false 4) ∈ EvenRuns := evenRuns_rot k.val h4in
          simp only [bonus, hk, ↓reduceIte]; omega)
    rw [sum_w_eq_card_add_bonus]; omega
  · have ha : rot 8 (run2 false 6) ≠ run2 false 6 := by
      intro h; have := congrFun h 4; simp [rot, run2] at this
    have hH2 : (H2 (run2 false 6)).card = 2 := by rw [card_H2_eq_count16]; rfl
    have hbonf := card_U_bonferroni (run2 false 6) ha
    rw [hH2] at hbonf
    have hbon : 32 ≤ ∑ v ∈ U (run2 false 6), bonus v :=
      sum_bonus_two_orbits_ge (y₁ := run2 false 7) (y₂ := flip (run2 false 6) 4)
        (by rw [dist_eq_count16]; decide) (by rw [dist_eq_count16]; decide)
        (by intro h; have := congrFun h 6; simp [rot, run2] at this)
        (by intro h; have := congrFun h 6; simp [rot, flip, run2] at this)
        (by rw [weight_eq_count16, weight_eq_count16]; decide)
        (by rw [dist_eq_count16]; decide) (by rw [dist_eq_count16]; decide)
    rw [sum_w_eq_card_add_bonus]; omega
  · exact sum_U_near_period2 (p := run2 false 8)
      (by intro h; have := congrFun h 6; simp [rot, run2] at this)
      (by rw [card_H2_eq_count16]; rfl)
      (by
        funext i; have := i.isLt; simp only [rot, run2]
        have hpar : (i.val + 2) % 16 % 2 = i.val % 2 := by omega
        have h1 : (i.val + 2) % 16 / 2 < 8 := by omega
        have h2 : i.val / 2 < 8 := by omega
        simp [hpar, h1, h2])
      (by intro h; have := congrFun h 0; simp [rot, run2] at this)
      (by rw [dist_eq_count16]; decide)
  · exact sum_U_periodic (run2 false 8) (by
      funext i; have := i.isLt; simp only [rot, run2]
      have hpar : (i.val + 8) % 16 % 2 = i.val % 2 := by omega
      have h1 : (i.val + 8) % 16 / 2 < 8 := by omega
      have h2 : i.val / 2 < 8 := by omega
      simp [hpar, h1, h2])

lemma sum_U_run2 (b : Bool) (r : Fin 9) : 272 ≤ ∑ v ∈ U (run2 b r.val), w v := by
  cases b
  · exact sum_U_run2_false r
  · have hcomp : comp (run2 true r.val) = rot (2 * (8 - r.val)) (run2 false (8 - r.val)) := by
      funext i
      have hi := i.isLt
      have hr := r.isLt
      simp only [comp, rot, run2]
      have hpar : (i.val + 2 * (8 - r.val)) % 16 % 2 = i.val % 2 := by omega
      rw [hpar]
      split_ifs with h1
      · rfl
      · have hdiv : (i.val + 2 * (8 - r.val)) % 16 / 2 = (i.val / 2 + (8 - r.val)) % 8 := by omega
        rw [hdiv]
        by_cases hir : i.val / 2 < r.val
        · have h2 : ¬ (i.val / 2 + (8 - r.val)) % 8 < 8 - r.val := by omega
          simp [hir, h2]
        · have h2 : (i.val / 2 + (8 - r.val)) % 8 < 8 - r.val := by omega
          simp [hir, h2]
    rw [← sum_U_comp, hcomp, sum_U_rot]
    exact sum_U_run2_false ⟨8 - r.val, by omega⟩

lemma sum_U_near_period4 {a p : Word} (ha : rot 8 a ≠ a) (hH2 : (H2 a).card = 3)
    (hp4 : rot 4 p = p) (hp2 : rot 2 p ≠ p) (hd : dist p a ≤ 1) :
    272 ≤ ∑ v ∈ U a, w v := by
  have hbonf := card_U_bonferroni a ha
  rw [hH2] at hbonf
  have hinj : Function.Injective fun k : Fin 4 => rot k.val p := by
    intro k₁ k₂ h
    dsimp only at h
    by_contra hne
    have hval : k₁.val ≠ k₂.val := fun hv => hne (Fin.ext hv)
    let d : ℕ := (k₂.val + (4 - k₁.val)) % 4
    have hrot : rot d p = p := by
      have h1 : rot (4 - k₁.val + k₂.val) p = p := by
        rw [← rot_add, ← h, rot_add, Nat.sub_add_cancel (le_of_lt k₁.isLt), hp4]
      have hq : 4 - k₁.val + k₂.val = ((4 - k₁.val + k₂.val) / 4) * 4 + d := by dsimp [d]; omega
      rw [hq, add_comm, ← rot_add, rot_eq_self_of_dvd hp4] at h1
      exact h1
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by dsimp [d]; omega
    apply hp2
    rcases hd_cases with hd1 | hd2 | hd3
    · rw [hd1] at hrot; simpa using rot_eq_self_of_dvd hrot 2
    · rwa [hd2] at hrot
    · rw [hd3] at hrot
      have h6 := rot_eq_self_of_dvd hrot 2
      rw [show 2 * 3 = 2 + 4 by omega, ← rot_add, hp4] at h6
      exact h6
  have hsub : (Finset.univ.image fun k : Fin 4 => rot k.val p) ⊆ U a := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨k, rfl⟩ := hv
    exact rot_mem_U k.val (mem_U_of_dist_le_one a p hd)
  have hbon : 136 ≤ ∑ v ∈ U a, bonus v := by
    calc 136 = ∑ _k : Fin 4, 34 := by simp
      _ ≤ ∑ k : Fin 4, bonus (rot k.val p) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hr4 : rot 4 (rot k.val p) = rot k.val p := by
            rw [rot_add, add_comm, ← rot_add, hp4]
          simp only [bonus, hr4, ↓reduceIte]; omega
      _ = ∑ v ∈ Finset.univ.image (fun k : Fin 4 => rot k.val p), bonus v :=
          (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
      _ ≤ ∑ v ∈ U a, bonus v := Finset.sum_le_sum_of_subset hsub
  rw [sum_w_eq_card_add_bonus]; omega

lemma sum_U_run4_one (b₁ b₂ b₃ : Bool) : 272 ≤ ∑ v ∈ U (run4 b₁ b₂ b₃ 1), w v := by
  have hp4 : rot 4 (run4 b₁ b₂ b₃ 0) = run4 b₁ b₂ b₃ 0 := by
    funext i; have := i.isLt
    simp only [rot, run4]
    have hmod : (i.val + 4) % 16 % 4 = i.val % 4 := by omega
    rw [hmod]
    have hcases : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [h]
  cases b₁ <;> cases b₂ <;> cases b₃
  · have heq : run4 false false false 1 = run1 1 := by
      funext i; have := i.isLt; simp only [run4, run1]
      have hcases : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · simp only [h0]
        have : (i.val / 4 < 1) ↔ (i.val < 1) := by omega
        simp [this]
      · simp only [h1]
        have : ¬ i.val < 1 := by omega
        simp [this]
      · simp only [h2]
        have : ¬ i.val < 1 := by omega
        simp [this]
      · simp only [h3]
        have : ¬ i.val < 1 := by omega
        simp [this]
    rw [heq]; exact sum_U_run1_one
  · exact sum_U_near_period4 (p := run4 false false true 0)
      (by intro h; have := congrFun h 0; simp [rot, run4] at this)
      (by rw [card_H2_eq_count16]; rfl) hp4
      (by intro h; have := congrFun h 1; simp [rot, run4] at this)
      (by rw [dist_eq_count16]; decide)
  · exact sum_U_near_period4 (p := run4 false true false 0)
      (by intro h; have := congrFun h 0; simp [rot, run4] at this)
      (by rw [card_H2_eq_count16]; rfl) hp4
      (by intro h; have := congrFun h 0; simp [rot, run4] at this)
      (by rw [dist_eq_count16]; decide)
  · exact sum_U_near_period4 (p := run4 false true true 0)
      (by intro h; have := congrFun h 0; simp [rot, run4] at this)
      (by rw [card_H2_eq_count16]; rfl) hp4
      (by intro h; have := congrFun h 0; simp [rot, run4] at this)
      (by rw [dist_eq_count16]; decide)
  · exact sum_U_near_period4 (p := run4 true false false 0)
      (by intro h; have := congrFun h 0; simp [rot, run4] at this)
      (by rw [card_H2_eq_count16]; rfl) hp4
      (by intro h; have := congrFun h 1; simp [rot, run4] at this)
      (by rw [dist_eq_count16]; decide)
  · exact sum_U_near_period2 (p := run4 true false true 0)
      (by intro h; have := congrFun h 0; simp [rot, run4] at this)
      (by rw [card_H2_eq_count16]; rfl)
      (by
        funext i; have := i.isLt; simp only [rot, run4]
        have hcases : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
        rcases hcases with h0 | h1 | h2 | h3
        · have hm : (i.val + 2) % 16 % 4 = 2 := by omega
          simp [h0, hm]
        · have hm : (i.val + 2) % 16 % 4 = 3 := by omega
          simp [h1, hm]
        · have hm : (i.val + 2) % 16 % 4 = 0 := by omega
          simp [h2, hm]
        · have hm : (i.val + 2) % 16 % 4 = 1 := by omega
          simp [h3, hm])
      (by intro h; have := congrFun h 0; simp [rot, run4] at this)
      (by rw [dist_eq_count16]; decide)
  · exact sum_U_near_period4 (p := run4 true true false 0)
      (by intro h; have := congrFun h 0; simp [rot, run4] at this)
      (by rw [card_H2_eq_count16]; rfl) hp4
      (by intro h; have := congrFun h 0; simp [rot, run4] at this)
      (by rw [dist_eq_count16]; decide)
  · exact sum_U_near_period4 (p := run4 true true true 0)
      (by intro h; have := congrFun h 0; simp [rot, run4] at this)
      (by rw [card_H2_eq_count16]; rfl) hp4
      (by intro h; have := congrFun h 0; simp [rot, run4] at this)
      (by rw [dist_eq_count16]; decide)

lemma sum_U_run4_two (b₁ b₂ b₃ : Bool) : 272 ≤ ∑ v ∈ U (run4 b₁ b₂ b₃ 2), w v := by
  have ha : rot 8 (run4 b₁ b₂ b₃ 2) ≠ run4 b₁ b₂ b₃ 2 := by
    intro h; have := congrFun h 0; simp [rot, run4] at this
  have hH2 : (H2 (run4 b₁ b₂ b₃ 2)).card = 2 := by
    rw [card_H2_eq_count16]
    cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
  have hbonf := card_U_bonferroni (run4 b₁ b₂ b₃ 2) ha
  rw [hH2] at hbonf
  have hbon : 32 ≤ ∑ v ∈ U (run4 b₁ b₂ b₃ 2), bonus v :=
    sum_bonus_two_orbits_ge (y₁ := run4 b₁ b₂ b₃ 1) (y₂ := run4 b₁ b₂ b₃ 3)
      (by rw [dist_eq_count16]; cases b₁ <;> cases b₂ <;> cases b₃ <;> decide)
      (by rw [dist_eq_count16]; cases b₁ <;> cases b₂ <;> cases b₃ <;> decide)
      (by intro h; have := congrFun h 0; simp [rot, run4] at this)
      (by intro h; have := congrFun h 4; simp [rot, run4] at this)
      (by rw [weight_eq_count16, weight_eq_count16]; cases b₁ <;> cases b₂ <;> cases b₃ <;> decide)
      (by rw [dist_eq_count16]; cases b₁ <;> cases b₂ <;> cases b₃ <;> decide)
      (by rw [dist_eq_count16]; cases b₁ <;> cases b₂ <;> cases b₃ <;> decide)
  rw [sum_w_eq_card_add_bonus]; omega

lemma sum_U_run4 (b₁ b₂ b₃ : Bool) (r : Fin 5) : 272 ≤ ∑ v ∈ U (run4 b₁ b₂ b₃ r.val), w v := by
  have hr : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 := by omega
  rcases hr with hv | hv | hv | hv | hv <;> rw [hv]
  · exact sum_U_periodic (run4 b₁ b₂ b₃ 0) (by
      funext i; have := i.isLt; simp only [rot, run4]
      have hmod : (i.val + 8) % 16 % 4 = i.val % 4 := by omega
      rw [hmod]
      have hcases : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
      rcases hcases with h | h | h | h <;> simp [h])
  · exact sum_U_run4_one b₁ b₂ b₃
  · exact sum_U_run4_two b₁ b₂ b₃
  · have hcomp : comp (run4 b₁ b₂ b₃ 3) = rot 4 (run4 (!b₁) (!b₂) (!b₃) 1) := by
      funext i; have := i.isLt; simp only [comp, rot, run4]
      have hmod : (i.val + 4) % 16 % 4 = i.val % 4 := by omega
      rw [hmod]
      have hcases : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · simp only [h0]
        have hdiv : (i.val + 4) % 16 / 4 = (i.val / 4 + 1) % 4 := by omega
        rw [hdiv]
        by_cases hlt : i.val / 4 < 3
        · have h1 : ¬ (i.val / 4 + 1) % 4 < 1 := by omega
          simp [hlt, h1]
        · have h1 : (i.val / 4 + 1) % 4 < 1 := by omega
          simp [hlt, h1]
      · simp [h1]
      · simp [h2]
      · simp [h3]
    rw [← sum_U_comp, hcomp, sum_U_rot]
    exact sum_U_run4_one (!b₁) (!b₂) (!b₃)
  · exact sum_U_periodic (run4 b₁ b₂ b₃ 4) (by
      funext i; have := i.isLt; simp only [rot, run4]
      have hmod : (i.val + 8) % 16 % 4 = i.val % 4 := by omega
      rw [hmod]
      have hcases : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · have hlt1 : (i.val + 8) % 16 / 4 < 4 := by omega
        have hlt2 : i.val / 4 < 4 := by omega
        simp [h0, hlt1, hlt2]
      · simp [h1]
      · simp [h2]
      · simp [h3])

lemma sum_U_ge_272 (a : Word) : 272 ≤ ∑ v ∈ U a, w v := by
  by_cases h8 : rot 8 a = a
  · exact sum_U_periodic a h8
  · by_cases hH2_small : ∃ h : Fin 16, h.val ≠ 0 ∧ h.val ≠ 8 ∧ dist a (rot h.val a) ≤ 2
    · obtain ⟨h, hh0, hh8, hdist⟩ := hH2_small
      have hsmall : ∃ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) ∧
          dist a (rot k a) ≤ 2 := by
        by_cases hlt : h.val < 8
        · exact ⟨h.val, by omega, hdist⟩
        · refine ⟨16 - h.val, by omega, ?_⟩
          have hsym := dist_rot_symm h.val a
          rw [Nat.mod_eq_of_lt h.isLt] at hsym
          rwa [hsym]
      obtain ⟨k, hk, hdk⟩ := hsmall
      have h_perm_h1 : ∀ m : ℕ, m % 2 = 1 → dist a (rot m a) ≤ 2 → 272 ≤ ∑ v ∈ U a, w v := by
        intro m hm hdm
        rw [← sum_U_perm m hm]
        have hd1 : dist (perm m a) (rot 1 (perm m a)) ≤ 2 := by
          rw [rot_perm, mul_one, dist_perm m hm]; exact hdm
        obtain ⟨s, r, hs⟩ := classify_h1 hd1
        rw [← sum_U_rot s.val, hs]
        exact sum_U_run1 r
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h_perm_h1 1 (by omega) hdk
      · obtain ⟨s, b, r, hs⟩ := classify_h2 hdk
        rw [← sum_U_rot s.val, hs]
        exact sum_U_run2 b r
      · exact h_perm_h1 3 (by omega) hdk
      · obtain ⟨s, b₁, b₂, b₃, r, hs⟩ := classify_h4 hdk
        rw [← sum_U_rot s.val, hs]
        exact sum_U_run4 b₁ b₂ b₃ r
      · exact h_perm_h1 5 (by omega) hdk
      · rw [← sum_U_perm 3 (by omega)]
        have hd2 : dist (perm 3 a) (rot 2 (perm 3 a)) ≤ 2 := by
          rw [rot_perm, dist_perm 3 (by omega)]; exact hdk
        obtain ⟨s, b, r, hs⟩ := classify_h2 hd2
        rw [← sum_U_rot s.val, hs]
        exact sum_U_run2 b r
      · exact h_perm_h1 7 (by omega) hdk
    · push Not at hH2_small
      by_cases hd8 : dist a (rot 8 a) ≤ 2
      · have hH2_le : (H2 a).card ≤ 1 := by
          have hsub : H2 a ⊆ {⟨8, by omega⟩} := by
            intro h hh
            simp only [H2, Finset.mem_filter, Finset.mem_univ, true_and] at hh
            simp only [Finset.mem_singleton]
            by_contra hne
            have hh8 : h.val ≠ 8 := fun hv => hne (Fin.ext hv)
            have := hH2_small h hh.1 hh8
            omega
          exact (Finset.card_le_card hsub).trans (by simp)
        have hbonf := card_U_bonferroni a h8
        have hbon : 16 ≤ ∑ v ∈ U a, bonus v :=
          sum_bonus_orbit_ge (y := a) (by simp [dist_self]) h8 1 (fun k => by
            have hk : dist (rot k.val a) (rot 8 (rot k.val a)) ≤ 2 := by
              rw [rot_add, add_comm, ← rot_add, dist_rot]; exact hd8
            simp only [bonus, hk, ↓reduceIte]; omega)
        rw [sum_w_eq_card_add_bonus]; omega
      · have hH2_zero : (H2 a).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro h hh
          simp only [H2, Finset.mem_filter, Finset.mem_univ, true_and] at hh
          by_cases hh8 : h.val = 8
          · rw [hh8] at hh; exact hd8 hh.2
          · have := hH2_small h hh.1 hh8; omega
        have hbonf := card_U_bonferroni a h8
        rw [hH2_zero] at hbonf
        rw [sum_w_eq_card_add_bonus]; omega

lemma packing_contradiction (Uall : Finset Word) (hUall : ∀ v : Word, v ∈ Uall)
    (hcard : Uall.card ≤ 65536) (g : (Fin 8 → Bool) → Word)
    (hdist : ∀ x₁ x₂ : Fin 8 → Bool, x₁ ≠ x₂ → 2 < circDist (by omega) (g x₁) (g x₂)) :
    False := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 8 → Bool)))
      (fun x => U (g x)) := by
    intro x₁ _ x₂ _ hne
    exact U_disjoint (g x₁) (g x₂) (hdist x₁ x₂ hne)
  have h1 : 256 * 272 ≤ ∑ x : Fin 8 → Bool, ∑ v ∈ U (g x), w v := by
    calc 256 * 272 = ∑ _x : Fin 8 → Bool, 272 := by
          rw [sum_const_fin_bool]
          rfl
      _ ≤ ∑ x : Fin 8 → Bool, ∑ v ∈ U (g x), w v :=
          Finset.sum_le_sum fun x _ => sum_U_ge_272 (g x)
  have h2 : (∑ x : Fin 8 → Bool, ∑ v ∈ U (g x), w v) ≤ ∑ v ∈ Uall, w v := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset fun v _ => hUall v
  have h3 := sum_w_lt Uall hcard
  exact Nat.lt_irrefl _ (lt_of_le_of_lt (h1.trans h2) h3)

end Mo488814

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488814.main) := by
  intro hmain
  obtain ⟨g, _, hdist⟩ := hmain 8 (by decide)
  exact Mo488814.packing_contradiction Finset.univ Finset.mem_univ
    (by rw [Mo488814.card_fin_bool]; decide) g hdist
