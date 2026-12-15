-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_392596

namespace MO392596Proof

open OMA.S_mo_392596 (Plane triangle)

noncomputable section

/-! ### Section 1: Basic Plane coordinates, distances, determinants, triangles -/

def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]
def cx (p : Plane) : ℝ := p.ofLp 0
def cy (p : Plane) : ℝ := p.ofLp 1

lemma cx_pt (x y : ℝ) : cx (pt x y) = x := rfl
lemma cy_pt (x y : ℝ) : cy (pt x y) = y := rfl

lemma plane_ext {p q : Plane} (hx : cx p = cx q) (hy : cy p = cy q) : p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

lemma cx_zero : cx 0 = 0 := rfl
lemma cy_zero : cy 0 = 0 := rfl
lemma cx_add (p q : Plane) : cx (p + q) = cx p + cx q := rfl
lemma cy_add (p q : Plane) : cy (p + q) = cy p + cy q := rfl
lemma cx_sub (p q : Plane) : cx (p - q) = cx p - cx q := rfl
lemma cy_sub (p q : Plane) : cy (p - q) = cy p - cy q := rfl
lemma cx_neg (p : Plane) : cx (-p) = -cx p := rfl
lemma cy_neg (p : Plane) : cy (-p) = -cy p := rfl
lemma cx_smul (r : ℝ) (p : Plane) : cx (r • p) = r * cx p := rfl
lemma cy_smul (r : ℝ) (p : Plane) : cy (r • p) = r * cy p := rfl

lemma cx_sum {ι : Type*} (s : Finset ι) (f : ι → Plane) :
    cx (∑ i ∈ s, f i) = ∑ i ∈ s, cx (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cx_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, cx_add, ih]

lemma cy_sum {ι : Type*} (s : Finset ι) (f : ι → Plane) :
    cy (∑ i ∈ s, f i) = ∑ i ∈ s, cy (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cy_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, cy_add, ih]

lemma dist_sq_eq (p q : Plane) : dist p q ^ 2 = (cx p - cx q) ^ 2 + (cy p - cy q) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq, cx, cy]

lemma norm_sq_eq (p : Plane) : ‖p‖ ^ 2 = cx p ^ 2 + cy p ^ 2 := by
  have h := dist_sq_eq p 0
  rw [dist_zero_right] at h
  simpa [cx_zero, cy_zero] using h

lemma dist_eq_of_sq {p q : Plane} {r : ℝ} (hr : 0 ≤ r)
    (h : (cx p - cx q) ^ 2 + (cy p - cy q) ^ 2 = r ^ 2) : dist p q = r := by
  have hsq : dist p q ^ 2 = r ^ 2 := by rw [dist_sq_eq, h]
  nlinarith [dist_nonneg (x := p) (y := q)]

lemma dist_le_of_sq {p q : Plane} {r : ℝ} (hr : 0 ≤ r)
    (h : (cx p - cx q) ^ 2 + (cy p - cy q) ^ 2 ≤ r ^ 2) : dist p q ≤ r := by
  have hsq : dist p q ^ 2 ≤ r ^ 2 := by rw [dist_sq_eq]; exact h
  nlinarith [dist_nonneg (x := p) (y := q)]

def det2 (u v : Plane) : ℝ := cx u * cy v - cy u * cx v
def dot2 (u v : Plane) : ℝ := cx u * cx v + cy u * cy v

lemma det2_add_left (u v w : Plane) : det2 (u + v) w = det2 u w + det2 v w := by
  unfold det2; simp only [cx_add, cy_add]; ring

lemma det2_add_right (u v w : Plane) : det2 u (v + w) = det2 u v + det2 u w := by
  unfold det2; simp only [cx_add, cy_add]; ring

lemma det2_smul_left (r : ℝ) (u v : Plane) : det2 (r • u) v = r * det2 u v := by
  unfold det2; simp only [cx_smul, cy_smul]; ring

lemma det2_smul_right (r : ℝ) (u v : Plane) : det2 u (r • v) = r * det2 u v := by
  unfold det2; simp only [cx_smul, cy_smul]; ring

lemma det2_self (u : Plane) : det2 u u = 0 := by unfold det2; ring
lemma det2_swap (u v : Plane) : det2 u v = -det2 v u := by unfold det2; ring
lemma det2_zero_left (v : Plane) : det2 0 v = 0 := by unfold det2; simp [cx_zero, cy_zero]
lemma det2_zero_right (u : Plane) : det2 u 0 = 0 := by unfold det2; simp [cx_zero, cy_zero]

lemma cramer2 (u v x : Plane) (hD : det2 u v ≠ 0) :
    x = (det2 x v / det2 u v) • u + (det2 u x / det2 u v) • v := by
  apply plane_ext
  · simp only [cx_add, cx_smul]
    have h1 : det2 u v * cx x = det2 x v * cx u + det2 u x * cx v := by unfold det2; ring
    have h2 : det2 x v / det2 u v * cx u + det2 u x / det2 u v * cx v =
        (det2 x v * cx u + det2 u x * cx v) / det2 u v := by ring
    rw [h2, ← h1, mul_div_cancel_left₀ _ hD]
  · simp only [cy_add, cy_smul]
    have h1 : det2 u v * cy x = det2 x v * cy u + det2 u x * cy v := by unfold det2; ring
    have h2 : det2 x v / det2 u v * cy u + det2 u x / det2 u v * cy v =
        (det2 x v * cy u + det2 u x * cy v) / det2 u v := by ring
    rw [h2, ← h1, mul_div_cancel_left₀ _ hD]

lemma affineIndependent_of_det2_ne_zero (v : Fin 3 → Plane)
    (h : det2 (v 1 - v 0) (v 2 - v 0) ≠ 0) : AffineIndependent ℝ v := by
  rw [affineIndependent_iff]
  intro s w hsum hcomb e he
  let w' : Fin 3 → ℝ := fun i => if i ∈ s then w i else 0
  have hw_sum : w' 0 + w' 1 + w' 2 = 0 := by
    have h1 : ∑ i : Fin 3, w' i = ∑ i ∈ s, w i := by
      rw [← Finset.sum_filter]
      congr 1; ext i; simp
    rw [Fin.sum_univ_three] at h1
    linarith
  have hw_comb : w' 0 • v 0 + w' 1 • v 1 + w' 2 • v 2 = 0 := by
    have h1 : ∑ i : Fin 3, w' i • v i = ∑ i ∈ s, w i • v i := by
      have : ∀ i : Fin 3, w' i • v i = if i ∈ s then w i • v i else 0 := by
        intro i; by_cases hi : i ∈ s <;> simp [w', hi]
      simp_rw [this, ← Finset.sum_filter]
      congr 1; ext i; simp
    rw [Fin.sum_univ_three] at h1
    rw [h1, hcomb]
  have hrel : w' 1 • (v 1 - v 0) + w' 2 • (v 2 - v 0) = 0 := by
    have h0 : w' 0 = -(w' 1 + w' 2) := by linarith
    rw [h0] at hw_comb
    calc
      w' 1 • (v 1 - v 0) + w' 2 • (v 2 - v 0)
          = -(w' 1 + w' 2) • v 0 + w' 1 • v 1 + w' 2 • v 2 := by
            apply plane_ext <;> simp [cx_add, cy_add, cx_sub, cy_sub, cx_smul, cy_smul] <;> ring
      _ = 0 := hw_comb
  have hw1 : w' 1 = 0 := by
    have hd := congrArg (fun u => det2 u (v 2 - v 0)) hrel
    rw [det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero,
      det2_zero_left] at hd
    exact (mul_eq_zero.mp hd).resolve_right h
  have hw2 : w' 2 = 0 := by
    have hd := congrArg (fun u => det2 (v 1 - v 0) u) hrel
    rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add,
      det2_zero_right] at hd
    exact (mul_eq_zero.mp hd).resolve_right h
  have hw0 : w' 0 = 0 := by linarith
  have hwe : w' e = 0 := by fin_cases e <;> assumption
  simpa [w', he] using hwe

lemma mem_triangle_iff (v : Fin 3 → Plane) (p : Plane) :
    p ∈ triangle v ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        p = a • v 0 + b • v 1 + c • v 2 := by
  constructor
  · intro hp
    let T : Set Plane := { q | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      q = a • v 0 + b • v 1 + c • v 2 }
    have hconv : Convex ℝ T := by
      intro x hx y hy s t hs ht hst
      rcases hx with ⟨a1, b1, c1, ha1, hb1, hc1, h1, rfl⟩
      rcases hy with ⟨a2, b2, c2, ha2, hb2, hc2, h2, rfl⟩
      refine ⟨s * a1 + t * a2, s * b1 + t * b2, s * c1 + t * c2,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      apply plane_ext <;> simp [cx_add, cy_add, cx_smul, cy_smul] <;> ring
    have hsub : Set.range v ⊆ T := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    exact convexHull_min hsub hconv hp
  · rintro ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
    have h0 : v 0 ∈ triangle v := subset_convexHull ℝ _ ⟨0, rfl⟩
    have h1 : v 1 ∈ triangle v := subset_convexHull ℝ _ ⟨1, rfl⟩
    have h2 : v 2 ∈ triangle v := subset_convexHull ℝ _ ⟨2, rfl⟩
    have hconv : Convex ℝ (triangle v) := convex_convexHull ℝ _
    by_cases hbc : b + c = 0
    · have hb0 : b = 0 := by linarith
      have hc0 : c = 0 := by linarith
      have ha1 : a = 1 := by linarith
      simpa [ha1, hb0, hc0] using h0
    · have hbc_pos : 0 < b + c := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
      have h12 : (b / (b + c)) • v 1 + (c / (b + c)) • v 2 ∈ triangle v :=
        hconv h1 h2 (div_nonneg hb hbc_pos.le) (div_nonneg hc hbc_pos.le)
          (by field_simp)
      have hall := hconv h0 h12 ha hbc_pos.le (by linarith)
      convert hall using 1
      apply plane_ext <;> simp [cx_add, cy_add, cx_smul, cy_smul] <;> field_simp <;> ring

lemma diam_triangle_eq (v : Fin 3 → Plane) (d : ℝ) (hd : 0 ≤ d)
    (h01 : dist (v 0) (v 1) ≤ d) (h12 : dist (v 1) (v 2) ≤ d) (h02 : dist (v 0) (v 2) ≤ d)
    (hmax : dist (v 0) (v 1) = d ∨ dist (v 1) (v 2) = d ∨ dist (v 0) (v 2) = d) :
    Metric.diam (triangle v) = d := by
  have hall_vert : ∀ i j : Fin 3, dist (v i) (v j) ≤ d := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [dist_self] using hd
    · exact h01
    · exact h02
    · rw [dist_comm]; exact h01
    · simpa [dist_self] using hd
    · exact h12
    · rw [dist_comm]; exact h02
    · rw [dist_comm]; exact h12
    · simpa [dist_self] using hd
  have hle : Metric.diam (triangle v) ≤ d := by
    apply Metric.diam_le_of_forall_dist_le hd
    intro x hx y hy
    have hxv : ∀ i : Fin 3, dist x (v i) ≤ d := by
      intro i
      have hsub : triangle v ⊆ Metric.closedBall (v i) d := by
        apply convexHull_min _ (convex_closedBall (v i) d)
        rintro _ ⟨j, rfl⟩
        exact Metric.mem_closedBall.mpr (hall_vert j i)
      exact Metric.mem_closedBall.mp (hsub hx)
    have hsuby : triangle v ⊆ Metric.closedBall x d := by
      apply convexHull_min _ (convex_closedBall x d)
      rintro _ ⟨i, rfl⟩
      rw [Metric.mem_closedBall, dist_comm]
      exact hxv i
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (hsuby hy)
  have hge : d ≤ Metric.diam (triangle v) := by
    have hbdd : Bornology.IsBounded (triangle v) :=
      ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)).isBounded
    have hm : ∀ i : Fin 3, v i ∈ triangle v := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
    rcases hmax with h | h | h
    · rw [← h]; exact Metric.dist_le_diam_of_mem hbdd (hm 0) (hm 1)
    · rw [← h]; exact Metric.dist_le_diam_of_mem hbdd (hm 1) (hm 2)
    · rw [← h]; exact Metric.dist_le_diam_of_mem hbdd (hm 0) (hm 2)
  exact le_antisymm hle hge

lemma mem_interior_ball {S : Set Plane} {p : Plane} (hp : p ∈ interior S) :
    ∃ ε > 0, Metric.ball p ε ⊆ S :=
  Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)

lemma pos_of_mem_interior_of_affine_nonneg {S : Set Plane} {p : Plane}
    (hp : p ∈ interior S) (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hS : ∀ q ∈ S, 0 ≤ a * cx q + b * cy q + c) :
    0 < a * cx p + b * cy p + c := by
  obtain ⟨ε, hε, hball⟩ := mem_interior_ball hp
  let v := pt a b
  have hv_sq : ‖v‖ ^ 2 = a ^ 2 + b ^ 2 := by rw [norm_sq_eq]; rfl
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · positivity
    · positivity
  have hv_pos : 0 < ‖v‖ := by
    by_contra h
    push Not at h
    have h0 : ‖v‖ = 0 := le_antisymm h (norm_nonneg v)
    rw [h0] at hv_sq
    linarith
  let t := ε / (2 * ‖v‖)
  have ht_pos : 0 < t := by positivity
  let q := p - t • v
  have hq_ball : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : q - p = -(t • v) := by simp [q]
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have : t * ‖v‖ = ε / 2 := by dsimp [t]; field_simp
    linarith
  have hqS : 0 ≤ a * cx q + b * cy q + c := hS q (hball hq_ball)
  have hval : a * cx q + b * cy q + c = (a * cx p + b * cy p + c) - t * (a ^ 2 + b ^ 2) := by
    simp only [q, cx_sub, cy_sub, cx_smul, cy_smul, v, cx_pt, cy_pt]
    ring
  have hdrop : 0 < t * (a ^ 2 + b ^ 2) := mul_pos ht_pos hab_pos
  linarith

/-! ### Section 2: Partition structures, rigid motions, and combinators -/

structure TriPartition (S : Set Plane) where
  count : ℕ
  verts : Fin count → Fin 3 → Plane
  pos_count : 0 < count
  indep : ∀ i, AffineIndependent ℝ (verts i)
  cover : (⋃ i, triangle (verts i)) = S
  disj : Pairwise (fun i j => Disjoint (interior (triangle (verts i))) (interior (triangle (verts j))))

structure EqualDiamPartition (S : Set Plane) (d : ℝ) extends TriPartition S where
  diam_eq : ∀ i, Metric.diam (triangle (verts i)) = d

structure RigidMotion where
  origin : Plane
  e1 : Plane
  e2 : Plane
  norm1 : cx e1 ^ 2 + cy e1 ^ 2 = 1
  norm2 : cx e2 ^ 2 + cy e2 ^ 2 = 1
  orth : dot2 e1 e2 = 0

namespace RigidMotion

def apply (F : RigidMotion) (p : Plane) : Plane :=
  F.origin + cx p • F.e1 + cy p • F.e2

def inv (F : RigidMotion) (q : Plane) : Plane :=
  pt (dot2 (q - F.origin) F.e1) (dot2 (q - F.origin) F.e2)

lemma apply_dist (F : RigidMotion) (p q : Plane) : dist (F.apply p) (F.apply q) = dist p q := by
  apply dist_eq_of_sq dist_nonneg
  rw [dist_sq_eq]
  have h1 := F.norm1
  have h2 := F.norm2
  have ho : cx F.e1 * cx F.e2 + cy F.e1 * cy F.e2 = 0 := F.orth
  have hx : cx (F.apply p) - cx (F.apply q) = (cx p - cx q) * cx F.e1 + (cy p - cy q) * cx F.e2 := by
    simp only [apply, cx_add, cx_smul]; ring
  have hy : cy (F.apply p) - cy (F.apply q) = (cx p - cx q) * cy F.e1 + (cy p - cy q) * cy F.e2 := by
    simp only [apply, cy_add, cy_smul]; ring
  rw [hx, hy]
  calc
    ((cx p - cx q) * cx F.e1 + (cy p - cy q) * cx F.e2) ^ 2 +
        ((cx p - cx q) * cy F.e1 + (cy p - cy q) * cy F.e2) ^ 2
        = (cx p - cx q) ^ 2 * (cx F.e1 ^ 2 + cy F.e1 ^ 2) +
          (cy p - cy q) ^ 2 * (cx F.e2 ^ 2 + cy F.e2 ^ 2) +
          2 * (cx p - cx q) * (cy p - cy q) * (cx F.e1 * cx F.e2 + cy F.e1 * cy F.e2) := by ring
    _ = (cx p - cx q) ^ 2 + (cy p - cy q) ^ 2 := by rw [h1, h2, ho]; ring

lemma inv_apply (F : RigidMotion) (p : Plane) : F.inv (F.apply p) = p := by
  apply plane_ext
  · simp only [inv, cx_pt, dot2, apply, cx_sub, cy_sub, cx_add, cy_add, cx_smul, cy_smul]
    have h1 := F.norm1
    have ho : cx F.e1 * cx F.e2 + cy F.e1 * cy F.e2 = 0 := F.orth
    calc
      (cx F.origin + cx p * cx F.e1 + cy p * cx F.e2 - cx F.origin) * cx F.e1 +
          (cy F.origin + cx p * cy F.e1 + cy p * cy F.e2 - cy F.origin) * cy F.e1
          = cx p * (cx F.e1 ^ 2 + cy F.e1 ^ 2) + cy p * (cx F.e1 * cx F.e2 + cy F.e1 * cy F.e2) := by ring
      _ = cx p := by rw [h1, ho]; ring
  · simp only [inv, cy_pt, dot2, apply, cx_sub, cy_sub, cx_add, cy_add, cx_smul, cy_smul]
    have h2 := F.norm2
    have ho : cx F.e1 * cx F.e2 + cy F.e1 * cy F.e2 = 0 := F.orth
    calc
      (cx F.origin + cx p * cx F.e1 + cy p * cx F.e2 - cx F.origin) * cx F.e2 +
          (cy F.origin + cx p * cy F.e1 + cy p * cy F.e2 - cy F.origin) * cy F.e2
          = cx p * (cx F.e1 * cx F.e2 + cy F.e1 * cy F.e2) + cy p * (cx F.e2 ^ 2 + cy F.e2 ^ 2) := by ring
      _ = cy p := by rw [h2, ho]; ring

lemma det_sq (F : RigidMotion) : (cx F.e1 * cy F.e2 - cy F.e1 * cx F.e2) ^ 2 = 1 := by
  have h1 := F.norm1
  have h2 := F.norm2
  have ho : cx F.e1 * cx F.e2 + cy F.e1 * cy F.e2 = 0 := F.orth
  nlinarith

lemma apply_inv (F : RigidMotion) (q : Plane) : F.apply (F.inv q) = q := by
  have hdet := F.det_sq
  have h1 := F.norm1
  have h2 := F.norm2
  have ho : cx F.e1 * cx F.e2 + cy F.e1 * cy F.e2 = 0 := F.orth
  have hsq : (cx F.e1 * cx F.e2) ^ 2 = (cy F.e1 * cy F.e2) ^ 2 := by
    have : cx F.e1 * cx F.e2 = -(cy F.e1 * cy F.e2) := by linarith
    rw [this]; ring
  have hxx : cx F.e1 ^ 2 + cx F.e2 ^ 2 = 1 := by
    have hcalc : (cy F.e1 * cy F.e2) ^ 2 = (1 - cx F.e1 ^ 2) * (1 - cx F.e2 ^ 2) := by
      have hb : cy F.e1 ^ 2 = 1 - cx F.e1 ^ 2 := by linarith
      have hd : cy F.e2 ^ 2 = 1 - cx F.e2 ^ 2 := by linarith
      calc (cy F.e1 * cy F.e2) ^ 2 = cy F.e1 ^ 2 * cy F.e2 ^ 2 := by ring
        _ = (1 - cx F.e1 ^ 2) * (1 - cx F.e2 ^ 2) := by rw [hb, hd]
    nlinarith
  have hyy : cy F.e1 ^ 2 + cy F.e2 ^ 2 = 1 := by linarith
  have hxy : cx F.e1 * cy F.e1 + cx F.e2 * cy F.e2 = 0 := by
    have : (cx F.e1 * cy F.e1 + cx F.e2 * cy F.e2) ^ 2 =
        (cx F.e1 ^ 2 + cx F.e2 ^ 2) * (cy F.e1 ^ 2 + cy F.e2 ^ 2) -
        (cx F.e1 * cy F.e2 - cy F.e1 * cx F.e2) ^ 2 := by ring
    nlinarith
  apply plane_ext
  · simp only [apply, inv, cx_add, cx_smul, cx_pt, cy_pt, dot2, cx_sub, cy_sub]
    calc
      cx F.origin + ((cx q - cx F.origin) * cx F.e1 + (cy q - cy F.origin) * cy F.e1) * cx F.e1 +
          ((cx q - cx F.origin) * cx F.e2 + (cy q - cy F.origin) * cy F.e2) * cx F.e2
          = cx F.origin + (cx q - cx F.origin) * (cx F.e1 ^ 2 + cx F.e2 ^ 2) +
            (cy q - cy F.origin) * (cx F.e1 * cy F.e1 + cx F.e2 * cy F.e2) := by ring
      _ = cx q := by rw [hxx, hxy]; ring
  · simp only [apply, inv, cy_add, cy_smul, cx_pt, cy_pt, dot2, cx_sub, cy_sub]
    calc
      cy F.origin + ((cx q - cx F.origin) * cx F.e1 + (cy q - cy F.origin) * cy F.e1) * cy F.e1 +
          ((cx q - cx F.origin) * cx F.e2 + (cy q - cy F.origin) * cy F.e2) * cy F.e2
          = cy F.origin + (cx q - cx F.origin) * (cx F.e1 * cy F.e1 + cx F.e2 * cy F.e2) +
            (cy q - cy F.origin) * (cy F.e1 ^ 2 + cy F.e2 ^ 2) := by ring
      _ = cy q := by rw [hyy, hxy]; ring

def toIsometryEquiv (F : RigidMotion) : Plane ≃ᵢ Plane where
  toFun := F.apply
  invFun := F.inv
  left_inv := F.inv_apply
  right_inv := F.apply_inv
  isometry_toFun := Isometry.of_dist_eq F.apply_dist

lemma apply_convex_comb (F : RigidMotion) (a b c : ℝ) (hsum : a + b + c = 1) (p0 p1 p2 : Plane) :
    F.apply (a • p0 + b • p1 + c • p2) = a • F.apply p0 + b • F.apply p1 + c • F.apply p2 := by
  apply plane_ext
  · simp only [apply, cx_add, cx_smul, cy_add, cy_smul]
    calc
      cx F.origin + (a * cx p0 + b * cx p1 + c * cx p2) * cx F.e1 +
          (a * cy p0 + b * cy p1 + c * cy p2) * cx F.e2
          = (a + b + c) * cx F.origin + (a * cx p0 + b * cx p1 + c * cx p2) * cx F.e1 +
            (a * cy p0 + b * cy p1 + c * cy p2) * cx F.e2 := by rw [hsum]; ring
      _ = _ := by ring
  · simp only [apply, cx_add, cx_smul, cy_add, cy_smul]
    calc
      cy F.origin + (a * cx p0 + b * cx p1 + c * cx p2) * cy F.e1 +
          (a * cy p0 + b * cy p1 + c * cy p2) * cy F.e2
          = (a + b + c) * cy F.origin + (a * cx p0 + b * cx p1 + c * cx p2) * cy F.e1 +
            (a * cy p0 + b * cy p1 + c * cy p2) * cy F.e2 := by rw [hsum]; ring
      _ = _ := by ring

lemma apply_convex_comb2 (F : RigidMotion) (a b : ℝ) (hsum : a + b = 1) (p0 p1 : Plane) :
    F.apply (a • p0 + b • p1) = a • F.apply p0 + b • F.apply p1 := by
  have h := F.apply_convex_comb a b 0 (by linarith) p0 p1 0
  simpa using h

lemma image_convexHull (F : RigidMotion) (S : Set Plane) :
    F.apply '' convexHull ℝ S = convexHull ℝ (F.apply '' S) := by
  apply Set.Subset.antisymm
  · rw [Set.image_subset_iff]
    apply convexHull_min
    · intro x hx; exact subset_convexHull ℝ _ ⟨x, hx, rfl⟩
    · intro x hx y hy a b ha hb hab
      change F.apply (a • x + b • y) ∈ convexHull ℝ (F.apply '' S)
      rw [F.apply_convex_comb2 a b hab x y]
      exact convex_convexHull ℝ _ hx hy ha hb hab
  · apply convexHull_min
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, subset_convexHull ℝ _ hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
      refine ⟨a • x + b • y, convex_convexHull ℝ _ hx hy ha hb hab, ?_⟩
      exact F.apply_convex_comb2 a b hab x y

lemma image_triangle (F : RigidMotion) (v : Fin 3 → Plane) :
    F.apply '' triangle v = triangle (F.apply ∘ v) := by
  unfold triangle
  rw [F.image_convexHull, Set.range_comp]

lemma apply_affineIndependent (F : RigidMotion) (v : Fin 3 → Plane)
    (hv : AffineIndependent ℝ v) : AffineIndependent ℝ (F.apply ∘ v) := by
  rw [affineIndependent_iff] at hv ⊢
  intro s w hsum hcomb e he
  apply hv s w hsum _ e he
  have hlin : ∀ p, F.apply p - F.origin = cx p • F.e1 + cy p • F.e2 := by
    intro p; apply plane_ext <;> simp [apply, cx_sub, cy_sub, cx_add, cy_add, cx_smul, cy_smul] <;> ring
  have h0 : ∑ i ∈ s, w i • (F.apply (v i) - F.origin) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, zero_smul, sub_zero]
    exact hcomb
  have h1 : F.apply (∑ i ∈ s, w i • v i) = F.origin := by
    have hcx : cx (∑ i ∈ s, w i • v i) = ∑ i ∈ s, w i * cx (v i) := by
      rw [cx_sum]; simp [cx_smul]
    have hcy : cy (∑ i ∈ s, w i • v i) = ∑ i ∈ s, w i * cy (v i) := by
      rw [cy_sum]; simp [cy_smul]
    have hsum_eq : ∑ i ∈ s, w i • (F.apply (v i) - F.origin) =
        cx (∑ i ∈ s, w i • v i) • F.e1 + cy (∑ i ∈ s, w i • v i) • F.e2 := by
      simp_rw [hlin, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, hcx, hcy]
    rw [hsum_eq] at h0
    unfold apply
    rw [add_assoc, h0, add_zero]
  have h2 : F.apply 0 = F.origin := by
    unfold apply; simp [cx_zero, cy_zero]
  exact F.toIsometryEquiv.injective (h1.trans h2.symm)

lemma apply_diam (F : RigidMotion) (S : Set Plane) :
    Metric.diam (F.apply '' S) = Metric.diam S :=
  F.toIsometryEquiv.isometry.diam_image S

lemma image_interior (F : RigidMotion) (S : Set Plane) :
    F.apply '' interior S = interior (F.apply '' S) :=
  F.toIsometryEquiv.toHomeomorph.image_interior S

def map_equalDiam {S : Set Plane} {d : ℝ} (F : RigidMotion) (P : EqualDiamPartition S d) :
    EqualDiamPartition (F.apply '' S) d where
  count := P.count
  verts := fun i => F.apply ∘ P.verts i
  pos_count := P.pos_count
  indep := fun i => F.apply_affineIndependent (P.verts i) (P.indep i)
  cover := by
    simp_rw [← F.image_triangle, ← Set.image_iUnion, P.cover]
  disj := by
    intro i j hij
    simp_rw [← F.image_triangle, ← F.image_interior]
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    exact Set.disjoint_left.mp (P.disj hij) hx (F.toIsometryEquiv.injective heq ▸ hy)
  diam_eq := fun i => by
    rw [← F.image_triangle, F.apply_diam, P.diam_eq i]

def translate (O : Plane) : RigidMotion where
  origin := O
  e1 := pt 1 0
  e2 := pt 0 1
  norm1 := by simp [cx_pt, cy_pt]
  norm2 := by simp [cx_pt, cy_pt]
  orth := by simp [dot2, cx_pt, cy_pt]

lemma translate_apply (O p : Plane) : (translate O).apply p = O + p := by
  apply plane_ext <;> simp [translate, apply, cx_add, cy_add, cx_smul, cy_smul, cx_pt, cy_pt]

end RigidMotion

def EqualDiamPartition.biUnion {m : ℕ} (hm : 0 < m) {S : Set Plane} {A : Fin m → Set Plane}
    {d : ℝ} (hcover : (⋃ i, A i) = S)
    (hdisj : Pairwise (fun i j => Disjoint (interior (A i)) (interior (A j))))
    (P : ∀ i, EqualDiamPartition (A i) d) : EqualDiamPartition S d := by
  let σ := (i : Fin m) × Fin (P i).count
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  have hne : Nonempty σ := ⟨⟨⟨0, hm⟩, ⟨0, (P ⟨0, hm⟩).pos_count⟩⟩⟩
  refine
    { count := Fintype.card σ
      verts := fun k => (P (e.symm k).1).verts (e.symm k).2
      pos_count := Fintype.card_pos
      indep := fun k => (P (e.symm k).1).indep (e.symm k).2
      diam_eq := fun k => (P (e.symm k).1).diam_eq (e.symm k).2
      cover := ?_
      disj := ?_ }
  · ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      rw [← hcover]
      refine Set.mem_iUnion.mpr ⟨(e.symm k).1, ?_⟩
      rw [← (P (e.symm k).1).cover]
      exact Set.mem_iUnion.mpr ⟨(e.symm k).2, hk⟩
    · intro hp
      rw [← hcover] at hp
      rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
      rw [← (P i).cover] at hi
      rcases Set.mem_iUnion.mp hi with ⟨j, hj⟩
      refine ⟨e ⟨i, j⟩, ?_⟩
      have hsymm : e.symm (e ⟨i, j⟩) = ⟨i, j⟩ := e.symm_apply_apply ⟨i, j⟩
      rw [hsymm]
      exact hj
  · intro k1 k2 hk
    have hne' : e.symm k1 ≠ e.symm k2 := fun h => hk (e.symm.injective h)
    by_cases h1 : (e.symm k1).1 = (e.symm k2).1
    · rcases eq1 : e.symm k1 with ⟨i1, j1⟩
      rcases eq2 : e.symm k2 with ⟨i2, j2⟩
      simp only [eq1, eq2] at h1 hne' ⊢
      subst h1
      have hj : j1 ≠ j2 := fun h => hne' (by simp [h])
      exact (P i1).disj hj
    · have hsub1 : interior (triangle ((P (e.symm k1).1).verts (e.symm k1).2)) ⊆
          interior (A (e.symm k1).1) :=
        interior_mono (calc
          triangle ((P (e.symm k1).1).verts (e.symm k1).2)
              ⊆ ⋃ j, triangle ((P (e.symm k1).1).verts j) :=
            Set.subset_iUnion (fun j => triangle ((P (e.symm k1).1).verts j)) (e.symm k1).2
          _ = A (e.symm k1).1 := (P (e.symm k1).1).cover)
      have hsub2 : interior (triangle ((P (e.symm k2).1).verts (e.symm k2).2)) ⊆
          interior (A (e.symm k2).1) :=
        interior_mono (calc
          triangle ((P (e.symm k2).1).verts (e.symm k2).2)
              ⊆ ⋃ j, triangle ((P (e.symm k2).1).verts j) :=
            Set.subset_iUnion (fun j => triangle ((P (e.symm k2).1).verts j)) (e.symm k2).2
          _ = A (e.symm k2).1 := (P (e.symm k2).1).cover)
      exact (hdisj h1).mono hsub1 hsub2

/-! ### Section 3: Single-chord triangle split & horizontal strip partition -/

lemma split_triangle_chord (A B C : Plane) (hdet : det2 (B - A) (C - A) ≠ 0)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    let M := (1 - t) • A + t • B
    det2 (A - C) (M - C) ≠ 0 ∧ det2 (M - C) (B - C) ≠ 0 ∧
    triangle ![C, A, M] ∪ triangle ![C, M, B] = triangle ![C, A, B] ∧
    Disjoint (interior (triangle ![C, A, M])) (interior (triangle ![C, M, B])) := by
  intro M
  have h1t : 0 < 1 - t := by linarith
  have hMsub : M - C = (1 - t) • (A - C) + t • (B - C) := by
    apply plane_ext <;> simp [M, cx_sub, cy_sub, cx_add, cy_add, cx_smul, cy_smul] <;> ring
  have hdet_eq : det2 (A - C) (B - C) = det2 (B - A) (C - A) := by
    unfold det2; simp [cx_sub, cy_sub]; ring
  have hd1 : det2 (A - C) (M - C) = t * det2 (B - A) (C - A) := by
    rw [hMsub, det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add,
      hdet_eq]
  have hd2 : det2 (M - C) (B - C) = (1 - t) * det2 (B - A) (C - A) := by
    rw [hMsub, det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero,
      hdet_eq]
  have hd1_ne : det2 (A - C) (M - C) ≠ 0 := by rw [hd1]; exact mul_ne_zero ht0.ne' hdet
  have hd2_ne : det2 (M - C) (B - C) ≠ 0 := by rw [hd2]; exact mul_ne_zero h1t.ne' hdet
  refine ⟨hd1_ne, hd2_ne, ?_, ?_⟩
  · ext p
    simp only [Set.mem_union, mem_triangle_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · rintro (⟨u, v, w, hu, hv, hw, hsum, rfl⟩ | ⟨u, v, w, hu, hv, hw, hsum, rfl⟩)
      · refine ⟨u, v + w * (1 - t), w * t, hu, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        apply plane_ext <;> simp [M, cx_add, cy_add, cx_smul, cy_smul] <;> ring
      · refine ⟨u, v * (1 - t), w + v * t, hu, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        apply plane_ext <;> simp [M, cx_add, cy_add, cx_smul, cy_smul] <;> ring
    · rintro ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
      by_cases hcmp : (1 - t) * w ≤ t * v
      · left
        refine ⟨u, v - (1 - t) / t * w, w / t, hu, ?_, div_nonneg hw ht0.le, ?_, ?_⟩
        · have : (1 - t) / t * w ≤ v := by rw [div_mul_eq_mul_div, div_le_iff₀ ht0]; linarith
          linarith
        · field_simp; nlinarith
        · apply plane_ext <;> simp [M, cx_add, cy_add, cx_smul, cy_smul] <;> field_simp <;> ring
      · right
        push Not at hcmp
        refine ⟨u, v / (1 - t), w - t / (1 - t) * v, hu, div_nonneg hv h1t.le, ?_, ?_, ?_⟩
        · have : t / (1 - t) * v ≤ w := by rw [div_mul_eq_mul_div, div_le_iff₀ h1t]; linarith
          linarith
        · field_simp; nlinarith
        · apply plane_ext <;> simp [M, cx_add, cy_add, cx_smul, cy_smul] <;> field_simp <;> ring
  · rw [Set.disjoint_left]
    intro p hp1 hp2
    have hMC_ne : -cy (M - C) ≠ 0 ∨ cx (M - C) ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : M - C = 0 := plane_ext h.2 (by rw [cy_zero]; linarith [h.1])
      rw [h0, det2_zero_right] at hd1_ne
      exact hd1_ne rfl
    have hMC_ne' : cy (M - C) ≠ 0 ∨ -cx (M - C) ≠ 0 := by
      rcases hMC_ne with h | h
      · left; intro hc; apply h; linarith
      · right; intro hc; apply h; linarith
    have hdet_form : ∀ q : Plane,
        det2 (M - C) (q - C) =
          (-cy (M - C)) * cx q + cx (M - C) * cy q +
            (cy (M - C) * cx C - cx (M - C) * cy C) := by
      intro q; unfold det2; simp [cx_sub, cy_sub]; ring
    have hform' : ∀ q : Plane,
        -det2 (M - C) (q - C) =
          cy (M - C) * cx q + (-cx (M - C)) * cy q +
            (cx (M - C) * cy C - cy (M - C) * cx C) := by
      intro q; rw [hdet_form]; ring
    have h1_val : ∀ q ∈ triangle ![C, A, M],
        ∃ v : ℝ, 0 ≤ v ∧ det2 (M - C) (q - C) = -v * (t * det2 (B - A) (C - A)) := by
      intro q hq
      rw [mem_triangle_iff] at hq
      rcases hq with ⟨u, v, w, _, hv, _, hsum, rfl⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨v, hv, ?_⟩
      have hqsub : u • C + v • A + w • M - C = v • (A - C) + w • (M - C) := by
        apply plane_ext
        · simp only [cx_sub, cx_add, cx_smul]
          calc u * cx C + v * cx A + w * cx M - cx C
              = (u + v + w - 1) * cx C + v * (cx A - cx C) + w * (cx M - cx C) := by ring
            _ = v * (cx A - cx C) + w * (cx M - cx C) := by rw [hsum]; ring
        · simp only [cy_sub, cy_add, cy_smul]
          calc u * cy C + v * cy A + w * cy M - cy C
              = (u + v + w - 1) * cy C + v * (cy A - cy C) + w * (cy M - cy C) := by ring
            _ = v * (cy A - cy C) + w * (cy M - cy C) := by rw [hsum]; ring
      rw [hqsub, det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, add_zero,
        det2_swap, hd1]
      ring
    have h2_val : ∀ q ∈ triangle ![C, M, B],
        ∃ w : ℝ, 0 ≤ w ∧ det2 (M - C) (q - C) = w * ((1 - t) * det2 (B - A) (C - A)) := by
      intro q hq
      rw [mem_triangle_iff] at hq
      rcases hq with ⟨u, v, w, _, _, hw, hsum, rfl⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨w, hw, ?_⟩
      have hqsub : u • C + v • M + w • B - C = v • (M - C) + w • (B - C) := by
        apply plane_ext
        · simp only [cx_sub, cx_add, cx_smul]
          calc u * cx C + v * cx M + w * cx B - cx C
              = (u + v + w - 1) * cx C + v * (cx M - cx C) + w * (cx B - cx C) := by ring
            _ = v * (cx M - cx C) + w * (cx B - cx C) := by rw [hsum]; ring
        · simp only [cy_sub, cy_add, cy_smul]
          calc u * cy C + v * cy M + w * cy B - cy C
              = (u + v + w - 1) * cy C + v * (cy M - cy C) + w * (cy B - cy C) := by ring
            _ = v * (cy M - cy C) + w * (cy B - cy C) := by rw [hsum]; ring
      rw [hqsub, det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add,
        hd2]
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · have ht_neg : t * det2 (B - A) (C - A) < 0 := mul_neg_of_pos_of_neg ht0 hneg
      have h1t_neg : (1 - t) * det2 (B - A) (C - A) < 0 := mul_neg_of_pos_of_neg h1t hneg
      have hp1_pos : 0 < det2 (M - C) (p - C) := by
        rw [hdet_form]
        apply pos_of_mem_interior_of_affine_nonneg hp1 (-cy (M - C)) (cx (M - C)) _ hMC_ne
        intro q hq
        rw [← hdet_form]
        rcases h1_val q hq with ⟨v, hv, heq⟩
        rw [heq]; nlinarith
      have hp2_neg : 0 < -det2 (M - C) (p - C) := by
        rw [hform']
        apply pos_of_mem_interior_of_affine_nonneg hp2 (cy (M - C)) (-cx (M - C)) _ hMC_ne'
        intro q hq
        rw [← hform']
        rcases h2_val q hq with ⟨w, hw, heq⟩
        rw [heq]; nlinarith
      linarith
    · have ht_pos : 0 < t * det2 (B - A) (C - A) := mul_pos ht0 hpos
      have h1t_pos : 0 < (1 - t) * det2 (B - A) (C - A) := mul_pos h1t hpos
      have hp2_pos : 0 < det2 (M - C) (p - C) := by
        rw [hdet_form]
        apply pos_of_mem_interior_of_affine_nonneg hp2 (-cy (M - C)) (cx (M - C)) _ hMC_ne
        intro q hq
        rw [← hdet_form]
        rcases h2_val q hq with ⟨w, hw, heq⟩
        rw [heq]; nlinarith
      have hp1_neg : 0 < -det2 (M - C) (p - C) := by
        rw [hform']
        apply pos_of_mem_interior_of_affine_nonneg hp1 (cy (M - C)) (-cx (M - C)) _ hMC_ne'
        intro q hq
        rw [← hform']
        rcases h1_val q hq with ⟨v, hv, heq⟩
        rw [heq]; nlinarith
      linarith

def upTri (y0 y1 a0 b0 c1 : ℝ) : Fin 3 → Plane := ![pt a0 y0, pt b0 y0, pt c1 y1]
def downTri (y0 y1 c0 a1 b1 : ℝ) : Fin 3 → Plane := ![pt c0 y0, pt a1 y1, pt b1 y1]

lemma upTri_indep {y0 y1 a0 b0 c1 : ℝ} (hy : y0 < y1) (hab : a0 < b0) :
    AffineIndependent ℝ (upTri y0 y1 a0 b0 c1) := by
  apply affineIndependent_of_det2_ne_zero
  unfold upTri det2
  simp only [cx_sub, cy_sub, cx_pt, cy_pt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  intro h0; nlinarith

lemma downTri_indep {y0 y1 c0 a1 b1 : ℝ} (hy : y0 < y1) (hab : a1 < b1) :
    AffineIndependent ℝ (downTri y0 y1 c0 a1 b1) := by
  apply affineIndependent_of_det2_ne_zero
  unfold downTri det2
  simp only [cx_sub, cy_sub, cx_pt, cy_pt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  intro h0; nlinarith

lemma upTri_diam_eq {y0 y1 a0 b0 c1 d : ℝ} (hd : 0 ≤ d)
    (h01 : (a0 - b0) ^ 2 ≤ d ^ 2)
    (h12 : (b0 - c1) ^ 2 + (y0 - y1) ^ 2 ≤ d ^ 2)
    (h02 : (a0 - c1) ^ 2 + (y0 - y1) ^ 2 ≤ d ^ 2)
    (hmax : (b0 - c1) ^ 2 + (y0 - y1) ^ 2 = d ^ 2) :
    Metric.diam (triangle (upTri y0 y1 a0 b0 c1)) = d := by
  apply diam_triangle_eq _ d hd
  · apply dist_le_of_sq hd
    simp only [upTri, cx_pt, cy_pt, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · apply dist_le_of_sq hd
    simp only [upTri, cx_pt, cy_pt, Matrix.cons_val_one, Matrix.cons_val]
    exact h12
  · apply dist_le_of_sq hd
    simp only [upTri, cx_pt, cy_pt, Matrix.cons_val_zero, Matrix.cons_val]
    exact h02
  · right; left
    apply dist_eq_of_sq hd
    simp only [upTri, cx_pt, cy_pt, Matrix.cons_val_one, Matrix.cons_val]
    exact hmax

lemma downTri_diam_eq {y0 y1 c0 a1 b1 d : ℝ} (hd : 0 ≤ d)
    (h01 : (c0 - a1) ^ 2 + (y0 - y1) ^ 2 ≤ d ^ 2)
    (h12 : (a1 - b1) ^ 2 ≤ d ^ 2)
    (h02 : (c0 - b1) ^ 2 + (y0 - y1) ^ 2 ≤ d ^ 2)
    (hmax : (c0 - a1) ^ 2 + (y0 - y1) ^ 2 = d ^ 2) :
    Metric.diam (triangle (downTri y0 y1 c0 a1 b1)) = d := by
  apply diam_triangle_eq _ d hd
  · apply dist_le_of_sq hd
    simp only [downTri, cx_pt, cy_pt, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact h01
  · apply dist_le_of_sq hd
    simp only [downTri, cx_pt, cy_pt, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  · apply dist_le_of_sq hd
    simp only [downTri, cx_pt, cy_pt, Matrix.cons_val_zero, Matrix.cons_val]
    exact h02
  · left
    apply dist_eq_of_sq hd
    simp only [downTri, cx_pt, cy_pt, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hmax

lemma mem_upTri_iff {y0 y1 a0 b0 c1 : ℝ} (hy : y0 < y1) (hab : a0 < b0) (p : Plane) :
    p ∈ triangle (upTri y0 y1 a0 b0 c1) ↔
      y0 ≤ cy p ∧ cy p ≤ y1 ∧
      (1 - (cy p - y0) / (y1 - y0)) * a0 + ((cy p - y0) / (y1 - y0)) * c1 ≤ cx p ∧
      cx p ≤ (1 - (cy p - y0) / (y1 - y0)) * b0 + ((cy p - y0) / (y1 - y0)) * c1 := by
  have hdy : 0 < y1 - y0 := by linarith
  have hda : 0 < b0 - a0 := by linarith
  rw [mem_triangle_iff]
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
    have hcy : cy (u • upTri y0 y1 a0 b0 c1 0 + v • upTri y0 y1 a0 b0 c1 1 +
        w • upTri y0 y1 a0 b0 c1 2) = (u + v) * y0 + w * y1 := by
      simp [upTri, cy_add, cy_smul, cy_pt]; ring
    have hcx : cx (u • upTri y0 y1 a0 b0 c1 0 + v • upTri y0 y1 a0 b0 c1 1 +
        w • upTri y0 y1 a0 b0 c1 2) = u * a0 + v * b0 + w * c1 := by
      simp [upTri, cx_add, cx_smul, cx_pt]
    rw [hcy, hcx]
    have ht : ((u + v) * y0 + w * y1 - y0) / (y1 - y0) = w := by
      have : (u + v) * y0 + w * y1 - y0 = w * (y1 - y0) := by
        calc (u + v) * y0 + w * y1 - y0 = (u + v + w - 1) * y0 + w * (y1 - y0) := by ring
          _ = w * (y1 - y0) := by rw [hsum]; ring
      rw [this, mul_div_cancel_right₀ _ hdy.ne']
    rw [ht]
    have huv : u + v = 1 - w := by linarith
    have hw1 : w ≤ 1 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [huv]; nlinarith only [hw, hy]
    · rw [huv]; nlinarith only [hw1, hy]
    · rw [← huv]; nlinarith only [hv, hab]
    · rw [← huv]; nlinarith only [hu, hab]
  · rintro ⟨hy0, hy1, hxl, hxr⟩
    set w := (cy p - y0) / (y1 - y0) with hw_def
    have hw0 : 0 ≤ w := div_nonneg (by linarith) hdy.le
    have hw1 : w ≤ 1 := (div_le_one hdy).mpr (by linarith)
    set v := (cx p - (1 - w) * a0 - w * c1) / (b0 - a0) with hv_def
    set u := 1 - w - v with hu_def
    have hv0 : 0 ≤ v := div_nonneg (by linarith) hda.le
    have hu0 : 0 ≤ u := by
      have hvle : v ≤ 1 - w := by
        rw [hv_def, div_le_iff₀ hda]
        nlinarith
      linarith
    refine ⟨u, v, w, hu0, hv0, hw0, by linarith, ?_⟩
    apply plane_ext
    · simp only [upTri, cx_add, cx_smul, cx_pt, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [hu_def, hv_def]
      field_simp; ring
    · simp only [upTri, cy_add, cy_smul, cy_pt, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [hu_def, hw_def]
      field_simp; ring

lemma mem_downTri_iff {y0 y1 c0 a1 b1 : ℝ} (hy : y0 < y1) (hab : a1 < b1) (p : Plane) :
    p ∈ triangle (downTri y0 y1 c0 a1 b1) ↔
      y0 ≤ cy p ∧ cy p ≤ y1 ∧
      (1 - (cy p - y0) / (y1 - y0)) * c0 + ((cy p - y0) / (y1 - y0)) * a1 ≤ cx p ∧
      cx p ≤ (1 - (cy p - y0) / (y1 - y0)) * c0 + ((cy p - y0) / (y1 - y0)) * b1 := by
  have hdy : 0 < y1 - y0 := by linarith
  have hda : 0 < b1 - a1 := by linarith
  rw [mem_triangle_iff]
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
    have hcy : cy (u • downTri y0 y1 c0 a1 b1 0 + v • downTri y0 y1 c0 a1 b1 1 +
        w • downTri y0 y1 c0 a1 b1 2) = u * y0 + (v + w) * y1 := by
      simp [downTri, cy_add, cy_smul, cy_pt]; ring
    have hcx : cx (u • downTri y0 y1 c0 a1 b1 0 + v • downTri y0 y1 c0 a1 b1 1 +
        w • downTri y0 y1 c0 a1 b1 2) = u * c0 + v * a1 + w * b1 := by
      simp [downTri, cx_add, cx_smul, cx_pt]
    rw [hcy, hcx]
    have ht : (u * y0 + (v + w) * y1 - y0) / (y1 - y0) = v + w := by
      have : u * y0 + (v + w) * y1 - y0 = (v + w) * (y1 - y0) := by
        calc u * y0 + (v + w) * y1 - y0 = (u + v + w - 1) * y0 + (v + w) * (y1 - y0) := by ring
          _ = (v + w) * (y1 - y0) := by rw [hsum]; ring
      rw [this, mul_div_cancel_right₀ _ hdy.ne']
    rw [ht]
    have hu1 : 1 - (v + w) = u := by linarith
    have hvw0 : 0 ≤ v + w := by linarith
    have hvw1 : v + w ≤ 1 := by linarith
    rw [hu1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : u = 1 - (v + w) := hu1.symm; rw [this]; nlinarith only [hvw0, hy]
    · have : u = 1 - (v + w) := hu1.symm; rw [this]; nlinarith only [hvw1, hy]
    · nlinarith only [hw, hab]
    · nlinarith only [hv, hab]
  · rintro ⟨hy0, hy1, hxl, hxr⟩
    set t := (cy p - y0) / (y1 - y0) with ht_def
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hdy.le
    have ht1 : t ≤ 1 := (div_le_one hdy).mpr (by linarith)
    set u := 1 - t with hu_def
    set w := (cx p - u * c0 - t * a1) / (b1 - a1) with hw_def
    set v := t - w with hv_def
    have hu0 : 0 ≤ u := by linarith
    have hw0 : 0 ≤ w := div_nonneg (by linarith) hda.le
    have hv0 : 0 ≤ v := by
      have hwle : w ≤ t := by
        rw [hw_def, div_le_iff₀ hda]
        nlinarith
      linarith
    refine ⟨u, v, w, hu0, hv0, hw0, by linarith, ?_⟩
    apply plane_ext
    · simp only [downTri, cx_add, cx_smul, cx_pt, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [hv_def, hw_def]
      field_simp; ring
    · simp only [downTri, cy_add, cy_smul, cy_pt, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [hv_def, hu_def, ht_def]
      field_simp; ring

lemma interior_slice_bounds {S : Set Plane} {y0 y1 a0 a1 b0 b1 : ℝ} (hy : y0 < y1)
    (hsub : ∀ q ∈ S, y0 ≤ cy q ∧ cy q ≤ y1 ∧
      (1 - (cy q - y0) / (y1 - y0)) * a0 + ((cy q - y0) / (y1 - y0)) * a1 ≤ cx q ∧
      cx q ≤ (1 - (cy q - y0) / (y1 - y0)) * b0 + ((cy q - y0) / (y1 - y0)) * b1)
    {p : Plane} (hp : p ∈ interior S) :
    y0 < cy p ∧ cy p < y1 ∧
    (1 - (cy p - y0) / (y1 - y0)) * a0 + ((cy p - y0) / (y1 - y0)) * a1 < cx p ∧
    cx p < (1 - (cy p - y0) / (y1 - y0)) * b0 + ((cy p - y0) / (y1 - y0)) * b1 := by
  have hdy : 0 < y1 - y0 := by linarith
  have hy0' : y0 < cy p := by
    have h := pos_of_mem_interior_of_affine_nonneg hp 0 1 (-y0) (Or.inr one_ne_zero)
      (fun q hq => by linarith [(hsub q hq).1])
    linarith
  have hy1' : cy p < y1 := by
    have h := pos_of_mem_interior_of_affine_nonneg hp 0 (-1) y1 (Or.inr (by norm_num))
      (fun q hq => by linarith [(hsub q hq).2.1])
    linarith
  have hxl' : (1 - (cy p - y0) / (y1 - y0)) * a0 + ((cy p - y0) / (y1 - y0)) * a1 < cx p := by
    have h := pos_of_mem_interior_of_affine_nonneg hp 1 ((a0 - a1) / (y1 - y0))
      (-a0 - y0 * (a0 - a1) / (y1 - y0)) (Or.inl one_ne_zero)
      (fun q hq => by
        have hq3 := (hsub q hq).2.2.1
        have heq : 1 * cx q + (a0 - a1) / (y1 - y0) * cy q + (-a0 - y0 * (a0 - a1) / (y1 - y0)) =
            cx q - ((1 - (cy q - y0) / (y1 - y0)) * a0 + ((cy q - y0) / (y1 - y0)) * a1) := by
          field_simp; ring
        linarith)
    have heq : 1 * cx p + (a0 - a1) / (y1 - y0) * cy p + (-a0 - y0 * (a0 - a1) / (y1 - y0)) =
        cx p - ((1 - (cy p - y0) / (y1 - y0)) * a0 + ((cy p - y0) / (y1 - y0)) * a1) := by
      field_simp; ring
    linarith
  have hxr' : cx p < (1 - (cy p - y0) / (y1 - y0)) * b0 + ((cy p - y0) / (y1 - y0)) * b1 := by
    have h := pos_of_mem_interior_of_affine_nonneg hp (-1) ((b1 - b0) / (y1 - y0))
      (b0 - y0 * (b1 - b0) / (y1 - y0)) (Or.inl (by norm_num))
      (fun q hq => by
        have hq4 := (hsub q hq).2.2.2
        have heq : (-1) * cx q + (b1 - b0) / (y1 - y0) * cy q + (b0 - y0 * (b1 - b0) / (y1 - y0)) =
            ((1 - (cy q - y0) / (y1 - y0)) * b0 + ((cy q - y0) / (y1 - y0)) * b1) - cx q := by
          field_simp; ring
        linarith)
    have heq : (-1) * cx p + (b1 - b0) / (y1 - y0) * cy p + (b0 - y0 * (b1 - b0) / (y1 - y0)) =
        ((1 - (cy p - y0) / (y1 - y0)) * b0 + ((cy p - y0) / (y1 - y0)) * b1) - cx p := by
      field_simp; ring
    linarith
  exact ⟨hy0', hy1', hxl', hxr'⟩

/-! ### Strip-chain partition lemma -/

lemma chain_interval_cover : ∀ {N : ℕ} (f : Fin (N + 2) → ℝ),
    (∀ i : Fin (N + 1), f i.castSucc ≤ f i.succ) →
    ∀ {x : ℝ}, f 0 ≤ x → x ≤ f (Fin.last (N + 1)) →
    ∃ i : Fin (N + 1), f i.castSucc ≤ x ∧ x ≤ f i.succ
  | 0, f, _, x, hlo, hhi => ⟨0, hlo, hhi⟩
  | n + 1, f, hmono, x, hlo, hhi => by
    by_cases h : x ≤ f (Fin.last (n + 1)).castSucc
    · obtain ⟨i, hi1, hi2⟩ := chain_interval_cover (N := n) (fun j => f j.castSucc)
        (fun j => hmono j.castSucc) hlo h
      exact ⟨i.castSucc, hi1, hi2⟩
    · push Not at h
      exact ⟨Fin.last (n + 1), h.le, hhi⟩

lemma chain_mono_le {N : ℕ} (f : Fin (N + 1) → ℝ)
    (hmono : ∀ i : Fin N, f i.castSucc ≤ f i.succ)
    {i j : Fin (N + 1)} (hij : i ≤ j) : f i ≤ f j := by
  have hnat : ∀ d : ℕ, ∀ (a : Fin (N + 1)) (h : a.val + d < N + 1),
      f a ≤ f ⟨a.val + d, h⟩ := by
    intro d
    induction d with
    | zero => intro a _; exact le_rfl
    | succ d ih =>
      intro a h
      have h1 := ih a (by omega)
      have h2 := hmono ⟨a.val + d, by omega⟩
      exact le_trans h1 h2
  have hle : i.val ≤ j.val := hij
  have h := hnat (j.val - i.val) i (by omega)
  have heq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (N + 1)) = j := Fin.ext (by dsimp; omega)
  rwa [heq] at h

def stripSet (y0 y1 w δ : ℝ) : Set Plane :=
  { p | y0 ≤ cy p ∧ cy p ≤ y1 ∧ 0 ≤ cx p ∧
        cx p ≤ w + (1 - (cy p - y0) / (y1 - y0)) * δ }

def stripA (k : ℕ) (s w δ : ℝ) (i : ℕ) : ℝ :=
  if i ≤ 2 * k + 1 then (((i + 1) / 2 : ℕ) : ℝ) * s
  else if i = 2 * k + 2 then ((k : ℝ) + 1) * s
  else w + δ

def stripB (k : ℕ) (s w xR : ℝ) (i : ℕ) : ℝ :=
  if i ≤ 2 * k + 1 then ((i / 2 : ℕ) : ℝ) * s
  else if i ≤ 2 * k + 3 then (k : ℝ) * s + xR
  else w

def stripVerts (y0 y1 s w δ xR : ℝ) (k : ℕ) (i : ℕ) : Fin 3 → Plane :=
  if i < 2 * k + 1 then
    if i % 2 = 0 then
      upTri y0 y1 (((i / 2 : ℕ) : ℝ) * s) (((i / 2 + 1 : ℕ) : ℝ) * s) (((i / 2 : ℕ) : ℝ) * s)
    else
      downTri y0 y1 (((i / 2 + 1 : ℕ) : ℝ) * s)
        (((i / 2 : ℕ) : ℝ) * s) (((i / 2 + 1 : ℕ) : ℝ) * s)
  else if i = 2 * k + 1 then
    downTri y0 y1 (((k : ℝ) + 1) * s) ((k : ℝ) * s) ((k : ℝ) * s + xR)
  else if i = 2 * k + 2 then
    upTri y0 y1 (((k : ℝ) + 1) * s) (w + δ) ((k : ℝ) * s + xR)
  else
    downTri y0 y1 (w + δ) ((k : ℝ) * s + xR) w

def stripPartition (y0 y1 w δ d : ℝ) (hy : y0 < y1) (hd : 0 < d)
    (hhd : y1 - y0 < d) (hδ0 : 0 < δ)
    (hδs : δ < √(d ^ 2 - (y1 - y0) ^ 2)) (hdw : d ≤ w) :
    EqualDiamPartition (stripSet y0 y1 w δ) d := by
  set h := y1 - y0 with hh_def
  have hh0 : 0 < h := by linarith
  set s := √(d ^ 2 - h ^ 2) with hs_def
  have hdh_pos : 0 < d ^ 2 - h ^ 2 := by nlinarith
  have hs_sq : s ^ 2 = d ^ 2 - h ^ 2 := Real.sq_sqrt hdh_pos.le
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdh_pos
  have hs_lt_d : s < d := by nlinarith
  have hsd_sq : s ^ 2 + h ^ 2 = d ^ 2 := by linarith
  have hwd_gt_s : s < w + δ := by linarith
  set n_ceil := Nat.ceil ((w + δ) / s) with hnc_def
  have hgt1 : 1 < (w + δ) / s := (one_lt_div hs_pos).mpr hwd_gt_s
  have hnc_ge2 : 2 ≤ n_ceil := by
    by_contra hlt
    push Not at hlt
    have hle1 : n_ceil ≤ 1 := by omega
    have h1 : (w + δ) / s ≤ (n_ceil : ℝ) := Nat.le_ceil _
    have h2 : (n_ceil : ℝ) ≤ 1 := by exact_mod_cast hle1
    linarith
  set k := n_ceil - 2 with hk_def
  have hk_add2 : (k + 2 : ℕ) = n_ceil := by omega
  have hwd_gt : ((k : ℝ) + 1) * s < w + δ := by
    have hlt : ((k + 1 : ℕ) : ℝ) < (w + δ) / s := by
      have : k + 1 < n_ceil := by omega
      exact (Nat.lt_ceil).mp this
    have h1 : ((k : ℝ) + 1) < (w + δ) / s := by push_cast at hlt; exact hlt
    exact (lt_div_iff₀ hs_pos).mp h1
  have hwd_le : w + δ ≤ ((k : ℝ) + 2) * s := by
    have hle : (w + δ) / s ≤ (n_ceil : ℝ) := Nat.le_ceil _
    rw [← hk_add2] at hle
    push_cast at hle
    exact (div_le_iff₀ hs_pos).mp hle
  set xR := w + δ - ((k : ℝ) + 1) * s with hxR_def
  have hxR_pos : 0 < xR := by linarith
  have hxR_le : xR ≤ s := by linarith
  have hw_gt : (k : ℝ) * s + xR < w := by linarith
  let N := 2 * k + 3
  let a : Fin (N + 2) → ℝ := fun i => stripA k s w δ i.val
  let b : Fin (N + 2) → ℝ := fun i => stripB k s w xR i.val
  let verts : Fin (N + 1) → Fin 3 → Plane := fun i => stripVerts y0 y1 s w δ xR k i.val
  have ha_mono : ∀ i : Fin (N + 1), a i.castSucc ≤ a i.succ := by
    intro i
    show stripA k s w δ i.val ≤ stripA k s w δ (i.val + 1)
    unfold stripA
    by_cases h1 : i.val < 2 * k + 1
    · have h1a : i.val ≤ 2 * k + 1 := by omega
      have h1b : i.val + 1 ≤ 2 * k + 1 := by omega
      rw [if_pos h1a, if_pos h1b]
      have hdiv : (((i.val + 1) / 2 : ℕ) : ℝ) ≤ (((i.val + 1 + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_le_div_right (by omega : i.val + 1 ≤ i.val + 1 + 1)
      nlinarith
    · by_cases h2 : i.val = 2 * k + 1
      · rw [h2, if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        rw [hdiv]; push_cast; linarith
      · by_cases h3 : i.val = 2 * k + 2
        · rw [h3, if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)]
          linarith
        · have h4 : i.val = 2 * k + 3 := by omega
          rw [h4, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hb_mono : ∀ i : Fin (N + 1), b i.castSucc ≤ b i.succ := by
    intro i
    show stripB k s w xR i.val ≤ stripB k s w xR (i.val + 1)
    unfold stripB
    by_cases h1 : i.val < 2 * k + 1
    · rw [if_pos (by omega), if_pos (by omega)]
      have hdiv : ((i.val / 2 : ℕ) : ℝ) ≤ (((i.val + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_le_div_right (by omega : i.val ≤ i.val + 1)
      nlinarith
    · by_cases h2 : i.val = 2 * k + 1
      · rw [h2, if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        have hdiv : (2 * k + 1) / 2 = k := by omega
        rw [hdiv]; linarith
      · by_cases h3 : i.val = 2 * k + 2
        · rw [h3, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        · have h4 : i.val = 2 * k + 3 := by omega
          rw [h4, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
          linarith
  have hmem_piece : ∀ (i : Fin (N + 1)) (p : Plane),
      p ∈ triangle (verts i) ↔
        y0 ≤ cy p ∧ cy p ≤ y1 ∧
        (1 - (cy p - y0) / (y1 - y0)) * a i.castSucc +
          ((cy p - y0) / (y1 - y0)) * b i.castSucc ≤ cx p ∧
        cx p ≤ (1 - (cy p - y0) / (y1 - y0)) * a i.succ +
          ((cy p - y0) / (y1 - y0)) * b i.succ := by
    intro i p
    by_cases h1 : i.val < 2 * k + 1
    · have ha1 : a i.castSucc = (((i.val + 1) / 2 : ℕ) : ℝ) * s := by
        show stripA k s w δ i.val = _; unfold stripA; rw [if_pos (by omega)]
      have ha2 : a i.succ = (((i.val + 1 + 1) / 2 : ℕ) : ℝ) * s := by
        show stripA k s w δ (i.val + 1) = _; unfold stripA; rw [if_pos (by omega)]
      have hb1 : b i.castSucc = ((i.val / 2 : ℕ) : ℝ) * s := by
        show stripB k s w xR i.val = _; unfold stripB; rw [if_pos (by omega)]
      have hb2 : b i.succ = (((i.val + 1) / 2 : ℕ) : ℝ) * s := by
        show stripB k s w xR (i.val + 1) = _; unfold stripB; rw [if_pos (by omega)]
      rw [ha1, ha2, hb1, hb2]
      have hv_eq : verts i = stripVerts y0 y1 s w δ xR k i.val := rfl
      rw [hv_eq]; unfold stripVerts; rw [if_pos h1]
      by_cases hev : i.val % 2 = 0
      · rw [if_pos hev]
        have hlt : ((i.val / 2 : ℕ) : ℝ) * s < ((i.val / 2 + 1 : ℕ) : ℝ) * s := by
          push_cast; nlinarith only [hs_pos]
        rw [mem_upTri_iff hy hlt]
        have he1 : (i.val + 1) / 2 = i.val / 2 := by omega
        have he2 : (i.val + 1 + 1) / 2 = i.val / 2 + 1 := by omega
        rw [he1, he2]
      · rw [if_neg hev]
        have hlt : ((i.val / 2 : ℕ) : ℝ) * s < ((i.val / 2 + 1 : ℕ) : ℝ) * s := by
          push_cast; nlinarith only [hs_pos]
        rw [mem_downTri_iff hy hlt]
        have ho1 : (i.val + 1) / 2 = i.val / 2 + 1 := by omega
        have ho2 : (i.val + 1 + 1) / 2 = i.val / 2 + 1 := by omega
        rw [ho1, ho2]
    · by_cases h2 : i.val = 2 * k + 1
      · have ha1 : a i.castSucc = ((k : ℝ) + 1) * s := by
          show stripA k s w δ i.val = _; unfold stripA; rw [h2, if_pos (by omega)]
          have : (2 * k + 1 + 1) / 2 = k + 1 := by omega
          rw [this]; push_cast; rfl
        have ha2 : a i.succ = ((k : ℝ) + 1) * s := by
          show stripA k s w δ (i.val + 1) = _; unfold stripA
          rw [h2, if_neg (by omega), if_pos (by omega)]
        have hb1 : b i.castSucc = (k : ℝ) * s := by
          show stripB k s w xR i.val = _; unfold stripB; rw [h2, if_pos (by omega)]
          have : (2 * k + 1) / 2 = k := by omega
          rw [this]
        have hb2 : b i.succ = (k : ℝ) * s + xR := by
          show stripB k s w xR (i.val + 1) = _; unfold stripB
          rw [h2, if_neg (by omega), if_pos (by omega)]
        rw [ha1, ha2, hb1, hb2]
        have hv_eq : verts i = downTri y0 y1 (((k : ℝ) + 1) * s) ((k : ℝ) * s) ((k : ℝ) * s + xR) := by
          show stripVerts y0 y1 s w δ xR k i.val = _
          unfold stripVerts; rw [h2, if_neg (by omega), if_pos rfl]
        rw [hv_eq]
        exact mem_downTri_iff hy (by linarith only [hxR_pos]) p
      · by_cases h3 : i.val = 2 * k + 2
        · have ha1 : a i.castSucc = ((k : ℝ) + 1) * s := by
            show stripA k s w δ i.val = _; unfold stripA; rw [h3, if_neg (by omega), if_pos rfl]
          have ha2 : a i.succ = w + δ := by
            show stripA k s w δ (i.val + 1) = _; unfold stripA
            rw [h3, if_neg (by omega), if_neg (by omega)]
          have hb1 : b i.castSucc = (k : ℝ) * s + xR := by
            show stripB k s w xR i.val = _; unfold stripB
            rw [h3, if_neg (by omega), if_pos (by omega)]
          have hb2 : b i.succ = (k : ℝ) * s + xR := by
            show stripB k s w xR (i.val + 1) = _; unfold stripB
            rw [h3, if_neg (by omega), if_pos (by omega)]
          rw [ha1, ha2, hb1, hb2]
          have hv_eq : verts i = upTri y0 y1 (((k : ℝ) + 1) * s) (w + δ) ((k : ℝ) * s + xR) := by
            show stripVerts y0 y1 s w δ xR k i.val = _
            unfold stripVerts; rw [h3, if_neg (by omega), if_neg (by omega), if_pos rfl]
          rw [hv_eq]
          exact mem_upTri_iff hy hwd_gt p
        · have h4 : i.val = 2 * k + 3 := by omega
          have ha1 : a i.castSucc = w + δ := by
            show stripA k s w δ i.val = _; unfold stripA
            rw [h4, if_neg (by omega), if_neg (by omega)]
          have ha2 : a i.succ = w + δ := by
            show stripA k s w δ (i.val + 1) = _; unfold stripA
            rw [h4, if_neg (by omega), if_neg (by omega)]
          have hb1 : b i.castSucc = (k : ℝ) * s + xR := by
            show stripB k s w xR i.val = _; unfold stripB
            rw [h4, if_neg (by omega), if_pos (by omega)]
          have hb2 : b i.succ = w := by
            show stripB k s w xR (i.val + 1) = _; unfold stripB
            rw [h4, if_neg (by omega), if_neg (by omega)]
          rw [ha1, ha2, hb1, hb2]
          have hv_eq : verts i = downTri y0 y1 (w + δ) ((k : ℝ) * s + xR) w := by
            show stripVerts y0 y1 s w δ xR k i.val = _
            unfold stripVerts; rw [h4, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [hv_eq]
          exact mem_downTri_iff hy hw_gt p
  have hindep : ∀ i : Fin (N + 1), AffineIndependent ℝ (verts i) := by
    intro i
    change AffineIndependent ℝ (stripVerts y0 y1 s w δ xR k i.val)
    unfold stripVerts
    by_cases h1 : i.val < 2 * k + 1
    · rw [if_pos h1]
      by_cases hev : i.val % 2 = 0
      · rw [if_pos hev]; apply upTri_indep hy; push_cast; nlinarith only [hs_pos]
      · rw [if_neg hev]; apply downTri_indep hy; push_cast; nlinarith only [hs_pos]
    · by_cases h2 : i.val = 2 * k + 1
      · rw [h2, if_neg (by omega), if_pos rfl]; apply downTri_indep hy; linarith only [hxR_pos]
      · by_cases h3 : i.val = 2 * k + 2
        · rw [h3, if_neg (by omega), if_neg (by omega), if_pos rfl]
          apply upTri_indep hy; exact hwd_gt
        · rw [if_neg h1, if_neg h2, if_neg h3]; apply downTri_indep hy; exact hw_gt
  have hdiam : ∀ i : Fin (N + 1), Metric.diam (triangle (verts i)) = d := by
    intro i
    change Metric.diam (triangle (stripVerts y0 y1 s w δ xR k i.val)) = d
    unfold stripVerts
    have hhy : (y0 - y1) ^ 2 = h ^ 2 := by rw [hh_def]; ring
    by_cases h1 : i.val < 2 * k + 1
    · rw [if_pos h1]
      by_cases hev : i.val % 2 = 0
      · rw [if_pos hev]
        apply upTri_diam_eq hd.le <;> ((try rw [hhy]); push_cast; nlinarith only [hsd_sq, hh0, hs_pos])
      · rw [if_neg hev]
        apply downTri_diam_eq hd.le <;> ((try rw [hhy]); push_cast; nlinarith only [hsd_sq, hh0, hs_pos])
    · by_cases h2 : i.val = 2 * k + 1
      · rw [h2, if_neg (by omega), if_pos rfl]
        apply downTri_diam_eq hd.le
        · rw [hhy]; nlinarith only [hsd_sq]
        · nlinarith only [hxR_pos, hxR_le, hsd_sq, hh0]
        · rw [hhy]; nlinarith only [hxR_pos, hxR_le, hsd_sq]
        · rw [hhy]; nlinarith only [hsd_sq]
      · by_cases h3 : i.val = 2 * k + 2
        · rw [h3, if_neg (by omega), if_neg (by omega), if_pos rfl]
          apply upTri_diam_eq hd.le
          · nlinarith only [hxR_def, hxR_pos, hxR_le, hsd_sq, hh0]
          · rw [hhy]; nlinarith only [hxR_def, hsd_sq]
          · rw [hhy]; nlinarith only [hxR_pos, hxR_le, hsd_sq]
          · rw [hhy]; nlinarith only [hxR_def, hsd_sq]
        · rw [if_neg h1, if_neg h2, if_neg h3]
          apply downTri_diam_eq hd.le
          · rw [hhy]; nlinarith only [hxR_def, hsd_sq]
          · nlinarith only [hxR_def, hδ0, hδs, hsd_sq, hh0]
          · rw [hhy]; nlinarith only [hδ0, hδs, hsd_sq]
          · rw [hhy]; nlinarith only [hxR_def, hsd_sq]
  have ha0 : a 0 = 0 := by show stripA k s w δ 0 = 0; unfold stripA; simp
  have hb0 : b 0 = 0 := by show stripB k s w xR 0 = 0; unfold stripB; simp
  have ha_last : a (Fin.last (N + 1)) = w + δ := by
    show stripA k s w δ (2 * k + 4) = w + δ
    unfold stripA; rw [if_neg (by omega), if_neg (by omega)]
  have hb_last : b (Fin.last (N + 1)) = w := by
    show stripB k s w xR (2 * k + 4) = w
    unfold stripB; rw [if_neg (by omega), if_neg (by omega)]
  refine
    { count := N + 1
      verts := verts
      pos_count := Nat.succ_pos N
      indep := hindep
      diam_eq := hdiam
      cover := ?_
      disj := ?_ }
  · ext p
    simp only [Set.mem_iUnion, hmem_piece, stripSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hy0, hy1, hxl, hxr⟩
      set t := (cy p - y0) / (y1 - y0)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hh0.le
      have ht1 : t ≤ 1 := (div_le_one hh0).mpr (by linarith)
      let f : Fin (N + 2) → ℝ := fun j => (1 - t) * a j + t * b j
      have hf_mono : ∀ j : Fin (N + 1), f j.castSucc ≤ f j.succ := fun j => by
        dsimp [f]; nlinarith only [ht0, ht1, ha_mono j, hb_mono j]
      have hf0 : f 0 = 0 := by simp [f, ha0, hb0]
      have hfl : f (Fin.last (N + 1)) = w + (1 - t) * δ := by
        simp only [f, ha_last, hb_last]; ring
      have hlo : f 0 ≤ f i.castSucc := chain_mono_le f hf_mono (Fin.zero_le _)
      have hhi : f i.succ ≤ f (Fin.last (N + 1)) := chain_mono_le f hf_mono (Fin.le_last _)
      exact ⟨hy0, hy1, by linarith, by linarith⟩
    · rintro ⟨hy0, hy1, hxl, hxr⟩
      set t := (cy p - y0) / (y1 - y0)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hh0.le
      have ht1 : t ≤ 1 := (div_le_one hh0).mpr (by linarith)
      let f : Fin (N + 2) → ℝ := fun j => (1 - t) * a j + t * b j
      have hf_mono : ∀ j : Fin (N + 1), f j.castSucc ≤ f j.succ := fun j => by
        dsimp [f]; nlinarith only [ht0, ht1, ha_mono j, hb_mono j]
      have hf0 : f 0 ≤ cx p := by simp only [f, ha0, hb0]; linarith
      have hfl : cx p ≤ f (Fin.last (N + 1)) := by simp only [f, ha_last, hb_last]; linarith
      obtain ⟨i, hi1, hi2⟩ := chain_interval_cover f hf_mono hf0 hfl
      exact ⟨i, hy0, hy1, hi1, hi2⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    have hbi := interior_slice_bounds hy (fun q hq => (hmem_piece i q).mp hq) hpi
    have hbj := interior_slice_bounds hy (fun q hq => (hmem_piece j q).mp hq) hpj
    set t := (cy p - y0) / (y1 - y0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hbi.1]) hh0.le
    have ht1 : t ≤ 1 := (div_le_one hh0).mpr (by linarith [hbi.2.1])
    let f : Fin (N + 2) → ℝ := fun m => (1 - t) * a m + t * b m
    have hf_mono : ∀ m : Fin (N + 1), f m.castSucc ≤ f m.succ := fun m => by
      dsimp [f]; nlinarith only [ht0, ht1, ha_mono m, hb_mono m]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : f i.succ ≤ f j.castSucc :=
        chain_mono_le f hf_mono (show i.succ ≤ j.castSucc by exact hlt)
      linarith [hbi.2.2.2, hbj.2.2.1]
    · have hle : f j.succ ≤ f i.castSucc :=
        chain_mono_le f hf_mono (show j.succ ≤ i.castSucc by exact hgt)
      linarith [hbj.2.2.2, hbi.2.2.1]

/-! ### Section 4: Standard right triangle and arbitrary triangle equal-diameter partition -/

def stdRightTri (L b : ℝ) : Set Plane := triangle ![pt 0 0, pt L 0, pt 0 b]

lemma mem_stdRightTri_iff {L b : ℝ} (hL : 0 < L) (hb : 0 < b) (p : Plane) :
    p ∈ stdRightTri L b ↔
      0 ≤ cy p ∧ cy p ≤ b ∧ 0 ≤ cx p ∧ cx p ≤ L * (1 - cy p / b) := by
  have h := mem_upTri_iff (y0 := 0) (y1 := b) (a0 := 0) (b0 := L) (c1 := 0) hb hL p
  change p ∈ triangle (upTri 0 b 0 L 0) ↔ _
  rw [h]
  simp only [sub_zero, mul_zero, add_zero, mul_comm L]

def topRightTriPartition (d b0 : ℝ) (hd : 0 < d) (hb0 : 0 < b0) (hble : b0 ≤ d) :
    EqualDiamPartition (stdRightTri d b0) d := by
  set c0 := √(d ^ 2 + b0 ^ 2) with hc0_def
  have hc0_sq : c0 ^ 2 = d ^ 2 + b0 ^ 2 := Real.sq_sqrt (by positivity)
  have hc0_gt_d : d < c0 := by
    have : d ^ 2 < c0 ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg (d ^ 2 + b0 ^ 2)]
  have hc0_pos : 0 < c0 := lt_trans hd hc0_gt_d
  have hc0_lt_2d : c0 < 2 * d := by
    have hb2 : b0 ^ 2 ≤ d ^ 2 := by nlinarith
    have : c0 ^ 2 < (2 * d) ^ 2 := by nlinarith
    nlinarith
  set t := d / c0 with ht_def
  have ht0 : 0 < t := div_pos hd hc0_pos
  have ht1 : t < 1 := (div_lt_one hc0_pos).mpr hc0_gt_d
  let O := pt 0 0
  let P := pt d 0
  let Q := pt 0 b0
  have hdet : det2 (P - Q) (O - Q) ≠ 0 := by
    unfold det2; simp only [O, P, Q, cx_sub, cy_sub, cx_pt, cy_pt]
    intro h0; nlinarith
  have hsplit := split_triangle_chord Q P O hdet t ht0 ht1
  set M := (1 - t) • Q + t • P
  have hM_cx : cx M = t * d := by simp [M, P, Q, cx_add, cx_smul, cx_pt]
  have hM_cy : cy M = (1 - t) * b0 := by simp [M, P, Q, cy_add, cy_smul, cy_pt]
  have hOM_le : dist O M ≤ d := by
    apply dist_le_of_sq hd.le
    rw [hM_cx, hM_cy]
    simp only [O, cx_pt, cy_pt, zero_sub, neg_sq]
    have hb2 : b0 ^ 2 ≤ d ^ 2 := by nlinarith only [hb0, hble]
    have h1 : (t * d) ^ 2 + ((1 - t) * b0) ^ 2 ≤ (t ^ 2 + (1 - t) ^ 2) * d ^ 2 := by
      have : ((1 - t) * b0) ^ 2 ≤ ((1 - t) * d) ^ 2 := by
        calc ((1 - t) * b0) ^ 2 = (1 - t) ^ 2 * b0 ^ 2 := by ring
          _ ≤ (1 - t) ^ 2 * d ^ 2 := mul_le_mul_of_nonneg_left hb2 (sq_nonneg _)
          _ = ((1 - t) * d) ^ 2 := by ring
      linarith
    have h2 : t ^ 2 + (1 - t) ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
    nlinarith only [h1, h2, sq_nonneg d]
  have hQM_eq : dist Q M = d := by
    apply dist_eq_of_sq hd.le
    rw [hM_cx, hM_cy]
    simp only [Q, cx_pt, cy_pt, zero_sub, neg_sq]
    have h1 : (t * d) ^ 2 + (b0 - (1 - t) * b0) ^ 2 = t ^ 2 * (d ^ 2 + b0 ^ 2) := by ring
    rw [h1, ← hc0_sq, ht_def]
    field_simp
  have hMP_le : dist M P ≤ d := by
    apply dist_le_of_sq hd.le
    rw [hM_cx, hM_cy]
    simp only [P, cx_pt, cy_pt, sub_zero]
    have h1 : (t * d - d) ^ 2 + ((1 - t) * b0) ^ 2 = (1 - t) ^ 2 * (d ^ 2 + b0 ^ 2) := by ring
    rw [h1, ← hc0_sq]
    have h2 : (1 - t) * c0 = c0 - d := by rw [ht_def]; field_simp
    have h3 : (1 - t) ^ 2 * c0 ^ 2 = ((1 - t) * c0) ^ 2 := by ring
    rw [h3, h2]
    nlinarith
  have hOP_eq : dist O P = d := by
    apply dist_eq_of_sq hd.le; simp [O, P, cx_pt, cy_pt]
  have hOQ_le : dist O Q ≤ d := by
    apply dist_le_of_sq hd.le; simp [O, Q, cx_pt, cy_pt]; nlinarith
  have htri_eq : triangle ![O, Q, P] = stdRightTri d b0 := by
    unfold stdRightTri triangle
    congr 1; ext x; simp only [Set.mem_range]
    constructor <;> rintro ⟨i, rfl⟩ <;> fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  let verts : Fin 2 → Fin 3 → Plane := ![![O, Q, M], ![O, M, P]]
  refine
    { count := 2
      verts := verts
      pos_count := by norm_num
      indep := ?_
      cover := ?_
      disj := ?_
      diam_eq := ?_ }
  · intro i
    fin_cases i
    · exact affineIndependent_of_det2_ne_zero _ hsplit.1
    · exact affineIndependent_of_det2_ne_zero _ hsplit.2.1
  · rw [← htri_eq, ← hsplit.2.2.1]
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩; fin_cases i <;> [left; right] <;> exact hi
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hsplit.2.2.2
    · exact hsplit.2.2.2.symm
    · exact absurd rfl hij
  · intro i
    fin_cases i
    · apply diam_triangle_eq _ d hd.le
      · exact hOQ_le
      · exact hQM_eq.le
      · exact hOM_le
      · exact Or.inr (Or.inl hQM_eq)
    · apply diam_triangle_eq _ d hd.le
      · exact hOM_le
      · exact hMP_le
      · exact hOP_eq.le
      · exact Or.inr (Or.inr hOP_eq)

def stdRightTriPartition (L b d : ℝ) (hb : 0 < b) (hbL : b ≤ L) (hd : 0 < d) (hdL : d < L) :
    EqualDiamPartition (stdRightTri L b) d := by
  have hL : 0 < L := lt_of_lt_of_le hb hbL
  set H' := b * (1 - d / L) with hH'_def
  have hH'_pos : 0 < H' := by
    have : d / L < 1 := (div_lt_one hL).mpr hdL
    nlinarith
  have hH'_lt_b : H' < b := by
    have : 0 < d / L := div_pos hd hL
    nlinarith
  let M : ℕ := Nat.floor (H' * (L + b) / (d * b)) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_R_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM_gt : H' * (L + b) / (d * b) < (M : ℝ) := by
    dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
  set h := H' / (M : ℝ) with hh_def
  have hh_pos : 0 < h := div_pos hH'_pos hM_R_pos
  have hh_bound : h * (L + b) < d * b := by
    have h1 : H' * (L + b) < (M : ℝ) * (d * b) := (div_lt_iff₀ (mul_pos hd hb)).mp hM_gt
    have h2 : h * (L + b) = H' * (L + b) / (M : ℝ) := by rw [hh_def]; ring
    rw [h2, div_lt_iff₀ hM_R_pos]
    linarith
  have hhd : h < d := by nlinarith
  set δ := h * L / b with hδ_def
  have hδ_pos : 0 < δ := by positivity
  have hδ_sq_lt : δ ^ 2 + h ^ 2 < d ^ 2 := by
    have hprod : 0 < h ^ 2 * L * b := by positivity
    have h1 : (h * L) ^ 2 + (h * b) ^ 2 < (h * (L + b)) ^ 2 := by nlinarith only [hprod]
    have hpos1 : 0 < h * (L + b) := by positivity
    have h2 : (h * (L + b)) ^ 2 < (d * b) ^ 2 := by nlinarith only [hh_bound, hpos1]
    have h3 : (δ ^ 2 + h ^ 2) * b ^ 2 = (h * L) ^ 2 + (h * b) ^ 2 := by
      rw [hδ_def]; field_simp
    have hb2 : 0 < b ^ 2 := pow_pos hb 2
    nlinarith only [h1, h2, h3, hb2]
  have hδs : δ < √(d ^ 2 - h ^ 2) := by
    have hpos : 0 < d ^ 2 - h ^ 2 := by nlinarith
    have hsq : δ ^ 2 < (√(d ^ 2 - h ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt hpos.le]; linarith
    nlinarith [Real.sqrt_nonneg (d ^ 2 - h ^ 2)]
  let piece : Fin (M + 1) → Set Plane := fun m =>
    if hm : m.val < M then
      stripSet ((m.val : ℝ) * h) (((m.val : ℝ) + 1) * h)
        (L * (1 - (((m.val : ℝ) + 1) * h) / b)) δ
    else
      (RigidMotion.translate (pt 0 H')).apply '' stdRightTri d (d * b / L)
  have hpiece_eq : ∀ (m : Fin (M + 1)) (p : Plane),
      p ∈ piece m ↔
        (if m.val < M then
          (m.val : ℝ) * h ≤ cy p ∧ cy p ≤ ((m.val : ℝ) + 1) * h ∧
          0 ≤ cx p ∧ cx p ≤ L * (1 - cy p / b)
        else
          H' ≤ cy p ∧ cy p ≤ b ∧ 0 ≤ cx p ∧ cx p ≤ L * (1 - cy p / b)) := by
    intro m p
    dsimp only [piece]
    split_ifs with hm
    · unfold stripSet
      simp only [Set.mem_ofPred_eq]
      have heq : L * (1 - ((m.val : ℝ) + 1) * h / b) +
          (1 - (cy p - (m.val : ℝ) * h) / (((m.val : ℝ) + 1) * h - (m.val : ℝ) * h)) * δ =
          L * (1 - cy p / b) := by
        have hsub : ((m.val : ℝ) + 1) * h - (m.val : ℝ) * h = h := by ring
        rw [hsub, hδ_def]
        field_simp; ring
      rw [heq]
    · have hb0 : 0 < d * b / L := by positivity
      constructor
      · rintro ⟨q, hq, rfl⟩
        rw [RigidMotion.translate_apply]
        rw [mem_stdRightTri_iff hd hb0] at hq
        simp only [cx_add, cy_add, cx_pt, cy_pt, zero_add]
        have htop : H' + d * b / L = b := by rw [hH'_def]; field_simp; ring
        have hline : d * (1 - cy q / (d * b / L)) = L * (1 - (H' + cy q) / b) := by
          rw [hH'_def]; field_simp; ring
        refine ⟨by linarith [hq.1], by linarith [hq.2.1], hq.2.2.1, ?_⟩
        linarith [hq.2.2.2]
      · rintro ⟨hy0, hy1, hx0, hx1⟩
        refine ⟨p - pt 0 H', ?_, ?_⟩
        · rw [mem_stdRightTri_iff hd hb0]
          simp only [cx_sub, cy_sub, cx_pt, cy_pt, sub_zero]
          have htop : b - H' = d * b / L := by rw [hH'_def]; field_simp; ring
          have hline : d * (1 - (cy p - H') / (d * b / L)) = L * (1 - cy p / b) := by
            rw [hH'_def]; field_simp; ring
          refine ⟨by linarith, by linarith, hx0, by linarith⟩
        · rw [RigidMotion.translate_apply]
          apply plane_ext <;> simp
  have hcover : (⋃ m, piece m) = stdRightTri L b := by
    ext p
    simp only [Set.mem_iUnion, hpiece_eq, mem_stdRightTri_iff hL hb]
    constructor
    · rintro ⟨m, hm⟩
      split_ifs at hm with hlt
      · have hle : ((m.val : ℝ) + 1) * h ≤ H' := by
          have hm1 : ((m.val + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hlt
          push_cast at hm1
          rw [hh_def]
          have : ((m.val : ℝ) + 1) * (H' / (M : ℝ)) ≤ (M : ℝ) * (H' / (M : ℝ)) := by
            nlinarith [div_nonneg hH'_pos.le hM_R_pos.le]
          rw [mul_div_cancel₀ _ hM_R_pos.ne'] at this
          exact this
        have hge : 0 ≤ (m.val : ℝ) * h := by positivity
        exact ⟨by linarith [hm.1], by linarith [hm.2.1], hm.2.2.1, hm.2.2.2⟩
      · exact ⟨by linarith [hm.1], hm.2.1, hm.2.2.1, hm.2.2.2⟩
    · rintro ⟨hy0, hy1, hx0, hx1⟩
      by_cases htop : H' ≤ cy p
      · refine ⟨Fin.last M, ?_⟩
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte]
        exact ⟨htop, hy1, hx0, hx1⟩
      · push Not at htop
        let idx := Nat.floor (cy p / h)
        have hidx_lt : idx < M := by
          have h1 : cy p / h < (M : ℝ) := by
            rw [hh_def, div_lt_iff₀ hh_pos]
            have : (M : ℝ) * (H' / (M : ℝ)) = H' := mul_div_cancel₀ _ hM_R_pos.ne'
            rw [← hh_def] at this
            linarith
          exact (Nat.floor_lt (div_nonneg hy0 hh_pos.le)).mpr h1
        refine ⟨⟨idx, by omega⟩, ?_⟩
        simp only [hidx_lt, ↓reduceIte]
        have hlo : (idx : ℝ) ≤ cy p / h := Nat.floor_le (div_nonneg hy0 hh_pos.le)
        have hhi : cy p / h < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
        exact ⟨(le_div_iff₀ hh_pos).mp hlo, ((div_lt_iff₀ hh_pos).mp hhi).le, hx0, hx1⟩
  have hdisj : Pairwise (fun i j : Fin (M + 1) => Disjoint (interior (piece i)) (interior (piece j))) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    have hy_bounds : ∀ m : Fin (M + 1), p ∈ interior (piece m) →
        (if m.val < M then (m.val : ℝ) * h < cy p ∧ cy p < ((m.val : ℝ) + 1) * h
         else H' < cy p ∧ cy p < b) := by
      intro m hpm
      split_ifs with hm
      · constructor
        · have h := pos_of_mem_interior_of_affine_nonneg hpm 0 1 (-((m.val : ℝ) * h))
            (Or.inr one_ne_zero) (fun q hq => by
              have hqm := (hpiece_eq m q).mp hq
              simp only [hm, ↓reduceIte] at hqm
              linarith [hqm.1])
          linarith
        · have h := pos_of_mem_interior_of_affine_nonneg hpm 0 (-1) (((m.val : ℝ) + 1) * h)
            (Or.inr (by norm_num)) (fun q hq => by
              have hqm := (hpiece_eq m q).mp hq
              simp only [hm, ↓reduceIte] at hqm
              linarith [hqm.2.1])
          linarith
      · constructor
        · have h := pos_of_mem_interior_of_affine_nonneg hpm 0 1 (-H')
            (Or.inr one_ne_zero) (fun q hq => by
              have hqm := (hpiece_eq m q).mp hq
              simp only [hm, ↓reduceIte] at hqm
              linarith [hqm.1])
          linarith
        · have h := pos_of_mem_interior_of_affine_nonneg hpm 0 (-1) b
            (Or.inr (by norm_num)) (fun q hq => by
              have hqm := (hpiece_eq m q).mp hq
              simp only [hm, ↓reduceIte] at hqm
              linarith [hqm.2.1])
          linarith
    have hbi := hy_bounds i hpi
    have hbj := hy_bounds j hpj
    have hMH : (M : ℝ) * h = H' := by rw [hh_def]; exact mul_div_cancel₀ _ hM_R_pos.ne'
    by_cases hi : i.val < M <;> by_cases hj : j.val < M
    · rw [if_pos hi] at hbi; rw [if_pos hj] at hbj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : ((i.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast hlt
        nlinarith only [hbi.2, hbj.1, hle, hh_pos]
      · have hle : ((j.val : ℝ) + 1) ≤ (i.val : ℝ) := by exact_mod_cast hgt
        nlinarith only [hbj.2, hbi.1, hle, hh_pos]
    · rw [if_pos hi] at hbi; rw [if_neg hj] at hbj
      have hle : ((i.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hi
      nlinarith only [hbi.2, hbj.1, hle, hh_pos, hMH]
    · rw [if_neg hi] at hbi; rw [if_pos hj] at hbj
      have hle : ((j.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hj
      nlinarith only [hbj.2, hbi.1, hle, hh_pos, hMH]
    · exact hij (Fin.ext (by omega))
  have hpart : ∀ m : Fin (M + 1), EqualDiamPartition (piece m) d := by
    intro m
    dsimp only [piece]
    split_ifs with hm
    · have hy_lt : (m.val : ℝ) * h < ((m.val : ℝ) + 1) * h := by linarith
      have hsub : ((m.val : ℝ) + 1) * h - (m.val : ℝ) * h = h := by ring
      have hdw : d ≤ L * (1 - ((m.val : ℝ) + 1) * h / b) := by
        have hm1 : ((m.val : ℝ) + 1) * h ≤ H' := by
          have hleM : ((m.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hm
          have hMH : (M : ℝ) * h = H' := by rw [hh_def]; exact mul_div_cancel₀ _ hM_R_pos.ne'
          nlinarith only [hleM, hMH, hh_pos]
        have h1 : L * (1 - H' / b) = d := by rw [hH'_def]; field_simp; ring
        have h2 : ((m.val : ℝ) + 1) * h / b ≤ H' / b := div_le_div_of_nonneg_right hm1 hb.le
        nlinarith only [h1, h2, hL]
      exact stripPartition ((m.val : ℝ) * h) (((m.val : ℝ) + 1) * h)
        (L * (1 - ((m.val : ℝ) + 1) * h / b)) δ d hy_lt hd (by rw [hsub]; exact hhd)
        hδ_pos (by rw [hsub]; exact hδs) hdw
    · have hb0_pos : 0 < d * b / L := by positivity
      have hb0_le : d * b / L ≤ d := by
        rw [div_le_iff₀ hL]; nlinarith only [hd, hbL]
      exact (RigidMotion.translate (pt 0 H')).map_equalDiam
        (topRightTriPartition d (d * b / L) hd hb0_pos hb0_le)
  exact EqualDiamPartition.biUnion (Nat.succ_pos M) hcover hdisj hpart

/-! ### Arbitrary right triangle and arbitrary non-degenerate triangle -/

lemma right_triangle_equalDiam (H P Q : Plane)
    (hHP : H ≠ P) (hHQ : H ≠ Q) (horth : dot2 (P - H) (Q - H) = 0)
    (d : ℝ) (hd : 0 < d) (hd_lt : d < max (dist H P) (dist H Q)) :
    Nonempty (EqualDiamPartition (triangle ![H, P, Q]) d) := by
  have h1 : 0 < dist H P := dist_pos.mpr hHP
  have h2 : 0 < dist H Q := dist_pos.mpr hHQ
  have build : ∀ A B : Plane, 0 < dist H A → 0 < dist H B → dist H B ≤ dist H A →
      dot2 (A - H) (B - H) = 0 → d < dist H A →
      Nonempty (EqualDiamPartition (triangle ![H, A, B]) d) := by
    intro A B hA hB hBA hor hdA
    set L := dist H A
    set b := dist H B
    let e1 := L⁻¹ • (A - H)
    let e2 := b⁻¹ • (B - H)
    have hnorm1 : cx e1 ^ 2 + cy e1 ^ 2 = 1 := by
      have hsq : (cx A - cx H) ^ 2 + (cy A - cy H) ^ 2 = L ^ 2 := by
        rw [← dist_sq_eq, dist_comm]
      simp only [e1, cx_smul, cy_smul, cx_sub, cy_sub]
      have : (L⁻¹ * (cx A - cx H)) ^ 2 + (L⁻¹ * (cy A - cy H)) ^ 2 =
          ((cx A - cx H) ^ 2 + (cy A - cy H) ^ 2) / L ^ 2 := by field_simp
      rw [this, hsq, div_self (pow_ne_zero 2 hA.ne')]
    have hnorm2 : cx e2 ^ 2 + cy e2 ^ 2 = 1 := by
      have hsq : (cx B - cx H) ^ 2 + (cy B - cy H) ^ 2 = b ^ 2 := by
        rw [← dist_sq_eq, dist_comm]
      simp only [e2, cx_smul, cy_smul, cx_sub, cy_sub]
      have : (b⁻¹ * (cx B - cx H)) ^ 2 + (b⁻¹ * (cy B - cy H)) ^ 2 =
          ((cx B - cx H) ^ 2 + (cy B - cy H) ^ 2) / b ^ 2 := by field_simp
      rw [this, hsq, div_self (pow_ne_zero 2 hB.ne')]
    have hor' : dot2 e1 e2 = 0 := by
      unfold dot2 at hor ⊢
      simp only [e1, e2, cx_smul, cy_smul]
      calc L⁻¹ * cx (A - H) * (b⁻¹ * cx (B - H)) + L⁻¹ * cy (A - H) * (b⁻¹ * cy (B - H))
          = L⁻¹ * b⁻¹ * (cx (A - H) * cx (B - H) + cy (A - H) * cy (B - H)) := by ring
        _ = 0 := by rw [hor]; ring
    let F : RigidMotion := ⟨H, e1, e2, hnorm1, hnorm2, hor'⟩
    have hF0 : F.apply (pt 0 0) = H := by
      apply plane_ext <;> simp [F, RigidMotion.apply, cx_pt, cy_pt]
    have hF1 : F.apply (pt L 0) = A := by
      apply plane_ext <;>
        simp [F, RigidMotion.apply, e1, cx_pt, cy_pt, cx_smul, cy_smul, cx_sub, cy_sub, cx_add,
          cy_add] <;> field_simp [hA.ne'] <;> ring
    have hF2 : F.apply (pt 0 b) = B := by
      apply plane_ext <;>
        simp [F, RigidMotion.apply, e2, cx_pt, cy_pt, cx_smul, cy_smul, cx_sub, cy_sub, cx_add,
          cy_add] <;> field_simp [hB.ne'] <;> ring
    have himg : F.apply '' stdRightTri L b = triangle ![H, A, B] := by
      unfold stdRightTri
      rw [F.image_triangle]
      congr 1
      funext i
      fin_cases i
      · exact hF0
      · exact hF1
      · exact hF2
    rw [← himg]
    exact ⟨F.map_equalDiam (stdRightTriPartition L b d hB hBA hd hdA)⟩
  by_cases hcmp : dist H Q ≤ dist H P
  · exact build P Q h1 h2 hcmp horth (by rwa [max_eq_left hcmp] at hd_lt)
  · push Not at hcmp
    have hor' : dot2 (Q - H) (P - H) = 0 := by unfold dot2 at horth ⊢; linarith
    obtain ⟨part⟩ := build Q P h2 h1 hcmp.le hor' (by rwa [max_eq_right hcmp.le] at hd_lt)
    have hswap : triangle ![H, Q, P] = triangle ![H, P, Q] := by
      unfold triangle; congr 1; ext x; simp only [Set.mem_range]
      constructor <;> rintro ⟨i, rfl⟩ <;> fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
    rw [hswap] at part
    exact ⟨part⟩

lemma det2_ne_zero_of_affineIndependent (v : Fin 3 → Plane) (hv : AffineIndependent ℝ v) :
    det2 (v 1 - v 0) (v 2 - v 0) ≠ 0 := by
  intro hdet
  rw [affineIndependent_iff] at hv
  let u1 := v 1 - v 0
  let u2 := v 2 - v 0
  by_cases hu1 : u1 = 0
  · let w : Fin 3 → ℝ := ![-1, 1, 0]
    have hsum : (Finset.univ : Finset (Fin 3)).sum w = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hcomb : ∑ i : Fin 3, w i • v i = 0 := by
      rw [Fin.sum_univ_three]
      have h01 : v 1 = v 0 := sub_eq_zero.mp hu1
      apply plane_ext
      · simp only [w, cx_add, cx_smul, cx_zero, h01, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring
      · simp only [w, cy_add, cy_smul, cy_zero, h01, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring
    have h1 := hv Finset.univ w hsum hcomb 1 (Finset.mem_univ 1)
    norm_num [w] at h1
  · have hu1_coord : cx u1 ≠ 0 ∨ cy u1 ≠ 0 := by
      by_contra h; push Not at h
      exact hu1 (plane_ext h.1 h.2)
    have hdet' : (cx (v 1) - cx (v 0)) * (cy (v 2) - cy (v 0)) -
        (cy (v 1) - cy (v 0)) * (cx (v 2) - cx (v 0)) = 0 := by
      unfold det2 at hdet; simpa [cx_sub, cy_sub] using hdet
    rcases hu1_coord with hx | hy
    · let c1 := -cx u2
      let c2 := cx u1
      let w : Fin 3 → ℝ := ![-(c1 + c2), c1, c2]
      have hsum : ∑ i : Fin 3, w i = 0 := by rw [Fin.sum_univ_three]; simp [w]
      have hcomb : ∑ i : Fin 3, w i • v i = 0 := by
        rw [Fin.sum_univ_three]
        apply plane_ext
        · simp only [w, c1, c2, u1, u2, cx_add, cx_smul, cx_sub, cx_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
        · simp only [w, c1, c2, u1, u2, cy_add, cy_smul, cx_sub, cy_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          nlinarith
      have h2 := hv Finset.univ w hsum hcomb 2 (Finset.mem_univ 2)
      exact hx h2
    · let c1 := -cy u2
      let c2 := cy u1
      let w : Fin 3 → ℝ := ![-(c1 + c2), c1, c2]
      have hsum : ∑ i : Fin 3, w i = 0 := by rw [Fin.sum_univ_three]; simp [w]
      have hcomb : ∑ i : Fin 3, w i • v i = 0 := by
        rw [Fin.sum_univ_three]
        apply plane_ext
        · simp only [w, c1, c2, u1, u2, cx_add, cx_smul, cy_sub, cx_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          nlinarith
        · simp only [w, c1, c2, u1, u2, cy_add, cy_smul, cy_sub, cy_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
      have h2 := hv Finset.univ w hsum hcomb 2 (Finset.mem_univ 2)
      exact hy h2

lemma any_triangle_equalDiam_threshold (v : Fin 3 → Plane) (hv : AffineIndependent ℝ v) :
    ∃ ε > 0, ∀ d : ℝ, 0 < d → d < ε → Nonempty (EqualDiamPartition (triangle v) d) := by
  have from_longest : ∀ A B C : Plane,
      det2 (B - A) (C - A) ≠ 0 → dist A C ≤ dist A B → dist B C ≤ dist A B →
      ∃ ε > 0, ∀ d : ℝ, 0 < d → d < ε → Nonempty (EqualDiamPartition (triangle ![C, A, B]) d) := by
    intro A B C hdet hAC hBC
    have hAB_ne : A ≠ B := by intro h; subst h; simp [det2_zero_left] at hdet
    have hAC_ne : A ≠ C := by intro h; subst h; simp [det2_zero_right] at hdet
    have hBC_ne : B ≠ C := by intro h; subst h; simp [det2_self] at hdet
    have hAB_pos : 0 < dist A B := dist_pos.mpr hAB_ne
    have hAC_pos : 0 < dist A C := dist_pos.mpr hAC_ne
    have hBC_pos : 0 < dist B C := dist_pos.mpr hBC_ne
    set t := dot2 (C - A) (B - A) / dist A B ^ 2 with ht_def
    have hdot_id : 2 * dot2 (C - A) (B - A) = dist A B ^ 2 + dist A C ^ 2 - dist B C ^ 2 := by
      rw [dist_sq_eq, dist_sq_eq, dist_sq_eq]
      unfold dot2; simp [cx_sub, cy_sub]; ring
    have hdot_pos : 0 < dot2 (C - A) (B - A) := by nlinarith
    have hdot_lt : dot2 (C - A) (B - A) < dist A B ^ 2 := by nlinarith
    have ht0 : 0 < t := div_pos hdot_pos (pow_pos hAB_pos 2)
    have ht1 : t < 1 := (div_lt_one (pow_pos hAB_pos 2)).mpr hdot_lt
    set H := (1 - t) • A + t • B
    have hsplit := split_triangle_chord A B C hdet t ht0 ht1
    have hHA_ne : H ≠ A := by
      intro h; have : det2 (A - C) (H - C) = 0 := by rw [h, det2_self]
      exact hsplit.1 this
    have hHB_ne : H ≠ B := by
      intro h; have : det2 (H - C) (B - C) = 0 := by rw [h, det2_self]
      exact hsplit.2.1 this
    have hHC_ne : H ≠ C := by
      intro h; have : det2 (A - C) (H - C) = 0 := by rw [h, sub_self, det2_zero_right]
      exact hsplit.1 this
    have hB_sub_H : B - H = (1 - t) • (B - A) := by
      apply plane_ext <;> simp [H, cx_sub, cy_sub, cx_add, cy_add, cx_smul, cy_smul] <;> ring
    have horth_base : dot2 (B - A) (C - H) = 0 := by
      have hCH : C - H = (C - A) - t • (B - A) := by
        apply plane_ext <;> simp [H, cx_sub, cy_sub, cx_add, cy_add, cx_smul, cy_smul] <;> ring
      have hBA_sq : dot2 (B - A) (B - A) = dist A B ^ 2 := by
        rw [dist_sq_eq]; unfold dot2; simp [cx_sub, cy_sub]; ring
      rw [hCH]
      have h1 : dot2 (B - A) ((C - A) - t • (B - A)) =
          dot2 (C - A) (B - A) - t * dot2 (B - A) (B - A) := by
        unfold dot2; simp [cx_sub, cy_sub, cx_smul, cy_smul]; ring
      rw [h1, hBA_sq, ht_def]
      field_simp [hAB_pos.ne']
      ring
    have horth1 : dot2 (A - H) (C - H) = 0 := by
      have hAH : A - H = (-t) • (B - A) := by
        apply plane_ext <;>
          simp [H, cx_sub, cy_sub, cx_add, cy_add, cx_smul, cy_smul, cx_neg, cy_neg] <;> ring
      rw [hAH]
      unfold dot2 at horth_base ⊢
      simp only [cx_smul, cy_smul]
      calc (-t) * cx (B - A) * cx (C - H) + (-t) * cy (B - A) * cy (C - H)
          = (-t) * (cx (B - A) * cx (C - H) + cy (B - A) * cy (C - H)) := by ring
        _ = 0 := by rw [horth_base]; ring
    have horth2 : dot2 (B - H) (C - H) = 0 := by
      rw [hB_sub_H]
      unfold dot2 at horth_base ⊢
      simp only [cx_smul, cy_smul]
      calc (1 - t) * cx (B - A) * cx (C - H) + (1 - t) * cy (B - A) * cy (C - H)
          = (1 - t) * (cx (B - A) * cx (C - H) + cy (B - A) * cy (C - H)) := by ring
        _ = 0 := by rw [horth_base]; ring
    let ε := min (max (dist H A) (dist H C)) (max (dist H B) (dist H C))
    have hε : 0 < ε := by
      have : 0 < dist H C := dist_pos.mpr hHC_ne
      exact lt_min (lt_max_of_lt_right this) (lt_max_of_lt_right this)
    refine ⟨ε, hε, fun d hd hdε => ?_⟩
    obtain ⟨P1⟩ := right_triangle_equalDiam H A C hHA_ne hHC_ne horth1 d hd
      (lt_of_lt_of_le hdε (min_le_left _ _))
    obtain ⟨P2⟩ := right_triangle_equalDiam H B C hHB_ne hHC_ne horth2 d hd
      (lt_of_lt_of_le hdε (min_le_right _ _))
    have heq1 : triangle ![H, A, C] = triangle ![C, A, H] := by
      unfold triangle; congr 1; ext x; simp only [Set.mem_range]
      constructor <;> rintro ⟨i, rfl⟩ <;> fin_cases i
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    have heq2 : triangle ![H, B, C] = triangle ![C, H, B] := by
      unfold triangle; congr 1; ext x; simp only [Set.mem_range]
      constructor <;> rintro ⟨i, rfl⟩ <;> fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    rw [heq1] at P1
    rw [heq2] at P2
    let Aset : Fin 2 → Set Plane := ![triangle ![C, A, H], triangle ![C, H, B]]
    have hcov : (⋃ i, Aset i) = triangle ![C, A, B] := by
      rw [← hsplit.2.2.1]
      ext x; simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩; fin_cases i <;> [left; right] <;> exact hi
      · rintro (h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
    have hdj : Pairwise (fun i j => Disjoint (interior (Aset i)) (interior (Aset j))) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hsplit.2.2.2
      · exact hsplit.2.2.2.symm
      · exact absurd rfl hij
    exact ⟨EqualDiamPartition.biUnion (by norm_num) hcov hdj (fun i =>
      match i with
      | ⟨0, _⟩ => P1
      | ⟨1, _⟩ => P2)⟩
  have hdet0 := det2_ne_zero_of_affineIndependent v hv
  by_cases h1 : dist (v 0) (v 2) ≤ dist (v 0) (v 1) ∧ dist (v 1) (v 2) ≤ dist (v 0) (v 1)
  · have htri : triangle ![v 2, v 0, v 1] = triangle v := by
      unfold triangle; congr 1; ext x; simp only [Set.mem_range]
      constructor <;> rintro ⟨i, rfl⟩ <;> fin_cases i
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
    rw [← htri]
    exact from_longest (v 0) (v 1) (v 2) hdet0 h1.1 h1.2
  · by_cases h2 : dist (v 1) (v 0) ≤ dist (v 1) (v 2) ∧ dist (v 2) (v 0) ≤ dist (v 1) (v 2)
    · have htri : triangle ![v 0, v 1, v 2] = triangle v := by
        unfold triangle; congr 1; ext x; simp only [Set.mem_range]
        constructor <;> rintro ⟨i, rfl⟩ <;> fin_cases i
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      have hdet' : det2 (v 2 - v 1) (v 0 - v 1) ≠ 0 := by
        have : det2 (v 2 - v 1) (v 0 - v 1) = det2 (v 1 - v 0) (v 2 - v 0) := by
          unfold det2; simp [cx_sub, cy_sub]; ring
        rw [this]; exact hdet0
      rw [← htri]
      exact from_longest (v 1) (v 2) (v 0) hdet' h2.1 h2.2
    · have h3 : dist (v 0) (v 1) ≤ dist (v 0) (v 2) ∧ dist (v 2) (v 1) ≤ dist (v 0) (v 2) := by
        rw [dist_comm (v 1) (v 0), dist_comm (v 2) (v 0)] at h2
        rw [dist_comm (v 2) (v 1)]
        push Not at h1 h2
        constructor
        · by_cases ha : dist (v 0) (v 2) ≤ dist (v 0) (v 1)
          · have hb := h1 ha
            have hc := h2 (le_of_lt hb)
            linarith
          · linarith
        · by_cases ha : dist (v 0) (v 2) ≤ dist (v 0) (v 1)
          · have hb := h1 ha
            have hc := h2 (le_of_lt hb)
            linarith
          · push Not at ha
            by_cases hb : dist (v 1) (v 2) ≤ dist (v 0) (v 2)
            · exact hb
            · push Not at hb
              have := h2 (by linarith)
              linarith
      have htri : triangle ![v 1, v 0, v 2] = triangle v := by
        unfold triangle; congr 1; ext x; simp only [Set.mem_range]
        constructor <;> rintro ⟨i, rfl⟩ <;> fin_cases i
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
      have hdet' : det2 (v 2 - v 0) (v 1 - v 0) ≠ 0 := by
        rw [det2_swap]; exact neg_ne_zero.mpr hdet0
      rw [← htri]
      exact from_longest (v 0) (v 2) (v 1) hdet' h3.1 h3.2

/-! ### Section 5: Radial triangulation of any convex polygon with 0 in interior -/

def toC (p : Plane) : ℂ := ⟨cx p, cy p⟩
def unitVec (θ : ℝ) : Plane := pt (Real.cos θ) (Real.sin θ)

lemma toC_eq_zero_iff (p : Plane) : toC p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have hx : cx p = 0 := congrArg Complex.re h
    have hy : cy p = 0 := congrArg Complex.im h
    exact plane_ext hx hy
  · rintro rfl; apply Complex.ext <;> rfl

lemma norm_toC (p : Plane) : ‖toC p‖ = ‖p‖ := by
  have h1 : ‖toC p‖ ^ 2 = cx p ^ 2 + cy p ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [toC]; ring
  have h2 : ‖p‖ ^ 2 = cx p ^ 2 + cy p ^ 2 := norm_sq_eq p
  nlinarith [norm_nonneg (toC p), norm_nonneg p]

lemma norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  have h : ‖unitVec θ‖ ^ 2 = 1 := by
    rw [norm_sq_eq]; simp [unitVec, cx_pt, cy_pt, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitVec θ)]

lemma eq_norm_smul_unitVec (p : Plane) (hp : p ≠ 0) :
    p = ‖p‖ • unitVec (Complex.arg (toC p)) := by
  have hne : toC p ≠ 0 := fun h => hp ((toC_eq_zero_iff p).mp h)
  have hnorm_pos : 0 < ‖toC p‖ := norm_pos_iff.mpr hne
  have hcos : Real.cos (Complex.arg (toC p)) = cx p / ‖toC p‖ := Complex.cos_arg hne
  have hsin : Real.sin (Complex.arg (toC p)) = cy p / ‖toC p‖ := Complex.sin_arg (toC p)
  apply plane_ext
  · simp only [cx_smul, unitVec, cx_pt, hcos, ← norm_toC]
    field_simp [hnorm_pos.ne']
  · simp only [cy_smul, unitVec, cy_pt, hsin, ← norm_toC]
    field_simp [hnorm_pos.ne']

lemma det2_unitVec (θ₁ θ₂ : ℝ) : det2 (unitVec θ₁) (unitVec θ₂) = Real.sin (θ₂ - θ₁) := by
  unfold det2 unitVec; simp only [cx_pt, cy_pt, Real.sin_sub]; ring

lemma dot2_unitVec (θ₁ θ₂ : ℝ) : dot2 (unitVec θ₁) (unitVec θ₂) = Real.cos (θ₂ - θ₁) := by
  unfold dot2 unitVec; simp only [cx_pt, cy_pt, Real.cos_sub]; ring

lemma sin_neg_implies_gt_pi {t : ℝ} (h0 : 0 < t) (hs : Real.sin t < 0) :
    Real.pi < t := by
  by_contra h
  push Not at h
  have := Real.sin_nonneg_of_nonneg_of_le_pi h0.le h
  linarith

lemma sin_neg_of_pi_lt_of_lt_two_pi {t : ℝ} (h1 : Real.pi < t) (h2 : t < 2 * Real.pi) :
    Real.sin t < 0 := by
  have hpos : 0 < Real.sin (t - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsub : Real.sin (t - Real.pi) = -Real.sin t := Real.sin_sub_pi t
  linarith

lemma open_arc_standard {θ1 θ2 φ : ℝ}
    (h1lo : -Real.pi < θ1) (h2hi : θ2 ≤ Real.pi) (hlt : θ1 < θ2) (hgap : θ2 - θ1 < Real.pi)
    (hφlo : -Real.pi < φ) (hφhi : φ ≤ Real.pi)
    (hs1 : 0 < Real.sin (φ - θ1)) (hs2 : 0 < Real.sin (θ2 - φ)) :
    θ1 < φ ∧ φ < θ2 := by
  constructor
  · by_contra hle
    push Not at hle
    have hne : φ ≠ θ1 := by intro h; subst h; simp at hs1
    have ha0 : 0 < θ1 - φ := lt_of_le_of_ne (by linarith) (by intro h; apply hne; linarith)
    have hsa : Real.sin (θ1 - φ) < 0 := by
      have : Real.sin (φ - θ1) = -Real.sin (θ1 - φ) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
    have hapi : Real.pi < θ1 - φ := sin_neg_implies_gt_pi ha0 hsa
    have h2neg : Real.sin (θ2 - φ) < 0 :=
      sin_neg_of_pi_lt_of_lt_two_pi (by linarith) (by linarith)
    linarith
  · by_contra hle
    push Not at hle
    have hne : φ ≠ θ2 := by intro h; subst h; simp at hs2
    have hc0 : 0 < φ - θ2 := lt_of_le_of_ne (by linarith) (by intro h; apply hne; linarith)
    have hsc : Real.sin (φ - θ2) < 0 := by
      have : Real.sin (θ2 - φ) = -Real.sin (φ - θ2) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
    have hcpi : Real.pi < φ - θ2 := sin_neg_implies_gt_pi hc0 hsc
    have h1neg : Real.sin (φ - θ1) < 0 :=
      sin_neg_of_pi_lt_of_lt_two_pi (by linarith) (by linarith)
    linarith

lemma open_arc_wrap {θ0 θl φ : ℝ}
    (h0lo : -Real.pi < θ0) (hlhi : θl ≤ Real.pi)
    (hs1 : 0 < Real.sin (φ - θl)) (hs2 : 0 < Real.sin (θ0 - φ)) :
    φ < θ0 ∨ θl < φ := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, hl⟩
  have hne0 : φ ≠ θ0 := by intro heq; subst heq; simp at hs2
  have hnel : φ ≠ θl := by intro heq; subst heq; simp at hs1
  have ha0 : 0 < φ - θ0 := lt_of_le_of_ne (by linarith) (by intro heq; apply hne0; linarith)
  have hc0 : 0 < θl - φ := lt_of_le_of_ne (by linarith) (by intro heq; apply hnel; linarith)
  have hsa : Real.sin (φ - θ0) < 0 := by
    have : Real.sin (θ0 - φ) = -Real.sin (φ - θ0) := by rw [← Real.sin_neg]; congr 1; ring
    linarith
  have hsc : Real.sin (θl - φ) < 0 := by
    have : Real.sin (φ - θl) = -Real.sin (θl - φ) := by rw [← Real.sin_neg]; congr 1; ring
    linarith
  have hapi : Real.pi < φ - θ0 := sin_neg_implies_gt_pi ha0 hsa
  have hcpi : Real.pi < θl - φ := sin_neg_implies_gt_pi hc0 hsc
  linarith

lemma radial_triangulation (corners : Finset Plane)
    (h0 : (0 : Plane) ∈ interior (convexHull ℝ (corners : Set Plane))) :
    Nonempty (TriPartition (convexHull ℝ (corners : Set Plane))) := by
  classical
  set P := convexHull ℝ (corners : Set Plane) with hP_def
  have hP_compact : IsCompact P := corners.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hP_closed : IsClosed P := hP_compact.isClosed
  have hP_bdd : Bornology.IsBounded P := hP_compact.isBounded
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  obtain ⟨δ, hδ, hball⟩ := mem_interior_ball h0
  have h0_mem : (0 : Plane) ∈ P := interior_subset h0
  let S' : Finset Plane := corners.filter (· ≠ 0)
  let angles : Finset ℝ := S'.image (fun p => Complex.arg (toC p))
  let k := angles.card
  have hk_pos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    have hang_empty : angles = ∅ := Finset.card_eq_zero.mp hk0
    have hS'_empty : S' = ∅ := Finset.image_eq_empty.mp hang_empty
    have hsub0 : (corners : Set Plane) ⊆ {(0 : Plane)} := by
      intro x hx
      by_contra hx0
      have : x ∈ S' := Finset.mem_filter.mpr ⟨hx, hx0⟩
      rw [hS'_empty] at this
      exact Finset.notMem_empty x this
    have hP0 : P ⊆ {(0 : Plane)} := convexHull_min hsub0 (convex_singleton 0)
    have hq_ball : pt (δ / 2) 0 ∈ Metric.ball (0 : Plane) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖pt (δ / 2) 0‖ ^ 2 = (δ / 2) ^ 2 := by
        rw [norm_sq_eq]; simp [cx_pt, cy_pt]
      have hnorm : ‖pt (δ / 2) 0‖ = δ / 2 := by nlinarith [norm_nonneg (pt (δ / 2) 0)]
      linarith
    have hq0 : pt (δ / 2) 0 = 0 := Set.mem_singleton_iff.mp (hP0 (hball hq_ball))
    have hcx0 : cx (pt (δ / 2) 0) = cx 0 := congrArg cx hq0
    simp only [cx_pt, cx_zero] at hcx0
    linarith
  let emb : Fin k ↪o ℝ := angles.orderEmbOfFin rfl
  let θ : Fin k → ℝ := fun i => emb i
  have hθ_mono : StrictMono θ := emb.strictMono
  have hθ_mem : ∀ i : Fin k, θ i ∈ angles := fun i => Finset.orderEmbOfFin_mem angles rfl i
  have hθ_range : ∀ s ∈ corners, s ≠ 0 → ∃ i : Fin k, Complex.arg (toC s) = θ i := by
    intro s hs hne
    have hmem : Complex.arg (toC s) ∈ angles :=
      Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hne⟩, rfl⟩
    have hr : Complex.arg (toC s) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    rcases hr with ⟨i, hi⟩
    exact ⟨i, hi.symm⟩
  have hθ_bounds : ∀ i : Fin k, -Real.pi < θ i ∧ θ i ≤ Real.pi := by
    intro i
    rcases Finset.mem_image.mp (hθ_mem i) with ⟨s, _, hs⟩
    rw [← hs]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  let u : Fin k → Plane := fun i => unitVec (θ i)
  let next : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩
  let gap : Fin k → ℝ := fun i =>
    if i.val + 1 < k then θ (next i) - θ i else θ ⟨0, hk_pos⟩ + 2 * Real.pi - θ i
  -- Helper: no nonzero vector w has dot2 w s >= 0 for all s in corners
  have no_halfplane : ∀ w : Plane, ‖w‖ = 1 → ¬ (∀ s ∈ corners, 0 ≤ dot2 w s) := by
    intro w hw hall
    let H : Set Plane := { x | 0 ≤ dot2 w x }
    have hH_conv : Convex ℝ H := by
      intro x hx y hy a b ha hb _
      change 0 ≤ dot2 w (a • x + b • y)
      have : dot2 w (a • x + b • y) = a * dot2 w x + b * dot2 w y := by
        unfold dot2; simp [cx_add, cy_add, cx_smul, cy_smul]; ring
      rw [this]; nlinarith [show 0 ≤ dot2 w x from hx, show 0 ≤ dot2 w y from hy]
    have hPH : P ⊆ H := convexHull_min (fun s hs => hall s hs) hH_conv
    let q := (-(δ / 2)) • w
    have hq_ball : q ∈ Metric.ball (0 : Plane) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    have hqH : 0 ≤ dot2 w q := hPH (hball hq_ball)
    have hdot_q : dot2 w q = -(δ / 2) * (cx w ^ 2 + cy w ^ 2) := by
      unfold dot2; simp only [q, cx_smul, cy_smul]; ring
    have hw_sq : cx w ^ 2 + cy w ^ 2 = 1 := by
      rw [← norm_sq_eq, hw]; ring
    rw [hdot_q, hw_sq] at hqH
    linarith
  have hgap_pos : ∀ i : Fin k, 0 < gap i := by
    intro i
    dsimp only [gap]
    split_ifs with hlt
    · have hnext : next i = ⟨i.val + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hnext]
      exact sub_pos.mpr (hθ_mono (show i < ⟨i.val + 1, hlt⟩ from Nat.lt_succ_self i.val))
    · have h0b := hθ_bounds ⟨0, hk_pos⟩
      have hib := hθ_bounds i
      linarith
  have hgap_lt_pi : ∀ i : Fin k, gap i < Real.pi := by
    intro i
    by_contra hge
    push Not at hge
    dsimp only [gap] at hge
    split_ifs at hge with hlt
    · have hnext : next i = ⟨i.val + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hnext] at hge
      set i1 : Fin k := ⟨i.val + 1, hlt⟩
      set α := (θ i + θ i1) / 2 with hα_def
      let w := -(unitVec α)
      have hw : ‖w‖ = 1 := by rw [norm_neg, norm_unitVec]
      apply no_halfplane w hw
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0; unfold dot2; simp [cx_zero, cy_zero]
      · obtain ⟨j, hj⟩ := hθ_range s hs hs0
        have hs_eq : s = ‖s‖ • u j := by
          dsimp [u]; rw [← hj]; exact eq_norm_smul_unitVec s hs0
        rw [hs_eq]
        have hdot : dot2 w (‖s‖ • u j) = ‖s‖ * (-Real.cos (θ j - α)) := by
          have : dot2 (-(unitVec α)) (‖s‖ • unitVec (θ j)) =
              ‖s‖ * (-dot2 (unitVec α) (unitVec (θ j))) := by
            unfold dot2; simp [cx_neg, cy_neg, cx_smul, cy_smul]; ring
          rw [this, dot2_unitVec]
        rw [hdot]
        apply mul_nonneg (norm_nonneg s)
        have hbi := hθ_bounds i
        have hbi1 := hθ_bounds i1
        have hbj := hθ_bounds j
        have hα_le : α ≤ Real.pi / 2 := by linarith
        have hα_gt : -Real.pi / 2 < α := by linarith
        by_cases hji : j ≤ i
        · have hθji : θ j ≤ θ i := hθ_mono.monotone hji
          have hcos : Real.cos (α - θ j) ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
          have heq : Real.cos (θ j - α) = Real.cos (α - θ j) := by
            rw [← Real.cos_neg]; congr 1; ring
          linarith
        · have hj1 : i1 ≤ j := by
            show i.val + 1 ≤ j.val
            have : ¬ j.val ≤ i.val := hji
            omega
          have hθj1 : θ i1 ≤ θ j := hθ_mono.monotone hj1
          have hcos : Real.cos (θ j - α) ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
          linarith
    · have hi_last : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      set α := (θ ⟨0, hk_pos⟩ + θ i) / 2 with hα_def
      let w := unitVec α
      have hw : ‖w‖ = 1 := norm_unitVec α
      apply no_halfplane w hw
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0; unfold dot2; simp [cx_zero, cy_zero]
      · obtain ⟨j, hj⟩ := hθ_range s hs hs0
        have hs_eq : s = ‖s‖ • u j := by
          dsimp [u]; rw [← hj]; exact eq_norm_smul_unitVec s hs0
        rw [hs_eq]
        have hdot : dot2 w (‖s‖ • u j) = ‖s‖ * Real.cos (θ j - α) := by
          have : dot2 (unitVec α) (‖s‖ • unitVec (θ j)) =
              ‖s‖ * dot2 (unitVec α) (unitVec (θ j)) := by
            unfold dot2; simp [cx_smul, cy_smul]; ring
          rw [this, dot2_unitVec]
        rw [hdot]
        apply mul_nonneg (norm_nonneg s)
        have hlo : θ ⟨0, hk_pos⟩ ≤ θ j := hθ_mono.monotone (Nat.zero_le j.val)
        have hhi : θ j ≤ θ i := hθ_mono.monotone (by rw [hi_last]; show j.val ≤ k - 1; omega)
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hdet_u : ∀ i : Fin k, det2 (u i) (u (next i)) = Real.sin (gap i) := by
    intro i
    dsimp only [u, gap]
    rw [det2_unitVec]
    split_ifs with hlt
    · rfl
    · have hnext0 : next i = ⟨0, hk_pos⟩ := Fin.ext (by
        show (i.val + 1) % k = 0
        have : i.val + 1 = k := by omega
        rw [this, Nat.mod_self])
      rw [hnext0]
      have : θ ⟨0, hk_pos⟩ + 2 * Real.pi - θ i = (θ ⟨0, hk_pos⟩ - θ i) + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi]
  have hdet_u_pos : ∀ i : Fin k, 0 < det2 (u i) (u (next i)) := by
    intro i
    rw [hdet_u i]
    exact Real.sin_pos_of_pos_of_lt_pi (hgap_pos i) (hgap_lt_pi i)
  -- Radial boundary distance r i on each ray u i
  let raySet : Fin k → Set ℝ := fun i => { t : ℝ | t • u i ∈ P }
  let r : Fin k → ℝ := fun i => sSup (raySet i)
  obtain ⟨R, hR_sub⟩ := hP_bdd.subset_closedBall (0 : Plane)
  have hray_bdd : ∀ i : Fin k, BddAbove (raySet i) := by
    intro i
    refine ⟨R, fun t ht => ?_⟩
    have hnorm : ‖t • u i‖ ≤ R := by
      have := Metric.mem_closedBall.mp (hR_sub ht)
      rwa [dist_zero_right] at this
    rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs] at hnorm
    exact le_trans (le_abs_self t) hnorm
  have hray_closed : ∀ i : Fin k, IsClosed (raySet i) := by
    intro i
    exact hP_closed.preimage (continuous_id.smul continuous_const)
  have hray_half : ∀ i : Fin k, (δ / 2) ∈ raySet i := by
    intro i
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_unitVec, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hr_pos : ∀ i : Fin k, 0 < r i := fun i =>
    lt_of_lt_of_le (by linarith) (le_csSup (hray_bdd i) (hray_half i))
  have hr_mem : ∀ i : Fin k, r i • u i ∈ P := fun i =>
    (hray_closed i).csSup_mem ⟨δ / 2, hray_half i⟩ (hray_bdd i)
  have hr_max : ∀ (i : Fin k) (t : ℝ), t • u i ∈ P → t ≤ r i := fun i _ ht =>
    le_csSup (hray_bdd i) ht
  let q : Fin k → Plane := fun i => r i • u i
  have hdet_q_pos : ∀ i : Fin k, 0 < det2 (q i) (q (next i)) := by
    intro i
    dsimp only [q]
    rw [det2_smul_left, det2_smul_right]
    exact mul_pos (hr_pos i) (mul_pos (hr_pos (next i)) (hdet_u_pos i))
  -- Open-sector characterization for any nonzero point x
  have hopen_sector : ∀ (i : Fin k) (x : Plane),
      0 < det2 (u i) x → 0 < det2 x (u (next i)) →
      x ≠ 0 ∧ (if i.val + 1 < k then θ i < Complex.arg (toC x) ∧ Complex.arg (toC x) < θ (next i)
               else Complex.arg (toC x) < θ ⟨0, hk_pos⟩ ∨ θ i < Complex.arg (toC x)) := by
    intro i x h1 h2
    have hx0 : x ≠ 0 := by intro h; subst h; rw [det2_zero_right] at h1; linarith
    refine ⟨hx0, ?_⟩
    set φ := Complex.arg (toC x)
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hxeq : x = ‖x‖ • unitVec φ := eq_norm_smul_unitVec x hx0
    have hs1 : 0 < Real.sin (φ - θ i) := by
      rw [hxeq, det2_smul_right, det2_unitVec] at h1
      exact (mul_pos_iff_of_pos_left hxn).mp h1
    have hs2 : 0 < Real.sin (θ (next i) - φ) := by
      rw [hxeq, det2_smul_left, det2_unitVec] at h2
      exact (mul_pos_iff_of_pos_left hxn).mp h2
    split_ifs with hlt
    · have hnext : next i = ⟨i.val + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
      have hgap_i : θ (next i) - θ i < Real.pi := by
        have := hgap_lt_pi i; dsimp only [gap] at this; rwa [if_pos hlt] at this
      have hlt_θ : θ i < θ (next i) := by
        rw [hnext]; exact hθ_mono (Nat.lt_succ_self i.val)
      exact open_arc_standard (hθ_bounds i).1 (hθ_bounds (next i)).2 hlt_θ hgap_i
        (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _) hs1 hs2
    · have hnext0 : next i = ⟨0, hk_pos⟩ := by
        apply Fin.ext
        dsimp [next]
        have heq : i.val + 1 = k := by omega
        rw [heq, Nat.mod_self]
      rw [hnext0] at hs2
      exact open_arc_wrap (hθ_bounds ⟨0, hk_pos⟩).1 (hθ_bounds i).2 hs1 hs2
  -- Key supporting linear functional on each sector: ell_i(s) <= 1 for all s in corners
  have hsector_support : ∀ (i : Fin k) (s : Plane), s ∈ corners →
      det2 s (q (next i)) + det2 (q i) s ≤ det2 (q i) (q (next i)) := by
    intro i s hs
    by_cases hs0 : s = 0
    · subst hs0; rw [det2_zero_left, det2_zero_right, add_zero]; exact (hdet_q_pos i).le
    · have hD_pos := hdet_q_pos i
      set α := det2 s (q (next i)) / det2 (q i) (q (next i))
      set β := det2 (q i) s / det2 (q i) (q (next i))
      have hs_decomp : s = α • q i + β • q (next i) :=
        cramer2 (q i) (q (next i)) s hD_pos.ne'
      -- s cannot lie in the open sector i
      have hnot_open : ¬ (0 < α ∧ 0 < β) := by
        rintro ⟨hα, hβ⟩
        have h1 : 0 < det2 (u i) s := by
          have hb : 0 < det2 (q i) s := (div_pos_iff_of_pos_right hD_pos).mp hβ
          dsimp only [q] at hb; rw [det2_smul_left] at hb
          exact (mul_pos_iff_of_pos_left (hr_pos i)).mp hb
        have h2 : 0 < det2 s (u (next i)) := by
          have ha : 0 < det2 s (q (next i)) := (div_pos_iff_of_pos_right hD_pos).mp hα
          dsimp only [q] at ha; rw [det2_smul_right] at ha
          exact (mul_pos_iff_of_pos_left (hr_pos (next i))).mp ha
        have harc := (hopen_sector i s h1 h2).2
        obtain ⟨m, hm⟩ := hθ_range s hs hs0
        rw [hm] at harc
        split_ifs at harc with hlt
        · have hnext : next i = ⟨i.val + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
          rw [hnext] at harc
          have hm1 : i.val < m.val := hθ_mono.lt_iff_lt.mp harc.1
          have hm2 : m.val < i.val + 1 := hθ_mono.lt_iff_lt.mp harc.2
          omega
        · have hi_last : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rcases harc with hlt0 | hgtl
          · have : m.val < 0 := hθ_mono.lt_iff_lt.mp hlt0
            omega
          · rw [hi_last] at hgtl
            have : k - 1 < m.val := hθ_mono.lt_iff_lt.mp hgtl
            omega
      by_contra hgt
      push Not at hgt
      have hsum_gt : 1 < α + β := by
        dsimp only [α, β]
        rw [← add_div, one_lt_div hD_pos]
        exact hgt
      have hcases : α ≤ 0 ∨ β ≤ 0 := by
        by_contra h; push Not at h; exact hnot_open h
      rcases hcases with hα | hβ
      · have h1α : 0 < 1 - α := by linarith
        set t := (-α) / (1 - α)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) h1α.le
        have h1t : 0 ≤ 1 - t := by
          have : 1 - t = 1 / (1 - α) := by dsimp [t]; field_simp; ring
          rw [this]; positivity
        have hcomb_mem : (1 - t) • s + t • q i ∈ P :=
          hP_conv (subset_convexHull ℝ _ hs) (hr_mem i) h1t ht0 (by ring)
        have hcomb_eq : (1 - t) • s + t • q i = (β / (1 - α) * r (next i)) • u (next i) := by
          rw [hs_decomp]
          apply plane_ext
          · simp only [q, cx_add, cx_smul, t]; field_simp [h1α.ne']; ring
          · simp only [q, cy_add, cy_smul, t]; field_simp [h1α.ne']; ring
        rw [hcomb_eq] at hcomb_mem
        have hle := hr_max (next i) (β / (1 - α) * r (next i)) hcomb_mem
        have hgt1 : 1 < β / (1 - α) := (one_lt_div h1α).mpr (by linarith)
        nlinarith [hr_pos (next i)]
      · have h1β : 0 < 1 - β := by linarith
        set t := (-β) / (1 - β)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) h1β.le
        have h1t : 0 ≤ 1 - t := by
          have : 1 - t = 1 / (1 - β) := by dsimp [t]; field_simp; ring
          rw [this]; positivity
        have hcomb_mem : (1 - t) • s + t • q (next i) ∈ P :=
          hP_conv (subset_convexHull ℝ _ hs) (hr_mem (next i)) h1t ht0 (by ring)
        have hcomb_eq : (1 - t) • s + t • q (next i) = (α / (1 - β) * r i) • u i := by
          rw [hs_decomp]
          apply plane_ext
          · simp only [q, cx_add, cx_smul, t]; field_simp [h1β.ne']; ring
          · simp only [q, cy_add, cy_smul, t]; field_simp [h1β.ne']; ring
        rw [hcomb_eq] at hcomb_mem
        have hle := hr_max i (α / (1 - β) * r i) hcomb_mem
        have hgt1 : 1 < α / (1 - β) := (one_lt_div h1β).mpr (by linarith)
        nlinarith [hr_pos i]
  -- Every nonzero x lies in some closed sector
  have hexists_sector : ∀ x : Plane, x ≠ 0 →
      ∃ i : Fin k, 0 ≤ det2 (u i) x ∧ 0 ≤ det2 x (u (next i)) := by
    intro x hx0
    set φ := Complex.arg (toC x)
    have hφlo : -Real.pi < φ := Complex.neg_pi_lt_arg _
    have hφhi : φ ≤ Real.pi := Complex.arg_le_pi _
    have hxeq : x = ‖x‖ • unitVec φ := eq_norm_smul_unitVec x hx0
    have hxn : 0 ≤ ‖x‖ := norm_nonneg x
    by_cases hwrap : φ < θ ⟨0, hk_pos⟩ ∨ θ ⟨k - 1, by omega⟩ ≤ φ
    · refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
      · have hgap_last : θ ⟨0, hk_pos⟩ + 2 * Real.pi - θ ⟨k - 1, by omega⟩ < Real.pi := by
          have := hgap_lt_pi ⟨k - 1, by omega⟩
          dsimp only [gap] at this
          rwa [if_neg (by omega)] at this
        rw [hxeq, det2_smul_right, det2_unitVec]
        apply mul_nonneg hxn
        rcases hwrap with hlt0 | hgel
        · have hrew : Real.sin (φ - θ ⟨k - 1, by omega⟩) =
              Real.sin (φ + 2 * Real.pi - θ ⟨k - 1, by omega⟩) := by
            have : φ + 2 * Real.pi - θ ⟨k - 1, by omega⟩ = (φ - θ ⟨k - 1, by omega⟩) + 2 * Real.pi := by ring
            rw [this, Real.sin_add_two_pi]
          rw [hrew]
          exact Real.sin_nonneg_of_nonneg_of_le_pi
            (by linarith [(hθ_bounds ⟨k - 1, by omega⟩).2]) (by linarith)
        · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
            (by linarith [(hθ_bounds ⟨0, hk_pos⟩).1])
      · have hnext0 : next ⟨k - 1, by omega⟩ = ⟨0, hk_pos⟩ := by
          apply Fin.ext
          dsimp [next]
          have heq : k - 1 + 1 = k := by omega
          rw [heq, Nat.mod_self]
        rw [hnext0, hxeq, det2_smul_left, det2_unitVec]
        apply mul_nonneg hxn
        have hgap_last : θ ⟨0, hk_pos⟩ + 2 * Real.pi - θ ⟨k - 1, by omega⟩ < Real.pi := by
          have := hgap_lt_pi ⟨k - 1, by omega⟩
          dsimp only [gap] at this
          rwa [if_neg (by omega)] at this
        rcases hwrap with hlt0 | hgel
        · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
            (by linarith [(hθ_bounds ⟨k - 1, by omega⟩).2])
        · have hrew : Real.sin (θ ⟨0, hk_pos⟩ - φ) =
              Real.sin (θ ⟨0, hk_pos⟩ + 2 * Real.pi - φ) := by
            have : θ ⟨0, hk_pos⟩ + 2 * Real.pi - φ = (θ ⟨0, hk_pos⟩ - φ) + 2 * Real.pi := by ring
            rw [this, Real.sin_add_two_pi]
          rw [hrew]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(hθ_bounds ⟨0, hk_pos⟩).1])
            (by linarith)
    · push Not at hwrap
      rcases hwrap with ⟨hge0, hltl⟩
      let S_le : Finset (Fin k) := Finset.univ.filter (fun i => θ i ≤ φ)
      have hSne : S_le.Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge0⟩⟩
      let i := S_le.max' hSne
      have hi_le : θ i ≤ φ := (Finset.mem_filter.mp (Finset.max'_mem S_le hSne)).2
      have hi_lt : i.val + 1 < k := by
        by_contra hge
        have : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this] at hi_le
        linarith
      have hnext : next i = ⟨i.val + 1, hi_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hi_lt)
      have hnext_gt : φ < θ (next i) := by
        by_contra hle
        push Not at hle
        have hmem : next i ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        have hmax : (next i).val ≤ i.val := Finset.le_max' S_le (next i) hmem
        rw [hnext] at hmax
        dsimp at hmax
        omega
      have hgap_i : θ (next i) - θ i < Real.pi := by
        have := hgap_lt_pi i; dsimp only [gap] at this; rwa [if_pos hi_lt] at this
      refine ⟨i, ?_, ?_⟩
      · rw [hxeq, det2_smul_right, det2_unitVec]
        exact mul_nonneg hxn (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      · rw [hxeq, det2_smul_left, det2_unitVec]
        exact mul_nonneg hxn (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  -- Build the TriPartition
  let verts : Fin k → Fin 3 → Plane := fun i => ![0, q i, q (next i)]
  refine ⟨{
    count := k
    verts := verts
    pos_count := hk_pos
    indep := ?_
    cover := ?_
    disj := ?_
  }⟩
  · intro i
    apply affineIndependent_of_det2_ne_zero
    simp only [verts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
    exact (hdet_q_pos i).ne'
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      have hsub : triangle (verts i) ⊆ P := by
        apply convexHull_min _ hP_conv
        rintro _ ⟨j, rfl⟩
        fin_cases j
        · exact h0_mem
        · exact hr_mem i
        · exact hr_mem (next i)
      exact hsub hi
    · intro hx
      by_cases hx0 : x = 0
      · subst hx0
        refine ⟨⟨0, hk_pos⟩, ?_⟩
        exact subset_convexHull ℝ _ ⟨0, rfl⟩
      · obtain ⟨i, h1, h2⟩ := hexists_sector x hx0
        refine ⟨i, ?_⟩
        rw [mem_triangle_iff]
        simp only [verts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hD_pos := hdet_q_pos i
        set α := det2 x (q (next i)) / det2 (q i) (q (next i))
        set β := det2 (q i) x / det2 (q i) (q (next i))
        have hα0 : 0 ≤ α := by
          apply div_nonneg _ hD_pos.le
          dsimp only [q]; rw [det2_smul_right]
          exact mul_nonneg (hr_pos (next i)).le h2
        have hβ0 : 0 ≤ β := by
          apply div_nonneg _ hD_pos.le
          dsimp only [q]; rw [det2_smul_left]
          exact mul_nonneg (hr_pos i).le h1
        have hsum_le : α + β ≤ 1 := by
          let Lset : Set Plane := { y | det2 y (q (next i)) + det2 (q i) y ≤ det2 (q i) (q (next i)) }
          have hL_conv : Convex ℝ Lset := by
            intro y1 hy1 y2 hy2 a b ha hb hab
            change det2 (a • y1 + b • y2) (q (next i)) + det2 (q i) (a • y1 + b • y2) ≤
              det2 (q i) (q (next i))
            have hlin : det2 (a • y1 + b • y2) (q (next i)) + det2 (q i) (a • y1 + b • y2) =
                a * (det2 y1 (q (next i)) + det2 (q i) y1) +
                b * (det2 y2 (q (next i)) + det2 (q i) y2) := by
              unfold det2; simp only [cx_add, cy_add, cx_smul, cy_smul]; ring
            have h1' : det2 y1 (q (next i)) + det2 (q i) y1 ≤ det2 (q i) (q (next i)) := hy1
            have h2' : det2 y2 (q (next i)) + det2 (q i) y2 ≤ det2 (q i) (q (next i)) := hy2
            calc det2 (a • y1 + b • y2) (q (next i)) + det2 (q i) (a • y1 + b • y2)
                = a * (det2 y1 (q (next i)) + det2 (q i) y1) +
                  b * (det2 y2 (q (next i)) + det2 (q i) y2) := hlin
              _ ≤ a * det2 (q i) (q (next i)) + b * det2 (q i) (q (next i)) :=
                  add_le_add (mul_le_mul_of_nonneg_left h1' ha) (mul_le_mul_of_nonneg_left h2' hb)
              _ = det2 (q i) (q (next i)) := by rw [← add_mul, hab, one_mul]
          have hPL : P ⊆ Lset := convexHull_min (fun s hs => hsector_support i s hs) hL_conv
          have hxL : det2 x (q (next i)) + det2 (q i) x ≤ det2 (q i) (q (next i)) := hPL hx
          dsimp only [α, β]
          rw [← add_div, div_le_one hD_pos]
          exact hxL
        refine ⟨1 - α - β, α, β, by linarith, hα0, hβ0, by ring, ?_⟩
        rw [smul_zero, zero_add]
        exact cramer2 (q i) (q (next i)) x hD_pos.ne'
  · intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    have htri_pos : ∀ m : Fin k, p ∈ interior (triangle (verts m)) →
        0 < det2 (u m) p ∧ 0 < det2 p (u (next m)) := by
      intro m hpm
      have hqm_ne : -cy (u m) ≠ 0 ∨ cx (u m) ≠ 0 := by
        by_contra h; push Not at h
        have h0' : u m = 0 := plane_ext h.2 (by rw [cy_zero]; linarith [h.1])
        have := norm_unitVec (θ m)
        rw [show unitVec (θ m) = 0 from h0', norm_zero] at this
        norm_num at this
      have hqnm_ne : cy (u (next m)) ≠ 0 ∨ -cx (u (next m)) ≠ 0 := by
        by_contra h; push Not at h
        have h0' : u (next m) = 0 := plane_ext (by rw [cx_zero]; linarith [h.2]) h.1
        have := norm_unitVec (θ (next m))
        rw [show unitVec (θ (next m)) = 0 from h0', norm_zero] at this
        norm_num at this
      constructor
      · have hform : ∀ x, det2 (u m) x = (-cy (u m)) * cx x + cx (u m) * cy x + 0 := by
          intro x; unfold det2; ring
        rw [hform]
        apply pos_of_mem_interior_of_affine_nonneg hpm (-cy (u m)) (cx (u m)) 0 hqm_ne
        intro x hx
        rw [← hform]
        rw [mem_triangle_iff] at hx
        rcases hx with ⟨a, b, c, _, _, hc, _, rfl⟩
        simp only [verts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_zero,
          zero_add, q]
        rw [det2_add_right, det2_smul_right, det2_smul_right, det2_smul_right, det2_smul_right,
          det2_self, mul_zero, mul_zero, zero_add]
        exact mul_nonneg hc (mul_nonneg (hr_pos (next m)).le (hdet_u_pos m).le)
      · have hform : ∀ x, det2 x (u (next m)) = cy (u (next m)) * cx x + (-cx (u (next m))) * cy x + 0 := by
          intro x; unfold det2; ring
        rw [hform]
        apply pos_of_mem_interior_of_affine_nonneg hpm (cy (u (next m))) (-cx (u (next m))) 0 hqnm_ne
        intro x hx
        rw [← hform]
        rw [mem_triangle_iff] at hx
        rcases hx with ⟨a, b, c, _, hb, _, _, rfl⟩
        simp only [verts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_zero,
          zero_add, q]
        rw [det2_add_left, det2_smul_left, det2_smul_left, det2_smul_left, det2_smul_left,
          det2_self, mul_zero, mul_zero, add_zero]
        exact mul_nonneg hb (mul_nonneg (hr_pos m).le (hdet_u_pos m).le)
    have hbi := htri_pos i hpi
    have hbj := htri_pos j hpj
    have hari := (hopen_sector i p hbi.1 hbi.2).2
    have harj := (hopen_sector j p hbj.1 hbj.2).2
    set φ := Complex.arg (toC p)
    by_cases hi : i.val + 1 < k <;> by_cases hj : j.val + 1 < k
    · rw [if_pos hi] at hari; rw [if_pos hj] at harj
      have hni : next i = ⟨i.val + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
      have hnj : next j = ⟨j.val + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hni] at hari; rw [hnj] at harj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : θ ⟨i.val + 1, hi⟩ ≤ θ j := hθ_mono.monotone (show i.val + 1 ≤ j.val from hlt)
        linarith
      · have hle : θ ⟨j.val + 1, hj⟩ ≤ θ i := hθ_mono.monotone (show j.val + 1 ≤ i.val from hgt)
        linarith
    · rw [if_pos hi] at hari; rw [if_neg hj] at harj
      have hj_last : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hni : next i = ⟨i.val + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
      rw [hni] at hari
      rcases harj with hlt0 | hgtl
      · have : θ ⟨0, hk_pos⟩ ≤ θ i := hθ_mono.monotone (Nat.zero_le i.val)
        linarith
      · have : θ ⟨i.val + 1, hi⟩ ≤ θ j := hθ_mono.monotone (by rw [hj_last]; show i.val + 1 ≤ k - 1; omega)
        linarith
    · rw [if_neg hi] at hari; rw [if_pos hj] at harj
      have hi_last : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hnj : next j = ⟨j.val + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hnj] at harj
      rcases hari with hlt0 | hgtl
      · have : θ ⟨0, hk_pos⟩ ≤ θ j := hθ_mono.monotone (Nat.zero_le j.val)
        linarith
      · have : θ ⟨j.val + 1, hj⟩ ≤ θ i := hθ_mono.monotone (by rw [hi_last]; show j.val + 1 ≤ k - 1; omega)
        linarith
    · exact hij (Fin.ext (by omega))

/-! ### Section 6: Final assembly -/

theorem main_proof : ∀ corners : Finset Plane,
    (interior (convexHull ℝ (corners : Set Plane))).Nonempty →
    ∃ (count : ℕ) (vertices : Fin count → Fin 3 → Plane) (diameter : ℝ),
      0 < count ∧ 0 < diameter ∧
      (∀ i, AffineIndependent ℝ (vertices i) ∧ Metric.diam (triangle (vertices i)) = diameter) ∧
      (⋃ i, triangle (vertices i)) = convexHull ℝ (corners : Set Plane) ∧
      Pairwise (fun i j => Disjoint (interior (triangle (vertices i)))
        (interior (triangle (vertices j)))) := by
  classical
  intro corners ⟨O, hO⟩
  let Fneg := RigidMotion.translate (-O)
  let Fpos := RigidMotion.translate O
  let corners0 : Finset Plane := corners.image Fneg.apply
  have hcorners0_coe : (corners0 : Set Plane) = Fneg.apply '' (corners : Set Plane) := by
    simp [corners0]
  have hP0 : convexHull ℝ (corners0 : Set Plane) = Fneg.apply '' convexHull ℝ (corners : Set Plane) := by
    rw [hcorners0_coe, Fneg.image_convexHull]
  have h0_int : (0 : Plane) ∈ interior (convexHull ℝ (corners0 : Set Plane)) := by
    rw [hP0, ← Fneg.image_interior]
    refine ⟨O, hO, ?_⟩
    rw [RigidMotion.translate_apply, neg_add_cancel]
  obtain ⟨T⟩ := radial_triangulation corners0 h0_int
  have hex : ∀ i : Fin T.count, ∃ ε > 0, ∀ d : ℝ, 0 < d → d < ε →
      Nonempty (EqualDiamPartition (triangle (T.verts i)) d) :=
    fun i => any_triangle_equalDiam_threshold (T.verts i) (T.indep i)
  choose ε hε_pos hε_part using hex
  have huniv_ne : (Finset.univ : Finset (Fin T.count)).Nonempty :=
    ⟨⟨0, T.pos_count⟩, Finset.mem_univ _⟩
  set εmin := Finset.univ.inf' huniv_ne ε
  have hεmin_pos : 0 < εmin := (Finset.lt_inf'_iff huniv_ne).mpr (fun i _ => hε_pos i)
  set d := εmin / 2 with hd_def
  have hd_pos : 0 < d := by linarith
  have hpart_i : ∀ i : Fin T.count, EqualDiamPartition (triangle (T.verts i)) d := by
    intro i
    have hle : εmin ≤ ε i := Finset.inf'_le ε (Finset.mem_univ i)
    have hd_lt : d < ε i := by linarith
    exact Classical.choice (hε_part i d hd_pos hd_lt)
  let P0 := EqualDiamPartition.biUnion T.pos_count T.cover T.disj hpart_i
  let Pfinal := Fpos.map_equalDiam P0
  have hF_back : Fpos.apply '' convexHull ℝ (corners0 : Set Plane) =
      convexHull ℝ (corners : Set Plane) := by
    rw [hP0, ← Set.image_comp]
    have hcomp : Fpos.apply ∘ Fneg.apply = id := by
      funext p; simp [Fpos, Fneg, RigidMotion.translate_apply]
    rw [hcomp, Set.image_id]
  exact ⟨Pfinal.count, Pfinal.verts, d, Pfinal.pos_count, hd_pos,
    fun i => ⟨Pfinal.indep i, Pfinal.diam_eq i⟩,
    by rw [Pfinal.cover, hF_back], Pfinal.disj⟩

end
end MO392596Proof

theorem OMA.solution : type_of% @OMA.S_mo_392596.main := by
  exact MO392596Proof.main_proof
