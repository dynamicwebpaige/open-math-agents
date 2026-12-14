-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_225299

/-!
# Large deviations and almost-sure convergence for minimum-weight rooted subtrees

Proof of `OMA.S_mo_225299.main`: for every `d ≥ 1` and i.i.d. `Exp(1/d)` edge weights on the
infinite `d`-ary rooted tree, the minimum average weight of a rooted `n`-edge subtree converges
almost surely to a deterministic constant `c > 0` and satisfies a full speed-`n` large deviations
principle with a good rate function `I`.
-/

namespace OMA.P_mo_225299

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

open OMA.S_mo_225299

/-! ## Section 1: Exponential Measure Properties -/

section ExponentialFacts

lemma expMeasure_eq_withDensity (r : ℝ) :
    expMeasure r = volume.withDensity (exponentialPDF r) := rfl

lemma expMeasure_Iic_zero {r : ℝ} (hr : 0 < r) :
    expMeasure r (Iic 0) = 0 := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iic,
    lintegral_exponentialPDF_eq_antiDeriv hr 0]
  simp

lemma expMeasure_Iic {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Iic x) = ENNReal.ofReal (1 - Real.exp (-(r * x))) := by
  rw [expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iic,
    lintegral_exponentialPDF_eq_antiDeriv hr x, if_pos hx]

lemma expMeasure_Ioi {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Ioi x) = ENNReal.ofReal (Real.exp (-(r * x))) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hcompl : Ioi x = (Iic x)ᶜ := by ext y; simp
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic, expMeasure_Iic hr hx]
  have h0 : 0 ≤ Real.exp (-(r * x)) := Real.exp_nonneg _
  have h1 : Real.exp (-(r * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
  congr 1; ring

lemma expMeasure_singleton {r x : ℝ} :
    expMeasure r {x} = 0 := by
  rw [expMeasure_eq_withDensity, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_singleton, lintegral_smul_measure]
  simp

lemma expMeasure_Ici {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Ici x) = ENNReal.ofReal (Real.exp (-(r * x))) := by
  have hsplit : Ici x = {x} ∪ Ioi x := by ext y; simp [le_iff_eq_or_lt]
  rw [hsplit, measure_union (by simp) measurableSet_Ioi, expMeasure_singleton, zero_add,
    expMeasure_Ioi hr hx]

lemma expMeasure_ae_pos {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂(expMeasure r), 0 < x := by
  rw [ae_iff]
  have : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
  rw [this, expMeasure_Iic_zero hr]

lemma measurable_exponentialPDF (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

lemma lintegral_exp_mul_expMeasure {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(expMeasure r) =
      ENNReal.ofReal (r / (r - t)) := by
  rw [expMeasure_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _
    (measurable_exponentialPDF r) (by fun_prop)]
  simp only [Pi.mul_apply]
  have hlt : ∫⁻ x in Iio 0, exponentialPDF r x * ENNReal.ofReal (Real.exp (t * x)) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Iio (fun x (hx : x < 0) => by
      rw [exponentialPDF_of_neg hx, zero_mul])]
    simp
  have hge : ∫⁻ x in Ici 0, exponentialPDF r x * ENNReal.ofReal (Real.exp (t * x)) =
      ∫⁻ x in Ici 0, ENNReal.ofReal (r * Real.exp (-((r - t) * x))) := by
    refine setLIntegral_congr_fun measurableSet_Ici fun x (hx : 0 ≤ x) => ?_
    rw [exponentialPDF_of_nonneg hx, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [← lintegral_add_compl _ (measurableSet_Ici (a := (0 : ℝ))), compl_Ici, hlt, add_zero, hge]
  have ha : 0 < r - t := sub_pos.2 ht
  have hint : IntegrableOn (fun x : ℝ => r * Real.exp (-((r - t) * x))) (Ioi 0) volume := by
    have h1 := (exp_neg_integrableOn_Ioi 0 ha).const_mul r
    show Integrable _ _
    convert h1 using 2 with x
    ring_nf
  have hint_ici : IntegrableOn (fun x : ℝ => r * Real.exp (-((r - t) * x))) (Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ici (ae_of_all _ fun x => by positivity)]
  congr 1
  rw [integral_Ici_eq_integral_Ioi, integral_const_mul]
  have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := r - t) zero_lt_one ha
  simp only [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, Real.rpow_one, mul_one] at hval
  rw [hval, mul_one_div]

lemma integrable_exp_mul_expMeasure {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (expMeasure r) := by
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun x : ℝ => ‖Real.exp (t * x)‖ₑ) = fun x => ENNReal.ofReal (Real.exp (t * x)) := by
    ext x
    rw [Real.enorm_eq_ofReal (Real.exp_nonneg _)]
  rw [heq, lintegral_exp_mul_expMeasure hr ht]
  exact ENNReal.ofReal_lt_top

lemma mgf_id_expMeasure {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    mgf id (expMeasure r) t = r / (r - t) := by
  rw [mgf]
  simp only [id_eq]
  have hint := integrable_exp_mul_expMeasure hr ht
  have hpos : 0 ≤ᵐ[expMeasure r] fun x : ℝ => Real.exp (t * x) :=
    ae_of_all _ fun _ => Real.exp_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hpos hint.aestronglyMeasurable,
    lintegral_exp_mul_expMeasure hr ht, ENNReal.toReal_ofReal (div_nonneg hr.le (sub_pos.2 ht).le)]

lemma integrable_pow_expMeasure {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (expMeasure r) := by
  have ht : r / 2 ≠ 0 := by positivity
  have hint : Integrable (fun x : ℝ => Real.exp (r / 2 * x)) (expMeasure r) :=
    integrable_exp_mul_expMeasure hr (by linarith)
  have hint_neg : Integrable (fun x : ℝ => Real.exp (-(r / 2) * x)) (expMeasure r) :=
    integrable_exp_mul_expMeasure hr (by linarith)
  have h1 := integrable_pow_of_integrable_exp_mul (X := id) (μ := expMeasure r) (t := r / 2)
    ht hint (by simpa using hint_neg) k
  simpa using h1

lemma Iio_subset_integrableExpSet_expMeasure {r : ℝ} (hr : 0 < r) :
    Iio r ⊆ integrableExpSet id (expMeasure r) :=
  fun _ ht => integrable_exp_mul_expMeasure hr ht

lemma mem_interior_integrableExpSet_expMeasure {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    t ∈ interior (integrableExpSet id (expMeasure r)) :=
  interior_mono (Iio_subset_integrableExpSet_expMeasure hr) (by simpa [isOpen_Iio.interior_eq] using ht)

lemma hasDerivAt_mgf_id_expMeasure {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    HasDerivAt (mgf id (expMeasure r)) (r / (r - t) ^ 2) t := by
  have hev : mgf id (expMeasure r) =ᶠ[𝓝 t] fun u => r / (r - u) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
    exact mgf_id_expMeasure hr hu
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hsub : HasDerivAt (fun u : ℝ => r - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub r
  have hne : r - t ≠ 0 := (sub_pos.2 ht).ne'
  refine ((hasDerivAt_const t r).div hsub hne).congr_deriv ?_
  ring

lemma integral_id_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x, x ∂(expMeasure r) = 1 / r := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (expMeasure r)) :=
    mem_interior_integrableExpSet_expMeasure hr hr
  have h1 := deriv_mgf_zero h0
  have h2 := (hasDerivAt_mgf_id_expMeasure hr hr).deriv
  have h3 : (∫ x, x ∂(expMeasure r)) = deriv (mgf id (expMeasure r)) 0 := h1.symm
  rw [h3, h2, sub_zero]
  field_simp [hr.ne']

lemma integral_sq_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x, x ^ 2 ∂(expMeasure r) = 2 / r ^ 2 := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (expMeasure r)) :=
    mem_interior_integrableExpSet_expMeasure hr hr
  have h1 := iteratedDeriv_mgf_zero h0 2
  have hd1 : deriv (mgf id (expMeasure r)) =ᶠ[𝓝 (0 : ℝ)] fun u => r / (r - u) ^ 2 := by
    filter_upwards [isOpen_Iio.mem_nhds hr] with u hu
    exact (hasDerivAt_mgf_id_expMeasure hr hu).deriv
  have hd2 : HasDerivAt (fun u : ℝ => r / (r - u) ^ 2) (2 * r / r ^ 3) 0 := by
    have hsub : HasDerivAt (fun u : ℝ => r - u) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub r
    have hsq : HasDerivAt (fun u : ℝ => (r - u) ^ 2) (-2 * r) 0 := by
      refine (hsub.pow 2).congr_deriv ?_
      simp
    have hne : (r - 0) ^ 2 ≠ 0 := by simp [hr.ne']
    refine ((hasDerivAt_const (0 : ℝ) r).div hsq hne).congr_deriv ?_
    rw [sub_zero]
    field_simp [hr.ne']
    ring
  have h2 : iteratedDeriv 2 (mgf id (expMeasure r)) 0 = 2 * r / r ^ 3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hd2.congr_of_eventuallyEq hd1).deriv
  have h3 : (∫ x, x ^ 2 ∂(expMeasure r)) = iteratedDeriv 2 (mgf id (expMeasure r)) 0 := h1.symm
  rw [h3, h2]
  field_simp [hr.ne']

lemma map_exp_ae_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → ℝ} {r : ℝ}
    (hr : 0 < r) (hW : Measurable W) (hmap : Measure.map W μ = expMeasure r) :
    ∀ᵐ ω ∂μ, 0 < W ω := by
  have h : ∀ᵐ x ∂(Measure.map W μ), x ∈ Ioi (0 : ℝ) := by
    rw [hmap]; exact expMeasure_ae_pos hr
  exact ae_of_ae_map hW.aemeasurable h

lemma map_exp_Iic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → ℝ} {r x : ℝ}
    (hr : 0 < r) (hx : 0 ≤ x) (hW : Measurable W) (hmap : Measure.map W μ = expMeasure r) :
    μ (W ⁻¹' Iic x) = ENNReal.ofReal (1 - Real.exp (-(r * x))) := by
  rw [← Measure.map_apply hW measurableSet_Iic, hmap, expMeasure_Iic hr hx]

lemma map_exp_Ici {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → ℝ} {r x : ℝ}
    (hr : 0 < r) (hx : 0 ≤ x) (hW : Measurable W) (hmap : Measure.map W μ = expMeasure r) :
    μ (W ⁻¹' Ici x) = ENNReal.ofReal (Real.exp (-(r * x))) := by
  rw [← Measure.map_apply hW measurableSet_Ici, hmap, expMeasure_Ici hr hx]

lemma map_exp_integrable_exp_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} {r t : ℝ} (hr : 0 < r) (ht : t < r) (hW : Measurable W)
    (hmap : Measure.map W μ = expMeasure r) :
    Integrable (fun ω => Real.exp (t * W ω)) μ := by
  have h := integrable_exp_mul_expMeasure hr ht
  rw [← hmap] at h
  exact (integrable_map_measure (by fun_prop) hW.aemeasurable).1 h

lemma map_exp_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} {r t : ℝ} (hr : 0 < r) (ht : t < r) (hW : Measurable W)
    (hmap : Measure.map W μ = expMeasure r) :
    mgf W μ t = r / (r - t) := by
  rw [← mgf_id_map hW.aemeasurable, hmap, mgf_id_expMeasure hr ht]

lemma map_exp_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hW : Measurable W)
    (hmap : Measure.map W μ = expMeasure r) :
    Integrable W μ := by
  have h := integrable_pow_expMeasure hr 1
  simp only [pow_one] at h
  rw [← hmap] at h
  exact (integrable_map_measure (by fun_prop) hW.aemeasurable).1 h

lemma map_exp_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hW : Measurable W)
    (hmap : Measure.map W μ = expMeasure r) :
    ∫ ω, W ω ∂μ = 1 / r := by
  have := integral_id_expMeasure hr
  rw [← hmap, integral_map hW.aemeasurable (by fun_prop)] at this
  exact this

lemma map_exp_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hW : Measurable W)
    (hmap : Measure.map W μ = expMeasure r) :
    Integrable (fun ω => W ω ^ 2) μ := by
  have h := integrable_pow_expMeasure hr 2
  rw [← hmap] at h
  exact (integrable_map_measure (by fun_prop) hW.aemeasurable).1 h

lemma map_exp_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hW : Measurable W)
    (hmap : Measure.map W μ = expMeasure r) :
    ∫ ω, W ω ^ 2 ∂μ = 2 / r ^ 2 := by
  have := integral_sq_expMeasure hr
  rw [← hmap, integral_map hW.aemeasurable (by fun_prop)] at this
  exact this

end ExponentialFacts

/-! ## Section 2: Combinatorics of Rooted Subtrees -/

section TreeCombinatorics

variable {d : ℕ}

def wordsOfLen (d : ℕ) : ℕ → Finset (List (Fin d))
  | 0 => {[]}
  | k + 1 => (wordsOfLen d k).biUnion fun w => Finset.univ.image fun a : Fin d => a :: w

lemma mem_wordsOfLen {k : ℕ} {w : List (Fin d)} :
    w ∈ wordsOfLen d k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [wordsOfLen]
  | succ k ih =>
    simp only [wordsOfLen, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, ih]
    constructor
    · rintro ⟨u, hu, a, rfl⟩
      simp [hu]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons a u =>
        simp only [List.length_cons, Nat.succ.injEq] at hw
        exact ⟨u, hw, a, rfl⟩

lemma card_wordsOfLen (k : ℕ) : (wordsOfLen d k).card = d ^ k := by
  induction k with
  | zero => simp [wordsOfLen]
  | succ k ih =>
    rw [wordsOfLen, Finset.card_biUnion]
    · have hcard : ∀ w ∈ wordsOfLen d k,
          (Finset.univ.image fun a : Fin d => a :: w).card = d := by
        intro w _
        rw [Finset.card_image_of_injective _ (fun a b h => (List.cons.inj h).1),
          Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, ih, pow_succ]
    · intro u _ v _ huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with ⟨a, rfl⟩
      rcases hx2 with ⟨b, hb⟩
      exact huv (List.cons.inj hb).2.symm

def edgesOfLen (d : ℕ) (k : ℕ) : Finset (Edge d) :=
  (wordsOfLen d (k + 1)).attach.image fun w =>
    ⟨w.1, by intro h; have := mem_wordsOfLen.1 w.2; simp [h] at this⟩

lemma mem_edgesOfLen {k : ℕ} {e : Edge d} :
    e ∈ edgesOfLen d k ↔ e.val.length = k + 1 := by
  simp only [edgesOfLen, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨w, hw, he⟩
    have := mem_wordsOfLen.1 hw
    rw [← he]; exact this
  · intro hlen
    exact ⟨e.val, mem_wordsOfLen.2 hlen, Subtype.ext rfl⟩

def edgesUpTo (d : ℕ) (n : ℕ) : Finset (Edge d) :=
  (Finset.range n).biUnion fun k => edgesOfLen d k

lemma mem_edgesUpTo {n : ℕ} {e : Edge d} :
    e ∈ edgesUpTo d n ↔ e.val.length ≤ n := by
  simp only [edgesUpTo, Finset.mem_biUnion, Finset.mem_range, mem_edgesOfLen]
  constructor
  · rintro ⟨k, hk, hlen⟩; omega
  · intro hlen
    have hpos : 0 < e.val.length := List.length_pos_of_ne_nil e.property
    exact ⟨e.val.length - 1, by omega, by omega⟩

lemma rooted_take_mem {T : Finset (Edge d)} (hT : Rooted T) {e : Edge d} (he : e ∈ T) :
    ∀ k, 1 ≤ k → k ≤ e.val.length →
      ∃ hne : e.val.take k ≠ [], (⟨e.val.take k, hne⟩ : Edge d) ∈ T := by
  have hmain : ∀ m : ℕ, ∀ e : Edge d, e ∈ T → m < e.val.length →
      ∃ hne : e.val.take (e.val.length - m) ≠ [],
        (⟨e.val.take (e.val.length - m), hne⟩ : Edge d) ∈ T := by
    intro m
    induction m with
    | zero =>
      intro e he _
      simp only [Nat.sub_zero, List.take_length]
      exact ⟨e.property, he⟩
    | succ m ih =>
      intro e he hm
      have hlen : 2 ≤ e.val.length := by omega
      have hdl_ne : e.val.dropLast ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp only [List.length_dropLast, List.length_nil] at this
        omega
      have he' : (⟨e.val.dropLast, hdl_ne⟩ : Edge d) ∈ T := hT e he hdl_ne
      have hdl_len : e.val.dropLast.length = e.val.length - 1 := List.length_dropLast
      have hm' : m < e.val.dropLast.length := by omega
      rcases ih ⟨e.val.dropLast, hdl_ne⟩ he' hm' with ⟨hne, hmem⟩
      have htake : e.val.dropLast.take (e.val.dropLast.length - m) =
          e.val.take (e.val.length - (m + 1)) := by
        rw [List.dropLast_eq_take, List.take_take, List.length_take,
          min_eq_left (by omega), min_eq_left (by omega)]
        congr 1; omega
      refine ⟨by rwa [← htake], ?_⟩
      convert hmem using 1
      exact Subtype.ext htake.symm
  intro k hk1 hk2
  have h1 := hmain (e.val.length - k) e he (by omega)
  have hsub : e.val.length - (e.val.length - k) = k := by omega
  simpa [hsub] using h1

lemma rooted_length_le_card {T : Finset (Edge d)} (hT : Rooted T) {e : Edge d} (he : e ∈ T) :
    e.val.length ≤ T.card := by
  let f : Fin e.val.length → Edge d := fun i =>
    ⟨e.val.take (i.1 + 1), by
      intro h0
      have := congrArg List.length h0
      simp only [List.length_take, List.length_nil] at this
      omega⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hlen := congrArg (fun x : Edge d => x.val.length) hij
    simp only [f, List.length_take, min_eq_left (Nat.succ_le_of_lt i.2),
      min_eq_left (Nat.succ_le_of_lt j.2)] at hlen
    exact Fin.ext (by omega)
  have hfmem : ∀ i, f i ∈ T := by
    intro i
    rcases rooted_take_mem hT he (i.1 + 1) (by omega) (Nat.succ_le_of_lt i.2) with ⟨_, hm⟩
    exact hm
  have hsub : Finset.univ.image f ⊆ T := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    exact hfmem i
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at this

lemma rooted_subset_edgesUpTo {T : Finset (Edge d)} (hT : Rooted T) :
    T ⊆ edgesUpTo d T.card := by
  intro e he
  exact mem_edgesUpTo.2 (rooted_length_le_card hT he)

noncomputable def rootedTrees (d n : ℕ) : Finset (Finset (Edge d)) := by
  classical
  exact (edgesUpTo d n).powerset.filter fun T => T.card = n ∧ Rooted T

lemma mem_rootedTrees {n : ℕ} {T : Finset (Edge d)} :
    T ∈ rootedTrees d n ↔ T.card = n ∧ Rooted T := by
  classical
  simp only [rootedTrees, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact fun h => h.2
  · rintro ⟨hcard, hroot⟩
    refine ⟨?_, hcard, hroot⟩
    rw [← hcard]
    exact rooted_subset_edgesUpTo hroot

def prependEdge (p : List (Fin d)) (e : Edge d) : Edge d :=
  ⟨p ++ e.val, by simp [e.property]⟩

lemma prependEdge_injective (p : List (Fin d)) : Function.Injective (prependEdge p) := by
  intro e₁ e₂ h
  apply Subtype.ext
  exact List.append_cancel_left (congrArg Subtype.val h)

def rootEdge (i : Fin d) : Edge d := ⟨[i], List.cons_ne_nil _ _⟩

def spineEdge (hd : 0 < d) (k : ℕ) : Edge d :=
  ⟨List.replicate (k + 1) ⟨0, hd⟩, by simp⟩

lemma spineEdge_injective (hd : 0 < d) : Function.Injective (spineEdge hd) := by
  intro k₁ k₂ h
  have := congrArg (fun e : Edge d => e.val.length) h
  simp [spineEdge] at this
  exact this

def spineTree (hd : 0 < d) (n : ℕ) : Finset (Edge d) :=
  (Finset.range n).image (spineEdge hd)

lemma card_spineTree (hd : 0 < d) (n : ℕ) : (spineTree hd n).card = n := by
  rw [spineTree, Finset.card_image_of_injective _ (spineEdge_injective hd), Finset.card_range]

lemma rooted_spineTree (hd : 0 < d) (n : ℕ) : Rooted (spineTree hd n) := by
  intro e he hne
  rcases Finset.mem_image.1 he with ⟨k, hk, rfl⟩
  rw [Finset.mem_range] at hk
  cases k with
  | zero =>
    simp [spineEdge] at hne
  | succ k =>
    refine Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), ?_⟩
    apply Subtype.ext
    simp [spineEdge, List.dropLast_eq_take, List.take_replicate]

lemma spineTree_mem_rootedTrees (hd : 0 < d) (n : ℕ) :
    spineTree hd n ∈ rootedTrees d n :=
  mem_rootedTrees.2 ⟨card_spineTree hd n, rooted_spineTree hd n⟩

lemma rootedTrees_nonempty (hd : 0 < d) (n : ℕ) : (rootedTrees d n).Nonempty :=
  ⟨spineTree hd n, spineTree_mem_rootedTrees hd n⟩

lemma rootedTrees_zero : rootedTrees d 0 = {∅} := by
  ext T
  simp only [mem_rootedTrees, Finset.card_eq_zero, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, fun _ h => by simp at h⟩

def shiftWeight {Ω : Type*} (weight : Edge d → Ω → ℝ) (p : List (Fin d)) : Edge d → Ω → ℝ :=
  fun e => weight (prependEdge p e)

noncomputable def minWeight (hd : 0 < d) {Ω : Type*}
    (weight : Edge d → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (rootedTrees d n).inf' (rootedTrees_nonempty hd n) fun T => ∑ e ∈ T, weight e ω

lemma minWeight_zero (hd : 0 < d) {Ω : Type*} (weight : Edge d → Ω → ℝ) (ω : Ω) :
    minWeight hd weight 0 ω = 0 := by
  simp [minWeight, rootedTrees_zero]

lemma minWeight_le_sum (hd : 0 < d) {Ω : Type*} (weight : Edge d → Ω → ℝ) {n : ℕ}
    {T : Finset (Edge d)} (hT : T ∈ rootedTrees d n) (ω : Ω) :
    minWeight hd weight n ω ≤ ∑ e ∈ T, weight e ω :=
  Finset.inf'_le _ hT

lemma exists_eq_minWeight (hd : 0 < d) {Ω : Type*} (weight : Edge d → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∃ T ∈ rootedTrees d n, minWeight hd weight n ω = ∑ e ∈ T, weight e ω := by
  obtain ⟨T, hT, hmin⟩ := Finset.exists_mem_eq_inf' (rootedTrees_nonempty hd n)
    (fun T => ∑ e ∈ T, weight e ω)
  exact ⟨T, hT, hmin⟩

lemma minAverage_eq_minWeight_div (hd : 0 < d) {Ω : Type*} (weight : Edge d → Ω → ℝ)
    {n : ℕ} (hn : 0 < n) (ω : Ω) :
    minAverage weight n ω = minWeight hd weight n ω / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  unfold minAverage
  have hset : {x : ℝ | ∃ T : Finset (Edge d), T.card = n ∧ Rooted T ∧
      x = (∑ e ∈ T, weight e ω) / (n : ℝ)} =
      ((rootedTrees d n).image fun T => (∑ e ∈ T, weight e ω) / (n : ℝ) : Set ℝ) := by
    ext x
    simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, mem_rootedTrees]
    constructor
    · rintro ⟨T, h1, h2, rfl⟩; exact ⟨T, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨T, ⟨h1, h2⟩, rfl⟩; exact ⟨T, h1, h2, rfl⟩
  rw [hset]
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨T, hT⟩ := rootedTrees_nonempty hd n
    exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hT)⟩
  · intro x hx
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨T, hT, rfl⟩
    exact div_le_div_of_nonneg_right (minWeight_le_sum hd weight hT ω) hnR.le
  · intro w hw
    obtain ⟨T, hT, hmin⟩ := exists_eq_minWeight hd weight n ω
    refine ⟨(∑ e ∈ T, weight e ω) / (n : ℝ), Finset.mem_coe.2 (Finset.mem_image_of_mem _ hT), ?_⟩
    rwa [← hmin]

lemma measurable_minWeight (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {weight : Edge d → Ω → ℝ} (hmeas : ∀ e, Measurable (weight e)) (n : ℕ) :
    Measurable (minWeight hd weight n) := by
  unfold minWeight
  classical
  have : ∀ (s : Finset (Finset (Edge d))) (hs : s.Nonempty),
      Measurable fun ω => s.inf' hs fun T => ∑ e ∈ T, weight e ω := by
    intro s
    refine Finset.induction_on s (fun hs => (Finset.not_nonempty_empty hs).elim) ?_
    intro a s _ ih _
    by_cases hs : s.Nonempty
    · have heq : (fun ω => (insert a s).inf' (Finset.insert_nonempty a s)
          fun T => ∑ e ∈ T, weight e ω) =
          fun ω => min (∑ e ∈ a, weight e ω) (s.inf' hs fun T => ∑ e ∈ T, weight e ω) := by
        ext ω
        exact Finset.inf'_insert hs _
      rw [heq]
      exact (Finset.measurable_sum a fun e _ => hmeas e).min (ih hs)
    · have hsemp := Finset.not_nonempty_iff_eq_empty.1 hs
      subst hsemp
      simpa using Finset.measurable_sum a fun e _ => hmeas e
  exact this _ _

lemma measurable_minAverage (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {weight : Edge d → Ω → ℝ} (hmeas : ∀ e, Measurable (weight e)) (n : ℕ) :
    Measurable (minAverage weight n) := by
  by_cases hn : n = 0
  · subst hn
    have hconst : minAverage weight 0 = fun _ => 0 := by
      ext ω
      unfold minAverage
      have : {x : ℝ | ∃ T : Finset (Edge d), T.card = 0 ∧ Rooted T ∧
          x = (∑ e ∈ T, weight e ω) / (0 : ℕ)} = {0} := by
        ext x
        simp only [mem_ofPred_eq, Finset.card_eq_zero, Nat.cast_zero, div_zero, mem_singleton_iff]
        constructor
        · rintro ⟨_, _, _, rfl⟩; rfl
        · rintro rfl; exact ⟨∅, rfl, fun _ h => by simp at h, rfl⟩
      rw [this, csInf_singleton]
    rw [hconst]
    exact measurable_const
  · have heq : minAverage weight n = fun ω => minWeight hd weight n ω / (n : ℝ) := by
      ext ω; exact minAverage_eq_minWeight_div hd weight (Nat.pos_of_ne_zero hn) ω
    rw [heq]
    exact (measurable_minWeight hd hmeas n).div_const _

lemma minWeight_nonneg_of_nonneg (hd : 0 < d) {Ω : Type*} {weight : Edge d → Ω → ℝ}
    {ω : Ω} (hpos : ∀ e, 0 ≤ weight e ω) (n : ℕ) :
    0 ≤ minWeight hd weight n ω := by
  obtain ⟨T, _, hmin⟩ := exists_eq_minWeight hd weight n ω
  rw [hmin]
  exact Finset.sum_nonneg fun e _ => hpos e

lemma minWeight_pos_of_pos (hd : 0 < d) {Ω : Type*} {weight : Edge d → Ω → ℝ}
    {ω : Ω} (hpos : ∀ e, 0 < weight e ω) {n : ℕ} (hn : 0 < n) :
    0 < minWeight hd weight n ω := by
  obtain ⟨T, hT, hmin⟩ := exists_eq_minWeight hd weight n ω
  rw [hmin]
  have hne : T.Nonempty := Finset.card_pos.1 (by rw [(mem_rootedTrees.1 hT).1]; exact hn)
  exact Finset.sum_pos (fun e _ => hpos e) hne

lemma minWeight_mono_of_nonneg (hd : 0 < d) {Ω : Type*} {weight : Edge d → Ω → ℝ}
    {ω : Ω} (hpos : ∀ e, 0 ≤ weight e ω) (n : ℕ) :
    minWeight hd weight n ω ≤ minWeight hd weight (n + 1) ω := by
  obtain ⟨T, hT, hmin⟩ := exists_eq_minWeight hd weight (n + 1) ω
  rw [hmin]
  rcases mem_rootedTrees.1 hT with ⟨hcard, hroot⟩
  have hne : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image T (fun e => e.val.length) hne
  have hcard' : (T.erase e₀).card = n := by
    rw [Finset.card_erase_of_mem he₀, hcard]; omega
  have hroot' : Rooted (T.erase e₀) := by
    intro e he hdl
    rcases Finset.mem_erase.1 he with ⟨hne0, heT⟩
    refine Finset.mem_erase.2 ⟨?_, hroot e heT hdl⟩
    intro heq
    have hlen1 := congrArg (fun x : Edge d => x.val.length) heq
    simp only [List.length_dropLast] at hlen1
    have hle := hmax e heT
    have hpos_len : 0 < e.val.length := List.length_pos_of_ne_nil e.property
    omega
  have hmem : T.erase e₀ ∈ rootedTrees d n := mem_rootedTrees.2 ⟨hcard', hroot'⟩
  calc minWeight hd weight n ω
      ≤ ∑ e ∈ T.erase e₀, weight e ω := minWeight_le_sum hd weight hmem ω
    _ ≤ ∑ e ∈ T.erase e₀, weight e ω + weight e₀ ω := le_add_of_nonneg_right (hpos e₀)
    _ = ∑ e ∈ T, weight e ω := Finset.sum_erase_add T (fun e => weight e ω) he₀

lemma rooted_lift_branch (i : Fin d) {S : Finset (Edge d)} (hS : Rooted S) :
    Rooted (insert (rootEdge i) (S.image (prependEdge [i]))) := by
  intro e he hdl
  rcases Finset.mem_insert.1 he with rfl | he'
  · simp [rootEdge] at hdl
  · rcases Finset.mem_image.1 he' with ⟨e₀, he₀, rfl⟩
    have hdl_eq : (prependEdge [i] e₀).val.dropLast = i :: e₀.val.dropLast :=
      List.dropLast_cons_of_ne_nil e₀.property
    rw [Finset.mem_insert]
    by_cases h0 : e₀.val.dropLast = []
    · left
      apply Subtype.ext
      simp [rootEdge, hdl_eq, h0]
    · right
      refine Finset.mem_image.2 ⟨⟨e₀.val.dropLast, h0⟩, hS e₀ he₀ h0, ?_⟩
      apply Subtype.ext
      exact hdl_eq.symm

lemma rootEdge_not_mem_image_prepend (i : Fin d) (S : Finset (Edge d)) :
    rootEdge i ∉ S.image (prependEdge [i]) := by
  intro h
  rcases Finset.mem_image.1 h with ⟨e, _, he⟩
  have hlen := congrArg (fun x : Edge d => x.val.length) he
  have hpos : 0 < e.val.length := List.length_pos_of_ne_nil e.property
  simp only [prependEdge, rootEdge, List.length_append, List.length_singleton] at hlen
  omega

lemma card_lift_branch (i : Fin d) (S : Finset (Edge d)) :
    (insert (rootEdge i) (S.image (prependEdge [i]))).card = S.card + 1 := by
  rw [Finset.card_insert_of_notMem (rootEdge_not_mem_image_prepend i S),
    Finset.card_image_of_injective _ (prependEdge_injective [i])]

lemma sum_lift_branch (i : Fin d) (S : Finset (Edge d)) {Ω : Type*}
    (weight : Edge d → Ω → ℝ) (ω : Ω) :
    ∑ e ∈ insert (rootEdge i) (S.image (prependEdge [i])), weight e ω =
      weight (rootEdge i) ω + ∑ e ∈ S, shiftWeight weight [i] e ω := by
  rw [Finset.sum_insert (rootEdge_not_mem_image_prepend i S),
    Finset.sum_image (fun _ _ _ _ h => prependEdge_injective [i] h)]
  rfl

lemma disjoint_lift_branch {i j : Fin d} (hij : i ≠ j) (S₁ S₂ : Finset (Edge d)) :
    Disjoint (insert (rootEdge i) (S₁.image (prependEdge [i])))
      (insert (rootEdge j) (S₂.image (prependEdge [j]))) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have hhead1 : e.val.head e.property = i := by
    rcases Finset.mem_insert.1 he₁ with rfl | h
    · rfl
    · rcases Finset.mem_image.1 h with ⟨e₀, _, rfl⟩; rfl
  have hhead2 : e.val.head e.property = j := by
    rcases Finset.mem_insert.1 he₂ with rfl | h
    · rfl
    · rcases Finset.mem_image.1 h with ⟨e₀, _, rfl⟩; rfl
  exact hij (hhead1.symm.trans hhead2)

lemma rooted_union {T₁ T₂ : Finset (Edge d)} (h₁ : Rooted T₁) (h₂ : Rooted T₂) :
    Rooted (T₁ ∪ T₂) := by
  intro e he hdl
  rcases Finset.mem_union.1 he with h | h
  · exact Finset.mem_union_left _ (h₁ e h hdl)
  · exact Finset.mem_union_right _ (h₂ e h hdl)

lemma minWeight_succ_le (hd : 0 < d) {Ω : Type*} (weight : Edge d → Ω → ℝ)
    (i : Fin d) (n : ℕ) (ω : Ω) :
    minWeight hd weight (n + 1) ω ≤
      weight (rootEdge i) ω + minWeight hd (shiftWeight weight [i]) n ω := by
  obtain ⟨S, hS, hmin⟩ := exists_eq_minWeight hd (shiftWeight weight [i]) n ω
  rw [hmin]
  rcases mem_rootedTrees.1 hS with ⟨hcard, hroot⟩
  have hmem : insert (rootEdge i) (S.image (prependEdge [i])) ∈ rootedTrees d (n + 1) := by
    refine mem_rootedTrees.2 ⟨?_, rooted_lift_branch i hroot⟩
    rw [card_lift_branch, hcard]
  have hle := minWeight_le_sum hd weight hmem ω
  rwa [sum_lift_branch] at hle

lemma minWeight_add_two_le (hd : 0 < d) {Ω : Type*} (weight : Edge d → Ω → ℝ)
    {i j : Fin d} (hij : i ≠ j) (n₁ n₂ : ℕ) (ω : Ω) :
    minWeight hd weight (n₁ + n₂ + 2) ω ≤
      weight (rootEdge i) ω + minWeight hd (shiftWeight weight [i]) n₁ ω +
      (weight (rootEdge j) ω + minWeight hd (shiftWeight weight [j]) n₂ ω) := by
  obtain ⟨S₁, hS₁, hmin₁⟩ := exists_eq_minWeight hd (shiftWeight weight [i]) n₁ ω
  obtain ⟨S₂, hS₂, hmin₂⟩ := exists_eq_minWeight hd (shiftWeight weight [j]) n₂ ω
  rw [hmin₁, hmin₂]
  rcases mem_rootedTrees.1 hS₁ with ⟨hc₁, hr₁⟩
  rcases mem_rootedTrees.1 hS₂ with ⟨hc₂, hr₂⟩
  let B₁ := insert (rootEdge i) (S₁.image (prependEdge [i]))
  let B₂ := insert (rootEdge j) (S₂.image (prependEdge [j]))
  have hdisj : Disjoint B₁ B₂ := disjoint_lift_branch hij S₁ S₂
  have hmem : B₁ ∪ B₂ ∈ rootedTrees d (n₁ + n₂ + 2) := by
    refine mem_rootedTrees.2 ⟨?_, rooted_union (rooted_lift_branch i hr₁) (rooted_lift_branch j hr₂)⟩
    rw [Finset.card_union_of_disjoint hdisj, card_lift_branch, card_lift_branch, hc₁, hc₂]
    omega
  have hle := minWeight_le_sum hd weight hmem ω
  rw [Finset.sum_union hdisj, sum_lift_branch, sum_lift_branch] at hle
  exact hle

/-- Edges along the path from the root to a vertex `v`. -/
def pathEdges (v : List (Fin d)) : Finset (Edge d) :=
  (Finset.range v.length).attach.image fun k =>
    ⟨v.take (k.1 + 1), by
      intro h0
      have := congrArg List.length h0
      have hk := Finset.mem_range.1 k.2
      simp only [List.length_take, List.length_nil] at this
      omega⟩

lemma mem_pathEdges {v : List (Fin d)} {e : Edge d} :
    e ∈ pathEdges v ↔ ∃ k < v.length, e.val = v.take (k + 1) := by
  simp only [pathEdges, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range]
  constructor
  · rintro ⟨k, hk, he⟩
    exact ⟨k, hk, congrArg Subtype.val he.symm⟩
  · rintro ⟨k, hk, hval⟩
    exact ⟨k, hk, Subtype.ext hval.symm⟩

lemma card_pathEdges (v : List (Fin d)) : (pathEdges v).card = v.length := by
  rw [pathEdges, Finset.card_image_of_injective]
  · simp
  · intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ h
    have hlen := congrArg (fun x : Edge d => x.val.length) h
    have h1 := Finset.mem_range.1 hk₁
    have h2 := Finset.mem_range.1 hk₂
    change (v.take (k₁ + 1)).length = (v.take (k₂ + 1)).length at hlen
    rw [List.length_take, List.length_take, min_eq_left (by omega), min_eq_left (by omega)] at hlen
    exact Subtype.ext (Nat.succ_injective hlen)

lemma rooted_pathEdges (v : List (Fin d)) : Rooted (pathEdges v) := by
  intro e he hdl
  rcases mem_pathEdges.1 he with ⟨k, hk, hval⟩
  cases k with
  | zero =>
    have hlen : e.val.length = 1 := by rw [hval, List.length_take]; omega
    have : e.val.dropLast.length = 0 := by rw [List.length_dropLast, hlen]
    exact (hdl (List.eq_nil_of_length_eq_zero this)).elim
  | succ k =>
    refine mem_pathEdges.2 ⟨k, by omega, ?_⟩
    change e.val.dropLast = v.take (k + 1)
    rw [List.dropLast_eq_take, hval, List.length_take, min_eq_left (by omega), List.take_take,
      min_eq_left (by omega)]
    congr 1

lemma minWeight_path_add_le (hd : 0 < d) {Ω : Type*} (weight : Edge d → Ω → ℝ)
    (v : List (Fin d)) (m : ℕ) (ω : Ω) :
    minWeight hd weight (v.length + m) ω ≤
      (∑ e ∈ pathEdges v, weight e ω) + minWeight hd (shiftWeight weight v) m ω := by
  obtain ⟨S, hS, hmin⟩ := exists_eq_minWeight hd (shiftWeight weight v) m ω
  rw [hmin]
  rcases mem_rootedTrees.1 hS with ⟨hcard, hroot⟩
  let T := pathEdges v ∪ S.image (prependEdge v)
  have hdisj : Disjoint (pathEdges v) (S.image (prependEdge v)) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases mem_pathEdges.1 he₁ with ⟨k, hk, hval⟩
    rcases Finset.mem_image.1 he₂ with ⟨e₀, _, rfl⟩
    have hlen := congrArg List.length hval
    have hpos : 0 < e₀.val.length := List.length_pos_of_ne_nil e₀.property
    simp only [prependEdge, List.length_append, List.length_take] at hlen
    omega
  have hT_root : Rooted T := by
    intro e he hdl
    rcases Finset.mem_union.1 he with h | h
    · exact Finset.mem_union_left _ (rooted_pathEdges v e h hdl)
    · rcases Finset.mem_image.1 h with ⟨e₀, he₀, rfl⟩
      have hdl_eq : (v ++ e₀.val).dropLast = v ++ e₀.val.dropLast :=
        List.dropLast_append_of_ne_nil e₀.property
      by_cases h0 : e₀.val.dropLast = []
      · refine Finset.mem_union_left _ (mem_pathEdges.2 ?_)
        have hvne : v ≠ [] := by
          intro hv0
          apply hdl
          simp [prependEdge, h0, hv0]
        have hvpos : 0 < v.length := List.length_pos_of_ne_nil hvne
        refine ⟨v.length - 1, by omega, ?_⟩
        simp [prependEdge, hdl_eq, h0, Nat.sub_add_cancel hvpos]
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨e₀.val.dropLast, h0⟩, hroot e₀ he₀ h0, ?_⟩)
        apply Subtype.ext
        exact hdl_eq.symm
  have hT_mem : T ∈ rootedTrees d (v.length + m) := by
    refine mem_rootedTrees.2 ⟨?_, hT_root⟩
    rw [Finset.card_union_of_disjoint hdisj, card_pathEdges,
      Finset.card_image_of_injective _ (prependEdge_injective v), hcard]
  have hle := minWeight_le_sum hd weight hT_mem ω
  rw [Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h => prependEdge_injective v h)] at hle
  exact hle

/-- Decompose a rooted tree `T` into its branches under each child `i : Fin d`. -/
noncomputable def branchSubtree (T : Finset (Edge d)) (i : Fin d) : Finset (Edge d) :=
  T.preimage (prependEdge [i]) (fun _ _ _ _ h => prependEdge_injective [i] h)

lemma mem_branchSubtree {T : Finset (Edge d)} {i : Fin d} {e : Edge d} :
    e ∈ branchSubtree T i ↔ prependEdge [i] e ∈ T :=
  Finset.mem_preimage

lemma rooted_branchSubtree {T : Finset (Edge d)} (hT : Rooted T) (i : Fin d) :
    Rooted (branchSubtree T i) := by
  intro e he hdl
  rw [mem_branchSubtree] at he ⊢
  have hdl_ne : (prependEdge [i] e).val.dropLast ≠ [] := by
    rw [show (prependEdge [i] e).val = i :: e.val from rfl,
      List.dropLast_cons_of_ne_nil e.property]
    exact List.cons_ne_nil _ _
  have hmem := hT (prependEdge [i] e) he hdl_ne
  convert hmem using 1
  apply Subtype.ext
  exact (List.dropLast_cons_of_ne_nil e.property).symm

lemma rootEdge_mem_of_head {T : Finset (Edge d)} (hT : Rooted T) {e : Edge d}
    (he : e ∈ T) : rootEdge (e.val.head e.property) ∈ T := by
  rcases e with ⟨l, hl⟩
  cases l with
  | nil => exact (hl rfl).elim
  | cons a rest =>
    have hpos : 1 ≤ (a :: rest).length := by simp
    rcases rooted_take_mem hT he 1 le_rfl hpos with ⟨_, hmem⟩
    simpa [rootEdge] using hmem

lemma rooted_eq_biUnion_branches {T : Finset (Edge d)} (hT : Rooted T) :
    T = (Finset.univ.filter fun i : Fin d => rootEdge i ∈ T).biUnion
      (fun i => insert (rootEdge i) ((branchSubtree T i).image (prependEdge [i]))) := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_image, mem_branchSubtree]
  constructor
  · intro he
    rcases e with ⟨l, hl⟩
    cases l with
    | nil => exact (hl rfl).elim
    | cons a rest =>
      refine ⟨a, ?_, ?_⟩
      · simpa using rootEdge_mem_of_head hT he
      · cases rest with
        | nil => left; rfl
        | cons b rest' =>
          right
          exact ⟨⟨b :: rest', List.cons_ne_nil _ _⟩, he, rfl⟩
  · rintro ⟨i, hi, rfl | ⟨e₀, he₀, rfl⟩⟩
    · exact hi
    · exact he₀

lemma rooted_decompose_sum {T : Finset (Edge d)} (hT : Rooted T) {Ω : Type*}
    (weight : Edge d → Ω → ℝ) (ω : Ω) :
    let active := Finset.univ.filter fun i : Fin d => rootEdge i ∈ T
    T.card = ∑ i ∈ active, ((branchSubtree T i).card + 1) ∧
    ∑ e ∈ T, weight e ω = ∑ i ∈ active,
      (weight (rootEdge i) ω + ∑ e ∈ branchSubtree T i, shiftWeight weight [i] e ω) := by
  intro active
  have hdisj : Set.PairwiseDisjoint (active : Set (Fin d))
      (fun i => insert (rootEdge i) ((branchSubtree T i).image (prependEdge [i]))) := by
    intro i _ j _ hij
    exact disjoint_lift_branch hij _ _
  have heq := rooted_eq_biUnion_branches hT
  constructor
  · conv_lhs => rw [heq]
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ => card_lift_branch i _
  · conv_lhs => rw [heq]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ => sum_lift_branch i _ weight ω

lemma rooted_decompose_minWeight (hd : 0 < d) {Ω : Type*} (weight : Edge d → Ω → ℝ)
    {n : ℕ} (hn : 0 < n) (ω : Ω) :
    ∃ (active : Finset (Fin d)) (s : Fin d → ℕ),
      active.Nonempty ∧
      (∑ i ∈ active, (s i + 1) = n) ∧
      minWeight hd weight n ω ≥
        ∑ i ∈ active, (weight (rootEdge i) ω + minWeight hd (shiftWeight weight [i]) (s i) ω) := by
  obtain ⟨T, hT, hmin⟩ := exists_eq_minWeight hd weight n ω
  rcases mem_rootedTrees.1 hT with ⟨hcard, hroot⟩
  let active := Finset.univ.filter fun i : Fin d => rootEdge i ∈ T
  have ⟨hcard_eq, hsum_eq⟩ := rooted_decompose_sum hroot weight ω
  have hact_ne : active.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    change T.card = ∑ i ∈ active, ((branchSubtree T i).card + 1) at hcard_eq
    rw [hemp, Finset.sum_empty] at hcard_eq
    omega
  refine ⟨active, fun i => (branchSubtree T i).card, hact_ne, ?_, ?_⟩
  · change ∑ i ∈ active, ((branchSubtree T i).card + 1) = n
    rw [← hcard_eq, hcard]
  · rw [hmin, hsum_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    gcongr
    exact minWeight_le_sum hd (shiftWeight weight [i])
      (mem_rootedTrees.2 ⟨rfl, rooted_branchSubtree hroot i⟩) ω

/-- Counting bound: the number of rooted `n`-edge subtrees is at most `2 ^ (d * (n + 1))`. -/
lemma card_rootedTrees_le (d n : ℕ) : (rootedTrees d n).card ≤ 2 ^ (d * (n + 1)) := by
  classical
  let R : ℕ → Finset (Finset (Edge d)) := fun N =>
    (Finset.range (N + 1)).biUnion (fun k => rootedTrees d k)
  have hmemR : ∀ N T, T ∈ R N ↔ T.card ≤ N ∧ Rooted T := by
    intro N T
    simp only [R, Finset.mem_biUnion, Finset.mem_range, mem_rootedTrees]
    constructor
    · rintro ⟨k, hk, rfl, hroot⟩; exact ⟨by omega, hroot⟩
    · rintro ⟨hle, hroot⟩; exact ⟨T.card, by omega, rfl, hroot⟩
  let x : ℝ := (2 : ℝ)⁻¹ ^ d
  have hx_pos : 0 < x := by positivity
  have hsum_le : ∀ N : ℕ, ∑ T ∈ R N, x ^ T.card ≤ (2 : ℝ) ^ d := by
    intro N
    induction N with
    | zero =>
      have hR0 : R 0 = {∅} := by
        ext T
        simp only [hmemR, Nat.le_zero, Finset.card_eq_zero, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, fun _ h => by simp at h⟩
      rw [hR0, Finset.sum_singleton, Finset.card_empty, pow_zero]
      exact one_le_pow₀ (by norm_num)
    | succ N ih =>
      let φ : Finset (Edge d) → Fin d → Option (Finset (Edge d)) := fun T i =>
        if rootEdge i ∈ T then some (branchSubtree T i) else none
      let B : Finset (Option (Finset (Edge d))) := insert none ((R N).image some)
      let target : Finset (Fin d → Option (Finset (Edge d))) := Fintype.piFinset (fun _ : Fin d => B)
      have hφ_maps : ∀ T ∈ R (N + 1), φ T ∈ target := by
        intro T hT
        rcases (hmemR (N + 1) T).1 hT with ⟨hcard, hroot⟩
        rw [Fintype.mem_piFinset]
        intro i
        dsimp only [φ, B]
        split_ifs with hi
        · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨branchSubtree T i, ?_, rfl⟩)
          refine (hmemR N _).2 ⟨?_, rooted_branchSubtree hroot i⟩
          have hsub : insert (rootEdge i) ((branchSubtree T i).image (prependEdge [i])) ⊆ T := by
            intro e he
            rcases Finset.mem_insert.1 he with rfl | h
            · exact hi
            · rcases Finset.mem_image.1 h with ⟨e₀, he₀, rfl⟩
              exact mem_branchSubtree.1 he₀
          have hcle := Finset.card_le_card hsub
          rw [card_lift_branch] at hcle
          omega
        · exact Finset.mem_insert_self _ _
      have hφ_inj : Set.InjOn φ (R (N + 1)) := by
        intro T₁ hT₁ T₂ hT₂ heq
        have hr₁ := ((hmemR _ _).1 hT₁).2
        have hr₂ := ((hmemR _ _).1 hT₂).2
        rw [rooted_eq_biUnion_branches hr₁, rooted_eq_biUnion_branches hr₂]
        have hact : (Finset.univ.filter fun i : Fin d => rootEdge i ∈ T₁) =
            (Finset.univ.filter fun i : Fin d => rootEdge i ∈ T₂) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hi := congrFun heq i
          dsimp only [φ] at hi
          by_cases h1 : rootEdge i ∈ T₁ <;> by_cases h2 : rootEdge i ∈ T₂ <;> simp [h1, h2] at hi ⊢
        rw [hact]
        refine Finset.biUnion_congr rfl fun i hi => ?_
        have h2 : rootEdge i ∈ T₂ := (Finset.mem_filter.1 hi).2
        have h1 : rootEdge i ∈ T₁ := by
          have := hact.symm ▸ hi
          exact (Finset.mem_filter.1 this).2
        have hbi := congrFun heq i
        simp only [φ, if_pos h1, if_pos h2, Option.some.injEq] at hbi
        rw [hbi]
      let w : Option (Finset (Edge d)) → ℝ
        | none => 1
        | some S => x * x ^ S.card
      have hweight : ∀ T ∈ R (N + 1), x ^ T.card = ∏ i : Fin d, w (φ T i) := by
        intro T hT
        have hr := ((hmemR _ _).1 hT).2
        have hcard_eq := (rooted_decompose_sum hr (fun _ _ => (0 : ℝ)) ()).1
        rw [hcard_eq]
        have hprod : ∏ i : Fin d, w (φ T i) =
            ∏ i ∈ Finset.univ.filter (fun i : Fin d => rootEdge i ∈ T),
              x ^ ((branchSubtree T i).card + 1) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun i : Fin d => rootEdge i ∈ T)]
          have hright : ∏ i ∈ Finset.univ.filter (fun i : Fin d => ¬ rootEdge i ∈ T),
              w (φ T i) = 1 := by
            refine Finset.prod_eq_one fun i hi => ?_
            have hni : rootEdge i ∉ T := (Finset.mem_filter.1 hi).2
            simp [φ, hni, w]
          rw [hright, mul_one]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hmi : rootEdge i ∈ T := (Finset.mem_filter.1 hi).2
          simp [φ, hmi, w, pow_succ']
        rw [hprod, Finset.prod_pow_eq_pow_sum]
      have hw_nonneg : ∀ f ∈ target, 0 ≤ ∏ i : Fin d, w (f i) := by
        intro f _
        refine Finset.prod_nonneg fun i _ => ?_
        cases f i with
        | none => norm_num [w]
        | some S => dsimp [w]; positivity
      have hstep1 : ∑ T ∈ R (N + 1), x ^ T.card ≤ ∑ f ∈ target, ∏ i : Fin d, w (f i) := by
        calc ∑ T ∈ R (N + 1), x ^ T.card
            = ∑ T ∈ R (N + 1), ∏ i : Fin d, w (φ T i) := Finset.sum_congr rfl hweight
          _ = ∑ f ∈ (R (N + 1)).image φ, ∏ i : Fin d, w (f i) :=
              (Finset.sum_image (f := fun f => ∏ i : Fin d, w (f i))
                (fun _ h1 _ h2 h => hφ_inj h1 h2 h)).symm
          _ ≤ ∑ f ∈ target, ∏ i : Fin d, w (f i) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun f hf _ => hw_nonneg f hf)
              intro f hf
              rcases Finset.mem_image.1 hf with ⟨T, hT, rfl⟩
              exact hφ_maps T hT
      have hstep2 : ∑ f ∈ target, ∏ i : Fin d, w (f i) = (∑ o ∈ B, w o) ^ d := by
        have := (Finset.prod_univ_sum (t := fun (_ : Fin d) => B)
          (f := fun (_ : Fin d) o => w o)).symm
        simpa [target] using this
      have hB : ∑ o ∈ B, w o = 1 + x * ∑ S ∈ R N, x ^ S.card := by
        have hnone : none ∉ (R N).image some := by simp
        rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
        simp only [w, Finset.mul_sum]
      calc ∑ T ∈ R (N + 1), x ^ T.card
          ≤ ∑ f ∈ target, ∏ i : Fin d, w (f i) := hstep1
        _ = (∑ o ∈ B, w o) ^ d := hstep2
        _ = (1 + x * ∑ S ∈ R N, x ^ S.card) ^ d := by rw [hB]
        _ ≤ (1 + x * (2 : ℝ) ^ d) ^ d := by
            gcongr
        _ = (2 : ℝ) ^ d := by
            have hx2 : x * (2 : ℝ) ^ d = 1 := by
              simp [x, inv_pow]
            rw [hx2]; norm_num
  have hmem_sub : rootedTrees d n ⊆ R n := by
    intro T hT
    exact Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), hT⟩
  have h1 : ((rootedTrees d n).card : ℝ) * x ^ n ≤ (2 : ℝ) ^ d := by
    calc ((rootedTrees d n).card : ℝ) * x ^ n
        = ∑ _T ∈ rootedTrees d n, x ^ n := by simp
      _ = ∑ T ∈ rootedTrees d n, x ^ T.card := by
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [(mem_rootedTrees.1 hT).1]
      _ ≤ ∑ T ∈ R n, x ^ T.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hmem_sub (fun _ _ _ => by positivity)
      _ ≤ (2 : ℝ) ^ d := hsum_le n
  have h2 : ((rootedTrees d n).card : ℝ) ≤ (2 : ℝ) ^ (d * (n + 1)) := by
    have hxn : x ^ n = ((2 : ℝ) ^ (d * n))⁻¹ := by
      simp [x, inv_pow, pow_mul]
    rw [hxn] at h1
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (d * n) := by positivity
    have h3 : ((rootedTrees d n).card : ℝ) ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (d * n) := by
      rwa [mul_inv_le_iff₀ hpos2] at h1
    calc ((rootedTrees d n).card : ℝ)
        ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (d * n) := h3
      _ = (2 : ℝ) ^ (d * (n + 1)) := by rw [← pow_add]; congr 1; ring
  exact_mod_cast h2

/-- Spine + blocks upper bound for `d ≥ 2`. -/
def branchEdge (hd : 2 ≤ d) (k : ℕ) : Edge d :=
  ⟨List.replicate k ⟨0, by omega⟩ ++ [⟨1, by omega⟩], by simp⟩

lemma minWeight_spine_blocks_le (hd : 2 ≤ d) {Ω : Type*} (weight : Edge d → Ω → ℝ)
    (B n : ℕ) (ω : Ω) :
    let m := n / (B + 2)
    let r := n % (B + 2)
    let hd0 : 0 < d := by omega
    minWeight hd0 weight n ω ≤
      (∑ k ∈ Finset.range m,
        (weight (spineEdge hd0 k) ω + weight (branchEdge hd k) ω +
          minWeight hd0 (shiftWeight weight (branchEdge hd k).val) B ω)) +
      ∑ j ∈ Finset.range r, weight (spineEdge hd0 (m + j)) ω := by
  intro m r hd0
  let i0 : Fin d := ⟨0, hd0⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  choose S hS hmin using fun k : ℕ =>
    exists_eq_minWeight hd0 (shiftWeight weight (branchEdge hd k).val) B ω
  let spineAll : Finset (Edge d) := spineTree hd0 (m + r)
  let block : ℕ → Finset (Edge d) := fun k =>
    insert (branchEdge hd k) ((S k).image (prependEdge (branchEdge hd k).val))
  let blocks : Finset (Edge d) := (Finset.range m).biUnion block
  let T : Finset (Edge d) := spineAll ∪ blocks
  have hspine_no1 : ∀ e ∈ spineAll, i1 ∉ e.val := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨k, _, rfl⟩
    simp [spineEdge, i1]
  have hblock_has1 : ∀ k, ∀ e ∈ block k,
      e.val.take k = List.replicate k i0 ∧ e.val[k]? = some i1 := by
    intro k e he
    rcases Finset.mem_insert.1 he with rfl | he'
    · simp [branchEdge, i0, i1]
    · rcases Finset.mem_image.1 he' with ⟨e₀, _, rfl⟩
      simp [prependEdge, branchEdge, i0, i1]
  have hdisj_sb : Disjoint spineAll blocks := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_biUnion.1 he2 with ⟨k, _, hek⟩
    have h1 := (hblock_has1 k e hek).2
    have hmem1 : i1 ∈ e.val := List.mem_of_getElem? h1
    exact hspine_no1 e he1 hmem1
  have hdisj_blocks : Set.PairwiseDisjoint (Finset.range m : Set ℕ) block := by
    intro k₁ _ k₂ _ hk
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have h1 := (hblock_has1 k₁ e he₁).2
      have h2 := (hblock_has1 k₂ e he₂).1
      have hget : e.val[k₁]? = some i0 := by
        have := List.getElem?_take_of_lt hlt (l := e.val)
        rw [← this, h2, List.getElem?_replicate, if_pos hlt]
      rw [h1] at hget
      exact h01 (Option.some.inj hget).symm
    · have h1 := (hblock_has1 k₂ e he₂).2
      have h2 := (hblock_has1 k₁ e he₁).1
      have hget : e.val[k₂]? = some i0 := by
        have := List.getElem?_take_of_lt hgt (l := e.val)
        rw [← this, h2, List.getElem?_replicate, if_pos hgt]
      rw [h1] at hget
      exact h01 (Option.some.inj hget).symm
  have hbe_not_mem : ∀ k, branchEdge hd k ∉ (S k).image (prependEdge (branchEdge hd k).val) := by
    intro k h
    rcases Finset.mem_image.1 h with ⟨e₀, _, heq⟩
    have hlen := congrArg (fun x : Edge d => x.val.length) heq
    have hpos := List.length_pos_of_ne_nil e₀.property
    simp only [prependEdge, List.length_append] at hlen
    omega
  have hcard_block : ∀ k, (block k).card = B + 1 := by
    intro k
    rw [Finset.card_insert_of_notMem (hbe_not_mem k),
      Finset.card_image_of_injective _ (prependEdge_injective _), (mem_rootedTrees.1 (hS k)).1]
  have hcard_T : T.card = n := by
    rw [Finset.card_union_of_disjoint hdisj_sb, card_spineTree,
      Finset.card_biUnion hdisj_blocks]
    simp only [hcard_block, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hdiv : n = (B + 2) * m + r := (Nat.div_add_mod n (B + 2)).symm
    have hmul : m + r + m * (B + 1) = (B + 2) * m + r := by ring
    omega
  have hroot_T : Rooted T := by
    intro e he hdl
    rcases Finset.mem_union.1 he with hsp | hbl
    · exact Finset.mem_union_left _ (rooted_spineTree hd0 (m + r) e hsp hdl)
    · rcases Finset.mem_biUnion.1 hbl with ⟨k, hk, hek⟩
      rw [Finset.mem_range] at hk
      rcases Finset.mem_insert.1 hek with rfl | he'
      · refine Finset.mem_union_left _ ?_
        have hdl_eq : (branchEdge hd k).val.dropLast = List.replicate k i0 := by
          simp [branchEdge, i0]
        cases k with
        | zero => simp [hdl_eq] at hdl
        | succ k' =>
          refine Finset.mem_image.2 ⟨k', Finset.mem_range.2 (by omega), ?_⟩
          apply Subtype.ext
          simp [spineEdge, hdl_eq, i0]
      · rcases Finset.mem_image.1 he' with ⟨e₀, he₀, rfl⟩
        have hdl_eq : (prependEdge (branchEdge hd k).val e₀).val.dropLast =
            (branchEdge hd k).val ++ e₀.val.dropLast :=
          List.dropLast_append_of_ne_nil e₀.property
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, ?_⟩)
        dsimp only [block]
        rw [Finset.mem_insert]
        by_cases h0 : e₀.val.dropLast = []
        · left
          apply Subtype.ext
          simp [hdl_eq, h0]
        · right
          refine Finset.mem_image.2 ⟨⟨e₀.val.dropLast, h0⟩,
            (mem_rootedTrees.1 (hS k)).2 e₀ he₀ h0, ?_⟩
          apply Subtype.ext
          exact hdl_eq.symm
  have hle := minWeight_le_sum hd0 weight (mem_rootedTrees.2 ⟨hcard_T, hroot_T⟩) ω
  rw [Finset.sum_union hdisj_sb] at hle
  dsimp only [spineAll, blocks] at hle
  rw [spineTree, Finset.sum_image (fun _ _ _ _ h => spineEdge_injective hd0 h),
    Finset.sum_range_add, Finset.sum_biUnion hdisj_blocks] at hle
  have hsum_bl : ∀ k ∈ Finset.range m,
      ∑ e ∈ block k, weight e ω =
        weight (branchEdge hd k) ω + minWeight hd0 (shiftWeight weight (branchEdge hd k).val) B ω := by
    intro k _
    rw [Finset.sum_insert (hbe_not_mem k),
      Finset.sum_image (fun _ _ _ _ h => prependEdge_injective _ h)]
    exact congrArg (weight (branchEdge hd k) ω + ·) (hmin k).symm
  rw [Finset.sum_congr rfl hsum_bl] at hle
  calc minWeight hd0 weight n ω
      ≤ (∑ k ∈ Finset.range m, weight (spineEdge hd0 k) ω +
          ∑ j ∈ Finset.range r, weight (spineEdge hd0 (m + j)) ω) +
        ∑ k ∈ Finset.range m,
          (weight (branchEdge hd k) ω +
            minWeight hd0 (shiftWeight weight (branchEdge hd k).val) B ω) := hle
    _ = (∑ k ∈ Finset.range m,
          (weight (spineEdge hd0 k) ω + weight (branchEdge hd k) ω +
            minWeight hd0 (shiftWeight weight (branchEdge hd k).val) B ω)) +
        ∑ j ∈ Finset.range r, weight (spineEdge hd0 (m + j)) ω := by
        simp only [Finset.sum_add_distrib]
        ring

end TreeCombinatorics

/-! ## Section 3: Independence and Identical Distribution Infrastructure -/

section IndependenceFacts

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Pairwise disjoint finite blocks of independent edge weights yield mutually independent functions. -/
lemma iIndepFun_disjoint_blocks {κ : Type*} [DecidableEq κ]
    {weight : Edge d → Ω → ℝ}
    (h_indep : iIndepFun weight μ) (h_meas : ∀ e, Measurable (weight e))
    (S : κ → Finset (Edge d)) (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    (g : ∀ k, (S k → ℝ) → β k) (hg : ∀ k, Measurable (g k)) :
    iIndepFun (fun k ω => g k (fun e : S k => weight e.val ω)) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro K sets hsets
  induction K using Finset.induction_on with
  | empty => simp
  | insert k K hk ih =>
    have hsetsK : ∀ j ∈ K, MeasurableSet (sets j) := fun j hj =>
      hsets j (Finset.mem_insert_of_mem hj)
    let V : Finset (Edge d) := K.biUnion S
    have hdisj_kK : Disjoint (S k) V := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj (fun heq => hk (heq ▸ hj))
    have hind_fin := h_indep.indepFun_finset (S k) V hdisj_kK h_meas
    let proj : ∀ j ∈ K, (V → ℝ) → (S j → ℝ) :=
      fun j hj f e => f ⟨e.1, Finset.mem_biUnion.2 ⟨j, hj, e.2⟩⟩
    have hproj_meas : ∀ j (hj : j ∈ K), Measurable (proj j hj) := fun j hj =>
      measurable_pi_lambda _ fun e => measurable_pi_apply _
    let U' : Set (V → ℝ) :=
      ⋂ j : K, (fun f => g j.1 (proj j.1 j.2 f)) ⁻¹' sets j.1
    have hU'_meas : MeasurableSet U' := by
      refine MeasurableSet.iInter fun j => ?_
      exact (hg j.1 |>.comp (hproj_meas j.1 j.2)) (hsetsK j.1 j.2)
    have hset_k : MeasurableSet ((g k) ⁻¹' sets k) := (hg k) (hsets k (Finset.mem_insert_self k K))
    have hpre_K : (⋂ j ∈ K, (fun ω => g j (fun e : S j => weight e.val ω)) ⁻¹' sets j) =
        (fun ω (e : V) => weight e.val ω) ⁻¹' U' := by
      ext ω
      simp [U', proj]
    have hpre_k : ((fun ω => g k (fun e : S k => weight e.val ω)) ⁻¹' sets k) =
        (fun ω (e : S k) => weight e.val ω) ⁻¹' ((g k) ⁻¹' sets k) := rfl
    rw [Finset.set_biInter_insert, Finset.prod_insert hk, hpre_k, hpre_K,
      hind_fin.measure_inter_preimage_eq_mul _ _ hset_k hU'_meas, ← hpre_k, ← hpre_K, ih hsetsK]

/-- Two injections from a finite index type into `Edge d` induce identically distributed tuples. -/
lemma identDistrib_injective_tuple {ι : Type*} [Fintype ι] {β : Type*} [MeasurableSpace β]
    {weight : Edge d → Ω → ℝ} {r : ℝ}
    (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure r)
    (φ₁ φ₂ : ι → Edge d) (hφ₁ : Function.Injective φ₁) (hφ₂ : Function.Injective φ₂)
    (F : (ι → ℝ) → β) (hF : Measurable F) :
    IdentDistrib (fun ω => F (fun i => weight (φ₁ i) ω))
      (fun ω => F (fun i => weight (φ₂ i) ω)) μ μ := by
  have hm₁ : Measurable (fun ω (i : ι) => weight (φ₁ i) ω) :=
    measurable_pi_lambda _ fun i => (h_dist (φ₁ i)).1
  have hm₂ : Measurable (fun ω (i : ι) => weight (φ₂ i) ω) :=
    measurable_pi_lambda _ fun i => (h_dist (φ₂ i)).1
  refine ⟨(hF.comp hm₁).aemeasurable, (hF.comp hm₂).aemeasurable, ?_⟩
  change Measure.map (F ∘ fun ω i => weight (φ₁ i) ω) μ =
    Measure.map (F ∘ fun ω i => weight (φ₂ i) ω) μ
  rw [← Measure.map_map hF hm₁, ← Measure.map_map hF hm₂]
  congr 1
  have hi₁ := (h_indep.precomp hφ₁).map_fun_eq_pi_map (fun i => (h_dist (φ₁ i)).1.aemeasurable)
  have hi₂ := (h_indep.precomp hφ₂).map_fun_eq_pi_map (fun i => (h_dist (φ₂ i)).1.aemeasurable)
  rw [hi₁, hi₂]
  congr 1; ext i
  rw [(h_dist (φ₁ i)).2, (h_dist (φ₂ i)).2]

/-- Express `minWeight` as a measurable function of edge weights in `edgesUpTo d n`. -/
noncomputable def minWeightOfFinset (hd : 0 < d) (n : ℕ) (f : edgesUpTo d n → ℝ) : ℝ :=
  (rootedTrees d n).inf' (rootedTrees_nonempty hd n) fun T =>
    ∑ e ∈ T, if h : e ∈ edgesUpTo d n then f ⟨e, h⟩ else 0

lemma measurable_minWeightOfFinset (hd : 0 < d) (n : ℕ) :
    Measurable (minWeightOfFinset hd n) := by
  unfold minWeightOfFinset
  classical
  have haux : ∀ (s : Finset (Finset (Edge d))) (hs : s.Nonempty),
      Measurable fun f : edgesUpTo d n → ℝ =>
        s.inf' hs fun T => ∑ e ∈ T, if h : e ∈ edgesUpTo d n then f ⟨e, h⟩ else 0 := by
    intro s
    refine Finset.induction_on s (fun hs => (Finset.not_nonempty_empty hs).elim) ?_
    intro a s _ ih _
    have hterm : Measurable fun f : edgesUpTo d n → ℝ =>
        ∑ e ∈ a, if h : e ∈ edgesUpTo d n then f ⟨e, h⟩ else 0 := by
      refine Finset.measurable_sum a fun e _ => ?_
      by_cases h : e ∈ edgesUpTo d n
      · simp only [dif_pos h]; exact measurable_pi_apply _
      · simp only [dif_neg h]; exact measurable_const
    by_cases hs : s.Nonempty
    · have heq : (fun f : edgesUpTo d n → ℝ =>
          (insert a s).inf' (Finset.insert_nonempty a s) fun T =>
            ∑ e ∈ T, if h : e ∈ edgesUpTo d n then f ⟨e, h⟩ else 0) =
          fun f => min (∑ e ∈ a, if h : e ∈ edgesUpTo d n then f ⟨e, h⟩ else 0)
            (s.inf' hs fun T => ∑ e ∈ T, if h : e ∈ edgesUpTo d n then f ⟨e, h⟩ else 0) := by
        ext f; exact Finset.inf'_insert hs _
      rw [heq]
      exact hterm.min (ih hs)
    · have hsemp := Finset.not_nonempty_iff_eq_empty.1 hs
      subst hsemp
      simpa using hterm
  exact haux _ _

omit [MeasurableSpace Ω] in
lemma minWeight_eq_ofFinset (hd : 0 < d) (weight : Edge d → Ω → ℝ) (n : ℕ) (ω : Ω) :
    minWeight hd weight n ω = minWeightOfFinset hd n (fun e => weight e.1 ω) := by
  unfold minWeight minWeightOfFinset
  refine Finset.inf'_congr (rootedTrees_nonempty hd n) rfl fun T hT => ?_
  refine Finset.sum_congr rfl fun e he => ?_
  have hmem : e ∈ edgesUpTo d n := by
    rcases mem_rootedTrees.1 hT with ⟨hcard, hroot⟩
    exact mem_edgesUpTo.2 (hcard ▸ rooted_length_le_card hroot he)
  simp [dif_pos hmem]

omit [MeasurableSpace Ω] in
lemma minWeight_shift_eq_ofFinset (hd : 0 < d) (weight : Edge d → Ω → ℝ)
    (p : List (Fin d)) (n : ℕ) (ω : Ω) :
    minWeight hd (shiftWeight weight p) n ω =
      minWeightOfFinset hd n (fun e => weight (prependEdge p e.1) ω) :=
  minWeight_eq_ofFinset hd (shiftWeight weight p) n ω

lemma identDistrib_shift_minWeight (hd : 0 < d) {weight : Edge d → Ω → ℝ} {r : ℝ}
    (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure r)
    (p : List (Fin d)) (n : ℕ) :
    IdentDistrib (minWeight hd (shiftWeight weight p) n) (minWeight hd weight n) μ μ := by
  have heq1 : minWeight hd (shiftWeight weight p) n =
      fun ω => minWeightOfFinset hd n (fun e => weight (prependEdge p e.1) ω) := by
    ext ω; exact minWeight_shift_eq_ofFinset hd weight p n ω
  have heq2 : minWeight hd weight n =
      fun ω => minWeightOfFinset hd n (fun e => weight e.1 ω) := by
    ext ω; exact minWeight_eq_ofFinset hd weight n ω
  rw [heq1, heq2]
  exact identDistrib_injective_tuple h_indep h_dist
    (fun e : edgesUpTo d n => prependEdge p e.1) (fun e : edgesUpTo d n => e.1)
    (fun e₁ e₂ h => Subtype.ext (prependEdge_injective p h))
    Subtype.val_injective
    (minWeightOfFinset hd n) (measurable_minWeightOfFinset hd n)

end IndependenceFacts

/-! ## Section 4: General Large Deviations and Good Rate Function Infrastructure -/

section LDPHelpers

lemma scaledLog_mono {n : ℕ} {p q : ℝ≥0∞} (hpq : p ≤ q) (hq : q ≤ 1) :
    scaledLog n p ≤ scaledLog n q := by
  unfold scaledLog
  by_cases hp : p = 0
  · simp [hp]
  · have hq0 : q ≠ 0 := fun h0 => hp (le_antisymm (hpq.trans h0.le) bot_le)
    simp only [if_neg hp, if_neg hq0, EReal.coe_le_coe_iff]
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp (lt_of_le_of_lt (hpq.trans hq) ENNReal.one_lt_top).ne
    have hq_ne : q ≠ ⊤ := (lt_of_le_of_lt hq ENNReal.one_lt_top).ne
    have hle : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_ne hpq
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos hle) (by positivity)

lemma scaledLog_le_zero {n : ℕ} {p : ℝ≥0∞} (hp : p ≤ 1) :
    scaledLog n p ≤ 0 := by
  unfold scaledLog
  by_cases hp0 : p = 0
  · simp [hp0]
  · simp only [if_neg hp0]
    change (((n : ℝ)⁻¹ * Real.log p.toReal : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    have hle : p.toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hp
      simpa using this
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos ENNReal.toReal_nonneg hle)

lemma scaledLog_of_pos {n : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0) :
    scaledLog n p = (((n : ℝ)⁻¹ * Real.log p.toReal : ℝ) : EReal) := by
  simp [scaledLog, hp]

lemma ereal_le_of_forall_real_gt {a b : EReal}
    (h : ∀ x : ℝ, b < (x : EReal) → a ≤ (x : EReal)) : a ≤ b := by
  cases b using EReal.rec with
  | top => exact le_top
  | coe r =>
    cases a using EReal.rec with
    | bot => exact bot_le
    | top =>
      have h1 := h (r + 1) (EReal.coe_lt_coe_iff.2 (by linarith))
      exact (not_le_of_gt (EReal.coe_lt_top (r + 1)) h1).elim
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := h (r + ε) (EReal.coe_lt_coe_iff.2 (by linarith))
      exact EReal.coe_le_coe_iff.1 this
  | bot =>
    cases a using EReal.rec with
    | bot => exact le_rfl
    | top =>
      have h1 := h 0 (EReal.bot_lt_coe 0)
      exact (not_le_of_gt (EReal.coe_lt_top 0) h1).elim
    | coe s =>
      have h1 := h (s - 1) (EReal.bot_lt_coe (s - 1))
      have h2 := EReal.coe_le_coe_iff.1 h1
      linarith

lemma liminf_scaledLog_ge_of_exp_lower {p : ℕ → ℝ≥0∞} {c r : ℝ} (hc : 0 < c)
    (hp1 : ∀ n, p n ≤ 1)
    (hlow : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * Real.exp (n * r)) ≤ p n) :
    (r : EReal) ≤ liminf (fun n => scaledLog n (p n)) atTop := by
  have htend_real : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log c + r) atTop (𝓝 r) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log c) atTop (𝓝 (0 * Real.log c)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const _
    simpa using h1.add_const r
  have htend : Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ * Real.log c + r : ℝ) : EReal))
      atTop (𝓝 (r : EReal)) := EReal.tendsto_coe.2 htend_real
  rw [← htend.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hlow, eventually_ge_atTop 1] with n hn hn1
  have hpos_val : 0 < c * Real.exp (n * r) := by positivity
  have hp_ne : p n ≠ 0 := by
    intro h0
    rw [h0] at hn
    have hpos_of : (0 : ℝ≥0∞) < ENNReal.ofReal (c * Real.exp (n * r)) :=
      ENNReal.ofReal_pos.2 hpos_val
    exact not_lt_of_ge hn hpos_of
  have hp_nt : p n ≠ ⊤ := (lt_of_le_of_lt (hp1 n) ENNReal.one_lt_top).ne
  rw [scaledLog_of_pos hp_ne, EReal.coe_le_coe_iff]
  have htoReal : c * Real.exp (n * r) ≤ (p n).toReal := by
    have := ENNReal.toReal_mono hp_nt hn
    rwa [ENNReal.toReal_ofReal hpos_val.le] at this
  have hlog : Real.log c + n * r ≤ Real.log (p n).toReal := by
    have h1 := Real.log_le_log hpos_val htoReal
    rwa [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  calc (n : ℝ)⁻¹ * Real.log c + r
      = (n : ℝ)⁻¹ * (Real.log c + n * r) := by field_simp [hn_pos.ne']
    _ ≤ (n : ℝ)⁻¹ * Real.log (p n).toReal :=
        mul_le_mul_of_nonneg_left hlog (by positivity)

lemma limsup_scaledLog_le_of_exp_upper {p : ℕ → ℝ≥0∞} {C r : ℝ} (hC : 0 < C)
    (hp1 : ∀ n, p n ≤ 1)
    (hup : ∀ᶠ n : ℕ in atTop, p n ≤ ENNReal.ofReal (C * Real.exp (n * r))) :
    limsup (fun n => scaledLog n (p n)) atTop ≤ (r : EReal) := by
  have htend_real : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log C + r) atTop (𝓝 r) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log C) atTop (𝓝 (0 * Real.log C)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const _
    simpa using h1.add_const r
  have htend : Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ * Real.log C + r : ℝ) : EReal))
      atTop (𝓝 (r : EReal)) := EReal.tendsto_coe.2 htend_real
  rw [← htend.limsup_eq]
  refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hup, eventually_ge_atTop 1] with n hn hn1
  by_cases hp0 : p n = 0
  · simp [scaledLog, hp0]
  · rw [scaledLog_of_pos hp0, EReal.coe_le_coe_iff]
    have hpos_val : 0 < C * Real.exp (n * r) := by positivity
    have hp_pos : 0 < (p n).toReal :=
      ENNReal.toReal_pos hp0 (lt_of_le_of_lt (hp1 n) ENNReal.one_lt_top).ne
    have htoReal : (p n).toReal ≤ C * Real.exp (n * r) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
      rwa [ENNReal.toReal_ofReal hpos_val.le] at this
    have hlog : Real.log (p n).toReal ≤ Real.log C + n * r := by
      have h1 := Real.log_le_log hp_pos htoReal
      rwa [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
    calc (n : ℝ)⁻¹ * Real.log (p n).toReal
        ≤ (n : ℝ)⁻¹ * (Real.log C + n * r) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (n : ℝ)⁻¹ * Real.log C + r := by field_simp [hn_pos.ne']

lemma limsup_scaledLog_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A B : ℕ → Set Ω) :
    limsup (fun n => scaledLog n (μ (A n ∪ B n))) atTop ≤
      max (limsup (fun n => scaledLog n (μ (A n))) atTop)
          (limsup (fun n => scaledLog n (μ (B n))) atTop) := by
  refine ereal_le_of_forall_real_gt fun a ha => ?_
  have hA : limsup (fun n => scaledLog n (μ (A n))) atTop < (a : EReal) :=
    lt_of_le_of_lt (le_max_left _ _) ha
  have hB : limsup (fun n => scaledLog n (μ (B n))) atTop < (a : EReal) :=
    lt_of_le_of_lt (le_max_right _ _) ha
  have hevA : ∀ᶠ n in atTop, scaledLog n (μ (A n)) < (a : EReal) :=
    eventually_lt_of_limsup_lt hA (by isBoundedDefault)
  have hevB : ∀ᶠ n in atTop, scaledLog n (μ (B n)) < (a : EReal) :=
    eventually_lt_of_limsup_lt hB (by isBoundedDefault)
  have hle_exp : ∀ {n : ℕ} {p : ℝ≥0∞}, 1 ≤ n → p ≤ 1 → scaledLog n p < (a : EReal) →
      p ≤ ENNReal.ofReal (Real.exp (n * a)) := by
    intro n p hn hp1 hlt
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [scaledLog_of_pos hp0, EReal.coe_lt_coe_iff] at hlt
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      have hp_nt : p ≠ ⊤ := (lt_of_le_of_lt hp1 ENNReal.one_lt_top).ne
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_nt
      have hlog : Real.log p.toReal < n * a := by
        have := mul_lt_mul_of_pos_left hlt hn_pos
        rwa [mul_inv_cancel_left₀ hn_pos.ne'] at this
      have htr : p.toReal ≤ Real.exp (n * a) := by
        have := Real.exp_lt_exp.2 hlog
        rw [Real.exp_log hp_pos] at this
        exact this.le
      rw [← ENNReal.ofReal_toReal hp_nt]
      exact ENNReal.ofReal_le_ofReal htr
  refine limsup_scaledLog_le_of_exp_upper (C := 2) (by norm_num) (fun _ => prob_le_one) ?_
  filter_upwards [hevA, hevB, eventually_ge_atTop 1] with n hnA hnB hn1
  have h1 := hle_exp hn1 prob_le_one hnA
  have h2 := hle_exp hn1 prob_le_one hnB
  calc μ (A n ∪ B n)
      ≤ μ (A n) + μ (B n) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (n * a)) + ENNReal.ofReal (Real.exp (n * a)) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp (n * a)) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]

/-- Rate function built from a continuous real function on `(0, ∞)` with value `⊤` on `(-∞, 0]`. -/
noncomputable def rateOfReal (f : ℝ → ℝ) (x : ℝ) : EReal :=
  if 0 < x then (f x : EReal) else ⊤

lemma goodRate_of_rateOfReal {f : ℝ → ℝ}
    (hnonneg : ∀ x > 0, 0 ≤ f x)
    (hcont : ContinuousOn f (Ioi 0))
    (hzero : Tendsto f (𝓝[>] 0) atTop)
    (hinf : Tendsto f atTop atTop) :
    GoodRate (rateOfReal f) := by
  have hcont_all : Continuous (rateOfReal f) := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : rateOfReal f =ᶠ[𝓝 x] fun _ => (⊤ : EReal) := by
        filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
        simp [rateOfReal, not_lt.2 (le_of_lt (mem_Iio.1 hy))]
      exact continuousAt_const.congr hev.symm
    · rw [ContinuousAt, show rateOfReal f 0 = ⊤ by simp [rateOfReal],
        EReal.tendsto_nhds_top_iff_real]
      intro M
      have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), M < f y := hzero.eventually (eventually_gt_atTop M)
      rw [eventually_nhdsWithin_iff] at hev
      rcases Metric.eventually_nhds_iff.1 hev with ⟨δ, hδ, hM⟩
      filter_upwards [Iio_mem_nhds hδ] with y hy
      by_cases hy0 : 0 < y
      · simp only [rateOfReal, if_pos hy0, EReal.coe_lt_coe_iff]
        have hdist : dist y 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hy0]; exact hy
        exact hM hdist hy0
      · simp [rateOfReal, hy0, EReal.coe_lt_top]
    · have hev : rateOfReal f =ᶠ[𝓝 x] fun y => (f y : EReal) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        simp [rateOfReal, mem_Ioi.1 hy]
      have hc : ContinuousAt (fun y => (f y : EReal)) x :=
        (EReal.continuous_coe_iff.2 continuous_id).continuousAt.comp
          (hcont.continuousAt (isOpen_Ioi.mem_nhds hx))
      exact hc.congr hev.symm
  refine ⟨?_, hcont_all.lowerSemicontinuous, ?_⟩
  · intro x
    by_cases hx : 0 < x
    · simp only [rateOfReal, if_pos hx]
      exact EReal.coe_nonneg.2 (hnonneg x hx)
    · simp [rateOfReal, hx]
  · intro a
    have hclosed : IsClosed {x : ℝ | rateOfReal f x ≤ (a : EReal)} :=
      isClosed_le hcont_all continuous_const
    rcases (tendsto_atTop.1 hinf (a + 1)).exists_forall_of_atTop with ⟨R, hR⟩
    let R' := max R 0
    have hsub : {x : ℝ | rateOfReal f x ≤ (a : EReal)} ⊆ Icc 0 R' := by
      intro x hx
      have hx_pos : 0 < x := by
        by_contra hle
        simp only [mem_ofPred_eq, rateOfReal, if_neg hle] at hx
        exact not_le_of_gt (EReal.coe_lt_top a) hx
      refine ⟨hx_pos.le, ?_⟩
      by_contra hgt
      push Not at hgt
      have hgeR : R ≤ x := le_trans (le_max_left R 0) hgt.le
      have h1 := hR x hgeR
      simp only [mem_ofPred_eq, rateOfReal, if_pos hx_pos, EReal.coe_le_coe_iff] at hx
      linarith
    exact isCompact_Icc.of_isClosed_subset hclosed hsub

lemma ldp_upper_of_tails {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {I : ℝ → EReal} {c : ℝ}
    (_hc : 0 < c) (hIc : I c = 0)
    (hzero : ∀ n ≥ 1, μ (X n ⁻¹' Iic 0) = 0)
    (hlow : ∀ x, 0 < x → x < c →
      limsup (fun n => scaledLog n (μ (X n ⁻¹' Iic x))) atTop ≤ -I x)
    (hhigh : ∀ x, c < x →
      limsup (fun n => scaledLog n (μ (X n ⁻¹' Ici x))) atTop ≤ -I x) :
    ∀ F : Set ℝ, IsClosed F →
      limsup (fun n => scaledLog n (μ (X n ⁻¹' F))) atTop ≤ -sInf (I '' F) := by
  intro F hF
  by_cases hFe : F = ∅
  · subst hFe
    have heq : (fun n => scaledLog n (μ (X n ⁻¹' ∅))) = fun _ => ⊥ := by
      ext n; simp [scaledLog]
    rw [heq, limsup_const]
    exact bot_le
  by_cases hcF : c ∈ F
  · have hinf : sInf (I '' F) ≤ 0 := by
      calc sInf (I '' F) ≤ I c := sInf_le ⟨c, hcF, rfl⟩
        _ = 0 := hIc
    have hneg : (0 : EReal) ≤ -sInf (I '' F) := by
      simpa using EReal.neg_le_neg_iff.2 hinf
    refine le_trans ?_ hneg
    calc limsup (fun n => scaledLog n (μ (X n ⁻¹' F))) atTop
        ≤ limsup (fun _ : ℕ => (0 : EReal)) atTop :=
          limsup_le_limsup (Eventually.of_forall fun n => scaledLog_le_zero prob_le_one)
            (by isBoundedDefault) (by isBoundedDefault)
      _ = 0 := limsup_const _
  · let F1 := F ∩ Iic c
    let F2 := F ∩ Ici c
    have hF_eq : F = F1 ∪ F2 := by
      ext x
      simp only [F1, F2, mem_union, mem_inter_iff, mem_Iic, mem_Ici]
      constructor
      · intro hx
        rcases le_total x c with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hF1_bound : limsup (fun n => scaledLog n (μ (X n ⁻¹' F1))) atTop ≤ -sInf (I '' F) := by
      by_cases h1 : F1.Nonempty
      · have hF1_cl : IsClosed F1 := hF.inter isClosed_Iic
        have hF1_bdd : BddAbove F1 := ⟨c, fun _ hx => hx.2⟩
        have hu_mem : sSup F1 ∈ F1 := hF1_cl.csSup_mem h1 hF1_bdd
        have hu_lt : sSup F1 < c := lt_of_le_of_ne hu_mem.2 (fun heq => hcF (heq ▸ hu_mem.1))
        have hsub : F1 ⊆ Iic (sSup F1) := fun _ hx => le_csSup hF1_bdd hx
        by_cases hu0 : 0 < sSup F1
        · calc limsup (fun n => scaledLog n (μ (X n ⁻¹' F1))) atTop
              ≤ limsup (fun n => scaledLog n (μ (X n ⁻¹' Iic (sSup F1)))) atTop :=
                limsup_le_limsup (Eventually.of_forall fun n =>
                  scaledLog_mono (measure_mono (preimage_mono hsub)) prob_le_one)
                  (by isBoundedDefault) (by isBoundedDefault)
            _ ≤ -I (sSup F1) := hlow (sSup F1) hu0 hu_lt
            _ ≤ -sInf (I '' F) := EReal.neg_le_neg_iff.2 (sInf_le ⟨sSup F1, hu_mem.1, rfl⟩)
        · have hsub0 : F1 ⊆ Iic 0 := hsub.trans (Iic_subset_Iic.2 (not_lt.1 hu0))
          have hev : ∀ᶠ n in atTop, scaledLog n (μ (X n ⁻¹' F1)) = ⊥ := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hm0 : μ (X n ⁻¹' F1) = 0 :=
              measure_mono_null (preimage_mono hsub0) (hzero n hn)
            simp [scaledLog, hm0]
          rw [limsup_congr hev, limsup_const]
          exact bot_le
      · rw [Set.not_nonempty_iff_eq_empty.1 h1]
        have heq : (fun n => scaledLog n (μ (X n ⁻¹' ∅))) = fun _ => ⊥ := by
          ext n; simp [scaledLog]
        rw [heq, limsup_const]
        exact bot_le
    have hF2_bound : limsup (fun n => scaledLog n (μ (X n ⁻¹' F2))) atTop ≤ -sInf (I '' F) := by
      by_cases h2 : F2.Nonempty
      · have hF2_cl : IsClosed F2 := hF.inter isClosed_Ici
        have hF2_bdd : BddBelow F2 := ⟨c, fun _ hx => hx.2⟩
        have hv_mem : sInf F2 ∈ F2 := hF2_cl.csInf_mem h2 hF2_bdd
        have hv_gt : c < sInf F2 := lt_of_le_of_ne hv_mem.2 (fun heq => hcF (heq.symm ▸ hv_mem.1))
        have hsub : F2 ⊆ Ici (sInf F2) := fun _ hx => csInf_le hF2_bdd hx
        calc limsup (fun n => scaledLog n (μ (X n ⁻¹' F2))) atTop
            ≤ limsup (fun n => scaledLog n (μ (X n ⁻¹' Ici (sInf F2)))) atTop :=
              limsup_le_limsup (Eventually.of_forall fun n =>
                scaledLog_mono (measure_mono (preimage_mono hsub)) prob_le_one)
                (by isBoundedDefault) (by isBoundedDefault)
          _ ≤ -I (sInf F2) := hhigh (sInf F2) hv_gt
          _ ≤ -sInf (I '' F) := EReal.neg_le_neg_iff.2 (sInf_le ⟨sInf F2, hv_mem.1, rfl⟩)
      · rw [Set.not_nonempty_iff_eq_empty.1 h2]
        have heq : (fun n => scaledLog n (μ (X n ⁻¹' ∅))) = fun _ => ⊥ := by
          ext n; simp [scaledLog]
        rw [heq, limsup_const]
        exact bot_le
    have hpre : ∀ n, X n ⁻¹' F = X n ⁻¹' F1 ∪ X n ⁻¹' F2 := fun n => by
      rw [← preimage_union, ← hF_eq]
    simp_rw [hpre]
    exact (limsup_scaledLog_union _ _).trans (max_le hF1_bound hF2_bound)

lemma ldp_lower_of_balls {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {I : ℝ → EReal}
    (hnonpos : ∀ x ≤ 0, I x = ⊤)
    (hball : ∀ x > 0, ∀ a b : ℝ, a < x → x < b →
      -I x ≤ liminf (fun n => scaledLog n (μ (X n ⁻¹' Ioo a b))) atTop) :
    ∀ G : Set ℝ, IsOpen G →
      -sInf (I '' G) ≤ liminf (fun n => scaledLog n (μ (X n ⁻¹' G))) atTop := by
  intro G hG
  rw [← EReal.neg_le_neg_iff, neg_neg]
  refine le_sInf ?_
  rintro _ ⟨x, hxG, rfl⟩
  rw [← EReal.neg_le_neg_iff, neg_neg]
  by_cases hx0 : 0 < x
  · rcases Metric.isOpen_iff.1 hG x hxG with ⟨δ, hδ, hsub⟩
    have hIoo : Ioo (x - δ) (x + δ) ⊆ G := by
      intro y hy
      refine hsub ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    calc -I x
        ≤ liminf (fun n => scaledLog n (μ (X n ⁻¹' Ioo (x - δ) (x + δ)))) atTop :=
          hball x hx0 (x - δ) (x + δ) (by linarith) (by linarith)
      _ ≤ liminf (fun n => scaledLog n (μ (X n ⁻¹' G))) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n =>
            scaledLog_mono (measure_mono (preimage_mono hIoo)) prob_le_one)
            (by isBoundedDefault) (by isBoundedDefault)
  · rw [hnonpos x (not_lt.1 hx0)]
    simp

lemma ae_tendsto_of_exp_tails {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {c : ℝ}
    (hexp : ∀ ε > 0, ∃ r > 0, ∀ᶠ n : ℕ in atTop,
      μ {ω | ε ≤ |X n ω - c|} ≤ ENNReal.ofReal (Real.exp (-r * n))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (nhds c) := by
  have hk : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |X n ω - c| < ((k : ℝ) + 1)⁻¹ := by
    intro k
    have hε : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    rcases hexp _ hε with ⟨r, hr, hev⟩
    rcases eventually_atTop.1 hev with ⟨N, hN⟩
    have hsum : ∑' n : ℕ, μ {ω | ((k : ℝ) + 1)⁻¹ ≤ |X n ω - c|} ≠ ⊤ := by
      have hsumm_geom : Summable (fun n : ℕ => (Real.exp (-r)) ^ n) :=
        summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.2 (by linarith))
      have hle_all : ∀ n : ℕ, μ {ω | ((k : ℝ) + 1)⁻¹ ≤ |X n ω - c|} ≤
          (if n < N then (1 : ℝ≥0∞) else 0) + ENNReal.ofReal ((Real.exp (-r)) ^ n) := by
        intro n
        by_cases hn : n < N
        · simp only [if_pos hn]
          exact prob_le_one.trans (le_self_add)
        · simp only [if_neg hn, zero_add]
          have h1 := hN n (not_lt.1 hn)
          rwa [← Real.exp_nat_mul, mul_comm (n : ℝ) (-r)]
      have htsum_le := ENNReal.tsum_le_tsum hle_all
      rw [ENNReal.tsum_add] at htsum_le
      refine ne_of_lt (lt_of_le_of_lt htsum_le (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
      · have hfin : (∑' n : ℕ, if n < N then (1 : ℝ≥0∞) else 0) =
            ∑ n ∈ Finset.range N, (1 : ℝ≥0∞) := by
          rw [tsum_eq_sum (s := Finset.range N)]
          · refine Finset.sum_congr rfl fun n hn => by simp [Finset.mem_range.1 hn]
          · intro n hn; simp [Finset.mem_range.not.1 hn]
        rw [hfin]
        simp
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => pow_nonneg (Real.exp_nonneg _) _) hsumm_geom]
        exact ENNReal.ofReal_lt_top
    have hbc := MeasureTheory.measure_limsup_atTop_eq_zero hsum
    have hae : ∀ᵐ ω ∂μ, ω ∉ limsup (fun n => {ω | ((k : ℝ) + 1)⁻¹ ≤ |X n ω - c|}) atTop := by
      rw [ae_iff]
      simpa using hbc
    filter_upwards [hae] with ω hω
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
    exact hω.mono fun n hn => not_le.1 hn
  filter_upwards [ae_all_iff.2 hk] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hkε⟩ := exists_nat_one_div_lt hε
  have hev := hω k
  rcases eventually_atTop.1 hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h1 := hN n hn
  rw [one_div] at hkε
  exact lt_trans h1 hkε

end LDPHelpers

/-! ## Section 5: The Case `d = 1` -/

section CaseDEqOne

lemma rootedTrees_one (n : ℕ) : rootedTrees 1 n = {spineTree Nat.zero_lt_one n} := by
  ext T
  simp only [mem_rootedTrees, Finset.mem_singleton]
  constructor
  · rintro ⟨hcard, hroot⟩
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_spineTree, hcard])
    intro e he
    have hlen_le : e.val.length ≤ n := hcard ▸ rooted_length_le_card hroot he
    have hlen_pos : 0 < e.val.length := List.length_pos_of_ne_nil e.property
    refine Finset.mem_image.2 ⟨e.val.length - 1, Finset.mem_range.2 (by omega), ?_⟩
    apply Subtype.ext
    have hrep : ∀ l : List (Fin 1), l = List.replicate l.length (0 : Fin 1) := by
      intro l
      induction l with
      | nil => rfl
      | cons a rest ih =>
        have ha : a = 0 := Subsingleton.elim _ _
        rw [ha, List.length_cons, List.replicate_succ, ← ih]
    simpa [spineEdge, Nat.sub_add_cancel hlen_pos] using (hrep e.val).symm
  · rintro rfl
    exact ⟨card_spineTree Nat.zero_lt_one n, rooted_spineTree Nat.zero_lt_one n⟩

lemma minWeight_one_eq_sum {Ω : Type*} (weight : Edge 1 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    minWeight Nat.zero_lt_one weight n ω =
      ∑ k ∈ Finset.range n, weight (spineEdge Nat.zero_lt_one k) ω := by
  simp only [minWeight, rootedTrees_one, Finset.inf'_singleton, spineTree,
    Finset.sum_image (fun _ _ _ _ h => spineEdge_injective Nat.zero_lt_one h)]

lemma integrable_exp_mul_sum_iid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℕ → Ω → ℝ} {r t : ℝ}
    (hr : 0 < r) (ht : t < r)
    (h_indep : iIndepFun W μ)
    (h_dist : ∀ k, Measurable (W k) ∧ Measure.map (W k) μ = expMeasure r) (n : ℕ) :
    Integrable (fun ω => Real.exp (t * ∑ k ∈ Finset.range n, W k ω)) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : (fun ω => Real.exp (t * ∑ k ∈ Finset.range (n + 1), W k ω)) =
        (fun ω => Real.exp (t * ∑ k ∈ Finset.range n, W k ω)) *
        (fun ω => Real.exp (t * W n ω)) := by
      ext ω
      simp [Finset.sum_range_succ, mul_add, Real.exp_add]
    rw [heq]
    have hdisj : Disjoint (Finset.range n) {n} := by simp
    have hind_fin := h_indep.indepFun_finset (Finset.range n) {n} hdisj (fun k => (h_dist k).1)
    have hf1 : Measurable (fun f : (Finset.range n) → ℝ => Real.exp (t * ∑ k : Finset.range n, f k)) :=
      (measurable_const.mul (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)).exp
    have hf2 : Measurable (fun f : ({n} : Finset ℕ) → ℝ => Real.exp (t * f ⟨n, Finset.mem_singleton_self n⟩)) :=
      (measurable_const.mul (measurable_pi_apply _)).exp
    have hind : IndepFun (fun ω => Real.exp (t * ∑ k ∈ Finset.range n, W k ω))
        (fun ω => Real.exp (t * W n ω)) μ := by
      have hcomp := hind_fin.comp hf1 hf2
      have h1 : (fun ω => Real.exp (t * ∑ k ∈ Finset.range n, W k ω)) =
          (fun f : (Finset.range n) → ℝ => Real.exp (t * ∑ k : Finset.range n, f k)) ∘
            (fun a (i : Finset.range n) => W i.1 a) := by
        ext ω
        simp only [Function.comp_apply, Finset.univ_eq_attach]
        congr 2
        exact (Finset.sum_attach (Finset.range n) (fun k => W k ω)).symm
      have h2 : (fun ω => Real.exp (t * W n ω)) =
          (fun f : ({n} : Finset ℕ) → ℝ => Real.exp (t * f ⟨n, Finset.mem_singleton_self n⟩)) ∘
            (fun a (i : ({n} : Finset ℕ)) => W i.1 a) := rfl
      rw [h1, h2]
      exact hcomp
    have hint_n := map_exp_integrable_exp_mul hr ht (h_dist n).1 (h_dist n).2
    exact hind.integrable_mul ih hint_n

lemma mgf_sum_iid_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℕ → Ω → ℝ} {r t : ℝ}
    (hr : 0 < r) (ht : t < r)
    (h_indep : iIndepFun W μ)
    (h_dist : ∀ k, Measurable (W k) ∧ Measure.map (W k) μ = expMeasure r) (n : ℕ) :
    mgf (fun ω => ∑ k ∈ Finset.range n, W k ω) μ t = (r / (r - t)) ^ n := by
  have hm := h_indep.mgf_sum (fun k => (h_dist k).1) (s := Finset.range n) (t := t)
  have heq : (fun ω => ∑ k ∈ Finset.range n, W k ω) = ∑ k ∈ Finset.range n, W k := by
    ext ω; simp
  rw [heq, hm]
  have hterm : ∀ k ∈ Finset.range n, mgf (W k) μ t = r / (r - t) := fun k _ =>
    map_exp_mgf hr ht (h_dist k).1 (h_dist k).2
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

lemma cgf_sum_iid_exp_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℕ → Ω → ℝ} {t : ℝ} (ht : t < 1)
    (h_indep : iIndepFun W μ)
    (h_dist : ∀ k, Measurable (W k) ∧ Measure.map (W k) μ = expMeasure 1) (n : ℕ) :
    cgf (fun ω => ∑ k ∈ Finset.range n, W k ω) μ t = -(n : ℝ) * Real.log (1 - t) := by
  rw [cgf, mgf_sum_iid_exp zero_lt_one ht h_indep h_dist n,
    Real.log_pow, one_div, Real.log_inv]
  ring

lemma chernoff_exp_one_arith {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.exp (-(1 - x⁻¹) * ((n : ℝ) * x)) * (1 / (1 - (1 - x⁻¹))) ^ n =
      Real.exp ((n : ℝ) * -(x - 1 - Real.log x)) := by
  have hpow : x ^ n = Real.exp ((n : ℝ) * Real.log x) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hx, mul_comm]
  rw [sub_sub_cancel, one_div, inv_inv, hpow, ← Real.exp_add]
  congr 1
  field_simp [hx.ne']
  ring

lemma case_d_eq_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (weight : Edge 1 → Ω → ℝ) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (1 : ℝ))) :
    ∃ (I : ℝ → EReal) (c : ℝ), GoodRate I ∧ LargeDeviations μ (minAverage weight) I ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => minAverage weight n ω) atTop (nhds c)) := by
  have h_dist1 : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure 1 := by
    intro e; simpa using h_dist e
  let W : ℕ → Ω → ℝ := fun k => weight (spineEdge Nat.zero_lt_one k)
  have hW_indep : iIndepFun W μ := h_indep.precomp (spineEdge_injective Nat.zero_lt_one)
  have hW_dist : ∀ k, Measurable (W k) ∧ Measure.map (W k) μ = expMeasure 1 := fun k => h_dist1 _
  let S : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ Finset.range n, W k ω
  have hX_eq : ∀ {n : ℕ}, 0 < n → ∀ ω, minAverage weight n ω = S n ω / (n : ℝ) := by
    intro n hn ω
    rw [minAverage_eq_minWeight_div Nat.zero_lt_one weight hn ω, minWeight_one_eq_sum]
  let f : ℝ → ℝ := fun x => x - 1 - Real.log x
  let I : ℝ → EReal := rateOfReal f
  refine ⟨I, 1, ?_, ?_, ?_⟩
  · -- GoodRate I
    refine goodRate_of_rateOfReal ?_ ?_ ?_ ?_
    · intro x hx
      have hlog := Real.log_le_sub_one_of_pos hx
      dsimp only [f]; linarith
    · refine (continuousOn_id.sub continuousOn_const).sub ?_
      exact Real.continuousOn_log.mono (fun x hx => ne_of_gt hx)
    · have hlog : Tendsto (fun x : ℝ => -Real.log x) (𝓝[>] (0 : ℝ)) atTop :=
        tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      have hsub : Tendsto (fun x : ℝ => x - 1) (𝓝[>] (0 : ℝ)) (𝓝 (-1 : ℝ)) := by
        have h1 : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using h1.sub (tendsto_const_nhds (x := (1 : ℝ)))
      have hadd := Tendsto.atTop_add hlog hsub
      convert hadd using 1
      ext x; dsimp only [f]; ring
    · have hdiv : Tendsto (fun x : ℝ => x / 2 - 1) atTop atTop :=
        (tendsto_id.atTop_div_const (by norm_num)).atTop_add tendsto_const_nhds
      refine tendsto_atTop_mono' atTop ?_ hdiv
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hlog : Real.log x ≤ x / 2 := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
        have h2 : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          exact le_trans (by norm_num) (Real.add_one_le_exp 1)
        rw [Real.log_div hx.ne' (by norm_num)] at h1
        linarith
      dsimp only [f]; linarith
  · -- LargeDeviations
    have hzero : ∀ n ≥ 1, μ (minAverage weight n ⁻¹' Iic 0) = 0 := by
      intro n hn
      have hae : ∀ᵐ ω ∂μ, ∀ k < n, 0 < W k ω := by
        have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ, 0 < W k ω :=
          ae_all_iff.2 fun k => map_exp_ae_pos zero_lt_one (hW_dist k).1 (hW_dist k).2
        filter_upwards [hall] with ω hω k _ using hω k
      have hpos : ∀ᵐ ω ∂μ, 0 < minAverage weight n ω := by
        filter_upwards [hae] with ω hω
        rw [hX_eq hn ω]
        have hsum : 0 < S n ω := Finset.sum_pos (fun k hk => hω k (Finset.mem_range.1 hk))
          (Finset.nonempty_range_iff.2 (by omega))
        exact div_pos hsum (Nat.cast_pos.2 hn)
      rw [ae_iff] at hpos
      have hsub : minAverage weight n ⁻¹' Iic 0 ⊆ {ω | ¬ 0 < minAverage weight n ω} := by
        intro ω hω; exact not_lt.2 hω
      exact measure_mono_null hsub hpos
    have hlow_tail : ∀ x, 0 < x → x < 1 →
        limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Iic x))) atTop ≤ -I x := by
      intro x hx0 hx1
      have hIx : -I x = ((-(f x) : ℝ) : EReal) := by simp [I, rateOfReal, hx0]
      rw [hIx]
      refine limsup_scaledLog_le_of_exp_upper (C := 1) zero_lt_one (fun _ => prob_le_one) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      have hpre : minAverage weight n ⁻¹' Iic x = {ω | S n ω ≤ n * x} := by
        ext ω
        simp only [mem_preimage, mem_Iic, mem_ofPred_eq, hX_eq hn ω, div_le_iff₀ hn_pos]
        rw [mul_comm]
      rw [hpre]
      let t : ℝ := 1 - x⁻¹
      have ht_neg : t ≤ 0 := by
        dsimp only [t]
        have : 1 ≤ x⁻¹ := (one_le_inv₀ hx0).2 hx1.le
        linarith
      have ht_lt1 : t < 1 := by
        dsimp only [t]
        have : 0 < x⁻¹ := inv_pos.2 hx0
        linarith
      have hch := measure_le_le_exp_mul_mgf (μ := μ) (X := S n) (t := t) (ε := (n : ℝ) * x)
        ht_neg (integrable_exp_mul_sum_iid zero_lt_one ht_lt1 hW_indep hW_dist n)
      rw [mgf_sum_iid_exp zero_lt_one ht_lt1 hW_indep hW_dist n] at hch
      have hrhs : Real.exp (-t * ((n : ℝ) * x)) * (1 / (1 - t)) ^ n =
          1 * Real.exp ((n : ℝ) * -(f x)) := by
        rw [one_mul]; exact chernoff_exp_one_arith hx0 n
      rw [hrhs] at hch
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal hch
    have hhigh_tail : ∀ x, 1 < x →
        limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici x))) atTop ≤ -I x := by
      intro x hx1
      have hx0 : 0 < x := by linarith
      have hIx : -I x = ((-(f x) : ℝ) : EReal) := by simp [I, rateOfReal, hx0]
      rw [hIx]
      refine limsup_scaledLog_le_of_exp_upper (C := 1) zero_lt_one (fun _ => prob_le_one) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      have hpre : minAverage weight n ⁻¹' Ici x = {ω | n * x ≤ S n ω} := by
        ext ω
        simp only [mem_preimage, mem_Ici, mem_ofPred_eq, hX_eq hn ω, le_div_iff₀ hn_pos]
        rw [mul_comm]
      rw [hpre]
      let t : ℝ := 1 - x⁻¹
      have ht_nonneg : 0 ≤ t := by
        dsimp only [t]
        have : x⁻¹ ≤ 1 := (inv_le_one₀ hx0).2 hx1.le
        linarith
      have ht_lt1 : t < 1 := by
        dsimp only [t]
        have : 0 < x⁻¹ := inv_pos.2 hx0
        linarith
      have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := S n) (t := t) (ε := (n : ℝ) * x)
        ht_nonneg (integrable_exp_mul_sum_iid zero_lt_one ht_lt1 hW_indep hW_dist n)
      rw [mgf_sum_iid_exp zero_lt_one ht_lt1 hW_indep hW_dist n] at hch
      have hrhs : Real.exp (-t * ((n : ℝ) * x)) * (1 / (1 - t)) ^ n =
          1 * Real.exp ((n : ℝ) * -(f x)) := by
        rw [one_mul]; exact chernoff_exp_one_arith hx0 n
      rw [hrhs] at hch
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal hch
    have hballs : ∀ x > 0, ∀ a b : ℝ, a < x → x < b →
        -I x ≤ liminf (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ioo a b))) atTop := by
      intro x hx0 a b ha hb
      have hIx : -I x = ((-(f x) : ℝ) : EReal) := by simp [I, rateOfReal, hx0]
      rw [hIx]
      let t : ℝ := 1 - x⁻¹
      have ht_lt1 : t < 1 := by
        dsimp only [t]
        have : 0 < x⁻¹ := inv_pos.2 hx0
        linarith
      have h1mt : 1 - t = x⁻¹ := by dsimp only [t]; ring
      have hbound_delta : ∀ δ : ℝ, 0 < δ → x - δ > a → x + δ < b →
          ((-(f x) - |t| * δ : ℝ) : EReal) ≤
            liminf (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ioo a b))) atTop := by
        intro δ hδ hda hdb
        refine liminf_scaledLog_ge_of_exp_lower (c := 1 / 2) (by norm_num) (fun _ => prob_le_one) ?_
        filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * x ^ 2 / δ ^ 2) + 1))] with n hn
        have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
        have hn_big : 2 * x ^ 2 / δ ^ 2 < (n : ℝ) := by
          have h1 : Nat.ceil (2 * x ^ 2 / δ ^ 2) + 1 ≤ n := le_trans (le_max_right _ _) hn
          have h2 : 2 * x ^ 2 / δ ^ 2 ≤ (Nat.ceil (2 * x ^ 2 / δ ^ 2) : ℝ) := Nat.le_ceil _
          have h3 : (Nat.ceil (2 * x ^ 2 / δ ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
          linarith
        have hint_Sn : ∀ u < 1, Integrable (fun ω => Real.exp (u * S n ω)) μ := fun u hu =>
          integrable_exp_mul_sum_iid zero_lt_one hu hW_indep hW_dist n
        have hIio_sub : Iio (1 : ℝ) ⊆ integrableExpSet (S n) μ := fun u hu => hint_Sn u hu
        have ht_int : t ∈ interior (integrableExpSet (S n) μ) :=
          interior_mono hIio_sub (by simpa [isOpen_Iio.interior_eq] using ht_lt1)
        let ν : Measure Ω := μ.tilted (fun ω => t * S n ω)
        have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (hint_Sn t ht_lt1)
        have hcgf_ev : ∀ u < 1, HasDerivAt (cgf (S n) μ) ((n : ℝ) / (1 - u)) u := by
          intro u hu
          have hev : cgf (S n) μ =ᶠ[𝓝 u] fun v => -(n : ℝ) * Real.log (1 - v) := by
            filter_upwards [isOpen_Iio.mem_nhds hu] with v hv
            exact cgf_sum_iid_exp_one hv hW_indep hW_dist n
          refine HasDerivAt.congr_of_eventuallyEq ?_ hev
          have hsub : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
            simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
          have h1mu : 1 - u ≠ 0 := (sub_pos.2 hu).ne'
          refine ((hsub.log h1mu).const_mul (-(n : ℝ))).congr_deriv ?_
          field_simp [h1mu]
        have hmean : ∫ ω, S n ω ∂ν = (n : ℝ) * x := by
          rw [integral_tilted_mul_self ht_int, (hcgf_ev t ht_lt1).deriv, h1mt, div_inv_eq_mul]
        have hvar : Var[S n; ν] = (n : ℝ) * x ^ 2 := by
          rw [variance_tilted_mul ht_int, iteratedDeriv_succ, iteratedDeriv_one]
          have hd1 : deriv (cgf (S n) μ) =ᶠ[𝓝 t] fun u => (n : ℝ) / (1 - u) := by
            filter_upwards [isOpen_Iio.mem_nhds ht_lt1] with u hu
            exact (hcgf_ev u hu).deriv
          have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
          have h1mt_ne : 1 - t ≠ 0 := (sub_pos.2 ht_lt1).ne'
          have hd2 : HasDerivAt (fun u : ℝ => (n : ℝ) / (1 - u)) ((n : ℝ) / (1 - t) ^ 2) t := by
            refine ((hasDerivAt_const t (n : ℝ)).div hsub h1mt_ne).congr_deriv ?_
            ring
          rw [(hd2.congr_of_eventuallyEq hd1).deriv, h1mt, inv_pow, div_inv_eq_mul]
        let E : Set Ω := {ω | |S n ω - (n : ℝ) * x| < (n : ℝ) * δ}
        have hS_meas : Measurable (S n) := Finset.measurable_sum _ fun k _ => (hW_dist k).1
        have hE_meas : MeasurableSet E :=
          measurableSet_lt ((hS_meas.sub measurable_const).abs) measurable_const
        have hcheb := meas_ge_le_variance_div_sq (μ := ν) (X := S n)
          (memLp_tilted_mul ht_int 2) (show 0 < (n : ℝ) * δ by positivity)
        rw [hmean, hvar] at hcheb
        have hcompl_le : ν Eᶜ ≤ ENNReal.ofReal (1 / 2) := by
          have hEc : Eᶜ = {ω | (n : ℝ) * δ ≤ |S n ω - (n : ℝ) * x|} := by
            ext ω; simp [E]
          rw [hEc]
          refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
          have hsimp : (n : ℝ) * x ^ 2 / ((n : ℝ) * δ) ^ 2 = x ^ 2 / ((n : ℝ) * δ ^ 2) := by
            field_simp [hn_pos.ne', hδ.ne']
          rw [hsimp]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : 2 * x ^ 2 < (n : ℝ) * δ ^ 2 := by
            rwa [div_lt_iff₀ (by positivity)] at hn_big
          linarith
        have hνE : ENNReal.ofReal (1 / 2) ≤ ν E := by
          have h1 : ν E = 1 - ν Eᶜ := by
            rw [prob_compl_eq_one_sub hE_meas, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
          rw [h1]
          have hhalf : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
            norm_num
          rw [← hhalf]
          exact tsub_le_tsub_left hcompl_le 1
        -- Upper bound ν E in terms of μ E via tilted_mul_apply_cgf
        have hcgf_val : cgf (S n) μ t = (n : ℝ) * Real.log x := by
          rw [cgf_sum_iid_exp_one ht_lt1 hW_indep hW_dist n, h1mt, Real.log_inv]
          ring
        let M : ℝ := (n : ℝ) * (f x + |t| * δ)
        have hνE_le : ν E ≤ ENNReal.ofReal (Real.exp M) * μ E := by
          rw [tilted_mul_apply_cgf' hE_meas (hint_Sn t ht_lt1)]
          calc ∫⁻ ω in E, ENNReal.ofReal (Real.exp (t * S n ω - cgf (S n) μ t)) ∂μ
              ≤ ∫⁻ _ω in E, ENNReal.ofReal (Real.exp M) ∂μ := by
                refine setLIntegral_mono' hE_meas fun ω hω => ?_
                refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
                rw [hcgf_val]
                have hdiff : t * S n ω - t * ((n : ℝ) * x) ≤ |t| * ((n : ℝ) * δ) := by
                  calc t * S n ω - t * ((n : ℝ) * x)
                      = t * (S n ω - (n : ℝ) * x) := by ring
                    _ ≤ |t * (S n ω - (n : ℝ) * x)| := le_abs_self _
                    _ = |t| * |S n ω - (n : ℝ) * x| := abs_mul _ _
                    _ ≤ |t| * ((n : ℝ) * δ) :=
                        mul_le_mul_of_nonneg_left hω.le (abs_nonneg t)
                have htx : t * ((n : ℝ) * x) = (n : ℝ) * (x - 1) := by
                  dsimp only [t]; field_simp [hx0.ne']
                dsimp only [M, f]
                linarith
            _ = ENNReal.ofReal (Real.exp M) * μ E := by
                rw [setLIntegral_const]
        have hE_sub : E ⊆ minAverage weight n ⁻¹' Ioo a b := by
          intro ω hω
          change |S n ω - (n : ℝ) * x| < (n : ℝ) * δ at hω
          simp only [mem_preimage, mem_Ioo, hX_eq hn1 ω]
          have h1 : |S n ω / (n : ℝ) - x| < δ := by
            have heq : S n ω / (n : ℝ) - x = (S n ω - (n : ℝ) * x) / (n : ℝ) := by
              field_simp [hn_pos.ne']
            rw [heq, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
            simpa [mul_comm] using hω
          rw [abs_lt] at h1
          constructor <;> linarith
        have hμE : ENNReal.ofReal (1 / 2 * Real.exp ((n : ℝ) * (-(f x) - |t| * δ))) ≤ μ E := by
          have h1 := hνE.trans hνE_le
          have hmul : ENNReal.ofReal (Real.exp (-M)) * ENNReal.ofReal (1 / 2) ≤
              ENNReal.ofReal (Real.exp (-M)) * (ENNReal.ofReal (Real.exp M) * μ E) := by
            gcongr
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
            ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hmul
          convert hmul using 2
          rw [mul_comm]
          congr 2
          dsimp only [M]; ring
        exact hμE.trans (measure_mono hE_sub)
      -- Let δ → 0⁺
      set L := liminf (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ioo a b))) atTop
      have hmin_pos : 0 < min (x - a) (b - x) / 2 := by
        have h1 : 0 < x - a := by linarith
        have h2 : 0 < b - x := by linarith
        positivity
      cases hL : L using EReal.rec with
      | top => exact le_top
      | bot =>
        have h1 := hbound_delta (min (x - a) (b - x) / 2) hmin_pos
          (by linarith [min_le_left (x - a) (b - x)])
          (by linarith [min_le_right (x - a) (b - x)])
        rw [hL] at h1
        exact (not_le_of_gt (EReal.bot_lt_coe _) h1).elim
      | coe s =>
        rw [EReal.coe_le_coe_iff]
        refine le_of_forall_pos_le_add fun ε hε => ?_
        let δ := min (min (x - a) (b - x) / 2) (ε / (|t| + 1))
        have hδ : 0 < δ := lt_min hmin_pos (by positivity)
        have h1 := hbound_delta δ hδ
          (by linarith [min_le_left (min (x - a) (b - x) / 2) (ε / (|t| + 1)),
            min_le_left (x - a) (b - x)])
          (by linarith [min_le_left (min (x - a) (b - x) / 2) (ε / (|t| + 1)),
            min_le_right (x - a) (b - x)])
        rw [hL, EReal.coe_le_coe_iff] at h1
        have htd : |t| * δ ≤ ε := by
          have hδ2 : δ ≤ ε / (|t| + 1) := min_le_right _ _
          have hpos : 0 < |t| + 1 := by positivity
          calc |t| * δ ≤ |t| * (ε / (|t| + 1)) := mul_le_mul_of_nonneg_left hδ2 (abs_nonneg t)
            _ ≤ (|t| + 1) * (ε / (|t| + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = ε := mul_div_cancel₀ ε hpos.ne'
        linarith
    refine ⟨ldp_lower_of_balls (fun x hx => by simp [I, rateOfReal, not_lt.2 hx]) hballs,
      ldp_upper_of_tails zero_lt_one (by simp [I, rateOfReal, f]) hzero hlow_tail hhigh_tail⟩
  · -- Almost sure convergence to 1
    refine ae_tendsto_of_exp_tails fun ε hε => ?_
    let x₁ := max (1 / 2) (1 - ε)
    have hx₁_pos : 0 < x₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hx₁_lt1 : x₁ < 1 := max_lt (by norm_num) (by linarith)
    let x₂ := 1 + ε
    have hx₂_gt1 : 1 < x₂ := by linarith
    have hf1_pos : 0 < f x₁ := by
      dsimp only [f]
      have := Real.log_lt_sub_one_of_pos hx₁_pos hx₁_lt1.ne
      linarith
    have hf2_pos : 0 < f x₂ := by
      dsimp only [f]
      have := Real.log_lt_sub_one_of_pos (by linarith : 0 < x₂) hx₂_gt1.ne'
      linarith
    let r : ℝ := min (f x₁) (f x₂) / 2
    have hr : 0 < r := by positivity
    refine ⟨r, hr, ?_⟩
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (Real.log 2 / r) + 1))] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
    have hsub : {ω | ε ≤ |minAverage weight n ω - 1|} ⊆
        {ω | S n ω ≤ (n : ℝ) * x₁} ∪ {ω | (n : ℝ) * x₂ ≤ S n ω} := by
      intro ω hω
      simp only [mem_ofPred_eq, mem_union, hX_eq hn1 ω] at hω ⊢
      rcases le_abs.1 hω with h | h
      · right
        have : x₂ ≤ S n ω / (n : ℝ) := by dsimp only [x₂]; linarith
        rwa [le_div_iff₀ hn_pos, mul_comm] at this
      · left
        have hle : S n ω / (n : ℝ) ≤ 1 - ε := by linarith
        have : S n ω / (n : ℝ) ≤ x₁ := hle.trans (le_max_right _ _)
        rwa [div_le_iff₀ hn_pos, mul_comm] at this
    have hch1 : μ {ω | S n ω ≤ (n : ℝ) * x₁} ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * f x₁))) := by
      let t := 1 - x₁⁻¹
      have ht_neg : t ≤ 0 := by
        dsimp only [t]; have : 1 ≤ x₁⁻¹ := (one_le_inv₀ hx₁_pos).2 hx₁_lt1.le; linarith
      have ht_lt1 : t < 1 := by
        dsimp only [t]; have : 0 < x₁⁻¹ := inv_pos.2 hx₁_pos; linarith
      have hch := measure_le_le_exp_mul_mgf (μ := μ) (X := S n) (t := t) (ε := (n : ℝ) * x₁)
        ht_neg (integrable_exp_mul_sum_iid zero_lt_one ht_lt1 hW_indep hW_dist n)
      rw [mgf_sum_iid_exp zero_lt_one ht_lt1 hW_indep hW_dist n] at hch
      have hrhs : Real.exp (-t * ((n : ℝ) * x₁)) * (1 / (1 - t)) ^ n =
          Real.exp (-((n : ℝ) * f x₁)) := by
        have h := chernoff_exp_one_arith hx₁_pos n
        rw [mul_neg] at h
        exact h
      rw [hrhs] at hch
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal hch
    have hch2 : μ {ω | (n : ℝ) * x₂ ≤ S n ω} ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * f x₂))) := by
      let t := 1 - x₂⁻¹
      have ht_nonneg : 0 ≤ t := by
        dsimp only [t]; have : x₂⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).2 hx₂_gt1.le; linarith
      have ht_lt1 : t < 1 := by
        dsimp only [t]; have : 0 < x₂⁻¹ := inv_pos.2 (by linarith); linarith
      have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := S n) (t := t) (ε := (n : ℝ) * x₂)
        ht_nonneg (integrable_exp_mul_sum_iid zero_lt_one ht_lt1 hW_indep hW_dist n)
      rw [mgf_sum_iid_exp zero_lt_one ht_lt1 hW_indep hW_dist n] at hch
      have hrhs : Real.exp (-t * ((n : ℝ) * x₂)) * (1 / (1 - t)) ^ n =
          Real.exp (-((n : ℝ) * f x₂)) := by
        have h := chernoff_exp_one_arith (by linarith : 0 < x₂) n
        rw [mul_neg] at h
        exact h
      rw [hrhs] at hch
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal hch
    have h2r : ∀ y, 2 * r ≤ y → Real.exp (-((n : ℝ) * y)) ≤ Real.exp (-2 * r * (n : ℝ)) := by
      intro y hy
      exact Real.exp_le_exp.2 (by nlinarith)
    have h1 : Real.exp (-((n : ℝ) * f x₁)) ≤ Real.exp (-2 * r * (n : ℝ)) :=
      h2r _ (by dsimp only [r]; linarith [min_le_left (f x₁) (f x₂)])
    have h2 : Real.exp (-((n : ℝ) * f x₂)) ≤ Real.exp (-2 * r * (n : ℝ)) :=
      h2r _ (by dsimp only [r]; linarith [min_le_right (f x₁) (f x₂)])
    have hn_log : Real.log 2 ≤ r * (n : ℝ) := by
      have h1 : Nat.ceil (Real.log 2 / r) + 1 ≤ n := le_trans (le_max_right _ _) hn
      have h2 : Real.log 2 / r ≤ (Nat.ceil (Real.log 2 / r) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (Real.log 2 / r) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      have : Real.log 2 / r ≤ (n : ℝ) := by linarith
      rwa [div_le_iff₀ hr, mul_comm] at this
    calc μ {ω | ε ≤ |minAverage weight n ω - 1|}
        ≤ μ ({ω | S n ω ≤ (n : ℝ) * x₁} ∪ {ω | (n : ℝ) * x₂ ≤ S n ω}) := measure_mono hsub
      _ ≤ μ {ω | S n ω ≤ (n : ℝ) * x₁} + μ {ω | (n : ℝ) * x₂ ≤ S n ω} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * f x₁))) +
            ENNReal.ofReal (Real.exp (-((n : ℝ) * f x₂))) := add_le_add hch1 hch2
      _ ≤ ENNReal.ofReal (Real.exp (-2 * r * (n : ℝ))) +
            ENNReal.ofReal (Real.exp (-2 * r * (n : ℝ))) :=
          add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
      _ = ENNReal.ofReal (2 * Real.exp (-2 * r * (n : ℝ))) := by
          rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-r * (n : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc 2 * Real.exp (-2 * r * (n : ℝ))
              = Real.exp (Real.log 2) * Real.exp (-2 * r * (n : ℝ)) := by
                rw [Real.exp_log (by norm_num)]
            _ = Real.exp (Real.log 2 + (-2 * r * (n : ℝ))) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (-r * (n : ℝ)) := Real.exp_le_exp.2 (by linarith)

end CaseDEqOne

/-! ## Section 6: The Case `d ≥ 2` -/

section CaseDGeTwo

/-! ### Part 6A: Elementary Analysis Helpers (Layer-Cake, Midpoint-Convexity, Continuity) -/

lemma lintegral_exp_mul_eq_layerCake {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (hX0 : 0 ≤ᵐ[μ] X)
    {θ : ℝ} (hθ : 0 < θ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X ω)) ∂μ =
      1 + ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (θ * Real.exp (θ * t)) * μ {ω | t ≤ X ω} := by
  have hpoint : ∀ x : ℝ, 0 ≤ x →
      ENNReal.ofReal (Real.exp (θ * x)) =
        1 + ∫⁻ t in Ioi (0 : ℝ),
          if t ≤ x then ENNReal.ofReal (θ * Real.exp (θ * t)) else 0 := by
    intro x hx
    have hsplit : (∫⁻ t in Ioi (0 : ℝ),
        if t ≤ x then ENNReal.ofReal (θ * Real.exp (θ * t)) else 0) =
        ∫⁻ t in Ioc (0 : ℝ) x, ENNReal.ofReal (θ * Real.exp (θ * t)) := by
      have hind : (fun t : ℝ => if t ≤ x then ENNReal.ofReal (θ * Real.exp (θ * t)) else 0) =
          (Iic x).indicator (fun t : ℝ => ENNReal.ofReal (θ * Real.exp (θ * t))) := by
        ext t; simp [Set.indicator]
      rw [hind, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, Ioi_inter_Iic]
    rw [hsplit]
    have hcont : Continuous (fun t : ℝ => θ * Real.exp (θ * t)) := by fun_prop
    have hint : IntegrableOn (fun t : ℝ => θ * Real.exp (θ * t)) (Ioc 0 x) volume :=
      hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
    have hftc : ∫ t in Ioc (0 : ℝ) x, θ * Real.exp (θ * t) = Real.exp (θ * x) - 1 := by
      have h1 : ∫ t in (0 : ℝ)..x, θ * Real.exp (θ * t) = Real.exp (θ * x) - Real.exp (θ * 0) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t => Real.exp (θ * t)) (fun t _ => ?_) (hcont.intervalIntegrable 0 x)
        have hd := ((hasDerivAt_id t).const_mul θ).exp
        simpa [mul_comm] using hd
      rw [intervalIntegral.integral_of_le hx] at h1
      simpa using h1
    rw [hftc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by
      have : 1 ≤ Real.exp (θ * x) := Real.one_le_exp (mul_nonneg hθ.le hx)
      linarith)]
    congr 1; ring
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X ω)) ∂μ =
      ∫⁻ ω, (1 + ∫⁻ t in Ioi (0 : ℝ),
        if t ≤ X ω then ENNReal.ofReal (θ * Real.exp (θ * t)) else 0) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hX0] with ω hω
    exact hpoint (X ω) hω
  rw [h1, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  congr 1
  have hmeas_prod : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) =>
      if t ≤ X ω then ENNReal.ofReal (θ * Real.exp (θ * t)) else 0) := by
    have hset : MeasurableSet {p : Ω × ℝ | p.2 ≤ X p.1} :=
      measurableSet_le measurable_snd (hX.comp measurable_fst)
    exact Measurable.ite hset ((measurable_const.mul ((measurable_const.mul measurable_snd).exp)).ennreal_ofReal)
      measurable_const
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hset_t : MeasurableSet {ω : Ω | t ≤ X ω} := measurableSet_le measurable_const hX
  have hind : (fun ω : Ω => if t ≤ X ω then ENNReal.ofReal (θ * Real.exp (θ * t)) else 0) =
      ({ω : Ω | t ≤ X ω}).indicator (fun _ => ENNReal.ofReal (θ * Real.exp (θ * t))) := by
    ext ω; simp [Set.indicator]
  rw [hind, lintegral_indicator hset_t, setLIntegral_const]

lemma convexOn_of_antitone_midpoint {f : ℝ → ℝ}
    (hanti : AntitoneOn f (Ioi 0))
    (hmid : ∀ x > 0, ∀ y > 0, f ((x + y) / 2) ≤ (f x + f y) / 2) :
    ConvexOn ℝ (Ioi 0) f := by
  have hdyadic : ∀ n : ℕ, ∀ k : ℕ, k ≤ 2 ^ n → ∀ x > 0, ∀ y > 0,
      f ((1 - (k : ℝ) / (2 : ℝ) ^ n) * x + ((k : ℝ) / (2 : ℝ) ^ n) * y) ≤
        (1 - (k : ℝ) / (2 : ℝ) ^ n) * f x + ((k : ℝ) / (2 : ℝ) ^ n) * f y := by
    intro n
    induction n with
    | zero =>
      intro k hk x _ y _
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl <;> simp
    | succ n ih =>
      intro k hk x hx y hy
      by_cases heven : k % 2 = 0
      · have h2k : 2 * (k / 2) = k := by omega
        have hdiv : (k : ℝ) / (2 : ℝ) ^ (n + 1) = ((k / 2 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
          have hkcast : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast h2k.symm
          rw [hkcast, pow_succ']
          field_simp
        rw [hdiv]
        exact ih (k / 2) (by omega) x hx y hy
      · have hodd : k = 2 * (k / 2) + 1 := by omega
        have hk1 : k / 2 ≤ 2 ^ n := by omega
        have hk2 : k / 2 + 1 ≤ 2 ^ n := by omega
        let t1 : ℝ := ((k / 2 : ℕ) : ℝ) / (2 : ℝ) ^ n
        let t2 : ℝ := (((k / 2 + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ n
        have ht1_nn : 0 ≤ t1 := by positivity
        have ht1_le : t1 ≤ 1 := by
          dsimp only [t1]; rw [div_le_one (by positivity)]; exact_mod_cast hk1
        have ht2_nn : 0 ≤ t2 := by positivity
        have ht2_le : t2 ≤ 1 := by
          dsimp only [t2]; rw [div_le_one (by positivity)]; exact_mod_cast hk2
        let p1 : ℝ := (1 - t1) * x + t1 * y
        let p2 : ℝ := (1 - t2) * x + t2 * y
        have hp1 : 0 < p1 := by
          have : 0 < (1 - t1) * x + t1 * y := by
            by_cases ht10 : t1 = 0
            · simp [ht10, hx]
            · have : 0 < t1 := lt_of_le_of_ne ht1_nn (Ne.symm ht10)
              have : 0 ≤ (1 - t1) * x := mul_nonneg (by linarith) hx.le
              nlinarith
          exact this
        have hp2 : 0 < p2 := by
          have : 0 < t2 := by dsimp only [t2]; positivity
          have : 0 ≤ (1 - t2) * x := mul_nonneg (by linarith) hx.le
          nlinarith
        have havg : (k : ℝ) / (2 : ℝ) ^ (n + 1) = (t1 + t2) / 2 := by
          have hkcast : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hodd
          dsimp only [t1, t2]
          rw [hkcast, Nat.cast_add, Nat.cast_one, pow_succ']
          field_simp
          ring
        have hpt : (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * x + ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * y =
            (p1 + p2) / 2 := by
          rw [havg]; dsimp only [p1, p2]; ring
        rw [hpt]
        have h1 := ih (k / 2) hk1 x hx y hy
        have h2 := ih (k / 2 + 1) hk2 x hx y hy
        have h3 := hmid p1 hp1 p2 hp2
        have hrhs : (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * f x + ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * f y =
            (((1 - t1) * f x + t1 * f y) + ((1 - t2) * f x + t2 * f y)) / 2 := by
          rw [havg]; ring
        rw [hrhs]
        linarith
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  suffices hmain : ∀ u > 0, ∀ v > 0, u ≤ v → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      f ((1 - t) * u + t * v) ≤ (1 - t) * f u + t * f v by
    rcases le_total x y with hxy | hyx
    · have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      simpa [smul_eq_mul] using hmain x hx0 y hy0 hxy b hb (by linarith)
    · have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      have h1 := hmain y hy0 x hx0 hyx a ha (by linarith)
      simpa [smul_eq_mul, add_comm] using h1
  intro u hu v hv huv t ht0 ht1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hC : 0 ≤ f u - f v := sub_nonneg.2 (hanti hu hv huv)
  obtain ⟨n, hn⟩ := exists_nat_gt ((f u - f v + 1) / ε)
  have h2n_gt : (f u - f v + 1) / ε < (2 : ℝ) ^ n :=
    lt_trans hn (by exact_mod_cast Nat.lt_two_pow_self)
  let k : ℕ := Nat.floor (t * (2 : ℝ) ^ n)
  have hk_le : k ≤ 2 ^ n := by
    have h1 : (k : ℝ) ≤ t * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
    have h2 : t * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right ht1 (by positivity)
    have h3 : (k : ℝ) ≤ (2 : ℝ) ^ n := h1.trans (by simpa using h2)
    exact_mod_cast h3
  let r : ℝ := (k : ℝ) / (2 : ℝ) ^ n
  have hr_le_t : r ≤ t := by
    dsimp only [r]; rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
  have ht_sub_r : t - r ≤ 1 / (2 : ℝ) ^ n := by
    have h1 : t * (2 : ℝ) ^ n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    dsimp only [r]
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
    linarith
  have hr_nn : 0 ≤ r := by positivity
  have hpt_pos : 0 < (1 - r) * u + r * v := by
    have : 0 ≤ r * v := mul_nonneg hr_nn hv.le
    have : (1 - r) * u + r * v ≥ u := by nlinarith
    linarith
  have hpt_le : (1 - r) * u + r * v ≤ (1 - t) * u + t * v := by nlinarith
  have hanti_step : f ((1 - t) * u + t * v) ≤ f ((1 - r) * u + r * v) :=
    hanti hpt_pos (lt_of_lt_of_le hpt_pos hpt_le) hpt_le
  have hdy := hdyadic n k hk_le u hu v hv
  have herr : (t - r) * (f u - f v) ≤ ε := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h1 : (f u - f v + 1) / (2 : ℝ) ^ n < ε := by
      rw [div_lt_iff₀ h2pos]
      have := (div_lt_iff₀ hε).1 h2n_gt
      linarith
    calc (t - r) * (f u - f v)
        ≤ (1 / (2 : ℝ) ^ n) * (f u - f v) := mul_le_mul_of_nonneg_right ht_sub_r hC
      _ = (f u - f v) / (2 : ℝ) ^ n := by ring
      _ ≤ (f u - f v + 1) / (2 : ℝ) ^ n := by gcongr; linarith
      _ ≤ ε := h1.le
  calc f ((1 - t) * u + t * v)
      ≤ f ((1 - r) * u + r * v) := hanti_step
    _ ≤ (1 - r) * f u + r * f v := hdy
    _ = (1 - t) * f u + t * f v + (t - r) * (f u - f v) := by ring
    _ ≤ (1 - t) * f u + t * f v + ε := by linarith

lemma continuousOn_of_convexOn_Ioi {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Ioi 0) f) :
    ContinuousOn f (Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := hx
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let a := x / 2
  let b := 2 * x
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  let L := (|f b - f x| + |f x - f a|) / (x / 2) + 1
  have hL : 0 < L := by positivity
  refine ⟨min (x / 2) (ε / L), lt_min (by positivity) (by positivity), fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy_lt : |y - x| < x / 2 := lt_of_lt_of_le hy (min_le_left _ _)
  have hy_eps : |y - x| < ε / L := lt_of_lt_of_le hy (min_le_right _ _)
  have hya : a < y := by dsimp only [a]; linarith [(abs_lt.1 hy_lt).1]
  have hyb : y < b := by dsimp only [b]; linarith [(abs_lt.1 hy_lt).2]
  have hy0 : 0 < y := lt_trans ha hya
  have hlip : |f y - f x| ≤ L * |y - x| := by
    rcases le_total x y with hxy | hyx
    · have ht0 : 0 ≤ (y - x) / (b - x) := div_nonneg (by linarith) (by dsimp only [b]; linarith)
      have ht1 : (y - x) / (b - x) ≤ 1 := (div_le_one (by dsimp only [b]; linarith)).2 (by linarith)
      have h1 := hconv.2 hx hb (show 0 ≤ 1 - (y - x) / (b - x) by linarith) ht0 (by ring)
      have hpt1 : (1 - (y - x) / (b - x)) • x + ((y - x) / (b - x)) • b = y := by
        simp only [smul_eq_mul]; field_simp [(by dsimp only [b]; linarith : b - x ≠ 0)]; ring
      rw [hpt1] at h1
      simp only [smul_eq_mul] at h1
      have hup : f y - f x ≤ (y - x) / (b - x) * (f b - f x) := by linarith
      have hs0 : 0 ≤ (x - a) / (y - a) := div_nonneg (by dsimp only [a]; linarith) (by linarith)
      have hs1 : (x - a) / (y - a) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have h2 := hconv.2 ha hy0 (show 0 ≤ 1 - (x - a) / (y - a) by linarith) hs0 (by ring)
      have hpt2 : (1 - (x - a) / (y - a)) • a + ((x - a) / (y - a)) • y = x := by
        simp only [smul_eq_mul]; field_simp [(by linarith : y - a ≠ 0)]; ring
      rw [hpt2] at h2
      simp only [smul_eq_mul] at h2
      have hlow : (y - x) / (x - a) * (f x - f a) ≤ f y - f x := by
        have hxa : 0 < x - a := by dsimp only [a]; linarith
        have hya' : 0 < y - a := by linarith
        have hmul : (y - a) * f x ≤ (y - x) * f a + (x - a) * f y := by
          have := mul_le_mul_of_nonneg_left h2 hya'.le
          have heq1 : (y - a) * ((1 - (x - a) / (y - a)) * f a + (x - a) / (y - a) * f y) =
              (y - x) * f a + (x - a) * f y := by field_simp [hya'.ne']; ring
          linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ hxa]
        linarith
      have hbx : b - x = x := by dsimp only [b]; ring
      have hxa : x - a = x / 2 := by dsimp only [a]; ring
      rw [abs_of_nonneg (by linarith : 0 ≤ y - x), abs_le]
      constructor
      · have hbound : -(L * (y - x)) ≤ (y - x) / (x / 2) * (f x - f a) := by
          have : -(|f x - f a|) ≤ f x - f a := neg_abs_le _
          have h1' : -(|f b - f x| + |f x - f a|) ≤ f x - f a := by linarith [abs_nonneg (f b - f x)]
          have hdiv : -(|f b - f x| + |f x - f a|) / (x / 2) ≤ (f x - f a) / (x / 2) :=
            div_le_div_of_nonneg_right h1' (by positivity)
          have hmul : -L * (y - x) ≤ (f x - f a) / (x / 2) * (y - x) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            have hnd : -(|f b - f x| + |f x - f a|) / (x / 2) =
                -((|f b - f x| + |f x - f a|) / (x / 2)) := neg_div _ _
            dsimp only [L]; linarith
          have heq : (y - x) / (x / 2) * (f x - f a) = (f x - f a) / (x / 2) * (y - x) := by ring
          linarith
        rw [hxa] at hlow
        linarith
      · rw [hbx] at hup
        have h1' : f b - f x ≤ |f b - f x| + |f x - f a| := by
          linarith [le_abs_self (f b - f x), abs_nonneg (f x - f a)]
        have h2' : (y - x) / x * (f b - f x) ≤ (y - x) / (x / 2) * (|f b - f x| + |f x - f a|) := by
          have hnn : 0 ≤ |f b - f x| + |f x - f a| := by positivity
          have hle1 : (y - x) / x * (f b - f x) ≤ (y - x) / x * (|f b - f x| + |f x - f a|) :=
            mul_le_mul_of_nonneg_left h1' (div_nonneg (by linarith) hx0.le)
          have hle2 : (y - x) / x ≤ (y - x) / (x / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
          exact hle1.trans (mul_le_mul_of_nonneg_right hle2 hnn)
        have heq : (y - x) / (x / 2) * (|f b - f x| + |f x - f a|) =
            (|f b - f x| + |f x - f a|) / (x / 2) * (y - x) := by ring
        dsimp only [L]; nlinarith
    · have ht0 : 0 ≤ (x - y) / (x - a) := div_nonneg (by linarith) (by dsimp only [a]; linarith)
      have ht1 : (x - y) / (x - a) ≤ 1 := (div_le_one (by dsimp only [a]; linarith)).2 (by linarith)
      have h1 := hconv.2 hx ha (show 0 ≤ 1 - (x - y) / (x - a) by linarith) ht0 (by ring)
      have hpt1 : (1 - (x - y) / (x - a)) • x + ((x - y) / (x - a)) • a = y := by
        simp only [smul_eq_mul]; field_simp [(by dsimp only [a]; linarith : x - a ≠ 0)]; ring
      rw [hpt1] at h1
      simp only [smul_eq_mul] at h1
      have hup : f y - f x ≤ (x - y) / (x - a) * (f a - f x) := by linarith
      have hs0 : 0 ≤ (b - x) / (b - y) := div_nonneg (by dsimp only [b]; linarith) (by linarith)
      have hs1 : (b - x) / (b - y) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have h2 := hconv.2 hb hy0 (show 0 ≤ 1 - (b - x) / (b - y) by linarith) hs0 (by ring)
      have hpt2 : (1 - (b - x) / (b - y)) • b + ((b - x) / (b - y)) • y = x := by
        simp only [smul_eq_mul]; field_simp [(by linarith : b - y ≠ 0)]; ring
      rw [hpt2] at h2
      simp only [smul_eq_mul] at h2
      have hlow : (x - y) / (b - x) * (f x - f b) ≤ f y - f x := by
        have hbx' : 0 < b - x := by dsimp only [b]; linarith
        have hby' : 0 < b - y := by linarith
        have hmul : (b - y) * f x ≤ (x - y) * f b + (b - x) * f y := by
          have := mul_le_mul_of_nonneg_left h2 hby'.le
          have heq1 : (b - y) * ((1 - (b - x) / (b - y)) * f b + (b - x) / (b - y) * f y) =
              (x - y) * f b + (b - x) * f y := by field_simp [hby'.ne']; ring
          linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ hbx']
        linarith
      have hbx : b - x = x := by dsimp only [b]; ring
      have hxa : x - a = x / 2 := by dsimp only [a]; ring
      have habs : |y - x| = x - y := by rw [abs_of_nonpos (by linarith)]; ring
      rw [habs, abs_le]
      constructor
      · rw [hbx] at hlow
        have h1' : -(|f b - f x| + |f x - f a|) ≤ f x - f b := by
          have : -(f b - f x) = f x - f b := by ring
          linarith [le_abs_self (f b - f x), abs_nonneg (f x - f a)]
        have h2' : -(|f b - f x| + |f x - f a|) / (x / 2) * (x - y) ≤ (x - y) / x * (f x - f b) := by
          have hnn : 0 ≤ |f b - f x| + |f x - f a| := by positivity
          have hle1 : (x - y) / x * (-(|f b - f x| + |f x - f a|)) ≤ (x - y) / x * (f x - f b) :=
            mul_le_mul_of_nonneg_left h1' (div_nonneg (by linarith) hx0.le)
          have hle2 : (x - y) / x ≤ (x - y) / (x / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
          have hle3 : -((x - y) / (x / 2) * (|f b - f x| + |f x - f a|)) ≤
              -((x - y) / x * (|f b - f x| + |f x - f a|)) := neg_le_neg (mul_le_mul_of_nonneg_right hle2 hnn)
          have heq1 : -(|f b - f x| + |f x - f a|) / (x / 2) * (x - y) =
              -((x - y) / (x / 2) * (|f b - f x| + |f x - f a|)) := by ring
          have heq2 : (x - y) / x * (-(|f b - f x| + |f x - f a|)) =
              -((x - y) / x * (|f b - f x| + |f x - f a|)) := by ring
          linarith
        have hnd : -(|f b - f x| + |f x - f a|) / (x / 2) =
            -((|f b - f x| + |f x - f a|) / (x / 2)) := neg_div _ _
        dsimp only [L]; nlinarith
      · rw [hxa] at hup
        have h1' : f a - f x ≤ |f b - f x| + |f x - f a| := by
          have : -(f x - f a) = f a - f x := by ring
          linarith [neg_abs_le (f x - f a), abs_nonneg (f b - f x)]
        have h2' : (x - y) / (x / 2) * (f a - f x) ≤ (x - y) / (x / 2) * (|f b - f x| + |f x - f a|) :=
          mul_le_mul_of_nonneg_left h1' (div_nonneg (by linarith) (by positivity))
        have heq : (x - y) / (x / 2) * (|f b - f x| + |f x - f a|) =
            (|f b - f x| + |f x - f a|) / (x / 2) * (x - y) := by ring
        dsimp only [L]; nlinarith
  calc |f y - f x| ≤ L * |y - x| := hlip
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hy_eps hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-! ### Part 6B: Integrability, Subadditivity, Constant `c_d > 0`, and Union Bound -/

section SubadditiveLimit

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {weight : Edge d → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
lemma all_edges_ae_pos (hd : 0 < d)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) :
    ∀ᵐ ω ∂μ, ∀ e : Edge d, 0 < weight e ω := by
  have hr : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  exact ae_all_iff.2 fun e => map_exp_ae_pos hr (h_dist e).1 (h_dist e).2

omit [IsProbabilityMeasure μ] in
lemma minWeight_ae_nonneg (hd : 0 < d)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (n : ℕ) : 0 ≤ᵐ[μ] minWeight hd weight n := by
  filter_upwards [all_edges_ae_pos hd h_dist] with ω hω
  exact minWeight_nonneg_of_nonneg hd (fun e => (hω e).le) n

omit [IsProbabilityMeasure μ] in
lemma minWeight_ae_pos (hd : 0 < d)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {n : ℕ} (hn : 0 < n) : ∀ᵐ ω ∂μ, 0 < minWeight hd weight n ω := by
  filter_upwards [all_edges_ae_pos hd h_dist] with ω hω
  exact minWeight_pos_of_pos hd hω hn

omit [IsProbabilityMeasure μ] in
lemma minAverage_Iic_zero_null (hd : 0 < d)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) : μ (minAverage weight n ⁻¹' Iic 0) = 0 := by
  have hpos : ∀ᵐ ω ∂μ, 0 < minAverage weight n ω := by
    filter_upwards [minWeight_ae_pos hd h_dist hn] with ω hω
    rw [minAverage_eq_minWeight_div hd weight hn ω]
    exact div_pos hω (Nat.cast_pos.2 hn)
  rw [ae_iff] at hpos
  exact measure_mono_null (fun ω hω => not_lt.2 hω) hpos

omit [IsProbabilityMeasure μ] in
lemma minWeight_ae_mono (hd : 0 < d)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (n : ℕ) : minWeight hd weight n ≤ᵐ[μ] minWeight hd weight (n + 1) := by
  filter_upwards [all_edges_ae_pos hd h_dist] with ω hω
  exact minWeight_mono_of_nonneg hd (fun e => (hω e).le) n

omit [MeasurableSpace Ω] in
lemma minWeight_le_spine_sum (hd : 0 < d) (n : ℕ) (ω : Ω) :
    minWeight hd weight n ω ≤ ∑ k ∈ Finset.range n, weight (spineEdge hd k) ω := by
  have hle := minWeight_le_sum hd weight (spineTree_mem_rootedTrees hd n) ω
  rwa [spineTree, Finset.sum_image (fun _ _ _ _ h => spineEdge_injective hd h)] at hle

omit [IsProbabilityMeasure μ] in
lemma integrable_minWeight (hd : 0 < d)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (n : ℕ) : Integrable (minWeight hd weight n) μ := by
  have hr : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hsum_int : Integrable (fun ω => ∑ k ∈ Finset.range n, weight (spineEdge hd k) ω) μ :=
    integrable_finsetSum _ fun k _ => map_exp_integrable hr (h_dist _).1 (h_dist _).2
  refine hsum_int.mono' (measurable_minWeight hd (fun e => (h_dist e).1) n).aestronglyMeasurable ?_
  filter_upwards [minWeight_ae_nonneg hd h_dist n] with ω hω
  rw [Real.norm_of_nonneg hω]
  exact minWeight_le_spine_sum hd n ω

omit [IsProbabilityMeasure μ] in
lemma integrable_sq_minWeight_and_bound (hd : 0 < d)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (n : ℕ) :
    Integrable (fun ω => (minWeight hd weight n ω) ^ 2) μ ∧
      ∫ ω, (minWeight hd weight n ω) ^ 2 ∂μ ≤ 2 * (d : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
  have hr : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  let dom : Ω → ℝ := fun ω => (n : ℝ) * ∑ k ∈ Finset.range n, (weight (spineEdge hd k) ω) ^ 2
  have hdom_int : Integrable dom μ :=
    (integrable_finsetSum _ fun k _ => map_exp_integrable_sq hr (h_dist _).1 (h_dist _).2).const_mul _
  have hle_ae : ∀ᵐ ω ∂μ, (minWeight hd weight n ω) ^ 2 ≤ dom ω := by
    filter_upwards [minWeight_ae_nonneg hd h_dist n] with ω hω
    have hsp := minWeight_le_spine_sum (weight := weight) hd n ω
    have hsq1 : (minWeight hd weight n ω) ^ 2 ≤ (∑ k ∈ Finset.range n, weight (spineEdge hd k) ω) ^ 2 :=
      pow_le_pow_left₀ hω hsp 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range n)
      (f := fun k => weight (spineEdge hd k) ω)
    rw [Finset.card_range] at hcs
    exact hsq1.trans hcs
  have hint : Integrable (fun ω => (minWeight hd weight n ω) ^ 2) μ := by
    refine hdom_int.mono' ((measurable_minWeight hd (fun e => (h_dist e).1) n).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hle_ae] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hω
  refine ⟨hint, ?_⟩
  calc ∫ ω, (minWeight hd weight n ω) ^ 2 ∂μ
      ≤ ∫ ω, dom ω ∂μ := integral_mono_ae hint hdom_int hle_ae
    _ = (n : ℝ) * ∑ k ∈ Finset.range n, ∫ ω, (weight (spineEdge hd k) ω) ^ 2 ∂μ := by
        dsimp only [dom]
        rw [integral_const_mul, integral_finsetSum]
        intro k _; exact map_exp_integrable_sq hr (h_dist _).1 (h_dist _).2
    _ = (n : ℝ) * ∑ _k ∈ Finset.range n, (2 / (1 / (d : ℝ)) ^ 2) := by
        congr 1
        refine Finset.sum_congr rfl fun k _ => map_exp_integral_sq hr (h_dist _).1 (h_dist _).2
    _ = 2 * (d : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hdne : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
        field_simp [hdne]

lemma integrable_exp_mul_minWeight (hd : 0 < d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {t : ℝ} (ht : t < 1 / (d : ℝ)) (n : ℕ) :
    Integrable (fun ω => Real.exp (t * minWeight hd weight n ω)) μ := by
  have hr : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hm : Measurable (fun ω => Real.exp (t * minWeight hd weight n ω)) :=
    (measurable_const.mul (measurable_minWeight hd (fun e => (h_dist e).1) n)).exp
  by_cases ht0 : 0 ≤ t
  · have hW_indep : iIndepFun (fun k => weight (spineEdge hd k)) μ :=
      h_indep.precomp (spineEdge_injective hd)
    have hdom := integrable_exp_mul_sum_iid hr ht hW_indep (fun k => h_dist _) n
    refine hdom.mono' hm.aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (minWeight_le_spine_sum hd n ω) ht0)
  · push Not at ht0
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [minWeight_ae_nonneg hd h_dist n] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ht0.le hω)

omit [IsProbabilityMeasure μ] in
lemma subadditive_integral_minWeight (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) :
    Subadditive (fun n => ∫ ω, minWeight (by omega) weight n ω ∂μ + 2 * (d : ℝ)) := by
  have hd0 : 0 < d := by omega
  have hr : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  intro m n
  cases m with
  | zero =>
    simp only [zero_add, minWeight_zero, integral_zero, zero_add]
    have : (0 : ℝ) ≤ 2 * (d : ℝ) := by positivity
    linarith
  | succ m' =>
    cases n with
    | zero =>
      simp only [add_zero, minWeight_zero, integral_zero, zero_add]
      have : (0 : ℝ) ≤ 2 * (d : ℝ) := by positivity
      linarith
    | succ n' =>
      let i0 : Fin d := ⟨0, hd0⟩
      let i1 : Fin d := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by
        intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have hle_ae : minWeight hd0 weight (m' + 1 + (n' + 1)) ≤ᵐ[μ]
          fun ω => weight (rootEdge i0) ω + minWeight hd0 (shiftWeight weight [i0]) (m' + 1) ω +
            (weight (rootEdge i1) ω + minWeight hd0 (shiftWeight weight [i1]) (n' + 1) ω) := by
        have hshift0 : ∀ e, Measurable (shiftWeight weight [i0] e) ∧
            Measure.map (shiftWeight weight [i0] e) μ = expMeasure (1 / (d : ℝ)) :=
          fun e => h_dist _
        have hshift1 : ∀ e, Measurable (shiftWeight weight [i1] e) ∧
            Measure.map (shiftWeight weight [i1] e) μ = expMeasure (1 / (d : ℝ)) :=
          fun e => h_dist _
        filter_upwards [minWeight_ae_mono hd0 hshift0 m', minWeight_ae_mono hd0 hshift1 n'] with ω h0 h1
        have h2 := minWeight_add_two_le hd0 weight h01 m' n' ω
        have hidx : m' + 1 + (n' + 1) = m' + n' + 2 := by omega
        rw [hidx]
        linarith
      have hsh0_int : Integrable (minWeight hd0 (shiftWeight weight [i0]) (m' + 1)) μ :=
        integrable_minWeight hd0 (fun e => h_dist _) (m' + 1)
      have hsh1_int : Integrable (minWeight hd0 (shiftWeight weight [i1]) (n' + 1)) μ :=
        integrable_minWeight hd0 (fun e => h_dist _) (n' + 1)
      have hw0_int := map_exp_integrable hr (h_dist (rootEdge i0)).1 (h_dist (rootEdge i0)).2
      have hw1_int := map_exp_integrable hr (h_dist (rootEdge i1)).1 (h_dist (rootEdge i1)).2
      have hint_rhs : Integrable (fun ω =>
          weight (rootEdge i0) ω + minWeight hd0 (shiftWeight weight [i0]) (m' + 1) ω +
            (weight (rootEdge i1) ω + minWeight hd0 (shiftWeight weight [i1]) (n' + 1) ω)) μ :=
        (hw0_int.add hsh0_int).add (hw1_int.add hsh1_int)
      have hmono := integral_mono_ae (integrable_minWeight hd0 h_dist _) hint_rhs hle_ae
      have hadd1 := integral_add (hw0_int.add hsh0_int) (hw1_int.add hsh1_int)
      have hadd2 := integral_add hw0_int hsh0_int
      have hadd3 := integral_add hw1_int hsh1_int
      simp only [Pi.add_apply] at hadd1 hadd2 hadd3
      rw [hadd1, hadd2, hadd3] at hmono
      have hw0_val : ∫ ω, weight (rootEdge i0) ω ∂μ = (d : ℝ) := by
        rw [map_exp_integral hr (h_dist _).1 (h_dist _).2, one_div_one_div]
      have hw1_val : ∫ ω, weight (rootEdge i1) ω ∂μ = (d : ℝ) := by
        rw [map_exp_integral hr (h_dist _).1 (h_dist _).2, one_div_one_div]
      have hsh0_val : ∫ ω, minWeight hd0 (shiftWeight weight [i0]) (m' + 1) ω ∂μ =
          ∫ ω, minWeight hd0 weight (m' + 1) ω ∂μ :=
        (identDistrib_shift_minWeight hd0 h_indep h_dist [i0] (m' + 1)).integral_eq
      have hsh1_val : ∫ ω, minWeight hd0 (shiftWeight weight [i1]) (n' + 1) ω ∂μ =
          ∫ ω, minWeight hd0 weight (n' + 1) ω ∂μ :=
        (identDistrib_shift_minWeight hd0 h_indep h_dist [i1] (n' + 1)).integral_eq
      rw [hw0_val, hw1_val, hsh0_val, hsh1_val] at hmono
      linarith

lemma union_bound_lower_tail (hd : 0 < d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx0 : 0 < x) (hxd : x < (d : ℝ)) (n : ℕ) :
    μ {ω | minWeight hd weight n ω ≤ (n : ℝ) * x} ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * ((2 : ℝ) ^ d * Real.exp 1 * x / (d : ℝ)) ^ n) := by
  have hr : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hsub : {ω | minWeight hd weight n ω ≤ (n : ℝ) * x} ⊆
      ⋃ T ∈ rootedTrees d n, {ω | ∑ e ∈ T, weight e ω ≤ (n : ℝ) * x} := by
    intro ω hω
    obtain ⟨T, hT, hmin⟩ := exists_eq_minWeight hd weight n ω
    exact mem_biUnion hT (show ∑ e ∈ T, weight e ω ≤ (n : ℝ) * x by rwa [← hmin])
  have htree : ∀ T ∈ rootedTrees d n,
      μ {ω | ∑ e ∈ T, weight e ω ≤ (n : ℝ) * x} ≤
        ENNReal.ofReal ((Real.exp 1 * x / (d : ℝ)) ^ n) := by
    intro T hT
    have hcard : T.card = n := (mem_rootedTrees.1 hT).1
    let t : ℝ := 1 / (d : ℝ) - x⁻¹
    have ht_neg : t ≤ 0 := by
      dsimp only [t]
      have : 1 / (d : ℝ) ≤ x⁻¹ := by
        rw [one_div]; exact inv_anti₀ hx0 hxd.le
      linarith
    have ht_lt : t < 1 / (d : ℝ) := by
      dsimp only [t]
      have : 0 < x⁻¹ := inv_pos.2 hx0
      linarith
    have hint_sum : Integrable (fun ω => Real.exp (t * ∑ e ∈ T, weight e ω)) μ := by
      have hmeas : Measurable (fun ω => Real.exp (t * ∑ e ∈ T, weight e ω)) :=
        (measurable_const.mul (Finset.measurable_sum T fun e _ => (h_dist e).1)).exp
      refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [all_edges_ae_pos hd h_dist] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hsum_nn : 0 ≤ ∑ e ∈ T, weight e ω := Finset.sum_nonneg fun e _ => (hω e).le
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ht_neg hsum_nn)
    have hmgf : mgf (fun ω => ∑ e ∈ T, weight e ω) μ t = (x / (d : ℝ)) ^ n := by
      have hm := h_indep.mgf_sum (fun e => (h_dist e).1) (s := T) (t := t)
      have heq : (fun ω => ∑ e ∈ T, weight e ω) = ∑ e ∈ T, weight e := by ext ω; simp
      rw [heq, hm]
      have hterm : ∀ e ∈ T, mgf (weight e) μ t = x / (d : ℝ) := by
        intro e _
        rw [map_exp_mgf hr ht_lt (h_dist e).1 (h_dist e).2]
        dsimp only [t]
        rw [sub_sub_cancel, one_div, div_inv_eq_mul, mul_comm, div_eq_mul_inv]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, hcard]
    have hch := measure_le_le_exp_mul_mgf (μ := μ) (X := fun ω => ∑ e ∈ T, weight e ω)
      (t := t) (ε := (n : ℝ) * x) ht_neg hint_sum
    rw [hmgf] at hch
    have hbound : Real.exp (-t * ((n : ℝ) * x)) * (x / (d : ℝ)) ^ n ≤
        (Real.exp 1 * x / (d : ℝ)) ^ n := by
      have hexp : Real.exp (-t * ((n : ℝ) * x)) ≤ (Real.exp 1) ^ n := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have heq : -t * ((n : ℝ) * x) = (n : ℝ) * (1 - x / (d : ℝ)) := by
          dsimp only [t]; field_simp [hx0.ne', hd_pos.ne']; ring
        rw [heq]
        have h1 : 1 - x / (d : ℝ) ≤ 1 := by
          have : 0 ≤ x / (d : ℝ) := by positivity
          linarith
        nlinarith
      calc Real.exp (-t * ((n : ℝ) * x)) * (x / (d : ℝ)) ^ n
          ≤ (Real.exp 1) ^ n * (x / (d : ℝ)) ^ n :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = (Real.exp 1 * (x / (d : ℝ))) ^ n := (mul_pow _ _ n).symm
        _ = (Real.exp 1 * x / (d : ℝ)) ^ n := by congr 1; ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (hch.trans hbound)
  calc μ {ω | minWeight hd weight n ω ≤ (n : ℝ) * x}
      ≤ μ (⋃ T ∈ rootedTrees d n, {ω | ∑ e ∈ T, weight e ω ≤ (n : ℝ) * x}) := measure_mono hsub
    _ ≤ ∑ T ∈ rootedTrees d n, μ {ω | ∑ e ∈ T, weight e ω ≤ (n : ℝ) * x} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _T ∈ rootedTrees d n, ENNReal.ofReal ((Real.exp 1 * x / (d : ℝ)) ^ n) :=
        Finset.sum_le_sum htree
    _ = ((rootedTrees d n).card : ℝ≥0∞) * ENNReal.ofReal ((Real.exp 1 * x / (d : ℝ)) ^ n) := by
        simp
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (d * (n + 1))) *
          ENNReal.ofReal ((Real.exp 1 * x / (d : ℝ)) ^ n) := by
        have hc : ((rootedTrees d n).card : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ (d * (n + 1))) := by
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ?_
          exact_mod_cast card_rootedTrees_le d n
        gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ d * ((2 : ℝ) ^ d * Real.exp 1 * x / (d : ℝ)) ^ n) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow : (2 : ℝ) ^ (d * (n + 1)) = (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ n := by
          rw [mul_add, mul_one, pow_add, pow_mul, mul_comm]
        rw [hpow, mul_assoc, ← mul_pow]
        congr 2; ring

lemma limit_constant_pos (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) :
    0 < (subadditive_integral_minWeight hd h_indep h_dist).lim := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd0
  let hsub := subadditive_integral_minWeight hd h_indep h_dist
  have hbdd : BddBelow (range fun n => (∫ ω, minWeight hd0 weight n ω ∂μ + 2 * (d : ℝ)) / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hint_nn : 0 ≤ ∫ ω, minWeight hd0 weight n ω ∂μ :=
      integral_nonneg_of_ae (minWeight_ae_nonneg hd0 h_dist n)
    positivity
  have htend_a : Tendsto (fun n => (∫ ω, minWeight hd0 weight n ω ∂μ + 2 * (d : ℝ)) / (n : ℝ))
      atTop (𝓝 hsub.lim) := hsub.tendsto_lim hbdd
  have htend_c : Tendsto (fun n => (∫ ω, minWeight hd0 weight n ω ∂μ) / (n : ℝ))
      atTop (𝓝 hsub.lim) := by
    have h2 : Tendsto (fun n : ℕ => (2 * (d : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hdiff := htend_a.sub h2
    rw [sub_zero] at hdiff
    refine hdiff.congr fun n => ?_
    ring
  let x₀ : ℝ := (d : ℝ) / (2 * (2 : ℝ) ^ d * Real.exp 1)
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_lt : x₀ < (d : ℝ) := by
    dsimp only [x₀]
    rw [div_lt_iff₀ (by positivity)]
    have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hprod : (2 : ℝ) ≤ 2 * (2 : ℝ) ^ d * Real.exp 1 := by nlinarith
    nlinarith
  have hlow_ev : ∀ᶠ n : ℕ in atTop, x₀ / 2 ≤ (∫ ω, minWeight hd0 weight n ω ∂μ) / (n : ℝ) := by
    have htend0 : Tendsto (fun n : ℕ => (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul ((2 : ℝ) ^ d)
    filter_upwards [eventually_ge_atTop 1, htend0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn hsmall
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hprob := union_bound_lower_tail hd0 h_indep h_dist hx₀_pos hx₀_lt n
    have hsimp : (2 : ℝ) ^ d * Real.exp 1 * x₀ / (d : ℝ) = 1 / 2 := by
      dsimp only [x₀]
      field_simp [hd_pos.ne']
    rw [hsimp] at hprob
    have hA_meas : MeasurableSet {ω | (n : ℝ) * x₀ < minWeight hd0 weight n ω} :=
      measurableSet_lt measurable_const (measurable_minWeight hd0 (fun e => (h_dist e).1) n)
    have hcompl : {ω | minWeight hd0 weight n ω ≤ (n : ℝ) * x₀} =
        {ω | (n : ℝ) * x₀ < minWeight hd0 weight n ω}ᶜ := by ext ω; simp
    have hprob_lt : μ.real {ω | minWeight hd0 weight n ω ≤ (n : ℝ) * x₀} ≤ 1 / 2 := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
      rw [ENNReal.toReal_ofReal (by positivity)] at htr
      exact htr.trans hsmall.le
    have hprob_gt : 1 / 2 ≤ μ.real {ω | (n : ℝ) * x₀ < minWeight hd0 weight n ω} := by
      have h1 : μ.real {ω | (n : ℝ) * x₀ < minWeight hd0 weight n ω} =
          1 - μ.real {ω | minWeight hd0 weight n ω ≤ (n : ℝ) * x₀} := by
        rw [hcompl, probReal_compl_eq_one_sub hA_meas]; ring
      linarith
    have hint_ge : ((n : ℝ) * x₀) * μ.real {ω | (n : ℝ) * x₀ < minWeight hd0 weight n ω} ≤
        ∫ ω, minWeight hd0 weight n ω ∂μ := by
      let A := {ω | (n : ℝ) * x₀ < minWeight hd0 weight n ω}
      have h1 : A.indicator (fun _ => (n : ℝ) * x₀) ≤ᵐ[μ] minWeight hd0 weight n := by
        filter_upwards [minWeight_ae_nonneg hd0 h_dist n] with ω hω
        by_cases hmem : ω ∈ A
        · simp only [Set.indicator_of_mem hmem]; exact le_of_lt hmem
        · simp only [Set.indicator_of_notMem hmem]; exact hω
      have h2 := integral_mono_ae ((integrable_const _).indicator hA_meas)
        (integrable_minWeight hd0 h_dist n) h1
      rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_comm] at h2
      exact h2
    rw [le_div_iff₀ hn_pos]
    calc x₀ / 2 * (n : ℝ)
        = (n : ℝ) * x₀ * (1 / 2) := by ring
      _ ≤ (n : ℝ) * x₀ * μ.real {ω | (n : ℝ) * x₀ < minWeight hd0 weight n ω} :=
          mul_le_mul_of_nonneg_left hprob_gt (by positivity)
      _ ≤ ∫ ω, minWeight hd0 weight n ω ∂μ := hint_ge
  have hge : x₀ / 2 ≤ hsub.lim := ge_of_tendsto htend_c hlow_ev
  linarith

end SubadditiveLimit

/-! ### Part 6C: Upper Tail via Spine Blocks and Exponent Multiplier Lemma -/

section UpperTail

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {weight : Edge d → Ω → ℝ}

lemma spine_mgf_initial_bound (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    let hsub := subadditive_integral_minWeight hd h_indep h_dist
    let hd0 : 0 < d := by omega
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 / (d : ℝ) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
        Integrable (fun ω => Real.exp (θ₀ * minWeight hd0 weight n ω)) μ ∧
        mgf (minWeight hd0 weight n) μ θ₀ ≤ C * Real.exp (θ₀ * (hsub.lim + ε) * (n : ℝ)) := by
  intro hsub hd0
  have hr : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd0
  have hbdd : BddBelow (range fun n => (∫ ω, minWeight hd0 weight n ω ∂μ + 2 * (d : ℝ)) / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have := integral_nonneg_of_ae (minWeight_ae_nonneg hd0 h_dist n)
    positivity
  have htend_a : Tendsto (fun n => (∫ ω, minWeight hd0 weight n ω ∂μ + 2 * (d : ℝ)) / (n : ℝ))
      atTop (𝓝 hsub.lim) := hsub.tendsto_lim hbdd
  have htend_shift : Tendsto (fun B : ℕ =>
      (∫ ω, minWeight hd0 weight B ω ∂μ + 2 * (d : ℝ)) / ((B : ℝ) + 2)) atTop (𝓝 hsub.lim) := by
    have hmul : Tendsto (fun B : ℕ => ((B : ℝ) / ((B : ℝ) + 2)) *
        ((∫ ω, minWeight hd0 weight B ω ∂μ + 2 * (d : ℝ)) / (B : ℝ))) atTop (𝓝 (1 * hsub.lim)) := by
      refine Tendsto.mul ?_ htend_a
      have h1 : Tendsto (fun B : ℕ => (1 : ℝ) / (1 + 2 / (B : ℝ))) atTop (𝓝 (1 / (1 + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)) (by norm_num)
      rw [add_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with B hB
      have hBp : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hB
      field_simp [hBp.ne']
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with B hB
    have hBp : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hB
    field_simp [hBp.ne']
  obtain ⟨B, hB⟩ := (htend_shift.eventually (gt_mem_nhds (by linarith : hsub.lim < hsub.lim + ε / 2))).exists
  let Y : ℕ → Ω → ℝ := fun k ω =>
    weight (spineEdge hd0 k) ω + weight (branchEdge hd k) ω +
      minWeight hd0 (shiftWeight weight (branchEdge hd k).val) B ω
  let i0 : Fin d := ⟨0, hd0⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  -- Block edges for each k
  let blockEdges : ℕ → Finset (Edge d) := fun k =>
    insert (spineEdge hd0 k) (insert (branchEdge hd k)
      ((edgesUpTo d B).image (prependEdge (branchEdge hd k).val)))
  -- Pairwise disjointness of blockEdges k and spineEdge (m + j)
  have hdisj_block : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (blockEdges k₁) (blockEdges k₂) := by
    intro k₁ k₂ hk
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hchar : ∀ k, ∀ e ∈ blockEdges k,
        e = spineEdge hd0 k ∨ (e.val.take k = List.replicate k i0 ∧ e.val[k]? = some i1) := by
      intro k e he
      rcases Finset.mem_insert.1 he with rfl | he'
      · exact Or.inl rfl
      · right
        rcases Finset.mem_insert.1 he' with rfl | he''
        · simp [branchEdge, i0, i1]
        · rcases Finset.mem_image.1 he'' with ⟨e₀, _, rfl⟩
          simp [prependEdge, branchEdge, i0, i1]
    have hsp_no1 : ∀ k, i1 ∉ (spineEdge hd0 k).val := by
      intro k; simp [spineEdge, i1]
    rcases hchar k₁ e he1 with rfl | ⟨ht1, hg1⟩
    · rcases hchar k₂ _ he2 with hsp | ⟨_, hg2⟩
      · exact hk (spineEdge_injective hd0 hsp)
      · exact hsp_no1 k₁ (List.mem_of_getElem? hg2)
    · rcases hchar k₂ e he2 with rfl | ⟨ht2, hg2⟩
      · exact hsp_no1 k₂ (List.mem_of_getElem? hg1)
      · rcases lt_or_gt_of_ne hk with hlt | hgt
        · have hget : e.val[k₁]? = some i0 := by
            have := List.getElem?_take_of_lt hlt (l := e.val)
            rw [← this, ht2, List.getElem?_replicate, if_pos hlt]
          rw [hg1] at hget
          exact h01 (Option.some.inj hget).symm
        · have hget : e.val[k₂]? = some i0 := by
            have := List.getElem?_take_of_lt hgt (l := e.val)
            rw [← this, ht1, List.getElem?_replicate, if_pos hgt]
          rw [hg2] at hget
          exact h01 (Option.some.inj hget).symm
  -- IdentDistrib of Y k and Y 0
  let ιY := Option (Option (edgesUpTo d B))
  let φY : ℕ → ιY → Edge d := fun k x =>
    match x with
    | none => spineEdge hd0 k
    | some none => branchEdge hd k
    | some (some e) => prependEdge (branchEdge hd k).val e.1
  have hφY_inj : ∀ k, Function.Injective (φY k) := by
    intro k x₁ x₂ h
    have hsp_no1 : i1 ∉ (spineEdge hd0 k).val := by simp [spineEdge, i1]
    cases x₁ with
    | none =>
      cases x₂ with
      | none => rfl
      | some y₂ =>
        cases y₂ with
        | none =>
          dsimp only [φY] at h
          have hmem : i1 ∈ (branchEdge hd k).val := by simp [branchEdge, i1]
          exact (hsp_no1 (h ▸ hmem)).elim
        | some e₂ =>
          dsimp only [φY] at h
          have hmem : i1 ∈ (prependEdge (branchEdge hd k).val e₂.1).val := by
            simp [prependEdge, branchEdge, i1]
          exact (hsp_no1 (h ▸ hmem)).elim
    | some y₁ =>
      cases x₂ with
      | none =>
        cases y₁ with
        | none =>
          dsimp only [φY] at h
          have hmem : i1 ∈ (branchEdge hd k).val := by simp [branchEdge, i1]
          exact (hsp_no1 (h.symm ▸ hmem)).elim
        | some e₁ =>
          dsimp only [φY] at h
          have hmem : i1 ∈ (prependEdge (branchEdge hd k).val e₁.1).val := by
            simp [prependEdge, branchEdge, i1]
          exact (hsp_no1 (h.symm ▸ hmem)).elim
      | some y₂ =>
        congr 1
        cases y₁ with
        | none =>
          cases y₂ with
          | none => rfl
          | some e₂ =>
            have hlen := congrArg (fun e : Edge d => e.val.length) h
            have hpos := List.length_pos_of_ne_nil e₂.1.property
            simp only [φY, prependEdge, List.length_append] at hlen
            omega
        | some e₁ =>
          cases y₂ with
          | none =>
            have hlen := congrArg (fun e : Edge d => e.val.length) h
            have hpos := List.length_pos_of_ne_nil e₁.1.property
            simp only [φY, prependEdge, List.length_append] at hlen
            omega
          | some e₂ =>
            congr 1; exact Subtype.ext (prependEdge_injective _ h)
  let FY : (ιY → ℝ) → ℝ := fun f => f none + f (some none) + minWeightOfFinset hd0 B (fun e => f (some (some e)))
  have hFY_meas : Measurable FY := by
    have h1 : Measurable fun f : ιY → ℝ => f none := measurable_pi_apply _
    have h2 : Measurable fun f : ιY → ℝ => f (some none) := measurable_pi_apply _
    have h3 : Measurable fun f : ιY → ℝ => minWeightOfFinset hd0 B (fun e => f (some (some e))) :=
      (measurable_minWeightOfFinset hd0 B).comp (measurable_pi_lambda _ fun e => measurable_pi_apply _)
    exact (h1.add h2).add h3
  have hY_eq_F : ∀ k, Y k = fun ω => FY (fun x => weight (φY k x) ω) := by
    intro k; ext ω
    simp only [Y, FY, φY, minWeight_shift_eq_ofFinset]
  have hY_id : ∀ k, IdentDistrib (Y k) (Y 0) μ μ := by
    intro k
    rw [hY_eq_F k, hY_eq_F 0]
    exact identDistrib_injective_tuple h_indep h_dist (φY k) (φY 0) (hφY_inj k) (hφY_inj 0) FY hFY_meas
  -- Exponential integrability of Y 0 for all t < 1/d
  have hY0_exp_int : ∀ t < 1 / (d : ℝ), Integrable (fun ω => Real.exp (t * Y 0 ω)) μ := by
    intro t ht
    have hY0_meas : Measurable (Y 0) := by
      rw [hY_eq_F 0]
      exact hFY_meas.comp (measurable_pi_lambda _ fun x => (h_dist (φY 0 x)).1)
    by_cases ht0 : 0 ≤ t
    · let eList : ℕ → Edge d := fun j =>
        if j = 0 then spineEdge hd0 0
        else if j = 1 then branchEdge hd 0
        else prependEdge (branchEdge hd 0).val (spineEdge hd0 (j - 2))
      have heList_inj : Function.Injective eList := by
        intro j₁ j₂ h
        have hsp_no1 : i1 ∉ (spineEdge hd0 0).val := by simp [spineEdge, i1]
        by_cases h10 : j₁ = 0
        · subst h10
          by_cases h20 : j₂ = 0
          · exact h20.symm
          · simp only [eList, if_pos rfl, if_neg h20] at h
            by_cases h21 : j₂ = 1
            · rw [if_pos h21] at h
              exact (hsp_no1 (h ▸ (by simp [branchEdge, i1]))).elim
            · rw [if_neg h21] at h
              exact (hsp_no1 (h ▸ (by simp [prependEdge, branchEdge, i1]))).elim
        · by_cases h20 : j₂ = 0
          · subst h20
            simp only [eList, if_neg h10, if_pos rfl] at h
            by_cases h11 : j₁ = 1
            · rw [if_pos h11] at h
              exact (hsp_no1 (h.symm ▸ (by simp [branchEdge, i1]))).elim
            · rw [if_neg h11] at h
              exact (hsp_no1 (h.symm ▸ (by simp [prependEdge, branchEdge, i1]))).elim
          · simp only [eList, if_neg h10, if_neg h20] at h
            by_cases h11 : j₁ = 1
            · subst h11
              by_cases h21 : j₂ = 1
              · exact h21.symm
              · rw [if_pos rfl, if_neg h21] at h
                have hlen := congrArg (fun e : Edge d => e.val.length) h
                simp only [prependEdge, branchEdge, spineEdge, List.length_append,
                  List.length_replicate, List.length_singleton] at hlen
                omega
            · by_cases h21 : j₂ = 1
              · subst h21
                rw [if_neg h11, if_pos rfl] at h
                have hlen := congrArg (fun e : Edge d => e.val.length) h
                simp only [prependEdge, branchEdge, spineEdge, List.length_append,
                  List.length_replicate, List.length_singleton] at hlen
                omega
              · rw [if_neg h11, if_neg h21] at h
                have hsp := spineEdge_injective hd0 (prependEdge_injective _ h)
                omega
      have hdom := integrable_exp_mul_sum_iid hr ht (h_indep.precomp heList_inj)
        (fun j => h_dist (eList j)) (B + 2)
      refine hdom.mono' ((measurable_const.mul hY0_meas).exp).aestronglyMeasurable ?_
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ht0)
      have hsum_eq : ∑ j ∈ Finset.range (B + 2), weight (eList j) ω =
          weight (spineEdge hd0 0) ω + weight (branchEdge hd 0) ω +
            ∑ j ∈ Finset.range B, shiftWeight weight (branchEdge hd 0).val (spineEdge hd0 j) ω := by
        rw [show B + 2 = 2 + B by omega, Finset.sum_range_add]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, eList, ite_true,
          Nat.one_ne_zero, ite_false]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have h2 : 2 + j ≠ 1 := by omega
        have h3 : 2 + j - 2 = j := by omega
        simp [h2, h3, shiftWeight]
      rw [hsum_eq]
      dsimp only [Y]
      gcongr
      exact minWeight_le_spine_sum hd0 B ω
    · push Not at ht0
      refine (integrable_const (1 : ℝ)).mono' ((measurable_const.mul hY0_meas).exp).aestronglyMeasurable ?_
      filter_upwards [all_edges_ae_pos hd0 h_dist] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hY_nn : 0 ≤ Y 0 ω := by
        dsimp only [Y]
        have h1 := (hω (spineEdge hd0 0)).le
        have h2 := (hω (branchEdge hd 0)).le
        have h3 := minWeight_nonneg_of_nonneg hd0
          (weight := shiftWeight weight (branchEdge hd 0).val) (fun e => (hω _).le) B
        linarith
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ht0.le hY_nn)
  -- Find θ₀ ∈ (0, 1/d) such that mgf (Y 0) μ θ₀ ≤ exp (θ₀ * (B + 2) * (hsub.lim + ε))
  have hY0_mean : ∫ ω, Y 0 ω ∂μ = ∫ ω, minWeight hd0 weight B ω ∂μ + 2 * (d : ℝ) := by
    have h1 := map_exp_integrable hr (h_dist (spineEdge hd0 0)).1 (h_dist (spineEdge hd0 0)).2
    have h2 := map_exp_integrable hr (h_dist (branchEdge hd 0)).1 (h_dist (branchEdge hd 0)).2
    have h3 : Integrable (minWeight hd0 (shiftWeight weight (branchEdge hd 0).val) B) μ :=
      integrable_minWeight hd0 (fun e => h_dist (prependEdge (branchEdge hd 0).val e)) B
    have hadd1 := integral_add (h1.add h2) h3
    have hadd2 := integral_add h1 h2
    simp only [Pi.add_apply] at hadd1 hadd2
    dsimp only [Y]
    rw [hadd1, hadd2,
      map_exp_integral hr (h_dist _).1 (h_dist _).2,
      map_exp_integral hr (h_dist _).1 (h_dist _).2,
      one_div_one_div,
      (identDistrib_shift_minWeight hd0 h_indep h_dist (branchEdge hd 0).val B).integral_eq]
    ring
  have hY0_lt : ∫ ω, Y 0 ω ∂μ < ((B : ℝ) + 2) * (hsub.lim + ε) := by
    rw [hY0_mean]
    have hB2_pos : (0 : ℝ) < (B : ℝ) + 2 := by positivity
    have h1 : ∫ ω, minWeight hd0 weight B ω ∂μ + 2 * (d : ℝ) < (hsub.lim + ε / 2) * ((B : ℝ) + 2) :=
      (div_lt_iff₀ hB2_pos).1 hB
    nlinarith
  have h0_int : (0 : ℝ) ∈ interior (integrableExpSet (Y 0) μ) := by
    have hsub_io : Iio (1 / (d : ℝ)) ⊆ integrableExpSet (Y 0) μ := fun t ht => hY0_exp_int t ht
    exact interior_mono hsub_io (by simpa [isOpen_Iio.interior_eq] using hr)
  let M_rate : ℝ := ((B : ℝ) + 2) * (hsub.lim + ε)
  have hderiv_diff : HasDerivAt (fun t => Real.exp (t * M_rate) - mgf (Y 0) μ t)
      (M_rate - ∫ ω, Y 0 ω ∂μ) 0 := by
    have h1 : HasDerivAt (fun t => Real.exp (t * M_rate)) M_rate 0 := by
      have hd1 := ((hasDerivAt_id (0 : ℝ)).mul_const M_rate).exp
      simpa using hd1
    have h2 : HasDerivAt (mgf (Y 0) μ) (∫ ω, Y 0 ω ∂μ) 0 := by
      have hdm := hasDerivAt_mgf h0_int
      simpa using hdm
    exact h1.sub h2
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hderiv_diff
  have hpos_der : 0 < M_rate - ∫ ω, Y 0 ω ∂μ := sub_pos.2 hY0_lt
  have hev_pos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ • ((Real.exp (t * M_rate) - mgf (Y 0) μ t) -
      (Real.exp (0 * M_rate) - mgf (Y 0) μ 0)) := by
    simpa only [zero_add] using hslope.eventually (lt_mem_nhds hpos_der)
  rw [eventually_nhdsWithin_iff] at hev_pos
  rcases Metric.eventually_nhds_iff.1 hev_pos with ⟨δ, hδ, hδ_prop⟩
  let θ₀ : ℝ := min (δ / 2) (1 / (2 * (d : ℝ)))
  have hθ₀_pos : 0 < θ₀ := lt_min (by positivity) (by positivity)
  have hθ₀_lt : θ₀ < 1 / (d : ℝ) := by
    calc θ₀ ≤ 1 / (2 * (d : ℝ)) := min_le_right _ _
      _ < 1 / (d : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hd_pos]; linarith
  have hθ₀_bound : mgf (Y 0) μ θ₀ ≤ Real.exp (θ₀ * M_rate) := by
    have hdist : dist θ₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ₀_pos]
      calc θ₀ ≤ δ / 2 := min_le_left _ _
        _ < δ := by linarith
    have hpos_sl := hδ_prop hdist hθ₀_pos.ne'
    simp only [zero_mul, Real.exp_zero, mgf_zero, sub_self, sub_zero, smul_eq_mul] at hpos_sl
    have hsub_pos : 0 < Real.exp (θ₀ * M_rate) - mgf (Y 0) μ θ₀ :=
      (mul_pos_iff_of_pos_left (inv_pos.2 hθ₀_pos)).1 hpos_sl
    linarith
  -- Now prove the bound for every n via spine_blocks
  let q_extra : ℝ := (1 / (d : ℝ)) / (1 / (d : ℝ) - θ₀)
  have hq_ge1 : 1 ≤ q_extra := by
    dsimp only [q_extra]
    rw [one_le_div (sub_pos.2 hθ₀_lt)]
    linarith
  refine ⟨θ₀, hθ₀_pos, hθ₀_lt, q_extra ^ (B + 2), one_le_pow₀ hq_ge1, fun n => ?_⟩
  refine ⟨integrable_exp_mul_minWeight hd0 h_indep h_dist hθ₀_lt n, ?_⟩
  let m := n / (B + 2)
  let r_rem := n % (B + 2)
  -- Index set Fin m ⊕ Fin r_rem for the independent summands
  let κ := Fin m ⊕ Fin r_rem
  let S_blk : κ → Finset (Edge d) := fun idx =>
    match idx with
    | Sum.inl k => blockEdges k.1
    | Sum.inr j => {spineEdge hd0 (m + j.1)}
  have hdisj_S : Pairwise fun a b : κ => Disjoint (S_blk a) (S_blk b) := by
    intro a b hab
    cases a with
    | inl k₁ =>
      cases b with
      | inl k₂ => exact hdisj_block k₁.1 k₂.1 (fun h => hab (congrArg Sum.inl (Fin.ext h)))
      | inr j₂ =>
        have hne : k₁.1 ≠ m + j₂.1 := by omega
        have hsub : ({spineEdge hd0 (m + j₂.1)} : Finset (Edge d)) ⊆ blockEdges (m + j₂.1) := by
          intro e he; rw [Finset.mem_singleton.1 he]; exact Finset.mem_insert_self _ _
        exact (hdisj_block k₁.1 (m + j₂.1) hne).mono_right hsub
    | inr j₁ =>
      cases b with
      | inl k₂ =>
        have hne : m + j₁.1 ≠ k₂.1 := by omega
        have hsub : ({spineEdge hd0 (m + j₁.1)} : Finset (Edge d)) ⊆ blockEdges (m + j₁.1) := by
          intro e he; rw [Finset.mem_singleton.1 he]; exact Finset.mem_insert_self _ _
        exact (hdisj_block (m + j₁.1) k₂.1 hne).mono_left hsub
      | inr j₂ =>
        rw [Finset.disjoint_singleton]
        intro h
        have := spineEdge_injective hd0 h
        exact hab (congrArg Sum.inr (Fin.ext (by omega)))
  let g_blk : ∀ idx : κ, (S_blk idx → ℝ) → ℝ := fun idx f =>
    match idx with
    | Sum.inl k =>
      f ⟨spineEdge hd0 k.1, Finset.mem_insert_self _ _⟩ +
      f ⟨branchEdge hd k.1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ +
      minWeightOfFinset hd0 B (fun e =>
        f ⟨prependEdge (branchEdge hd k.1).val e.1,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ e.2))⟩)
    | Sum.inr j => f ⟨spineEdge hd0 (m + j.1), Finset.mem_singleton_self _⟩
  have hg_meas : ∀ idx : κ, Measurable (g_blk idx) := by
    intro idx
    cases idx with
    | inl k =>
      have hm1 : Measurable fun f : S_blk (Sum.inl k) → ℝ =>
          f ⟨spineEdge hd0 k.1, Finset.mem_insert_self _ _⟩ := measurable_pi_apply _
      have hm2 : Measurable fun f : S_blk (Sum.inl k) → ℝ =>
          f ⟨branchEdge hd k.1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ :=
        measurable_pi_apply _
      have hm3 : Measurable fun f : S_blk (Sum.inl k) → ℝ =>
          minWeightOfFinset hd0 B (fun e =>
            f ⟨prependEdge (branchEdge hd k.1).val e.1,
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ e.2))⟩) :=
        (measurable_minWeightOfFinset hd0 B).comp (measurable_pi_lambda _ fun e => measurable_pi_apply _)
      exact (hm1.add hm2).add hm3
    | inr j => exact measurable_pi_apply _
  have hind_Z : iIndepFun (fun idx : κ => fun ω => g_blk idx (fun e : S_blk idx => weight e.1 ω)) μ :=
    iIndepFun_disjoint_blocks h_indep (fun e => (h_dist e).1) S_blk hdisj_S g_blk hg_meas
  let Z : κ → Ω → ℝ := fun idx ω => g_blk idx (fun e : S_blk idx => weight e.1 ω)
  have hZ_inl : ∀ k : Fin m, Z (Sum.inl k) = Y k.1 := by
    intro k; ext ω; simp only [Z, g_blk, Y, minWeight_shift_eq_ofFinset]
  have hZ_inr : ∀ j : Fin r_rem, Z (Sum.inr j) = weight (spineEdge hd0 (m + j.1)) := fun _ => rfl
  have hZ_meas : ∀ idx : κ, Measurable (Z idx) := fun idx =>
    (hg_meas idx).comp (measurable_pi_lambda _ fun e => (h_dist e.1).1)
  have hle_sum : minWeight hd0 weight n ≤ᵐ[μ] ∑ idx : κ, Z idx := by
    refine ae_of_all _ fun ω => ?_
    have hsp := minWeight_spine_blocks_le hd weight B n ω
    change minWeight hd0 weight n ω ≤
      (∑ k ∈ Finset.range m, Y k ω) + ∑ j ∈ Finset.range r_rem, weight (spineEdge hd0 (m + j)) ω at hsp
    have hsum_eq : (∑ idx : κ, Z idx) ω =
        (∑ k ∈ Finset.range m, Y k ω) + ∑ j ∈ Finset.range r_rem, weight (spineEdge hd0 (m + j)) ω := by
      rw [Finset.sum_apply, Fintype.sum_sum_type]
      congr 1
      · simp_rw [hZ_inl]; exact Fin.sum_univ_eq_sum_range (fun k => Y k ω) m
      · simp_rw [hZ_inr]; exact Fin.sum_univ_eq_sum_range (fun j => weight (spineEdge hd0 (m + j)) ω) r_rem
    rwa [hsum_eq]
  have hmgf_sum : mgf (∑ idx : κ, Z idx) μ θ₀ = (mgf (Y 0) μ θ₀) ^ m * q_extra ^ r_rem := by
    rw [hind_Z.mgf_sum hZ_meas, Fintype.prod_sum_type]
    congr 1
    · have hterm : ∀ k : Fin m, mgf (Z (Sum.inl k)) μ θ₀ = mgf (Y 0) μ θ₀ := fun k => by
        rw [hZ_inl k]; exact congrFun (mgf_congr_identDistrib (hY_id k.1)) θ₀
      rw [Finset.prod_congr rfl (fun k _ => hterm k), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · have hterm : ∀ j : Fin r_rem, mgf (Z (Sum.inr j)) μ θ₀ = q_extra := fun j => by
        rw [hZ_inr j]; exact map_exp_mgf hr hθ₀_lt (h_dist _).1 (h_dist _).2
      rw [Finset.prod_congr rfl (fun j _ => hterm j), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_int : Integrable (fun ω => Real.exp (θ₀ * (∑ idx : κ, Z idx) ω)) μ := by
    have hprod_eq : (fun ω => Real.exp (θ₀ * (∑ idx : κ, Z idx) ω)) =
        ∏ idx : κ, (fun ω => Real.exp (θ₀ * Z idx ω)) := by
      ext ω
      simp [Finset.sum_apply, Finset.mul_sum, Real.exp_sum, Finset.prod_apply]
    rw [hprod_eq]
    have hind_exp : iIndepFun (fun idx : κ => fun ω => Real.exp (θ₀ * Z idx ω)) μ :=
      hind_Z.comp (fun _ x => Real.exp (θ₀ * x)) (fun _ => (measurable_const.mul measurable_id).exp)
    have hint_each : ∀ idx : κ, Integrable (fun ω => Real.exp (θ₀ * Z idx ω)) μ := by
      intro idx
      cases idx with
      | inl k =>
        rw [hZ_inl k]
        exact ((hY_id k.1).comp ((measurable_const.mul measurable_id).exp)).integrable_iff.2
          (hY0_exp_int θ₀ hθ₀_lt)
      | inr j =>
        rw [hZ_inr j]
        exact map_exp_integrable_exp_mul hr hθ₀_lt (h_dist _).1 (h_dist _).2
    have haux : ∀ s : Finset κ, Integrable (∏ idx ∈ s, fun ω => Real.exp (θ₀ * Z idx ω)) μ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty]
        exact integrable_const (1 : ℝ)
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hind_as : IndepFun (fun ω => Real.exp (θ₀ * Z a ω))
            (∏ idx ∈ s, fun ω => Real.exp (θ₀ * Z idx ω)) μ := by
          have := hind_exp.indepFun_finsetProd_of_notMem (fun idx =>
            (measurable_const.mul (hZ_meas idx)).exp) ha
          exact this.symm
        exact hind_as.integrable_mul (hint_each a) ih
    exact haux Finset.univ
  have hmono := mgf_mono_of_nonneg hle_sum hθ₀_pos.le hsum_int
  rw [hmgf_sum] at hmono
  have hM_nonneg : 0 ≤ hsub.lim + ε := by
    have := limit_constant_pos hd h_indep h_dist; linarith
  have hdiv_le : (m : ℝ) * ((B : ℝ) + 2) ≤ (n : ℝ) := by
    have : m * (B + 2) ≤ n := Nat.div_mul_le_self n (B + 2)
    exact_mod_cast this
  have hr_le : r_rem ≤ B + 2 := (Nat.mod_lt n (by omega : 0 < B + 2)).le
  calc mgf (minWeight hd0 weight n) μ θ₀
      ≤ (mgf (Y 0) μ θ₀) ^ m * q_extra ^ r_rem := hmono
    _ ≤ (Real.exp (θ₀ * M_rate)) ^ m * q_extra ^ (B + 2) := by
        have hpow1 : (mgf (Y 0) μ θ₀) ^ m ≤ (Real.exp (θ₀ * M_rate)) ^ m :=
          pow_le_pow_left₀ mgf_nonneg hθ₀_bound m
        have hpow2 : q_extra ^ r_rem ≤ q_extra ^ (B + 2) :=
          pow_le_pow_right₀ hq_ge1 hr_le
        exact mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
    _ = q_extra ^ (B + 2) * Real.exp ((m : ℝ) * (θ₀ * M_rate)) := by
        rw [← Real.exp_nat_mul, mul_comm]
    _ ≤ q_extra ^ (B + 2) * Real.exp (θ₀ * (hsub.lim + ε) * (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h1 : (m : ℝ) * (θ₀ * M_rate) =
            θ₀ * (hsub.lim + ε) * ((m : ℝ) * ((B : ℝ) + 2)) := by dsimp only [M_rate]; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)

/-- Exponent Multiplier Lemma: any exponential moment rate `< 1/d` boosts by a factor `< d`. -/
lemma exponent_multiplier (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {γ c' C θ : ℝ} (hγ0 : 0 < γ) (hγd : γ < 1 / (d : ℝ)) (hc' : 0 < c') (hC : 1 ≤ C)
    (hθ0 : 0 < θ) (hθ_lt : θ < (d : ℝ) * γ)
    (h_hyp : ∀ n : ℕ,
      Integrable (fun ω => Real.exp (γ * minWeight (by omega) weight n ω)) μ ∧
      mgf (minWeight (by omega) weight n) μ γ ≤ C * Real.exp (γ * c' * (n : ℝ))) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ n : ℕ,
      Integrable (fun ω => Real.exp (θ * minWeight (by omega) weight n ω)) μ ∧
      mgf (minWeight (by omega) weight n) μ θ ≤ C' * Real.exp (θ * c' * (n : ℝ)) := by
  have hd0 : 0 < d := by omega
  have hr : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd0
  let q_γ : ℝ := (1 / (d : ℝ)) / (1 / (d : ℝ) - γ)
  have hq_pos : 0 < q_γ := div_pos hr (sub_pos.2 hγd)
  let K : ℝ := (C * q_γ) ^ d
  have hK_pos : 0 < K := by positivity
  let C' : ℝ := 1 + K * θ / ((d : ℝ) * γ - θ)
  have hC'_ge1 : 1 ≤ C' := by
    dsimp only [C']
    have : 0 ≤ K * θ / ((d : ℝ) * γ - θ) := div_nonneg (by positivity) (sub_pos.2 hθ_lt).le
    linarith
  refine ⟨C', hC'_ge1, fun n => ?_⟩
  cases n with
  | zero =>
    have h0 : minWeight hd0 weight 0 = fun _ => 0 := by ext ω; exact minWeight_zero hd0 weight ω
    rw [h0]
    refine ⟨by simp, ?_⟩
    simp [hC'_ge1]
  | succ n =>
    -- Step 1: tail bound on minWeight (n + 1) using d independent branches
    have htail : ∀ t : ℝ, μ {ω | t ≤ minWeight hd0 weight (n + 1) ω} ≤
        ENNReal.ofReal (K * Real.exp (-((d : ℝ) * γ) * (t - c' * (n : ℝ)))) := by
      intro t
      let B_i : Fin d → Ω → ℝ := fun i ω =>
        weight (rootEdge i) ω + minWeight hd0 (shiftWeight weight [i]) n ω
      have hsub : {ω | t ≤ minWeight hd0 weight (n + 1) ω} ⊆ ⋂ i : Fin d, {ω | t ≤ B_i i ω} := by
        intro ω hω
        rw [mem_iInter]
        intro i
        exact le_trans hω (minWeight_succ_le hd0 weight i n ω)
      let S_br : Fin d → Finset (Edge d) := fun i =>
        insert (rootEdge i) ((edgesUpTo d n).image (prependEdge [i]))
      have hdisj_br : Pairwise fun i j : Fin d => Disjoint (S_br i) (S_br j) := fun i j hij =>
        disjoint_lift_branch hij _ _
      let g_br : ∀ i : Fin d, (S_br i → ℝ) → ℝ := fun i f =>
        f ⟨rootEdge i, Finset.mem_insert_self _ _⟩ +
        minWeightOfFinset hd0 n (fun e => f ⟨prependEdge [i] e.1,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ e.2)⟩)
      have hg_br : ∀ i : Fin d, Measurable (g_br i) := fun i =>
        (measurable_pi_apply _).add
          ((measurable_minWeightOfFinset hd0 n).comp (measurable_pi_lambda _ fun e => measurable_pi_apply _))
      have hind_br : iIndepFun B_i μ := by
        have h := iIndepFun_disjoint_blocks h_indep (fun e => (h_dist e).1) S_br hdisj_br g_br hg_br
        convert h using 2 with i ω
        simp only [B_i, g_br, minWeight_shift_eq_ofFinset]
      have hmeas_inter : μ (⋂ i : Fin d, {ω | t ≤ B_i i ω}) =
          ∏ i : Fin d, μ {ω | t ≤ B_i i ω} := by
        have h := hind_br.measure_inter_preimage_eq_mul Finset.univ
          (sets := fun _ => Ici t) (fun _ _ => measurableSet_Ici)
        simpa [Set.preimage] using h
      have hbr_bound : ∀ i : Fin d, μ {ω | t ≤ B_i i ω} ≤
          ENNReal.ofReal (Real.exp (-γ * t) * (C * q_γ) * Real.exp (γ * c' * (n : ℝ))) := by
        intro i
        -- Independence of weight (rootEdge i) and minWeight (shiftWeight weight [i]) n
        have hdisj_2 : Disjoint ({rootEdge i} : Finset (Edge d))
            ((edgesUpTo d n).image (prependEdge [i])) := by
          rw [Finset.disjoint_singleton_left]
          exact rootEdge_not_mem_image_prepend i _
        have hind_2 := h_indep.indepFun_finset {rootEdge i}
          ((edgesUpTo d n).image (prependEdge [i])) hdisj_2 (fun e => (h_dist e).1)
        have hpair : IndepFun (weight (rootEdge i)) (minWeight hd0 (shiftWeight weight [i]) n) μ := by
          let f1 : ({rootEdge i} : Finset (Edge d)) → ℝ → ℝ := fun _ => id
          have hf1 : Measurable fun f : ({rootEdge i} : Finset (Edge d)) → ℝ =>
              f ⟨rootEdge i, Finset.mem_singleton_self _⟩ := measurable_pi_apply _
          have hf2 : Measurable fun f : ((edgesUpTo d n).image (prependEdge [i])) → ℝ =>
              minWeightOfFinset hd0 n (fun e => f ⟨prependEdge [i] e.1, Finset.mem_image_of_mem _ e.2⟩) :=
            (measurable_minWeightOfFinset hd0 n).comp (measurable_pi_lambda _ fun e => measurable_pi_apply _)
          have hcomp := hind_2.comp hf1 hf2
          have heq2 : minWeight hd0 (shiftWeight weight [i]) n =
              (fun f : ((edgesUpTo d n).image (prependEdge [i])) → ℝ =>
                minWeightOfFinset hd0 n (fun e => f ⟨prependEdge [i] e.1, Finset.mem_image_of_mem _ e.2⟩)) ∘
              (fun a (e : (edgesUpTo d n).image (prependEdge [i])) => weight e.1 a) := by
            ext ω; simp [Function.comp_apply, minWeight_shift_eq_ofFinset]
          rw [heq2]; exact hcomp
        have hid_sh := identDistrib_shift_minWeight hd0 h_indep h_dist [i] n
        have hint_w := map_exp_integrable_exp_mul hr hγd (h_dist (rootEdge i)).1 (h_dist (rootEdge i)).2
        have hint_m : Integrable (fun ω => Real.exp (γ * minWeight hd0 (shiftWeight weight [i]) n ω)) μ :=
          (hid_sh.comp ((measurable_const.mul measurable_id).exp)).integrable_iff.2 (h_hyp n).1
        have hint_sum : Integrable (fun ω => Real.exp (γ * B_i i ω)) μ := by
          have heq : (fun ω => Real.exp (γ * B_i i ω)) =
              (fun ω => Real.exp (γ * weight (rootEdge i) ω)) *
              (fun ω => Real.exp (γ * minWeight hd0 (shiftWeight weight [i]) n ω)) := by
            ext ω; simp [B_i, mul_add, Real.exp_add]
          rw [heq]
          exact (hpair.comp ((measurable_const.mul measurable_id).exp)
            ((measurable_const.mul measurable_id).exp)).integrable_mul hint_w hint_m
        have hmgf_B : mgf (B_i i) μ γ ≤ C * q_γ * Real.exp (γ * c' * (n : ℝ)) := by
          have hadd := hpair.mgf_add hint_w.aestronglyMeasurable hint_m.aestronglyMeasurable
          change mgf (B_i i) μ γ = mgf (weight (rootEdge i)) μ γ *
            mgf (minWeight hd0 (shiftWeight weight [i]) n) μ γ at hadd
          rw [hadd, map_exp_mgf hr hγd (h_dist _).1 (h_dist _).2, mgf_congr_identDistrib hid_sh]
          calc q_γ * mgf (minWeight hd0 weight n) μ γ
              ≤ q_γ * (C * Real.exp (γ * c' * (n : ℝ))) := mul_le_mul_of_nonneg_left (h_hyp n).2 hq_pos.le
            _ = C * q_γ * Real.exp (γ * c' * (n : ℝ)) := by ring
        have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := B_i i) (t := γ) (ε := t) hγ0.le hint_sum
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        refine ENNReal.ofReal_le_ofReal (hch.trans ?_)
        calc Real.exp (-γ * t) * mgf (B_i i) μ γ
            ≤ Real.exp (-γ * t) * (C * q_γ * Real.exp (γ * c' * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hmgf_B (Real.exp_nonneg _)
          _ = Real.exp (-γ * t) * (C * q_γ) * Real.exp (γ * c' * (n : ℝ)) := by ring
      calc μ {ω | t ≤ minWeight hd0 weight (n + 1) ω}
          ≤ μ (⋂ i : Fin d, {ω | t ≤ B_i i ω}) := measure_mono hsub
        _ = ∏ i : Fin d, μ {ω | t ≤ B_i i ω} := hmeas_inter
        _ ≤ ∏ _i : Fin d, ENNReal.ofReal (Real.exp (-γ * t) * (C * q_γ) * Real.exp (γ * c' * (n : ℝ))) :=
            Finset.prod_le_prod' fun i _ => hbr_bound i
        _ = ENNReal.ofReal ((Real.exp (-γ * t) * (C * q_γ) * Real.exp (γ * c' * (n : ℝ))) ^ d) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ENNReal.ofReal_pow (by positivity)]
        _ = ENNReal.ofReal (K * Real.exp (-((d : ℝ) * γ) * (t - c' * (n : ℝ)))) := by
            congr 1
            rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
            dsimp only [K]
            rw [mul_comm (Real.exp _) ((C * q_γ) ^ d), mul_assoc, ← Real.exp_add]
            congr 2; ring
    -- Step 2: Plug tail bound into Layer-Cake formula
    have hX_meas : Measurable (minWeight hd0 weight (n + 1)) :=
      measurable_minWeight hd0 (fun e => (h_dist e).1) (n + 1)
    have hlc := lintegral_exp_mul_eq_layerCake hX_meas (minWeight_ae_nonneg hd0 h_dist (n + 1)) hθ0
    let t₀ : ℝ := c' * (n : ℝ)
    have ht₀_nn : 0 ≤ t₀ := by positivity
    have hsplit : Ioi (0 : ℝ) = Ioc 0 t₀ ∪ Ioi t₀ := (Ioc_union_Ioi_eq_Ioi ht₀_nn).symm
    have hdisj_io : Disjoint (Ioc (0 : ℝ) t₀) (Ioi t₀) := Ioc_disjoint_Ioi_same
    have hint1 : 1 + ∫⁻ t in Ioc (0 : ℝ) t₀, ENNReal.ofReal (θ * Real.exp (θ * t)) *
        μ {ω | t ≤ minWeight hd0 weight (n + 1) ω} ≤ ENNReal.ofReal (Real.exp (θ * t₀)) := by
      have hle1 : ∫⁻ t in Ioc (0 : ℝ) t₀, ENNReal.ofReal (θ * Real.exp (θ * t)) *
          μ {ω | t ≤ minWeight hd0 weight (n + 1) ω} ≤
          ∫⁻ t in Ioc (0 : ℝ) t₀, ENNReal.ofReal (θ * Real.exp (θ * t)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
        calc ENNReal.ofReal (θ * Real.exp (θ * t)) * μ {ω | t ≤ minWeight hd0 weight (n + 1) ω}
            ≤ ENNReal.ofReal (θ * Real.exp (θ * t)) * 1 := by gcongr; exact prob_le_one
          _ = ENNReal.ofReal (θ * Real.exp (θ * t)) := mul_one _
      have hcont : Continuous (fun t : ℝ => θ * Real.exp (θ * t)) := by fun_prop
      have hint_on : IntegrableOn (fun t : ℝ => θ * Real.exp (θ * t)) (Ioc 0 t₀) volume :=
        hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hval : ∫⁻ t in Ioc (0 : ℝ) t₀, ENNReal.ofReal (θ * Real.exp (θ * t)) =
          ENNReal.ofReal (Real.exp (θ * t₀) - 1) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ fun _ => by positivity)]
        congr 1
        have hftc : ∫ t in (0 : ℝ)..t₀, θ * Real.exp (θ * t) = Real.exp (θ * t₀) - Real.exp (θ * 0) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.exp (θ * t))
            (fun t _ => ?_) (hcont.intervalIntegrable 0 t₀)
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul θ).exp
        rw [intervalIntegral.integral_of_le ht₀_nn] at hftc
        simpa using hftc
      calc 1 + ∫⁻ t in Ioc (0 : ℝ) t₀, ENNReal.ofReal (θ * Real.exp (θ * t)) *
            μ {ω | t ≤ minWeight hd0 weight (n + 1) ω}
          ≤ 1 + ENNReal.ofReal (Real.exp (θ * t₀) - 1) := by rw [← hval]; gcongr
        _ = ENNReal.ofReal (Real.exp (θ * t₀)) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by
              have : 1 ≤ Real.exp (θ * t₀) := Real.one_le_exp (mul_nonneg hθ0.le ht₀_nn)
              linarith)]
            congr 1; ring
    have hint2 : ∫⁻ t in Ioi t₀, ENNReal.ofReal (θ * Real.exp (θ * t)) *
        μ {ω | t ≤ minWeight hd0 weight (n + 1) ω} ≤
        ENNReal.ofReal (K * θ / ((d : ℝ) * γ - θ) * Real.exp (θ * t₀)) := by
      have ha : 0 < (d : ℝ) * γ - θ := sub_pos.2 hθ_lt
      have hle2 : ∫⁻ t in Ioi t₀, ENNReal.ofReal (θ * Real.exp (θ * t)) *
          μ {ω | t ≤ minWeight hd0 weight (n + 1) ω} ≤
          ∫⁻ t in Ioi t₀, ENNReal.ofReal (K * θ * Real.exp ((d : ℝ) * γ * t₀) *
            Real.exp (-(((d : ℝ) * γ - θ) * t))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t _ => ?_
        calc ENNReal.ofReal (θ * Real.exp (θ * t)) * μ {ω | t ≤ minWeight hd0 weight (n + 1) ω}
            ≤ ENNReal.ofReal (θ * Real.exp (θ * t)) *
                ENNReal.ofReal (K * Real.exp (-((d : ℝ) * γ) * (t - t₀))) := by
              gcongr; exact htail t
          _ = ENNReal.ofReal (K * θ * Real.exp ((d : ℝ) * γ * t₀) *
                Real.exp (-(((d : ℝ) * γ - θ) * t))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have h1 : θ * Real.exp (θ * t) * (K * Real.exp (-((d : ℝ) * γ) * (t - t₀))) =
                  K * θ * (Real.exp (θ * t) * Real.exp (-((d : ℝ) * γ) * (t - t₀))) := by ring
              rw [h1, ← Real.exp_add, mul_assoc (K * θ), ← Real.exp_add]
              congr 2; ring
      have hint_exp : IntegrableOn (fun t : ℝ => K * θ * Real.exp ((d : ℝ) * γ * t₀) *
          Real.exp (-(((d : ℝ) * γ - θ) * t))) (Ioi t₀) volume := by
        have h1 := (exp_neg_integrableOn_Ioi t₀ ha).const_mul (K * θ * Real.exp ((d : ℝ) * γ * t₀))
        show Integrable _ _
        convert h1 using 2 with t
        ring_nf
      have hval2 : ∫ t in Ioi t₀, Real.exp (-(((d : ℝ) * γ - θ) * t)) =
          Real.exp (-(((d : ℝ) * γ - θ) * t₀)) / ((d : ℝ) * γ - θ) := by
        have hderiv : ∀ t ∈ Ici t₀, HasDerivAt
            (fun u : ℝ => -(Real.exp (-(((d : ℝ) * γ - θ) * u)) / ((d : ℝ) * γ - θ)))
            (Real.exp (-(((d : ℝ) * γ - θ) * t))) t := by
          intro t _
          have h1 : HasDerivAt (fun u : ℝ => -(((d : ℝ) * γ - θ) * u)) (-((d : ℝ) * γ - θ)) t := by
            have h0 := (hasDerivAt_id t).const_mul (-((d : ℝ) * γ - θ))
            have heq : (fun u : ℝ => -(((d : ℝ) * γ - θ) * u)) = fun u => -((d : ℝ) * γ - θ) * u := by
              ext u; ring
            rw [heq]
            simpa using h0
          refine ((h1.exp.div_const ((d : ℝ) * γ - θ)).neg).congr_deriv ?_
          field_simp [ha.ne']
        have hlim : Tendsto (fun u : ℝ => -(Real.exp (-(((d : ℝ) * γ - θ) * u)) / ((d : ℝ) * γ - θ)))
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun u : ℝ => -(((d : ℝ) * γ - θ) * u)) atTop atBot :=
            tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha)
          have h2 := (Real.tendsto_exp_atBot.comp h1).div_const ((d : ℝ) * γ - θ)
          simpa using h2.neg
        have hbase : IntegrableOn (fun t : ℝ => Real.exp (-(((d : ℝ) * γ - θ) * t))) (Ioi t₀) volume := by
          have h1 := exp_neg_integrableOn_Ioi t₀ ha
          have heq : (fun t : ℝ => Real.exp (-(((d : ℝ) * γ - θ) * t))) =
              fun t => Real.exp (-((d : ℝ) * γ - θ) * t) := by ext t; ring_nf
          rw [heq]; exact h1
        have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hbase hlim
        simpa using hftc
      refine hle2.trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ => by positivity),
        integral_const_mul, hval2]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [mul_div_assoc', mul_assoc (K * θ), ← Real.exp_add]
      have harg : (d : ℝ) * γ * t₀ + -(((d : ℝ) * γ - θ) * t₀) = θ * t₀ := by ring
      rw [harg]
      ring
    have htotal : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * minWeight hd0 weight (n + 1) ω)) ∂μ ≤
        ENNReal.ofReal (C' * Real.exp (θ * c' * ((n + 1 : ℕ) : ℝ))) := by
      rw [hlc, hsplit, lintegral_union measurableSet_Ioi hdisj_io, ← add_assoc]
      calc (1 + ∫⁻ t in Ioc (0 : ℝ) t₀, ENNReal.ofReal (θ * Real.exp (θ * t)) *
              μ {ω | t ≤ minWeight hd0 weight (n + 1) ω}) +
            ∫⁻ t in Ioi t₀, ENNReal.ofReal (θ * Real.exp (θ * t)) *
              μ {ω | t ≤ minWeight hd0 weight (n + 1) ω}
          ≤ ENNReal.ofReal (Real.exp (θ * t₀)) +
              ENNReal.ofReal (K * θ / ((d : ℝ) * γ - θ) * Real.exp (θ * t₀)) := add_le_add hint1 hint2
        _ = ENNReal.ofReal (C' * Real.exp (θ * t₀)) := by
            rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]
            congr 1; dsimp only [C']; ring
        _ ≤ ENNReal.ofReal (C' * Real.exp (θ * c' * ((n + 1 : ℕ) : ℝ))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hle_t : θ * t₀ ≤ θ * c' * ((n + 1 : ℕ) : ℝ) := by
              dsimp only [t₀]; push_cast; nlinarith
            gcongr
    have hint_fin : Integrable (fun ω => Real.exp (θ * minWeight hd0 weight (n + 1) ω)) μ := by
      refine ⟨((measurable_const.mul hX_meas).exp).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun ω => ‖Real.exp (θ * minWeight hd0 weight (n + 1) ω)‖ₑ) =
          fun ω => ENNReal.ofReal (Real.exp (θ * minWeight hd0 weight (n + 1) ω)) := by
        ext ω; exact Real.enorm_eq_ofReal (Real.exp_nonneg _)
      rw [heq]
      exact lt_of_le_of_lt htotal ENNReal.ofReal_lt_top
    refine ⟨hint_fin, ?_⟩
    rw [mgf, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.exp_nonneg _)
      hint_fin.aestronglyMeasurable]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr

lemma mgf_all_theta_lt_one (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    let hsub := subadditive_integral_minWeight hd h_indep h_dist
    let hd0 : 0 < d := by omega
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
      Integrable (fun ω => Real.exp (θ * minWeight hd0 weight n ω)) μ ∧
      mgf (minWeight hd0 weight n) μ θ ≤ C * Real.exp (θ * (hsub.lim + ε) * (n : ℝ)) := by
  intro hsub hd0
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd0
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc'_pos : 0 < hsub.lim + ε := by
    have := limit_constant_pos hd h_indep h_dist; linarith
  rcases spine_mgf_initial_bound hd h_indep h_dist hε with ⟨θ₀, hθ₀_pos, hθ₀_lt, C₀, hC₀, hbound₀⟩
  let η : ℝ := (1 + θ) / 2
  have hθ_lt_η : θ < η := by dsimp only [η]; linarith
  have hη_lt1 : η < 1 := by dsimp only [η]; linarith
  have hη_pos : 0 < η := by linarith
  by_cases hcase : η / (d : ℝ) ≤ θ₀
  · have hθ_lt_dθ₀ : θ < (d : ℝ) * θ₀ := by
      have : η ≤ (d : ℝ) * θ₀ := by rwa [div_le_iff₀ hd_pos, mul_comm] at hcase
      linarith
    exact exponent_multiplier hd h_indep h_dist hθ₀_pos hθ₀_lt hc'_pos hC₀ hθ0 hθ_lt_dθ₀ hbound₀
  · push Not at hcase
    let P : ℝ → Prop := fun γ =>
      ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
        Integrable (fun ω => Real.exp (γ * minWeight hd0 weight n ω)) μ ∧
        mgf (minWeight hd0 weight n) μ γ ≤ C * Real.exp (γ * (hsub.lim + ε) * (n : ℝ))
    have hstep : ∀ k : ℕ, P (min (η / (d : ℝ)) ((3 / 2 : ℝ) ^ k * θ₀)) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, one_mul, min_eq_right hcase.le]
        exact ⟨C₀, hC₀, hbound₀⟩
      | succ k ih =>
        rcases ih with ⟨Ck, hCk, hbk⟩
        let γk := min (η / (d : ℝ)) ((3 / 2 : ℝ) ^ k * θ₀)
        let γnext := min (η / (d : ℝ)) ((3 / 2 : ℝ) ^ (k + 1) * θ₀)
        have hγk_pos : 0 < γk := lt_min (by positivity) (by positivity)
        have hγk_lt : γk < 1 / (d : ℝ) := by
          calc γk ≤ η / (d : ℝ) := min_le_left _ _
            _ < 1 / (d : ℝ) := div_lt_div_of_pos_right hη_lt1 hd_pos
        have hγnext_pos : 0 < γnext := lt_min (by positivity) (by positivity)
        have hγnext_lt : γnext < (d : ℝ) * γk := by
          by_cases hle : (3 / 2 : ℝ) ^ k * θ₀ ≤ η / (d : ℝ)
          · have hγk_eq : γk = (3 / 2 : ℝ) ^ k * θ₀ := min_eq_right hle
            calc γnext ≤ (3 / 2 : ℝ) ^ (k + 1) * θ₀ := min_le_right _ _
              _ = (3 / 2 : ℝ) * γk := by rw [hγk_eq, pow_succ']; ring
              _ < (d : ℝ) * γk := mul_lt_mul_of_pos_right (by linarith) hγk_pos
          · push Not at hle
            have hγk_eq : γk = η / (d : ℝ) := min_eq_left hle.le
            calc γnext ≤ η / (d : ℝ) := min_le_left _ _
              _ = 1 * γk := by rw [hγk_eq, one_mul]
              _ < (d : ℝ) * γk := mul_lt_mul_of_pos_right (by linarith) hγk_pos
        exact exponent_multiplier hd h_indep h_dist hγk_pos hγk_lt hc'_pos hCk hγnext_pos hγnext_lt hbk
    have htend_pow : Tendsto (fun k : ℕ => (3 / 2 : ℝ) ^ k * θ₀) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hθ₀_pos
    obtain ⟨k, hk⟩ := (htend_pow.eventually (Ici_mem_atTop (η / (d : ℝ)))).exists
    have hP_ηd : P (η / (d : ℝ)) := by
      have := hstep k
      rwa [min_eq_left hk] at this
    rcases hP_ηd with ⟨Cη, hCη, hbη⟩
    have hηd_pos : 0 < η / (d : ℝ) := by positivity
    have hηd_lt : η / (d : ℝ) < 1 / (d : ℝ) := div_lt_div_of_pos_right hη_lt1 hd_pos
    have hθ_lt_dηd : θ < (d : ℝ) * (η / (d : ℝ)) := by
      rw [mul_div_cancel₀ η hd_pos.ne']; exact hθ_lt_η
    exact exponent_multiplier hd h_indep h_dist hηd_pos hηd_lt hc'_pos hCη hθ0 hθ_lt_dηd hbη

lemma upper_tail_limsup (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx : (subadditive_integral_minWeight hd h_indep h_dist).lim < x) :
    limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici x))) atTop ≤
      -((x - (subadditive_integral_minWeight hd h_indep h_dist).lim : ℝ) : EReal) := by
  let hsub := subadditive_integral_minWeight hd h_indep h_dist
  have hd0 : 0 < d := by omega
  refine ereal_le_of_forall_real_gt fun a ha => ?_
  have ha_gt : -(x - hsub.lim) < a := by
    have h1 : ((-(x - hsub.lim) : ℝ) : EReal) < (a : EReal) := by
      rw [EReal.coe_neg]; exact ha
    exact EReal.coe_lt_coe_iff.1 h1
  let gap := a + (x - hsub.lim)
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  have hx_sub : 0 < x - hsub.lim := sub_pos.2 hx
  let ε : ℝ := min ((x - hsub.lim) / 2) (gap / 4)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  let θ : ℝ := max (1 / 2) (1 - gap / (4 * (x - hsub.lim)))
  have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ1 : θ < 1 := max_lt (by norm_num) (by
    have : 0 < gap / (4 * (x - hsub.lim)) := by positivity
    linarith)
  rcases mgf_all_theta_lt_one hd h_indep h_dist hθ0 hθ1 hε with ⟨C, hC, hmgf⟩
  have hrate : -θ * (x - (hsub.lim + ε)) ≤ a := by
    have h1 : 1 - gap / (4 * (x - hsub.lim)) ≤ θ := le_max_right _ _
    have h2 : ε ≤ gap / 4 := min_le_right _ _
    have h3 : (1 - θ) * (x - hsub.lim) ≤ gap / 4 := by
      have : 1 - θ ≤ gap / (4 * (x - hsub.lim)) := by linarith
      calc (1 - θ) * (x - hsub.lim)
          ≤ gap / (4 * (x - hsub.lim)) * (x - hsub.lim) :=
            mul_le_mul_of_nonneg_right this hx_sub.le
        _ = gap / 4 := by field_simp [hx_sub.ne']
    have h4 : θ * ε ≤ ε := mul_le_of_le_one_left hε.le hθ1.le
    dsimp only [gap] at h2 h3
    nlinarith
  have hup : limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici x))) atTop ≤
      ((-θ * (x - (hsub.lim + ε)) : ℝ) : EReal) := by
    refine limsup_scaledLog_le_of_exp_upper (C := C) (by linarith) (fun _ => prob_le_one) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hpre : minAverage weight n ⁻¹' Ici x = {ω | (n : ℝ) * x ≤ minWeight hd0 weight n ω} := by
      ext ω
      simp only [mem_preimage, mem_Ici, mem_ofPred_eq, minAverage_eq_minWeight_div hd0 weight hn ω,
        le_div_iff₀ hn_pos]
      rw [mul_comm]
    rw [hpre]
    have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := minWeight hd0 weight n)
      (t := θ) (ε := (n : ℝ) * x) hθ0.le (hmgf n).1
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    refine ENNReal.ofReal_le_ofReal (hch.trans ?_)
    calc Real.exp (-θ * ((n : ℝ) * x)) * mgf (minWeight hd0 weight n) μ θ
        ≤ Real.exp (-θ * ((n : ℝ) * x)) * (C * Real.exp (θ * (hsub.lim + ε) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (hmgf n).2 (Real.exp_nonneg _)
      _ = C * Real.exp ((n : ℝ) * (-θ * (x - (hsub.lim + ε)))) := by
          rw [mul_comm (Real.exp _) (C * _), mul_assoc, ← Real.exp_add]
          congr 2; ring
  exact hup.trans (EReal.coe_le_coe_iff.2 hrate)

end UpperTail

/-! ### Part 6D: Lower Tail Rate Function `I_minus` via Fekete Subadditivity -/

section LowerTailRate

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {weight : Edge d → Ω → ℝ}

noncomputable def expCdfVal (d : ℕ) (x : ℝ) : ℝ :=
  1 - Real.exp (-(1 / (d : ℝ) * x))

lemma expCdfVal_pos (hd : 0 < d) {x : ℝ} (hx : 0 < x) : 0 < expCdfVal d x := by
  dsimp only [expCdfVal]
  have hpos : 0 < 1 / (d : ℝ) * x := by positivity
  have : Real.exp (-(1 / (d : ℝ) * x)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  linarith

lemma expCdfVal_le_one (_hd : 0 < d) {x : ℝ} (_hx : 0 ≤ x) : expCdfVal d x ≤ 1 := by
  dsimp only [expCdfVal]
  linarith [Real.exp_nonneg (-(1 / (d : ℝ) * x))]

noncomputable def lowerProb (hd : 0 < d) (μ : Measure Ω) (weight : Edge d → Ω → ℝ)
    (n : ℕ) (x : ℝ) : ℝ :=
  μ.real {ω | minWeight hd weight n ω ≤ (n : ℝ) * x}

lemma lowerProb_zero (hd : 0 < d) (x : ℝ) : lowerProb hd μ weight 0 x = 1 := by
  simp [lowerProb, minWeight_zero]

lemma lowerProb_le_one (hd : 0 < d) (n : ℕ) (x : ℝ) : lowerProb hd μ weight n x ≤ 1 :=
  measureReal_le_one

lemma lowerProb_pos (hd : 0 < d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (expCdfVal d x) ^ n ≤ lowerProb hd μ weight n x := by
  have hr : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hsub : (⋂ k ∈ Finset.range n, {ω | weight (spineEdge hd k) ω ≤ x}) ⊆
      {ω | minWeight hd weight n ω ≤ (n : ℝ) * x} := by
    intro ω hω
    simp only [mem_iInter, Finset.mem_range] at hω
    calc minWeight hd weight n ω
        ≤ ∑ k ∈ Finset.range n, weight (spineEdge hd k) ω := minWeight_le_spine_sum hd n ω
      _ ≤ ∑ _k ∈ Finset.range n, x := Finset.sum_le_sum fun k hk => hω k (Finset.mem_range.1 hk)
      _ = (n : ℝ) * x := by simp
  have hW_indep : iIndepFun (fun k => weight (spineEdge hd k)) μ :=
    h_indep.precomp (spineEdge_injective hd)
  have hmeas : μ (⋂ k ∈ Finset.range n, {ω | weight (spineEdge hd k) ω ≤ x}) =
      ENNReal.ofReal ((expCdfVal d x) ^ n) := by
    have h := hW_indep.measure_inter_preimage_eq_mul (Finset.range n)
      (sets := fun _ => Iic x) (fun _ _ => measurableSet_Iic)
    have hterm : ∀ k ∈ Finset.range n, μ (weight (spineEdge hd k) ⁻¹' Iic x) =
        ENNReal.ofReal (expCdfVal d x) := fun k _ =>
      map_exp_Iic hr hx.le (h_dist _).1 (h_dist _).2
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range,
      ← ENNReal.ofReal_pow (expCdfVal_pos hd hx).le] at h
    exact h
  have hle : ENNReal.ofReal ((expCdfVal d x) ^ n) ≤ μ {ω | minWeight hd weight n ω ≤ (n : ℝ) * x} := by
    rw [← hmeas]; exact measure_mono hsub
  have htr := ENNReal.toReal_mono (measure_ne_top μ _) hle
  rwa [ENNReal.toReal_ofReal (pow_nonneg (expCdfVal_pos hd hx).le n)] at htr

lemma lowerProb_succ_ge (hd : 0 < d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    expCdfVal d x * lowerProb hd μ weight n x ≤ lowerProb hd μ weight (n + 1) x := by
  have hr : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  let i0 : Fin d := ⟨0, hd⟩
  have hsub : ({ω | weight (rootEdge i0) ω ≤ x} ∩
      {ω | minWeight hd (shiftWeight weight [i0]) n ω ≤ (n : ℝ) * x}) ⊆
      {ω | minWeight hd weight (n + 1) ω ≤ ((n + 1 : ℕ) : ℝ) * x} := by
    intro ω ⟨h1, h2⟩
    change weight (rootEdge i0) ω ≤ x at h1
    change minWeight hd (shiftWeight weight [i0]) n ω ≤ (n : ℝ) * x at h2
    show minWeight hd weight (n + 1) ω ≤ ((n + 1 : ℕ) : ℝ) * x
    have hle := minWeight_succ_le hd weight i0 n ω
    push_cast
    linarith
  have hdisj : Disjoint ({rootEdge i0} : Finset (Edge d))
      ((edgesUpTo d n).image (prependEdge [i0])) := by
    rw [Finset.disjoint_singleton_left]
    exact rootEdge_not_mem_image_prepend i0 _
  have hind_fin := h_indep.indepFun_finset {rootEdge i0}
    ((edgesUpTo d n).image (prependEdge [i0])) hdisj (fun e => (h_dist e).1)
  have hpair : IndepFun (weight (rootEdge i0)) (minWeight hd (shiftWeight weight [i0]) n) μ := by
    have hf1 : Measurable fun f : ({rootEdge i0} : Finset (Edge d)) → ℝ =>
        f ⟨rootEdge i0, Finset.mem_singleton_self _⟩ := measurable_pi_apply _
    have hf2 : Measurable fun f : ((edgesUpTo d n).image (prependEdge [i0])) → ℝ =>
        minWeightOfFinset hd n (fun e => f ⟨prependEdge [i0] e.1, Finset.mem_image_of_mem _ e.2⟩) :=
      (measurable_minWeightOfFinset hd n).comp (measurable_pi_lambda _ fun e => measurable_pi_apply _)
    have hcomp := hind_fin.comp hf1 hf2
    have heq2 : minWeight hd (shiftWeight weight [i0]) n =
        (fun f : ((edgesUpTo d n).image (prependEdge [i0])) → ℝ =>
          minWeightOfFinset hd n (fun e => f ⟨prependEdge [i0] e.1, Finset.mem_image_of_mem _ e.2⟩)) ∘
        (fun a (e : (edgesUpTo d n).image (prependEdge [i0])) => weight e.1 a) := by
      ext ω; simp [Function.comp_apply, minWeight_shift_eq_ofFinset]
    rw [heq2]; exact hcomp
  have hinter := hpair.measure_inter_preimage_eq_mul (Iic x) (Iic ((n : ℝ) * x))
    measurableSet_Iic measurableSet_Iic
  have hsh := (identDistrib_shift_minWeight hd h_indep h_dist [i0] n).measure_mem_eq
    (measurableSet_Iic (a := (n : ℝ) * x))
  have h1 : μ (weight (rootEdge i0) ⁻¹' Iic x) = ENNReal.ofReal (expCdfVal d x) :=
    map_exp_Iic hr hx.le (h_dist _).1 (h_dist _).2
  have hle : ENNReal.ofReal (expCdfVal d x) * μ (minWeight hd weight n ⁻¹' Iic ((n : ℝ) * x)) ≤
      μ {ω | minWeight hd weight (n + 1) ω ≤ ((n + 1 : ℕ) : ℝ) * x} := by
    rw [← h1, ← hsh, ← hinter]
    exact measure_mono hsub
  have htr := ENNReal.toReal_mono (measure_ne_top μ _) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (expCdfVal_pos hd hx).le] at htr
  exact htr

lemma lowerProb_add_two_ge (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (n₁ n₂ : ℕ) {x₁ x₂ x₀ : ℝ} (hx₀ : 0 < x₀)
    (hsum : 2 * x₀ + (n₁ : ℝ) * x₁ + (n₂ : ℝ) * x₂ ≤ ((n₁ + n₂ + 2 : ℕ) : ℝ) * x₀) :
    (expCdfVal d x₀) ^ 2 * lowerProb (by omega) μ weight n₁ x₁ *
        lowerProb (by omega) μ weight n₂ x₂ ≤
      lowerProb (by omega) μ weight (n₁ + n₂ + 2) x₀ := by
  have hd0 : 0 < d := by omega
  have hr : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  let i0 : Fin d := ⟨0, hd0⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let S4 : Fin 4 → Finset (Edge d) := fun j =>
    match j with
    | ⟨0, _⟩ => {rootEdge i0}
    | ⟨1, _⟩ => (edgesUpTo d n₁).image (prependEdge [i0])
    | ⟨2, _⟩ => {rootEdge i1}
    | ⟨3, _⟩ => (edgesUpTo d n₂).image (prependEdge [i1])
  have hdisj4 : Pairwise fun a b : Fin 4 => Disjoint (S4 a) (S4 b) := by
    have hbr := disjoint_lift_branch h01 (edgesUpTo d n₁) (edgesUpTo d n₂)
    have hbr' := disjoint_lift_branch h01.symm (edgesUpTo d n₂) (edgesUpTo d n₁)
    have hs0 : ({rootEdge i0} : Finset (Edge d)) ⊆ insert (rootEdge i0) ((edgesUpTo d n₁).image (prependEdge [i0])) :=
      fun e he => Finset.mem_singleton.1 he ▸ Finset.mem_insert_self _ _
    have hs1 : (edgesUpTo d n₁).image (prependEdge [i0]) ⊆ insert (rootEdge i0) ((edgesUpTo d n₁).image (prependEdge [i0])) :=
      Finset.subset_insert _ _
    have hs2 : ({rootEdge i1} : Finset (Edge d)) ⊆ insert (rootEdge i1) ((edgesUpTo d n₂).image (prependEdge [i1])) :=
      fun e he => Finset.mem_singleton.1 he ▸ Finset.mem_insert_self _ _
    have hs3 : (edgesUpTo d n₂).image (prependEdge [i1]) ⊆ insert (rootEdge i1) ((edgesUpTo d n₂).image (prependEdge [i1])) :=
      Finset.subset_insert _ _
    intro a b hab
    fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
    · exact Finset.disjoint_singleton_left.2 (rootEdge_not_mem_image_prepend i0 _)
    · exact hbr.mono hs0 hs2
    · exact hbr.mono hs0 hs3
    · exact Finset.disjoint_singleton_right.2 (rootEdge_not_mem_image_prepend i0 _)
    · exact hbr.mono hs1 hs2
    · exact hbr.mono hs1 hs3
    · exact hbr'.mono hs2 hs0
    · exact hbr'.mono hs2 hs1
    · exact Finset.disjoint_singleton_left.2 (rootEdge_not_mem_image_prepend i1 _)
    · exact hbr'.mono hs3 hs0
    · exact hbr'.mono hs3 hs1
    · exact Finset.disjoint_singleton_right.2 (rootEdge_not_mem_image_prepend i1 _)
  let g4 : ∀ j : Fin 4, (S4 j → ℝ) → ℝ := fun j =>
    match j with
    | ⟨0, _⟩ => fun f => f ⟨rootEdge i0, Finset.mem_singleton_self _⟩
    | ⟨1, _⟩ => fun f => minWeightOfFinset hd0 n₁ (fun e => f ⟨prependEdge [i0] e.1, Finset.mem_image_of_mem _ e.2⟩)
    | ⟨2, _⟩ => fun f => f ⟨rootEdge i1, Finset.mem_singleton_self _⟩
    | ⟨3, _⟩ => fun f => minWeightOfFinset hd0 n₂ (fun e => f ⟨prependEdge [i1] e.1, Finset.mem_image_of_mem _ e.2⟩)
  have hg4 : ∀ j : Fin 4, Measurable (g4 j) := by
    intro j
    fin_cases j
    · exact measurable_pi_apply _
    · exact (measurable_minWeightOfFinset hd0 n₁).comp (measurable_pi_lambda _ fun e => measurable_pi_apply _)
    · exact measurable_pi_apply _
    · exact (measurable_minWeightOfFinset hd0 n₂).comp (measurable_pi_lambda _ fun e => measurable_pi_apply _)
  have hind4 := iIndepFun_disjoint_blocks h_indep (fun e => (h_dist e).1) S4 hdisj4 g4 hg4
  let Z4 : Fin 4 → Ω → ℝ := fun j ω => g4 j (fun e : S4 j => weight e.1 ω)
  let sets4 : Fin 4 → Set ℝ := ![Iic x₀, Iic ((n₁ : ℝ) * x₁), Iic x₀, Iic ((n₂ : ℝ) * x₂)]
  have hsets4 : ∀ j ∈ (Finset.univ : Finset (Fin 4)), MeasurableSet (sets4 j) := by
    intro j _; fin_cases j <;> exact measurableSet_Iic
  have hprod := hind4.measure_inter_preimage_eq_mul Finset.univ hsets4
  have hsub : (⋂ j ∈ (Finset.univ : Finset (Fin 4)), Z4 j ⁻¹' sets4 j) ⊆
      {ω | minWeight hd0 weight (n₁ + n₂ + 2) ω ≤ ((n₁ + n₂ + 2 : ℕ) : ℝ) * x₀} := by
    intro ω hω
    simp only [mem_iInter, Finset.mem_univ, true_implies, mem_preimage] at hω
    have h0 : weight (rootEdge i0) ω ≤ x₀ := hω 0
    have h1 : minWeight hd0 (shiftWeight weight [i0]) n₁ ω ≤ (n₁ : ℝ) * x₁ := by
      simpa [Z4, g4, sets4, minWeight_shift_eq_ofFinset] using hω 1
    have h2 : weight (rootEdge i1) ω ≤ x₀ := hω 2
    have h3 : minWeight hd0 (shiftWeight weight [i1]) n₂ ω ≤ (n₂ : ℝ) * x₂ := by
      simpa [Z4, g4, sets4, minWeight_shift_eq_ofFinset] using hω 3
    have hmin := minWeight_add_two_le hd0 weight h01 n₁ n₂ ω
    show minWeight hd0 weight (n₁ + n₂ + 2) ω ≤ ((n₁ + n₂ + 2 : ℕ) : ℝ) * x₀
    linarith
  have hle_meas : (∏ j : Fin 4, μ (Z4 j ⁻¹' sets4 j)) ≤
      μ {ω | minWeight hd0 weight (n₁ + n₂ + 2) ω ≤ ((n₁ + n₂ + 2 : ℕ) : ℝ) * x₀} := by
    rw [← hprod]; exact measure_mono hsub
  have hm0 : μ (Z4 0 ⁻¹' sets4 0) = ENNReal.ofReal (expCdfVal d x₀) :=
    map_exp_Iic hr hx₀.le (h_dist _).1 (h_dist _).2
  have hm2 : μ (Z4 2 ⁻¹' sets4 2) = ENNReal.ofReal (expCdfVal d x₀) :=
    map_exp_Iic hr hx₀.le (h_dist _).1 (h_dist _).2
  have hm1 : μ (Z4 1 ⁻¹' sets4 1) = μ {ω | minWeight hd0 weight n₁ ω ≤ (n₁ : ℝ) * x₁} := by
    have heq : Z4 1 = minWeight hd0 (shiftWeight weight [i0]) n₁ := by
      ext ω; simp [Z4, g4, minWeight_shift_eq_ofFinset]
    rw [heq]
    exact (identDistrib_shift_minWeight hd0 h_indep h_dist [i0] n₁).measure_mem_eq measurableSet_Iic
  have hm3 : μ (Z4 3 ⁻¹' sets4 3) = μ {ω | minWeight hd0 weight n₂ ω ≤ (n₂ : ℝ) * x₂} := by
    have heq : Z4 3 = minWeight hd0 (shiftWeight weight [i1]) n₂ := by
      ext ω; simp [Z4, g4, minWeight_shift_eq_ofFinset]
    rw [heq]
    exact (identDistrib_shift_minWeight hd0 h_indep h_dist [i1] n₂).measure_mem_eq measurableSet_Iic
  rw [Fin.prod_univ_four, hm0, hm1, hm2, hm3] at hle_meas
  have htr := ENNReal.toReal_mono (measure_ne_top μ _) hle_meas
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (expCdfVal_pos hd0 hx₀).le] at htr
  dsimp only [lowerProb, measureReal_def]
  linarith [show expCdfVal d x₀ * (μ {ω | minWeight hd0 weight n₁ ω ≤ (n₁ : ℝ) * x₁}).toReal *
      expCdfVal d x₀ * (μ {ω | minWeight hd0 weight n₂ ω ≤ (n₂ : ℝ) * x₂}).toReal =
      (expCdfVal d x₀) ^ 2 * (μ {ω | minWeight hd0 weight n₁ ω ≤ (n₁ : ℝ) * x₁}).toReal *
      (μ {ω | minWeight hd0 weight n₂ ω ≤ (n₂ : ℝ) * x₂}).toReal by ring]

noncomputable def lowerSubSeq (hd : 0 < d) (μ : Measure Ω) (weight : Edge d → Ω → ℝ)
    (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -Real.log (expCdfVal d x)
  | n + 2 => -Real.log ((expCdfVal d x) ^ 2 * lowerProb hd μ weight n x)

lemma lowerSubSeq_nonneg (hd : 0 < d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx : 0 < x) (m : ℕ) :
    0 ≤ lowerSubSeq hd μ weight x m := by
  have hq0 : 0 < expCdfVal d x := expCdfVal_pos hd hx
  have hq1 : expCdfVal d x ≤ 1 := expCdfVal_le_one hd hx.le
  match m with
  | 0 => simp [lowerSubSeq]
  | 1 =>
    simp only [lowerSubSeq, Left.nonneg_neg_iff]
    exact Real.log_nonpos hq0.le hq1
  | n + 2 =>
    simp only [lowerSubSeq, Left.nonneg_neg_iff]
    have hp0 : 0 < lowerProb hd μ weight n x :=
      lt_of_lt_of_le (pow_pos hq0 n) (lowerProb_pos hd h_indep h_dist n hx)
    have hp1 : lowerProb hd μ weight n x ≤ 1 := lowerProb_le_one hd n x
    have hprod_le : (expCdfVal d x) ^ 2 * lowerProb hd μ weight n x ≤ 1 := by
      have : (expCdfVal d x) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    exact Real.log_nonpos (by positivity) hprod_le

lemma subadditive_lowerSubSeq (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    Subadditive (lowerSubSeq (by omega) μ weight x) := by
  have hd0 : 0 < d := by omega
  have hq0 : 0 < expCdfVal d x := expCdfVal_pos hd0 hx
  intro m₁ m₂
  match m₁, m₂ with
  | 0, m₂ => simp [lowerSubSeq]
  | m₁, 0 => simp [lowerSubSeq]
  | 1, 1 =>
    simp only [lowerSubSeq, lowerProb_zero, mul_one, Real.log_pow, Nat.cast_ofNat]
    ring_nf; rfl
  | 1, n₂ + 2 =>
    rw [show 1 + (n₂ + 2) = (n₂ + 1) + 2 by omega]
    simp only [lowerSubSeq]
    have hp0 : 0 < lowerProb hd0 μ weight n₂ x :=
      lt_of_lt_of_le (pow_pos hq0 n₂) (lowerProb_pos hd0 h_indep h_dist n₂ hx)
    have hstep := lowerProb_succ_ge hd0 h_indep h_dist n₂ hx
    have hmul : expCdfVal d x * ((expCdfVal d x) ^ 2 * lowerProb hd0 μ weight n₂ x) ≤
        (expCdfVal d x) ^ 2 * lowerProb hd0 μ weight (n₂ + 1) x := by
      calc expCdfVal d x * ((expCdfVal d x) ^ 2 * lowerProb hd0 μ weight n₂ x)
          = (expCdfVal d x) ^ 2 * (expCdfVal d x * lowerProb hd0 μ weight n₂ x) := by ring
        _ ≤ (expCdfVal d x) ^ 2 * lowerProb hd0 μ weight (n₂ + 1) x :=
            mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
    have hlog := Real.log_le_log (by positivity) hmul
    rw [Real.log_mul hq0.ne' (by positivity)] at hlog
    linarith
  | n₁ + 2, 1 =>
    rw [show (n₁ + 2) + 1 = (n₁ + 1) + 2 by omega]
    simp only [lowerSubSeq]
    have hp0 : 0 < lowerProb hd0 μ weight n₁ x :=
      lt_of_lt_of_le (pow_pos hq0 n₁) (lowerProb_pos hd0 h_indep h_dist n₁ hx)
    have hstep := lowerProb_succ_ge hd0 h_indep h_dist n₁ hx
    have hmul : ((expCdfVal d x) ^ 2 * lowerProb hd0 μ weight n₁ x) * expCdfVal d x ≤
        (expCdfVal d x) ^ 2 * lowerProb hd0 μ weight (n₁ + 1) x := by
      calc ((expCdfVal d x) ^ 2 * lowerProb hd0 μ weight n₁ x) * expCdfVal d x
          = (expCdfVal d x) ^ 2 * (expCdfVal d x * lowerProb hd0 μ weight n₁ x) := by ring
        _ ≤ (expCdfVal d x) ^ 2 * lowerProb hd0 μ weight (n₁ + 1) x :=
            mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
    have hlog := Real.log_le_log (by positivity) hmul
    rw [Real.log_mul (by positivity) hq0.ne'] at hlog
    linarith
  | n₁ + 2, n₂ + 2 =>
    rw [show (n₁ + 2) + (n₂ + 2) = (n₁ + n₂ + 2) + 2 by omega]
    simp only [lowerSubSeq]
    have hp1 : 0 < lowerProb hd0 μ weight n₁ x :=
      lt_of_lt_of_le (pow_pos hq0 n₁) (lowerProb_pos hd0 h_indep h_dist n₁ hx)
    have hp2 : 0 < lowerProb hd0 μ weight n₂ x :=
      lt_of_lt_of_le (pow_pos hq0 n₂) (lowerProb_pos hd0 h_indep h_dist n₂ hx)
    have hstep := lowerProb_add_two_ge hd h_indep h_dist n₁ n₂ hx (by push_cast; ring_nf; rfl)
    have hmul : ((expCdfVal d x) ^ 2 * lowerProb hd0 μ weight n₁ x) *
        ((expCdfVal d x) ^ 2 * lowerProb hd0 μ weight n₂ x) ≤
        (expCdfVal d x) ^ 2 * lowerProb hd0 μ weight (n₁ + n₂ + 2) x := by
      calc ((expCdfVal d x) ^ 2 * lowerProb hd0 μ weight n₁ x) *
            ((expCdfVal d x) ^ 2 * lowerProb hd0 μ weight n₂ x)
          = (expCdfVal d x) ^ 2 * ((expCdfVal d x) ^ 2 * lowerProb hd0 μ weight n₁ x *
              lowerProb hd0 μ weight n₂ x) := by ring
        _ ≤ (expCdfVal d x) ^ 2 * lowerProb hd0 μ weight (n₁ + n₂ + 2) x :=
            mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
    have hlog := Real.log_le_log (by positivity) hmul
    rw [Real.log_mul (by positivity) (by positivity)] at hlog
    linarith

noncomputable def lowerRate (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (x : ℝ) : ℝ :=
  if hx : 0 < x then (subadditive_lowerSubSeq hd h_indep h_dist hx).lim else 0

lemma tendsto_neg_log_lowerProb (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => -(Real.log (lowerProb (by omega) μ weight n x) / (n : ℝ)))
      atTop (𝓝 (lowerRate hd h_indep h_dist x)) := by
  have hd0 : 0 < d := by omega
  have hsub := subadditive_lowerSubSeq hd h_indep h_dist hx
  have hbdd : BddBelow (range fun m => lowerSubSeq hd0 μ weight x m / (m : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact div_nonneg (lowerSubSeq_nonneg hd0 h_indep h_dist hx m) (Nat.cast_nonneg m)
  have htend_m : Tendsto (fun m => lowerSubSeq hd0 μ weight x m / (m : ℝ)) atTop (𝓝 hsub.lim) :=
    hsub.tendsto_lim hbdd
  have htend_sh : Tendsto (fun n => lowerSubSeq hd0 μ weight x (n + 2) / ((n + 2 : ℕ) : ℝ))
      atTop (𝓝 hsub.lim) := htend_m.comp (tendsto_add_atTop_nat 2)
  have hratio : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + 2 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    push_cast; field_simp [hnp.ne']
  have hlog_q : Tendsto (fun n : ℕ => (2 * Real.log (expCdfVal d x)) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcomb := (hratio.mul htend_sh).add hlog_q
  rw [one_mul, add_zero] at hcomb
  have hrate_eq : lowerRate hd h_indep h_dist x = hsub.lim := by simp [lowerRate, hx]
  rw [hrate_eq]
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hq0 : 0 < expCdfVal d x := expCdfVal_pos hd0 hx
  have hp0 : 0 < lowerProb hd0 μ weight n x :=
    lt_of_lt_of_le (pow_pos hq0 n) (lowerProb_pos hd0 h_indep h_dist n hx)
  simp only [lowerSubSeq]
  rw [Real.log_mul (pow_pos hq0 2).ne' hp0.ne', Real.log_pow, Nat.cast_ofNat]
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hnp.ne', hn2]
  ring

lemma tendsto_scaledLog_Iic (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Iic x)))
      atTop (𝓝 (-(lowerRate hd h_indep h_dist x : EReal))) := by
  have hd0 : 0 < d := by omega
  have hreal := (tendsto_neg_log_lowerProb hd h_indep h_dist hx).neg
  have hereal : Tendsto (fun n : ℕ =>
      ((-( -(Real.log (lowerProb hd0 μ weight n x) / (n : ℝ))) : ℝ) : EReal))
      atTop (𝓝 ((-(lowerRate hd h_indep h_dist x) : ℝ) : EReal)) := EReal.tendsto_coe.2 hreal
  rw [EReal.coe_neg] at hereal
  refine hereal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hpre : minAverage weight n ⁻¹' Iic x = {ω | minWeight hd0 weight n ω ≤ (n : ℝ) * x} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, minAverage_eq_minWeight_div hd0 weight hn ω,
      div_le_iff₀ hn_pos]
    rw [mul_comm]
  have hp0 : 0 < lowerProb hd0 μ weight n x :=
    lt_of_lt_of_le (pow_pos (expCdfVal_pos hd0 hx) n) (lowerProb_pos hd0 h_indep h_dist n hx)
  have hmeas_ne : μ (minAverage weight n ⁻¹' Iic x) ≠ 0 := by
    intro h0
    rw [hpre] at h0
    have : lowerProb hd0 μ weight n x = 0 := by simp [lowerProb, measureReal_def, h0]
    linarith
  rw [scaledLog_of_pos hmeas_ne, hpre]
  congr 1
  simp only [neg_neg, lowerProb, measureReal_def, div_eq_inv_mul]

lemma lowerRate_nonneg (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    0 ≤ lowerRate hd h_indep h_dist x := by
  have htend := tendsto_neg_log_lowerProb hd h_indep h_dist hx
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hq0 : 0 < expCdfVal d x := expCdfVal_pos (by omega) hx
  have hp0 : 0 < lowerProb (by omega) μ weight n x :=
    lt_of_lt_of_le (pow_pos hq0 n) (lowerProb_pos (by omega) h_indep h_dist n hx)
  have hlog : Real.log (lowerProb (by omega) μ weight n x) ≤ 0 :=
    Real.log_nonpos hp0.le (lowerProb_le_one (by omega) n x)
  have : Real.log (lowerProb (by omega) μ weight n x) / (n : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hlog (Nat.cast_nonneg n)
  linarith

lemma lowerRate_antitone (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) :
    AntitoneOn (lowerRate hd h_indep h_dist) (Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hle
  have ht1 := tendsto_neg_log_lowerProb hd h_indep h_dist hx₁
  have ht2 := tendsto_neg_log_lowerProb hd h_indep h_dist hx₂
  refine le_of_tendsto_of_tendsto' ht2 ht1 fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp
  · have hq0 : 0 < expCdfVal d x₁ := expCdfVal_pos (by omega) hx₁
    have hp1 : 0 < lowerProb (by omega) μ weight n x₁ :=
      lt_of_lt_of_le (pow_pos hq0 n) (lowerProb_pos (by omega) h_indep h_dist n hx₁)
    have hmono : lowerProb (by omega) μ weight n x₁ ≤ lowerProb (by omega) μ weight n x₂ := by
      dsimp only [lowerProb, measureReal_def]
      refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω hω => ?_)
      exact le_trans hω (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n))
    have hlog := Real.log_le_log hp1 hmono
    have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
    linarith

lemma lowerRate_midpoint (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    lowerRate hd h_indep h_dist ((x₁ + x₂) / 2) ≤
      (lowerRate hd h_indep h_dist x₁ + lowerRate hd h_indep h_dist x₂) / 2 := by
  have hd0 : 0 < d := by omega
  let x₀ := (x₁ + x₂) / 2
  have hx₀ : 0 < x₀ := by positivity
  have hq0 : 0 < expCdfVal d x₀ := expCdfVal_pos hd0 hx₀
  have ht1 := tendsto_neg_log_lowerProb hd h_indep h_dist hx₁
  have ht2 := tendsto_neg_log_lowerProb hd h_indep h_dist hx₂
  have ht0 := tendsto_neg_log_lowerProb hd h_indep h_dist hx₀
  have hsub_seq : Tendsto (fun n : ℕ => 2 * n + 2) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2) |> fun _ =>
      tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩)
  have ht0_sub := ht0.comp hsub_seq
  have hrhs_tend : Tendsto (fun n : ℕ =>
      (-(2 * Real.log (expCdfVal d x₀)) / ((2 * n + 2 : ℕ) : ℝ)) +
      ((n : ℝ) / ((2 * n + 2 : ℕ) : ℝ)) *
        (-(Real.log (lowerProb hd0 μ weight n x₁) / (n : ℝ)) +
          -(Real.log (lowerProb hd0 μ weight n x₂) / (n : ℝ))))
      atTop (𝓝 ((lowerRate hd h_indep h_dist x₁ + lowerRate hd h_indep h_dist x₂) / 2)) := by
    have h1 : Tendsto (fun n : ℕ => -(2 * Real.log (expCdfVal d x₀)) / ((2 * n + 2 : ℕ) : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hsub_seq)
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) / ((2 * n + 2 : ℕ) : ℝ)) atTop (𝓝 (1 / 2)) := by
      have ha : Tendsto (fun n : ℕ => (1 : ℝ) / (2 + 2 / (n : ℝ))) atTop (𝓝 (1 / (2 + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)) (by norm_num)
      rw [add_zero] at ha
      refine ha.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      push_cast; field_simp [hnp.ne']
    have h3 := h1.add (h2.mul (ht1.add ht2))
    simpa [div_eq_inv_mul, mul_comm] using h3
  refine le_of_tendsto_of_tendsto ht0_sub hrhs_tend ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have h2n2 : (0 : ℝ) < ((2 * n + 2 : ℕ) : ℝ) := by positivity
  have hstep := lowerProb_add_two_ge hd h_indep h_dist n n hx₀ (x₁ := x₁) (x₂ := x₂)
    (by dsimp only [x₀]; push_cast; ring_nf; rfl)
  have hidx : n + n + 2 = 2 * n + 2 := by omega
  rw [hidx] at hstep
  have hp1 : 0 < lowerProb hd0 μ weight n x₁ :=
    lt_of_lt_of_le (pow_pos (expCdfVal_pos hd0 hx₁) n) (lowerProb_pos hd0 h_indep h_dist n hx₁)
  have hp2 : 0 < lowerProb hd0 μ weight n x₂ :=
    lt_of_lt_of_le (pow_pos (expCdfVal_pos hd0 hx₂) n) (lowerProb_pos hd0 h_indep h_dist n hx₂)
  have hlog := Real.log_le_log (by positivity) hstep
  rw [Real.log_mul (by positivity) hp2.ne', Real.log_mul (pow_pos hq0 2).ne' hp1.ne',
    Real.log_pow, Nat.cast_ofNat] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog h2n2.le
  change -(Real.log (lowerProb hd0 μ weight (2 * n + 2) x₀) / ((2 * n + 2 : ℕ) : ℝ)) ≤ _
  have heq : -(2 * Real.log (expCdfVal d x₀)) / ((2 * n + 2 : ℕ) : ℝ) +
      (n : ℝ) / ((2 * n + 2 : ℕ) : ℝ) *
        (-(Real.log (lowerProb hd0 μ weight n x₁) / (n : ℝ)) +
          -(Real.log (lowerProb hd0 μ weight n x₂) / (n : ℝ))) =
      -((2 * Real.log (expCdfVal d x₀) + Real.log (lowerProb hd0 μ weight n x₁) +
          Real.log (lowerProb hd0 μ weight n x₂)) / ((2 * n + 2 : ℕ) : ℝ)) := by
    field_simp [hnp.ne', h2n2.ne']
    ring
  rw [heq]
  linarith

lemma lowerRate_convexOn (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) :
    ConvexOn ℝ (Ioi 0) (lowerRate hd h_indep h_dist) :=
  convexOn_of_antitone_midpoint (lowerRate_antitone hd h_indep h_dist)
    (fun _ hx₁ _ hx₂ => lowerRate_midpoint hd h_indep h_dist hx₁ hx₂)

lemma lowerRate_continuousOn (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) :
    ContinuousOn (lowerRate hd h_indep h_dist) (Ioi 0) :=
  continuousOn_of_convexOn_Ioi (lowerRate_convexOn hd h_indep h_dist)

lemma lowerRate_tendsto_atTop_zero (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) :
    Tendsto (lowerRate hd h_indep h_dist) (𝓝[>] 0) atTop := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd0
  have hlow_bound : ∀ x, 0 < x → x < (d : ℝ) →
      -Real.log ((2 : ℝ) ^ d * Real.exp 1 * x / (d : ℝ)) ≤ lowerRate hd h_indep h_dist x := by
    intro x hx0 hxd
    have htend := tendsto_neg_log_lowerProb hd h_indep h_dist hx0
    have hlhs : Tendsto (fun n : ℕ =>
        -(Real.log ((2 : ℝ) ^ d) / (n : ℝ)) - Real.log ((2 : ℝ) ^ d * Real.exp 1 * x / (d : ℝ)))
        atTop (𝓝 (-Real.log ((2 : ℝ) ^ d * Real.exp 1 * x / (d : ℝ)))) := by
      have h1 : Tendsto (fun n : ℕ => Real.log ((2 : ℝ) ^ d) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using h1.neg.sub_const (Real.log ((2 : ℝ) ^ d * Real.exp 1 * x / (d : ℝ)))
    refine le_of_tendsto_of_tendsto hlhs htend ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hup := union_bound_lower_tail hd0 h_indep h_dist hx0 hxd n
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    have hp0 : 0 < lowerProb hd0 μ weight n x :=
      lt_of_lt_of_le (pow_pos (expCdfVal_pos hd0 hx0) n) (lowerProb_pos hd0 h_indep h_dist n hx0)
    have hlog := Real.log_le_log hp0 htr
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_pow ((2 : ℝ) ^ d * Real.exp 1 * x / (d : ℝ)) n] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hnp.le
    rw [add_div, mul_div_cancel_left₀ _ hnp.ne'] at hdiv
    linarith
  have ht_log : Tendsto (fun x : ℝ => -Real.log ((2 : ℝ) ^ d * Real.exp 1 * x / (d : ℝ)))
      (𝓝[>] (0 : ℝ)) atTop := by
    have h1 : Tendsto (fun x : ℝ => -Real.log x) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have h2 := h1.atTop_add (tendsto_const_nhds (x := -Real.log ((2 : ℝ) ^ d * Real.exp 1 / (d : ℝ))))
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := hx
    have hmul : (2 : ℝ) ^ d * Real.exp 1 * x / (d : ℝ) =
        ((2 : ℝ) ^ d * Real.exp 1 / (d : ℝ)) * x := by ring
    rw [hmul, Real.log_mul (by positivity) hx0.ne']
    ring
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ ht_log
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hd_pos)] with x hx0 hxd
  exact hlow_bound x hx0 hxd

lemma lowerRate_eq_zero_of_ge (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx : (subadditive_integral_minWeight hd h_indep h_dist).lim ≤ x) :
    lowerRate hd h_indep h_dist x = 0 := by
  let hsub := subadditive_integral_minWeight hd h_indep h_dist
  have hd0 : 0 < d := by omega
  have hc_pos : 0 < hsub.lim := limit_constant_pos hd h_indep h_dist
  have hgt : ∀ y, hsub.lim < y → lowerRate hd h_indep h_dist y = 0 := by
    intro y hy
    have hy0 : 0 < y := lt_trans hc_pos hy
    have hup := upper_tail_limsup hd h_indep h_dist hy
    have hneg_lt : -((y - hsub.lim : ℝ) : EReal) < 0 := by
      rw [← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      linarith
    have hev_lt : ∀ᶠ n in atTop, scaledLog n (μ (minAverage weight n ⁻¹' Ici y)) <
        ((-(y - hsub.lim) / 2 : ℝ) : EReal) := by
      refine eventually_lt_of_limsup_lt (lt_of_le_of_lt hup ?_) (by isBoundedDefault)
      rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith
    have hprob_ge : ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ lowerProb hd0 μ weight n y := by
      have hα : 0 < (y - hsub.lim) / 2 := by linarith
      filter_upwards [hev_lt, eventually_ge_atTop (max 1 (Nat.ceil (Real.log 2 / ((y - hsub.lim) / 2)) + 1))]
        with n hn hn_big
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_big
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
      have hupper_y : μ.real (minAverage weight n ⁻¹' Ici y) ≤ 1 / 2 := by
        by_cases h0 : μ (minAverage weight n ⁻¹' Ici y) = 0
        · simp [measureReal_def, h0]
        · rw [scaledLog_of_pos h0, EReal.coe_lt_coe_iff] at hn
          have hpos_tr : 0 < (μ (minAverage weight n ⁻¹' Ici y)).toReal :=
            ENNReal.toReal_pos h0 (measure_ne_top μ _)
          have hlog : Real.log (μ (minAverage weight n ⁻¹' Ici y)).toReal <
              -(n : ℝ) * ((y - hsub.lim) / 2) := by
            have := mul_lt_mul_of_pos_left hn hn_pos
            rw [mul_inv_cancel_left₀ hn_pos.ne'] at this
            linarith
          have hbig : Real.log 2 < (n : ℝ) * ((y - hsub.lim) / 2) := by
            have h1 : Nat.ceil (Real.log 2 / ((y - hsub.lim) / 2)) + 1 ≤ n :=
              le_trans (le_max_right _ _) hn_big
            have h2 : Real.log 2 / ((y - hsub.lim) / 2) ≤
                (Nat.ceil (Real.log 2 / ((y - hsub.lim) / 2)) : ℝ) := Nat.le_ceil _
            have h3 : (Nat.ceil (Real.log 2 / ((y - hsub.lim) / 2)) : ℝ) + 1 ≤ (n : ℝ) := by
              exact_mod_cast h1
            have : Real.log 2 / ((y - hsub.lim) / 2) < (n : ℝ) := by linarith
            rwa [div_lt_iff₀ hα] at this
          have hlt2 : Real.log (μ (minAverage weight n ⁻¹' Ici y)).toReal < Real.log (1 / 2) := by
            rw [one_div, Real.log_inv]; linarith
          exact (Real.log_lt_log_iff hpos_tr (by norm_num)).1 hlt2 |>.le
      have hmeas_Ici : MeasurableSet (minAverage weight n ⁻¹' Ici y) :=
        measurable_minAverage hd0 (fun e => (h_dist e).1) n measurableSet_Ici
      have hcompl_sub : (minAverage weight n ⁻¹' Ici y)ᶜ ⊆
          {ω | minWeight hd0 weight n ω ≤ (n : ℝ) * y} := by
        intro ω hω
        simp only [mem_compl_iff, mem_preimage, mem_Ici, not_le] at hω
        rw [minAverage_eq_minWeight_div hd0 weight hn1 ω, div_lt_iff₀ hn_pos] at hω
        show minWeight hd0 weight n ω ≤ (n : ℝ) * y
        linarith
      have h1 : 1 / 2 ≤ μ.real (minAverage weight n ⁻¹' Ici y)ᶜ := by
        rw [probReal_compl_eq_one_sub hmeas_Ici]; linarith
      exact h1.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hcompl_sub))
    have htend := tendsto_neg_log_lowerProb hd h_indep h_dist hy0
    have hle0 : lowerRate hd h_indep h_dist y ≤ 0 := by
      have h0 : Tendsto (fun n : ℕ => -(Real.log (1 / 2 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := Real.log (1 / 2 : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop).neg
      refine le_of_tendsto_of_tendsto htend h0 ?_
      filter_upwards [hprob_ge, eventually_ge_atTop 1] with n hn hn1
      have hlog := Real.log_le_log (by norm_num) hn
      have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
      linarith
    exact le_antisymm hle0 (lowerRate_nonneg hd h_indep h_dist hy0)
  rcases eq_or_lt_of_le hx with rfl | hlt
  · -- Continuity at c_d
    have hcont := (lowerRate_continuousOn hd h_indep h_dist).continuousAt (isOpen_Ioi.mem_nhds hc_pos)
    have htend : Tendsto (fun n : ℕ => hsub.lim + ((n : ℝ) + 1)⁻¹) atTop (𝓝 hsub.lim) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h1
    have h0 : Tendsto (fun n : ℕ => lowerRate hd h_indep h_dist (hsub.lim + ((n : ℝ) + 1)⁻¹))
        atTop (𝓝 (lowerRate hd h_indep h_dist hsub.lim)) := hcont.tendsto.comp htend
    have hconst : (fun n : ℕ => lowerRate hd h_indep h_dist (hsub.lim + ((n : ℝ) + 1)⁻¹)) = fun _ => 0 := by
      ext n
      exact hgt _ (lt_add_of_pos_right _ (by positivity))
    rw [hconst] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  · exact hgt x hlt

end LowerTailRate

/-! ### Part 6E: Galton-Watson Strict Positivity, A.S. Convergence, Upper Tail Lower Bound, and LDP -/

section StrictPositivityAndLDP

variable {d : ℕ} {Ω : Type*}

def goodPath (weight : Edge d → Ω → ℝ) (A : ℝ) (v : List (Fin d)) (ω : Ω) : Prop :=
  ∀ e ∈ pathEdges v, weight e ω ≤ A

noncomputable def goodSet (weight : Edge d → Ω → ℝ) (A : ℝ) (L : ℕ) (ω : Ω) :
    Finset (List (Fin d)) := by
  classical
  exact (wordsOfLen d L).filter fun v => goodPath weight A v ω

lemma mem_goodSet {weight : Edge d → Ω → ℝ} {A : ℝ} {L : ℕ} {ω : Ω} {v : List (Fin d)} :
    v ∈ goodSet weight A L ω ↔ v ∈ wordsOfLen d L ∧ goodPath weight A v ω := by
  classical
  unfold goodSet
  exact Finset.mem_filter

noncomputable def goodCount (weight : Edge d → Ω → ℝ) (A : ℝ) (L : ℕ) (ω : Ω) : ℝ :=
  ((goodSet weight A L ω).card : ℝ)

lemma pathEdges_nil : pathEdges ([] : List (Fin d)) = ∅ := by
  ext e; simp [mem_pathEdges]

lemma pathEdges_cons (i : Fin d) (u : List (Fin d)) :
    pathEdges (i :: u) = insert (rootEdge i) ((pathEdges u).image (prependEdge [i])) := by
  ext e
  simp only [mem_pathEdges, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, hval⟩
    cases k with
    | zero =>
      left; apply Subtype.ext; simpa [rootEdge] using hval
    | succ k' =>
      right
      have hk' : k' < u.length := by simpa using hk
      have hne : u.take (k' + 1) ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp only [List.length_take, List.length_nil] at this
        omega
      refine ⟨⟨u.take (k' + 1), hne⟩, ⟨k', hk', rfl⟩, ?_⟩
      apply Subtype.ext
      simpa [prependEdge] using hval.symm
  · rintro (rfl | ⟨e₀, ⟨k', hk', hval⟩, rfl⟩)
    · refine ⟨0, by simp, by simp [rootEdge]⟩
    · refine ⟨k' + 1, by simp [hk'], ?_⟩
      simp [prependEdge, hval]

lemma goodPath_cons_iff (weight : Edge d → Ω → ℝ) (A : ℝ) (i : Fin d) (u : List (Fin d)) (ω : Ω) :
    goodPath weight A (i :: u) ω ↔
      weight (rootEdge i) ω ≤ A ∧ goodPath (shiftWeight weight [i]) A u ω := by
  simp only [goodPath, pathEdges_cons, Finset.mem_insert, Finset.mem_image, forall_eq_or_imp,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl

lemma goodCount_zero (weight : Edge d → Ω → ℝ) (A : ℝ) (ω : Ω) :
    goodCount weight A 0 ω = 1 := by
  have hset : goodSet weight A 0 ω = {[]} := by
    ext v
    rw [mem_goodSet]
    simp only [wordsOfLen, Finset.mem_singleton, goodPath]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, by simp [pathEdges_nil]⟩
  simp [goodCount, hset]

lemma goodCount_succ (weight : Edge d → Ω → ℝ) (A : ℝ) (L : ℕ) (ω : Ω) :
    goodCount weight A (L + 1) ω =
      ∑ i : Fin d, (if weight (rootEdge i) ω ≤ A then (1 : ℝ) else 0) *
        goodCount (shiftWeight weight [i]) A L ω := by
  classical
  have hset : goodSet weight A (L + 1) ω =
      (Finset.univ : Finset (Fin d)).biUnion fun i =>
        if weight (rootEdge i) ω ≤ A then
          (goodSet (shiftWeight weight [i]) A L ω).image (fun u => i :: u)
        else ∅ := by
    ext w
    simp only [goodSet, Finset.mem_filter, mem_wordsOfLen, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hlen, hgp⟩
      cases w with
      | nil => simp at hlen
      | cons a u =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have ⟨ha, hu⟩ := (goodPath_cons_iff weight A a u ω).1 hgp
        refine ⟨a, ?_⟩
        rw [if_pos ha, Finset.mem_image]
        exact ⟨u, Finset.mem_filter.2 ⟨mem_wordsOfLen.2 hlen, hu⟩, rfl⟩
    · rintro ⟨i, hi⟩
      split_ifs at hi with hwi
      · rcases Finset.mem_image.1 hi with ⟨u, hu, rfl⟩
        rcases Finset.mem_filter.1 hu with ⟨hulen, hugp⟩
        exact ⟨by simp [mem_wordsOfLen.1 hulen], (goodPath_cons_iff weight A i u ω).2 ⟨hwi, hugp⟩⟩
      · simp at hi
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d))
      (fun i => if weight (rootEdge i) ω ≤ A then
        (goodSet (shiftWeight weight [i]) A L ω).image (fun u => i :: u) else ∅) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    split_ifs at hw1 with h1 <;> split_ifs at hw2 with h2
    · rcases Finset.mem_image.1 hw1 with ⟨u1, _, rfl⟩
      rcases Finset.mem_image.1 hw2 with ⟨u2, _, heq⟩
      exact hij (List.cons.inj heq).1.symm
    all_goals simp at hw1 hw2
  unfold goodCount
  rw [hset, Finset.card_biUnion hdisj, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hwi
  · rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), one_mul]
  · simp

noncomputable def goodSetOfFinset (d : ℕ) (A : ℝ) (L : ℕ) (f : edgesUpTo d L → ℝ) :
    Finset (List (Fin d)) := by
  classical
  exact (wordsOfLen d L).filter fun v =>
    ∀ e ∈ pathEdges v, if h : e ∈ edgesUpTo d L then f ⟨e, h⟩ ≤ A else True

lemma mem_goodSetOfFinset {d : ℕ} {A : ℝ} {L : ℕ} {f : edgesUpTo d L → ℝ} {v : List (Fin d)} :
    v ∈ goodSetOfFinset d A L f ↔
      v ∈ wordsOfLen d L ∧
        ∀ e ∈ pathEdges v, if h : e ∈ edgesUpTo d L then f ⟨e, h⟩ ≤ A else True := by
  classical
  unfold goodSetOfFinset
  exact Finset.mem_filter

noncomputable def goodCountOfFinset (d : ℕ) (A : ℝ) (L : ℕ) (f : edgesUpTo d L → ℝ) : ℝ :=
  ((goodSetOfFinset d A L f).card : ℝ)

lemma goodSet_eq_ofFinset (weight : Edge d → Ω → ℝ) (A : ℝ) (L : ℕ) (ω : Ω) :
    goodSet weight A L ω = goodSetOfFinset d A L (fun e => weight e.1 ω) := by
  ext v
  rw [mem_goodSet, mem_goodSetOfFinset]
  refine and_congr_right fun hv => ?_
  have hvlen : v.length = L := mem_wordsOfLen.1 hv
  refine forall₂_congr fun e he => ?_
  have helen : e ∈ edgesUpTo d L := by
    rcases mem_pathEdges.1 he with ⟨k, hk, hval⟩
    rw [mem_edgesUpTo, hval, List.length_take]
    omega
  simp [dif_pos helen]

lemma goodCount_eq_ofFinset (weight : Edge d → Ω → ℝ) (A : ℝ) (L : ℕ) (ω : Ω) :
    goodCount weight A L ω = goodCountOfFinset d A L (fun e => weight e.1 ω) := by
  simp only [goodCount, goodCountOfFinset, goodSet_eq_ofFinset]

lemma measurable_goodCountOfFinset (d : ℕ) (A : ℝ) (L : ℕ) :
    Measurable (goodCountOfFinset d A L) := by
  classical
  have heq : goodCountOfFinset d A L = fun f =>
      ∑ v ∈ wordsOfLen d L,
        ∏ e ∈ pathEdges v,
          if h : e ∈ edgesUpTo d L then (if f ⟨e, h⟩ ≤ A then (1 : ℝ) else 0) else 1 := by
    ext f
    unfold goodCountOfFinset goodSetOfFinset
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : ∀ e ∈ pathEdges v, if h : e ∈ edgesUpTo d L then f ⟨e, h⟩ ≤ A else True
    · rw [if_pos hv, Nat.cast_one]
      symm
      refine Finset.prod_eq_one fun e he => ?_
      have h1 := hv e he
      by_cases hmem : e ∈ edgesUpTo d L
      · simp only [dif_pos hmem] at h1 ⊢
        rw [if_pos h1]
      · simp [dif_neg hmem]
    · rw [if_neg hv, Nat.cast_zero]
      symm
      push Not at hv
      rcases hv with ⟨e, he, hbad⟩
      refine Finset.prod_eq_zero he ?_
      by_cases hmem : e ∈ edgesUpTo d L
      · simp only [dif_pos hmem] at hbad ⊢
        rw [if_neg hbad]
      · simp [dif_neg hmem] at hbad
  rw [heq]
  refine Finset.measurable_sum _ fun v _ => Finset.measurable_prod _ fun e _ => ?_
  by_cases hmem : e ∈ edgesUpTo d L
  · simp only [dif_pos hmem]
    exact Measurable.ite (measurableSet_le (measurable_pi_apply _) measurable_const)
      measurable_const measurable_const
  · simp only [dif_neg hmem]
    exact measurable_const

lemma measurable_goodSetOfFinset_eq (d : ℕ) (A : ℝ) (L : ℕ) (S : Finset (List (Fin d))) :
    MeasurableSet {f : edgesUpTo d L → ℝ | goodSetOfFinset d A L f = S} := by
  classical
  have h1 : ∀ v ∈ wordsOfLen d L,
      MeasurableSet {f : edgesUpTo d L → ℝ | v ∈ goodSetOfFinset d A L f} := by
    intro v hv
    have heq : {f : edgesUpTo d L → ℝ | v ∈ goodSetOfFinset d A L f} =
        ⋂ e ∈ pathEdges v, {f : edgesUpTo d L → ℝ |
          if h : e ∈ edgesUpTo d L then f ⟨e, h⟩ ≤ A else True} := by
      ext f
      simp [goodSetOfFinset, hv]
    rw [heq]
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun e _ => ?_
    by_cases hmem : e ∈ edgesUpTo d L
    · simp only [dif_pos hmem]
      exact measurableSet_le (measurable_pi_apply _) measurable_const
    · simp only [dif_neg hmem]
      exact MeasurableSet.univ
  have heq : {f : edgesUpTo d L → ℝ | goodSetOfFinset d A L f = S} =
      (if S ⊆ wordsOfLen d L then
        (⋂ v ∈ S, {f | v ∈ goodSetOfFinset d A L f}) ∩
        (⋂ v ∈ wordsOfLen d L \ S, {f | v ∉ goodSetOfFinset d A L f})
      else ∅) := by
    ext f
    split_ifs with hsub
    · simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_sdiff, Finset.ext_iff]
      constructor
      · intro h
        exact ⟨fun v hv => (h v).2 hv, fun v hv hmem => hv.2 ((h v).1 hmem)⟩
      · rintro ⟨h1, h2⟩ v
        constructor
        · intro hv
          by_contra hvS
          have hvw : v ∈ wordsOfLen d L := (mem_goodSetOfFinset.1 hv).1
          exact h2 v ⟨hvw, hvS⟩ hv
        · exact fun hvS => h1 v hvS
    · simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      exact hsub (h ▸ Finset.filter_subset _ _)
  rw [heq]
  split_ifs with hsub
  · refine MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.biInter (Finset.countable_toSet _) fun v hv => h1 v (hsub hv)
    · exact MeasurableSet.biInter (Finset.countable_toSet _) fun v hv =>
        (h1 v (Finset.mem_sdiff.1 hv).1).compl
  · exact MeasurableSet.empty

lemma goodCount_bounded (weight : Edge d → Ω → ℝ) (A : ℝ) (L : ℕ) (ω : Ω) :
    0 ≤ goodCount weight A L ω ∧ goodCount weight A L ω ≤ (d : ℝ) ^ L := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have h1 : (goodSet weight A L ω).card ≤ (wordsOfLen d L).card :=
    Finset.card_le_card fun v hv => (mem_goodSet.1 hv).1
  rw [card_wordsOfLen] at h1
  unfold goodCount
  exact_mod_cast h1

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}

lemma integrable_goodCount (weight : Edge d → Ω → ℝ)
    (h_meas : ∀ e, Measurable (weight e)) (A : ℝ) (L : ℕ) :
    Integrable (goodCount weight A L) μ ∧ Integrable (fun ω => (goodCount weight A L ω) ^ 2) μ := by
  have hm : Measurable (goodCount weight A L) := by
    have heq : goodCount weight A L = fun ω => goodCountOfFinset d A L (fun e => weight e.1 ω) := by
      ext ω; exact goodCount_eq_ofFinset weight A L ω
    rw [heq]
    exact (measurable_goodCountOfFinset d A L).comp (measurable_pi_lambda _ fun e => h_meas e.1)
  refine ⟨?_, ?_⟩
  · refine (integrable_const ((d : ℝ) ^ L)).mono' hm.aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    have ⟨h0, h1⟩ := goodCount_bounded weight A L ω
    rwa [Real.norm_of_nonneg h0]
  · refine (integrable_const (((d : ℝ) ^ L) ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    have ⟨h0, h1⟩ := goodCount_bounded weight A L ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ h0 h1 2

lemma goodCount_moments (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {A : ℝ} (hA : 0 < A) (hdp : 1 < (d : ℝ) * expCdfVal d A) (L : ℕ) :
    ∫ ω, goodCount weight A L ω ∂μ = ((d : ℝ) * expCdfVal d A) ^ L ∧
    ∫ ω, (goodCount weight A L ω) ^ 2 ∂μ ≤
      (((d : ℝ) - 1) * expCdfVal d A / ((d : ℝ) * expCdfVal d A - 1)) *
        ((d : ℝ) * expCdfVal d A) ^ (2 * L) := by
  have hd0 : 0 < d := by omega
  have hr : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  let p := expCdfVal d A
  have hp0 : 0 < p := expCdfVal_pos hd0 hA
  have hp1 : p ≤ 1 := expCdfVal_le_one hd0 hA.le
  induction L with
  | zero =>
    have h0 : goodCount weight A 0 = fun _ => 1 := by ext ω; exact goodCount_zero weight A ω
    rw [h0]
    simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, one_pow, mul_zero,
      true_and]
    rw [one_le_div (sub_pos.2 hdp)]
    linarith
  | succ L ih =>
    let ind_i : Fin d → Ω → ℝ := fun i ω => if weight (rootEdge i) ω ≤ A then 1 else 0
    let gc_i : Fin d → Ω → ℝ := fun i => goodCount (shiftWeight weight [i]) A L
    let Z : Fin d → Ω → ℝ := fun i ω => ind_i i ω * gc_i i ω
    have hgc_eq : goodCount weight A (L + 1) = fun ω => ∑ i : Fin d, Z i ω := by
      ext ω; exact goodCount_succ weight A L ω
    have hgc_id : ∀ i : Fin d, IdentDistrib (gc_i i) (goodCount weight A L) μ μ := by
      intro i
      have h1 : gc_i i = fun ω => goodCountOfFinset d A L (fun e => weight (prependEdge [i] e.1) ω) := by
        ext ω; exact goodCount_eq_ofFinset (shiftWeight weight [i]) A L ω
      have h2 : goodCount weight A L = fun ω => goodCountOfFinset d A L (fun e => weight e.1 ω) := by
        ext ω; exact goodCount_eq_ofFinset weight A L ω
      rw [h1, h2]
      exact identDistrib_injective_tuple h_indep h_dist
        (fun e : edgesUpTo d L => prependEdge [i] e.1) (fun e : edgesUpTo d L => e.1)
        (fun _ _ h => Subtype.ext (prependEdge_injective [i] h)) Subtype.val_injective
        (goodCountOfFinset d A L) (measurable_goodCountOfFinset d A L)
    have hpair_i : ∀ i : Fin d, IndepFun (ind_i i) (gc_i i) μ := by
      intro i
      have hdisj : Disjoint ({rootEdge i} : Finset (Edge d))
          ((edgesUpTo d L).image (prependEdge [i])) :=
        Finset.disjoint_singleton_left.2 (rootEdge_not_mem_image_prepend i _)
      have hind_fin := h_indep.indepFun_finset {rootEdge i}
        ((edgesUpTo d L).image (prependEdge [i])) hdisj (fun e => (h_dist e).1)
      have hf1 : Measurable fun f : ({rootEdge i} : Finset (Edge d)) → ℝ =>
          if f ⟨rootEdge i, Finset.mem_singleton_self _⟩ ≤ A then (1 : ℝ) else 0 :=
        Measurable.ite (measurableSet_le (measurable_pi_apply _) measurable_const)
          measurable_const measurable_const
      have hf2 : Measurable fun f : ((edgesUpTo d L).image (prependEdge [i])) → ℝ =>
          goodCountOfFinset d A L (fun e => f ⟨prependEdge [i] e.1, Finset.mem_image_of_mem _ e.2⟩) :=
        (measurable_goodCountOfFinset d A L).comp (measurable_pi_lambda _ fun e => measurable_pi_apply _)
      have hcomp := hind_fin.comp hf1 hf2
      have heq2 : gc_i i = (fun f : ((edgesUpTo d L).image (prependEdge [i])) → ℝ =>
          goodCountOfFinset d A L (fun e => f ⟨prependEdge [i] e.1, Finset.mem_image_of_mem _ e.2⟩)) ∘
          (fun a (e : (edgesUpTo d L).image (prependEdge [i])) => weight e.1 a) := by
        ext ω; exact goodCount_eq_ofFinset (shiftWeight weight [i]) A L ω
      rw [heq2]; exact hcomp
    have hind_Z : iIndepFun Z μ := by
      let S_br : Fin d → Finset (Edge d) := fun i =>
        insert (rootEdge i) ((edgesUpTo d L).image (prependEdge [i]))
      have hdisj_br : Pairwise fun i j : Fin d => Disjoint (S_br i) (S_br j) := fun i j hij =>
        disjoint_lift_branch hij _ _
      let g_br : ∀ i : Fin d, (S_br i → ℝ) → ℝ := fun i f =>
        (if f ⟨rootEdge i, Finset.mem_insert_self _ _⟩ ≤ A then (1 : ℝ) else 0) *
        goodCountOfFinset d A L (fun e => f ⟨prependEdge [i] e.1,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ e.2)⟩)
      have hg_br : ∀ i : Fin d, Measurable (g_br i) := fun i =>
        (Measurable.ite (measurableSet_le (measurable_pi_apply _) measurable_const)
          measurable_const measurable_const).mul
        ((measurable_goodCountOfFinset d A L).comp (measurable_pi_lambda _ fun e => measurable_pi_apply _))
      have h := iIndepFun_disjoint_blocks h_indep (fun e => (h_dist e).1) S_br hdisj_br g_br hg_br
      convert h using 1
      ext i ω
      simp only [Z, ind_i, gc_i, g_br, goodCount_eq_ofFinset]
      rfl
    have hind_meas : ∀ i : Fin d, Measurable (ind_i i) := fun i =>
      Measurable.ite (measurableSet_le (h_dist (rootEdge i)).1 measurable_const)
        measurable_const measurable_const
    have hgc_meas : ∀ i : Fin d, Measurable (gc_i i) := fun i => by
      have heq : gc_i i = fun ω => goodCountOfFinset d A L (fun e => weight (prependEdge [i] e.1) ω) := by
        ext ω; exact goodCount_eq_ofFinset (shiftWeight weight [i]) A L ω
      rw [heq]
      exact (measurable_goodCountOfFinset d A L).comp (measurable_pi_lambda _ fun e => (h_dist _).1)
    have hint_ind : ∀ i : Fin d, ∫ ω, ind_i i ω ∂μ = p := by
      intro i
      have heq : ind_i i = (weight (rootEdge i) ⁻¹' Iic A).indicator (fun _ => (1 : ℝ)) := by
        ext ω; simp [ind_i, Set.indicator]
      rw [heq, integral_indicator_const _ ((h_dist _).1 measurableSet_Iic), smul_eq_mul, mul_one,
        measureReal_def, map_exp_Iic hr hA.le (h_dist _).1 (h_dist _).2]
      exact ENNReal.toReal_ofReal hp0.le
    have hint_Z : ∀ i : Fin d, Integrable (Z i) μ ∧ ∫ ω, Z i ω ∂μ = p * ((d : ℝ) * p) ^ L := by
      intro i
      have hi1 : Integrable (ind_i i) μ :=
        (integrable_const (1 : ℝ)).mono' (hind_meas i).aestronglyMeasurable
          (ae_of_all _ fun ω => by dsimp only [ind_i]; split_ifs <;> norm_num)
      have hi2 : Integrable (gc_i i) μ := (integrable_goodCount (shiftWeight weight [i])
        (fun e => (h_dist _).1) A L).1
      refine ⟨(hpair_i i).integrable_mul hi1 hi2, ?_⟩
      have hmul := (hpair_i i).integral_mul_eq_mul_integral
        (hind_meas i).aestronglyMeasurable (hgc_meas i).aestronglyMeasurable
      change ∫ ω, Z i ω ∂μ = (∫ ω, ind_i i ω ∂μ) * ∫ ω, gc_i i ω ∂μ at hmul
      rw [hmul, hint_ind i, (hgc_id i).integral_eq, ih.1]
    have hint_Z_sq : ∀ i : Fin d, Integrable (fun ω => (Z i ω) ^ 2) μ ∧
        ∫ ω, (Z i ω) ^ 2 ∂μ = p * ∫ ω, (goodCount weight A L ω) ^ 2 ∂μ := by
      intro i
      have hsq : (fun ω => (Z i ω) ^ 2) = fun ω => ind_i i ω * (gc_i i ω) ^ 2 := by
        ext ω; dsimp only [Z, ind_i]; split_ifs <;> ring
      rw [hsq]
      have hpair_sq : IndepFun (ind_i i) (fun ω => (gc_i i ω) ^ 2) μ :=
        (hpair_i i).comp measurable_id (measurable_id.pow_const 2)
      have hi1 : Integrable (ind_i i) μ :=
        (integrable_const (1 : ℝ)).mono' (hind_meas i).aestronglyMeasurable
          (ae_of_all _ fun ω => by dsimp only [ind_i]; split_ifs <;> norm_num)
      have hi2 : Integrable (fun ω => (gc_i i ω) ^ 2) μ :=
        (integrable_goodCount (shiftWeight weight [i]) (fun e => (h_dist _).1) A L).2
      refine ⟨hpair_sq.integrable_mul hi1 hi2, ?_⟩
      have hmul := hpair_sq.integral_mul_eq_mul_integral
        (hind_meas i).aestronglyMeasurable ((hgc_meas i).pow_const 2).aestronglyMeasurable
      change ∫ ω, ind_i i ω * (gc_i i ω) ^ 2 ∂μ =
        (∫ ω, ind_i i ω ∂μ) * ∫ ω, (gc_i i ω) ^ 2 ∂μ at hmul
      have hsq_eq : ∫ ω, (gc_i i ω) ^ 2 ∂μ = ∫ ω, (goodCount weight A L ω) ^ 2 ∂μ :=
        ((hgc_id i).comp (measurable_id.pow_const 2)).integral_eq
      rw [hmul, hint_ind i, hsq_eq]
    constructor
    · rw [hgc_eq, integral_finsetSum _ (fun i _ => (hint_Z i).1)]
      simp only [fun i => (hint_Z i).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, pow_succ']
      ring
    · have hsq_expand : (fun ω => (goodCount weight A (L + 1) ω) ^ 2) =
          fun ω => (∑ i : Fin d, (Z i ω) ^ 2) +
            ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, Z i ω * Z j ω := by
        ext ω
        rw [hgc_eq, sq, Finset.sum_mul]
        have h1 : ∀ i : Fin d, Z i ω * ∑ j : Fin d, Z j ω =
            (Z i ω) ^ 2 + ∑ j ∈ Finset.univ.erase i, Z i ω * Z j ω := by
          intro i
          rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
        simp_rw [h1, Finset.sum_add_distrib]
      have hcross_int : ∀ i : Fin d, ∀ j ∈ Finset.univ.erase i,
          Integrable (fun ω => Z i ω * Z j ω) μ ∧
          ∫ ω, Z i ω * Z j ω ∂μ = (p * ((d : ℝ) * p) ^ L) ^ 2 := by
        intro i j hj
        have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
        have hind_ij := hind_Z.indepFun hij
        refine ⟨hind_ij.integrable_mul (hint_Z i).1 (hint_Z j).1, ?_⟩
        have hmul := hind_ij.integral_mul_eq_mul_integral
          ((hind_meas i).mul (hgc_meas i)).aestronglyMeasurable
          ((hind_meas j).mul (hgc_meas j)).aestronglyMeasurable
        change ∫ ω, Z i ω * Z j ω ∂μ = (∫ ω, Z i ω ∂μ) * ∫ ω, Z j ω ∂μ at hmul
        rw [hmul, (hint_Z i).2, (hint_Z j).2, sq]
      have hdiag_int : Integrable (fun ω => ∑ i : Fin d, (Z i ω) ^ 2) μ :=
        integrable_finsetSum _ fun i _ => (hint_Z_sq i).1
      have hoff_int : Integrable (fun ω => ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, Z i ω * Z j ω) μ :=
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj => (hcross_int i j hj).1
      rw [hsq_expand, integral_add hdiag_int hoff_int,
        integral_finsetSum _ fun i _ => (hint_Z_sq i).1,
        integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj => (hcross_int i j hj).1]
      have hdiag_val : ∑ i : Fin d, ∫ ω, (Z i ω) ^ 2 ∂μ =
          (d : ℝ) * p * ∫ ω, (goodCount weight A L ω) ^ 2 ∂μ := by
        simp only [fun i => (hint_Z_sq i).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      have hoff_val : ∑ i : Fin d, ∫ ω, (∑ j ∈ Finset.univ.erase i, Z i ω * Z j ω) ∂μ =
          (d : ℝ) * ((d : ℝ) - 1) * (p * ((d : ℝ) * p) ^ L) ^ 2 := by
        have hinner : ∀ i : Fin d,
            ∫ ω, (∑ j ∈ Finset.univ.erase i, Z i ω * Z j ω) ∂μ =
              ((d : ℝ) - 1) * (p * ((d : ℝ) * p) ^ L) ^ 2 := by
          intro i
          rw [integral_finsetSum _ fun j hj => (hcross_int i j hj).1]
          rw [Finset.sum_congr rfl fun j hj => (hcross_int i j hj).2]
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd0, Nat.cast_one]
        simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hdiag_val, hoff_val]
      have hdp_pos : 0 < (d : ℝ) * p - 1 := sub_pos.2 hdp
      calc (d : ℝ) * p * ∫ ω, (goodCount weight A L ω) ^ 2 ∂μ +
            (d : ℝ) * ((d : ℝ) - 1) * (p * ((d : ℝ) * p) ^ L) ^ 2
          ≤ (d : ℝ) * p * ((((d : ℝ) - 1) * p / ((d : ℝ) * p - 1)) * ((d : ℝ) * p) ^ (2 * L)) +
              (d : ℝ) * ((d : ℝ) - 1) * (p * ((d : ℝ) * p) ^ L) ^ 2 := by
            gcongr; exact ih.2
        _ = (((d : ℝ) - 1) * p / ((d : ℝ) * p - 1)) * ((d : ℝ) * p) ^ (2 * (L + 1)) := by
            have hpow : ((d : ℝ) * p) ^ (2 * (L + 1)) = ((d : ℝ) * p) ^ 2 * ((d : ℝ) * p) ^ (2 * L) := by
              rw [mul_add, mul_one, pow_add, mul_comm]
            have hpow2 : (p * ((d : ℝ) * p) ^ L) ^ 2 = p ^ 2 * ((d : ℝ) * p) ^ (2 * L) := by
              rw [mul_pow, ← pow_mul, mul_comm L 2]
            rw [hpow, hpow2]
            field_simp [hdp_pos.ne']
            ring

lemma goodCount_chebyshev (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {A : ℝ} (hA : 0 < A) (hdp : 1 < (d : ℝ) * expCdfVal d A) (L : ℕ) :
    μ {ω | goodCount weight A L ω < (1 / 2) * ((d : ℝ) * expCdfVal d A) ^ L} ≤
      ENNReal.ofReal (4 * (1 - expCdfVal d A) / ((d : ℝ) * expCdfVal d A - 1)) := by
  let p := expCdfVal d A
  let m := ((d : ℝ) * p) ^ L
  have hm_pos : 0 < m := pow_pos (by linarith) L
  have ⟨h1, h2⟩ := goodCount_moments hd h_indep h_dist hA hdp L
  have ⟨hint1, hint2⟩ := integrable_goodCount (μ := μ) weight (fun e => (h_dist e).1) A L
  have hvar_int : Integrable (fun ω => (goodCount weight A L ω - m) ^ 2) μ := by
    have heq : (fun ω => (goodCount weight A L ω - m) ^ 2) =
        fun ω => (goodCount weight A L ω) ^ 2 - (2 * m) * goodCount weight A L ω + m ^ 2 := by
      ext ω; ring
    rw [heq]
    exact (hint2.sub (hint1.const_mul _)).add (integrable_const _)
  have hvar_val : ∫ ω, (goodCount weight A L ω - m) ^ 2 ∂μ ≤
      (1 - p) / ((d : ℝ) * p - 1) * m ^ 2 := by
    have heq : (fun ω => (goodCount weight A L ω - m) ^ 2) =
        fun ω => (goodCount weight A L ω) ^ 2 - (2 * m) * goodCount weight A L ω + m ^ 2 := by
      ext ω; ring
    have hadd := integral_add (hint2.sub (hint1.const_mul (2 * m))) (integrable_const (m ^ 2))
    have hsub' := integral_sub hint2 (hint1.const_mul (2 * m))
    simp only [Pi.sub_apply] at hadd hsub'
    rw [heq, hadd, hsub', integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul, h1]
    have hm2 : m ^ 2 = ((d : ℝ) * p) ^ (2 * L) := by
      dsimp only [m]; rw [← pow_mul, mul_comm L 2]
    have hdp_pos : 0 < (d : ℝ) * p - 1 := sub_pos.2 hdp
    rw [← hm2] at h2
    have hdiff : ((d : ℝ) - 1) * p / ((d : ℝ) * p - 1) - 1 = (1 - p) / ((d : ℝ) * p - 1) := by
      field_simp [hdp_pos.ne']; ring
    nlinarith
  have hsub : {ω | goodCount weight A L ω < (1 / 2) * m} ⊆
      {ω | (1 / 4) * m ^ 2 ≤ (goodCount weight A L ω - m) ^ 2} := by
    intro ω hω
    change goodCount weight A L ω < (1 / 2) * m at hω
    show (1 / 4) * m ^ 2 ≤ (goodCount weight A L ω - m) ^ 2
    nlinarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun _ => sq_nonneg _) hvar_int ((1 / 4) * m ^ 2)
  have hle_real : μ.real {ω | (1 / 4) * m ^ 2 ≤ (goodCount weight A L ω - m) ^ 2} ≤
      4 * (1 - p) / ((d : ℝ) * p - 1) := by
    have hpos4 : 0 < (1 / 4) * m ^ 2 := by positivity
    rw [le_div_iff₀ (sub_pos.2 hdp)]
    have hstep := hmarkov.trans hvar_val
    have h1' : (1 / 4) * m ^ 2 * μ.real {ω | (1 / 4) * m ^ 2 ≤ (goodCount weight A L ω - m) ^ 2} *
        ((d : ℝ) * p - 1) ≤ (1 - p) * m ^ 2 := by
      have hdp_pos : 0 < (d : ℝ) * p - 1 := sub_pos.2 hdp
      have hmul := mul_le_mul_of_nonneg_right hstep hdp_pos.le
      have hrhs : (1 - p) / ((d : ℝ) * p - 1) * m ^ 2 * ((d : ℝ) * p - 1) = (1 - p) * m ^ 2 := by
        rw [mul_right_comm, div_mul_cancel₀ _ hdp_pos.ne']
      linarith
    nlinarith
  have hle_enn : μ {ω | (1 / 4) * m ^ 2 ≤ (goodCount weight A L ω - m) ^ 2} ≤
      ENNReal.ofReal (4 * (1 - p) / ((d : ℝ) * p - 1)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hle_real
  exact (measure_mono hsub).trans hle_enn

lemma galton_watson_upper_bound (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {A x : ℝ} (hA : 0 < A) (hdp : 1 < (d : ℝ) * expCdfVal d A)
    {L n : ℕ} (hLn : L ≤ n) :
    μ {ω | (L : ℝ) * A + ((n - L : ℕ) : ℝ) * x < minWeight (by omega) weight n ω} ≤
      ENNReal.ofReal (4 * (1 - expCdfVal d A) / ((d : ℝ) * expCdfVal d A - 1) +
        Real.exp (-((1 / 2) * ((d : ℝ) * expCdfVal d A) ^ L *
          lowerProb (by omega) μ weight (n - L) x))) := by
  classical
  have hd0 : 0 < d := by omega
  let p := expCdfVal d A
  let thresh := (1 / 2) * ((d : ℝ) * p) ^ L
  let bigSubsets : Finset (Finset (List (Fin d))) :=
    (wordsOfLen d L).powerset.filter fun S => thresh ≤ (S.card : ℝ)
  have hsplit : {ω | (L : ℝ) * A + ((n - L : ℕ) : ℝ) * x < minWeight hd0 weight n ω} ⊆
      {ω | goodCount weight A L ω < thresh} ∪
      ⋃ S ∈ bigSubsets, ({ω | goodSet weight A L ω = S} ∩
        {ω | (L : ℝ) * A + ((n - L : ℕ) : ℝ) * x < minWeight hd0 weight n ω}) := by
    intro ω hω
    by_cases hlt : goodCount weight A L ω < thresh
    · exact Or.inl hlt
    · right
      push Not at hlt
      refine mem_biUnion ?_ ⟨rfl, hω⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hlt⟩
  have hS_bound : ∀ S ∈ bigSubsets,
      μ ({ω | goodSet weight A L ω = S} ∩
        {ω | (L : ℝ) * A + ((n - L : ℕ) : ℝ) * x < minWeight hd0 weight n ω}) ≤
      μ {ω | goodSet weight A L ω = S} *
        ENNReal.ofReal (Real.exp (-(thresh * lowerProb hd0 μ weight (n - L) x))) := by
    intro S hS
    rcases Finset.mem_filter.1 hS with ⟨hSpow, hScard⟩
    have hSsub : S ⊆ wordsOfLen d L := Finset.mem_powerset.1 hSpow
    let κ := Option S
    let blk : κ → Finset (Edge d) := fun idx =>
      match idx with
      | none => edgesUpTo d L
      | some v => (edgesUpTo d (n - L)).image (prependEdge v.1)
    have hdisj_blk : Pairwise fun a b : κ => Disjoint (blk a) (blk b) := by
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => exact (hab rfl).elim
        | some v =>
          rw [Finset.disjoint_left]
          intro e he1 he2
          rcases Finset.mem_image.1 he2 with ⟨e₀, _, rfl⟩
          have h1 := mem_edgesUpTo.1 he1
          have hvlen : v.1.length = L := mem_wordsOfLen.1 (hSsub v.2)
          have hpos := List.length_pos_of_ne_nil e₀.property
          simp only [prependEdge, List.length_append, hvlen] at h1
          omega
      | some v₁ =>
        cases b with
        | none =>
          rw [Finset.disjoint_right]
          intro e he1 he2
          rcases Finset.mem_image.1 he2 with ⟨e₀, _, rfl⟩
          have h1 := mem_edgesUpTo.1 he1
          have hvlen : v₁.1.length = L := mem_wordsOfLen.1 (hSsub v₁.2)
          have hpos := List.length_pos_of_ne_nil e₀.property
          simp only [prependEdge, List.length_append, hvlen] at h1
          omega
        | some v₂ =>
          rw [Finset.disjoint_left]
          intro e he1 he2
          rcases Finset.mem_image.1 he1 with ⟨e₁, _, rfl⟩
          rcases Finset.mem_image.1 he2 with ⟨e₂, _, heq⟩
          have hv1 : v₁.1.length = L := mem_wordsOfLen.1 (hSsub v₁.2)
          have hv2 : v₂.1.length = L := mem_wordsOfLen.1 (hSsub v₂.2)
          have ht1 : (v₁.1 ++ e₁.1).take L = v₁.1 := by
            rw [List.take_append_of_le_length hv1.ge, ← hv1, List.take_length]
          have ht2 : (v₂.1 ++ e₂.1).take L = v₂.1 := by
            rw [List.take_append_of_le_length hv2.ge, ← hv2, List.take_length]
          have hv_eq : v₂.1 = v₁.1 := by
            have h1 : (v₂.1 ++ e₂.1).take L = (v₁.1 ++ e₁.1).take L :=
              congrArg (List.take L) (congrArg Subtype.val heq)
            rwa [ht2, ht1] at h1
          exact hab (congrArg some (Subtype.ext hv_eq.symm))
    let g_fn : ∀ idx : κ, (blk idx → ℝ) → ℝ := fun idx f =>
      match idx with
      | none => if goodSetOfFinset d A L f = S then 1 else 0
      | some v => minWeightOfFinset hd0 (n - L)
          (fun e => f ⟨prependEdge v.1 e.1, Finset.mem_image_of_mem _ e.2⟩)
    have hg_fn : ∀ idx : κ, Measurable (g_fn idx) := by
      intro idx
      cases idx with
      | none =>
        exact Measurable.ite (measurable_goodSetOfFinset_eq d A L S)
          measurable_const measurable_const
      | some v =>
        exact (measurable_minWeightOfFinset hd0 (n - L)).comp
          (measurable_pi_lambda _ fun e => measurable_pi_apply _)
    have hind := iIndepFun_disjoint_blocks h_indep (fun e => (h_dist e).1) blk hdisj_blk g_fn hg_fn
    let Z : κ → Ω → ℝ := fun idx ω => g_fn idx (fun e : blk idx => weight e.1 ω)
    let sets : κ → Set ℝ := fun idx =>
      match idx with
      | none => {1}
      | some _ => Ioi (((n - L : ℕ) : ℝ) * x)
    have hsets_m : ∀ idx ∈ (Finset.univ : Finset κ), MeasurableSet (sets idx) := by
      intro idx _
      cases idx with
      | none => exact measurableSet_singleton 1
      | some _ => exact measurableSet_Ioi
    have hprod := hind.measure_inter_preimage_eq_mul Finset.univ hsets_m
    have hsub_ev : ({ω | goodSet weight A L ω = S} ∩
        {ω | (L : ℝ) * A + ((n - L : ℕ) : ℝ) * x < minWeight hd0 weight n ω}) ⊆
        ⋂ idx ∈ (Finset.univ : Finset κ), Z idx ⁻¹' sets idx := by
      intro ω ⟨hGS, hM⟩
      simp only [mem_iInter, Finset.mem_univ, true_implies, mem_preimage]
      intro idx
      cases idx with
      | none =>
        simp only [Z, g_fn, sets, mem_singleton_iff]
        rw [← goodSet_eq_ofFinset weight A L ω, if_pos (show goodSet weight A L ω = S from hGS)]
      | some v =>
        simp only [Z, g_fn, sets, mem_Ioi, ← minWeight_shift_eq_ofFinset]
        have hvS : v.1 ∈ goodSet weight A L ω := hGS.symm ▸ v.2
        have hvgp : goodPath weight A v.1 ω := (Finset.mem_filter.1 hvS).2
        have hvlen : v.1.length = L := mem_wordsOfLen.1 (hSsub v.2)
        have hpath_le : ∑ e ∈ pathEdges v.1, weight e ω ≤ (L : ℝ) * A := by
          calc ∑ e ∈ pathEdges v.1, weight e ω
              ≤ ∑ _e ∈ pathEdges v.1, A := Finset.sum_le_sum fun e he => hvgp e he
            _ = (L : ℝ) * A := by rw [Finset.sum_const, card_pathEdges, hvlen, nsmul_eq_mul]
        have hmw := minWeight_path_add_le hd0 weight v.1 (n - L) ω
        have hadd_n : v.1.length + (n - L) = n := by omega
        rw [hadd_n] at hmw
        change (L : ℝ) * A + ((n - L : ℕ) : ℝ) * x < minWeight hd0 weight n ω at hM
        linarith
    have hle1 := (measure_mono hsub_ev).trans hprod.le
    rw [Fintype.prod_option] at hle1
    have hnone_eq : μ (Z none ⁻¹' sets none) = μ {ω | goodSet weight A L ω = S} := by
      congr 1; ext ω
      simp only [mem_preimage, Z, g_fn, sets, mem_singleton_iff, mem_ofPred_eq]
      rw [← goodSet_eq_ofFinset weight A L ω]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · exact ⟨fun h0 => by norm_num at h0, fun h' => (h h').elim⟩
    have hsome_eq : ∀ v : S, μ (Z (some v) ⁻¹' sets (some v)) =
        ENNReal.ofReal (1 - lowerProb hd0 μ weight (n - L) x) := by
      intro v
      have h1 : Z (some v) = minWeight hd0 (shiftWeight weight v.1) (n - L) := by
        ext ω; simp [Z, g_fn, minWeight_shift_eq_ofFinset]
      rw [h1, (identDistrib_shift_minWeight hd0 h_indep h_dist v.1 (n - L)).measure_mem_eq measurableSet_Ioi]
      have hcompl : minWeight hd0 weight (n - L) ⁻¹' Ioi (((n - L : ℕ) : ℝ) * x) =
          (minWeight hd0 weight (n - L) ⁻¹' Iic (((n - L : ℕ) : ℝ) * x))ᶜ := by
        ext ω; simp
      rw [hcompl, prob_compl_eq_one_sub (measurable_minWeight hd0 (fun e => (h_dist e).1) (n - L) measurableSet_Iic)]
      have hle1' : μ {ω | minWeight hd0 weight (n - L) ω ≤ ((n - L : ℕ) : ℝ) * x} ≤ 1 := prob_le_one
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
      rfl
    rw [hnone_eq] at hle1
    have hprod_some : ∏ v : S, μ (Z (some v) ⁻¹' sets (some v)) ≤
        ENNReal.ofReal (Real.exp (-(thresh * lowerProb hd0 μ weight (n - L) x))) := by
      rw [Finset.prod_congr rfl (fun v _ => hsome_eq v), Finset.prod_const, Finset.card_univ,
        Fintype.card_coe]
      have h1ml : 0 ≤ 1 - lowerProb hd0 μ weight (n - L) x := sub_nonneg.2 (lowerProb_le_one hd0 _ _)
      rw [← ENNReal.ofReal_pow h1ml]
      refine ENNReal.ofReal_le_ofReal ?_
      have hstep1 : 1 - lowerProb hd0 μ weight (n - L) x ≤
          Real.exp (-lowerProb hd0 μ weight (n - L) x) := by
        have := Real.add_one_le_exp (-lowerProb hd0 μ weight (n - L) x)
        linarith
      calc (1 - lowerProb hd0 μ weight (n - L) x) ^ S.card
          ≤ (Real.exp (-lowerProb hd0 μ weight (n - L) x)) ^ S.card :=
            pow_le_pow_left₀ h1ml hstep1 S.card
        _ = Real.exp (-((S.card : ℝ) * lowerProb hd0 μ weight (n - L) x)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(thresh * lowerProb hd0 μ weight (n - L) x)) := by
            refine Real.exp_le_exp.2 (neg_le_neg ?_)
            exact mul_le_mul_of_nonneg_right hScard ENNReal.toReal_nonneg
    exact hle1.trans (mul_le_mul_of_nonneg_left hprod_some zero_le)
  have hsum_disj : ∑ S ∈ bigSubsets, μ {ω | goodSet weight A L ω = S} ≤ 1 := by
    have hpd : Set.PairwiseDisjoint (bigSubsets : Set (Finset (List (Fin d))))
        (fun S => {ω | goodSet weight A L ω = S}) := by
      intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.symm.trans h2)
    have hmeas_S : ∀ S ∈ bigSubsets, MeasurableSet {ω | goodSet weight A L ω = S} := by
      intro S _
      have heq : {ω | goodSet weight A L ω = S} =
          (fun ω (e : edgesUpTo d L) => weight e.1 ω) ⁻¹'
            {f : edgesUpTo d L → ℝ | goodSetOfFinset d A L f = S} := by
        ext ω; simp [goodSet_eq_ofFinset]
      rw [heq]
      exact (measurable_pi_lambda _ fun e => (h_dist e.1).1) (measurable_goodSetOfFinset_eq d A L S)
    rw [← measure_biUnion_finset hpd hmeas_S]
    exact prob_le_one
  have hcheb := goodCount_chebyshev hd h_indep h_dist hA hdp L
  have hunion_bound : μ (⋃ S ∈ bigSubsets, ({ω | goodSet weight A L ω = S} ∩
      {ω | (L : ℝ) * A + ((n - L : ℕ) : ℝ) * x < minWeight hd0 weight n ω})) ≤
      ENNReal.ofReal (Real.exp (-(thresh * lowerProb hd0 μ weight (n - L) x))) := by
    calc μ (⋃ S ∈ bigSubsets, ({ω | goodSet weight A L ω = S} ∩
            {ω | (L : ℝ) * A + ((n - L : ℕ) : ℝ) * x < minWeight hd0 weight n ω}))
        ≤ ∑ S ∈ bigSubsets, μ ({ω | goodSet weight A L ω = S} ∩
            {ω | (L : ℝ) * A + ((n - L : ℕ) : ℝ) * x < minWeight hd0 weight n ω}) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ S ∈ bigSubsets, μ {ω | goodSet weight A L ω = S} *
            ENNReal.ofReal (Real.exp (-(thresh * lowerProb hd0 μ weight (n - L) x))) :=
          Finset.sum_le_sum hS_bound
      _ = (∑ S ∈ bigSubsets, μ {ω | goodSet weight A L ω = S}) *
            ENNReal.ofReal (Real.exp (-(thresh * lowerProb hd0 μ weight (n - L) x))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ENNReal.ofReal (Real.exp (-(thresh * lowerProb hd0 μ weight (n - L) x))) := by
          gcongr
      _ = ENNReal.ofReal (Real.exp (-(thresh * lowerProb hd0 μ weight (n - L) x))) := one_mul _
  calc μ {ω | (L : ℝ) * A + ((n - L : ℕ) : ℝ) * x < minWeight hd0 weight n ω}
      ≤ μ ({ω | goodCount weight A L ω < thresh} ∪
          ⋃ S ∈ bigSubsets, ({ω | goodSet weight A L ω = S} ∩
            {ω | (L : ℝ) * A + ((n - L : ℕ) : ℝ) * x < minWeight hd0 weight n ω})) :=
        measure_mono hsplit
    _ ≤ μ {ω | goodCount weight A L ω < thresh} +
          μ (⋃ S ∈ bigSubsets, ({ω | goodSet weight A L ω = S} ∩
            {ω | (L : ℝ) * A + ((n - L : ℕ) : ℝ) * x < minWeight hd0 weight n ω})) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (4 * (1 - p) / ((d : ℝ) * p - 1)) +
          ENNReal.ofReal (Real.exp (-(thresh * lowerProb hd0 μ weight (n - L) x))) :=
        add_le_add hcheb hunion_bound
    _ = ENNReal.ofReal (4 * (1 - p) / ((d : ℝ) * p - 1) +
          Real.exp (-(thresh * lowerProb hd0 μ weight (n - L) x))) := by
        rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (expCdfVal_le_one hd0 hA.le)))
          (sub_pos.2 hdp).le) (Real.exp_nonneg _)]

lemma lowerRate_zero_tail_prob_ev (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx0 : 0 < x) (hrate0 : lowerRate hd h_indep h_dist x = 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ n : ℕ in atTop,
      μ.real {ω | (n : ℝ) * (x + δ) < minWeight (by omega) weight n ω} ≤ δ := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd0
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let A : ℝ := (d : ℝ) * (Real.log (16 / δ) + 1)
  have hA_pos : 0 < A := by
    have h16 : 1 < 16 / δ := by rw [one_lt_div hδ]; linarith
    have hlog : 0 < Real.log (16 / δ) := Real.log_pos h16
    positivity
  let p := expCdfVal d A
  have h1mp_lt : 1 - p < δ / 16 := by
    have heq : 1 - p = Real.exp (-(1 / (d : ℝ) * A)) := by simp [p, expCdfVal]
    rw [heq]
    have harg : -(1 / (d : ℝ) * A) = -(Real.log (16 / δ) + 1) := by
      dsimp only [A]; field_simp [hd_pos.ne']
    rw [harg]
    calc Real.exp (-(Real.log (16 / δ) + 1))
        < Real.exp (-Real.log (16 / δ)) := Real.exp_lt_exp.2 (by linarith)
      _ = (16 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 16 := by field_simp
  have hdp_gt : (3 / 2 : ℝ) < (d : ℝ) * p := by
    have hp_gt : 3 / 4 < p := by linarith
    nlinarith
  have hdp_gt1 : 1 < (d : ℝ) * p := by linarith
  have hcheb_small : 4 * (1 - p) / ((d : ℝ) * p - 1) < δ / 2 := by
    rw [div_lt_iff₀ (sub_pos.2 hdp_gt1)]
    nlinarith
  let ε : ℝ := min (1 / 4) (δ / (2 * A))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le14 : ε ≤ 1 / 4 := min_le_left _ _
  have hεA : ε * A ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * A) := min_le_right _ _
    calc ε * A ≤ (δ / (2 * A)) * A := mul_le_mul_of_nonneg_right h1 hA_pos.le
      _ = δ / 2 := by field_simp [hA_pos.ne']
  let α : ℝ := ε * Real.log ((d : ℝ) * p) / 2
  have hlog_dp : 0 < Real.log ((d : ℝ) * p) := Real.log_pos hdp_gt1
  have hα_pos : 0 < α := by positivity
  have htend_lp := tendsto_neg_log_lowerProb hd h_indep h_dist hx0
  rw [hrate0] at htend_lp
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (htend_lp.eventually (gt_mem_nhds hα_pos))
  have htend_exp : Tendsto (fun n : ℕ =>
      Real.exp (-((1 / 2) * Real.exp (α * (n : ℝ))))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * Real.exp (α * (n : ℝ))) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hα_pos)).const_mul_atTop
        (by norm_num)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
  filter_upwards [eventually_ge_atTop (max (max 4 (2 * M₀ + 4)) (Nat.ceil (2 * A / δ) + 1)),
    htend_exp.eventually (gt_mem_nhds (by linarith : 0 < δ / 2))] with n hn hexp_small
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnM : 2 * M₀ + 4 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnA : 2 * A / δ ≤ (n : ℝ) := by
    have h1 : Nat.ceil (2 * A / δ) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : 2 * A / δ ≤ (Nat.ceil (2 * A / δ) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (2 * A / δ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  let L : ℕ := Nat.ceil (ε * (n : ℝ))
  have hL_ge : ε * (n : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_lt : (L : ℝ) < ε * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hLn : L ≤ n / 2 := by
    have h1 : (L : ℝ) ≤ (n : ℝ) / 2 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      nlinarith
    have h2 : 2 * L ≤ n := by
      have : (2 * L : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hLn' : L ≤ n := le_trans hLn (Nat.div_le_self n 2)
  have hm_ge : M₀ ≤ n - L := by omega
  have hLA_le : (L : ℝ) * A + ((n - L : ℕ) : ℝ) * x ≤ (n : ℝ) * (x + δ) := by
    have hsub_cast : ((n - L : ℕ) : ℝ) = (n : ℝ) - (L : ℝ) := Nat.cast_sub hLn'
    have hA_le : A ≤ (n : ℝ) * (δ / 2) := by
      have := (div_le_iff₀ hδ).1 hnA
      linarith
    rw [hsub_cast]
    have h1 : (L : ℝ) * A ≤ (ε * (n : ℝ) + 1) * A := mul_le_mul_of_nonneg_right hL_lt.le hA_pos.le
    have h2 : (ε * (n : ℝ) + 1) * A = (n : ℝ) * (ε * A) + A := by ring
    nlinarith
  have hlp_ge : Real.exp (-(α * (n : ℝ))) ≤ lowerProb hd0 μ weight (n - L) x := by
    have hm_pos : 0 < n - L := by omega
    have hm_Rpos : (0 : ℝ) < ((n - L : ℕ) : ℝ) := Nat.cast_pos.2 hm_pos
    have hm_le : ((n - L : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n L
    have h1 := hM₀ (n - L) hm_ge
    have h2 : -(α * ((n - L : ℕ) : ℝ)) < Real.log (lowerProb hd0 μ weight (n - L) x) := by
      have h3 : -Real.log (lowerProb hd0 μ weight (n - L) x) < α * ((n - L : ℕ) : ℝ) := by
        have := (div_lt_iff₀ hm_Rpos).1 (show (-Real.log (lowerProb hd0 μ weight (n - L) x)) / ((n - L : ℕ) : ℝ) < α by
          rw [neg_div]; exact h1)
        linarith
      linarith
    have hlp_pos : 0 < lowerProb hd0 μ weight (n - L) x :=
      lt_of_lt_of_le (pow_pos (expCdfVal_pos hd0 hx0) (n - L))
        (lowerProb_pos hd0 h_indep h_dist (n - L) hx0)
    calc Real.exp (-(α * (n : ℝ)))
        ≤ Real.exp (-(α * ((n - L : ℕ) : ℝ))) := Real.exp_le_exp.2 (by nlinarith)
      _ ≤ Real.exp (Real.log (lowerProb hd0 μ weight (n - L) x)) := Real.exp_le_exp.2 h2.le
      _ = lowerProb hd0 μ weight (n - L) x := Real.exp_log hlp_pos
  have hdpL_ge : Real.exp (2 * α * (n : ℝ)) ≤ ((d : ℝ) * p) ^ L := by
    have h1 : ((d : ℝ) * p) ^ L = Real.exp ((L : ℝ) * Real.log ((d : ℝ) * p)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
    rw [h1]
    refine Real.exp_le_exp.2 ?_
    have h2 : 2 * α * (n : ℝ) = (ε * (n : ℝ)) * Real.log ((d : ℝ) * p) := by dsimp only [α]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right hL_ge hlog_dp.le
  have hprod_ge : (1 / 2) * Real.exp (α * (n : ℝ)) ≤
      (1 / 2) * ((d : ℝ) * p) ^ L * lowerProb hd0 μ weight (n - L) x := by
    calc (1 / 2) * Real.exp (α * (n : ℝ))
        = (1 / 2) * (Real.exp (2 * α * (n : ℝ)) * Real.exp (-(α * (n : ℝ)))) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ (1 / 2) * (((d : ℝ) * p) ^ L * lowerProb hd0 μ weight (n - L) x) := by
          gcongr
      _ = (1 / 2) * ((d : ℝ) * p) ^ L * lowerProb hd0 μ weight (n - L) x := by ring
  have hgw := galton_watson_upper_bound hd h_indep h_dist hA_pos hdp_gt1 hLn' (x := x)
  have hsub_ev : {ω | (n : ℝ) * (x + δ) < minWeight hd0 weight n ω} ⊆
      {ω | (L : ℝ) * A + ((n - L : ℕ) : ℝ) * x < minWeight hd0 weight n ω} :=
    fun ω hω => lt_of_le_of_lt hLA_le hω
  have hle_m := (measure_mono (μ := μ) hsub_ev).trans hgw
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_m
  rw [ENNReal.toReal_ofReal (by
    have h1 : 0 ≤ 4 * (1 - p) / ((d : ℝ) * p - 1) :=
      div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (expCdfVal_le_one hd0 hA_pos.le)))
        (sub_pos.2 hdp_gt1).le
    have h2 := Real.exp_nonneg (-((1 / 2) * ((d : ℝ) * p) ^ L * lowerProb hd0 μ weight (n - L) x))
    linarith)] at htr
  have hexp_le : Real.exp (-((1 / 2) * ((d : ℝ) * p) ^ L * lowerProb hd0 μ weight (n - L) x)) ≤
      Real.exp (-((1 / 2) * Real.exp (α * (n : ℝ)))) :=
    Real.exp_le_exp.2 (neg_le_neg hprod_ge)
  change (μ {ω | (n : ℝ) * (x + δ) < minWeight hd0 weight n ω}).toReal ≤ δ
  linarith

lemma lowerRate_pos_of_lt (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx0 : 0 < x)
    (hxc : x < (subadditive_integral_minWeight hd h_indep h_dist).lim) :
    0 < lowerRate hd h_indep h_dist x := by
  let hsub := subadditive_integral_minWeight hd h_indep h_dist
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd0
  by_contra hnot
  have hrate0 : lowerRate hd h_indep h_dist x = 0 :=
    le_antisymm (not_lt.1 hnot) (lowerRate_nonneg hd h_indep h_dist hx0)
  have hbound_delta : ∀ δ : ℝ, 0 < δ → δ < 1 →
      hsub.lim ≤ x + δ + (3 / 2) * (d : ℝ) * Real.sqrt δ := by
    intro δ hδ hδ1
    have hprob_ev := lowerRate_zero_tail_prob_ev hd h_indep h_dist hx0 hrate0 hδ hδ1
    have hbdd : BddBelow (range fun n => (∫ ω, minWeight hd0 weight n ω ∂μ + 2 * (d : ℝ)) / (n : ℝ)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      have := integral_nonneg_of_ae (minWeight_ae_nonneg hd0 h_dist n)
      positivity
    have htend_c : Tendsto (fun n => (∫ ω, minWeight hd0 weight n ω ∂μ) / (n : ℝ))
        atTop (𝓝 hsub.lim) := by
      have h1 := hsub.tendsto_lim hbdd
      have h2 : Tendsto (fun n : ℕ => (2 * (d : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hdiff := h1.sub h2
      rw [sub_zero] at hdiff
      exact hdiff.congr fun n => by ring
    refine le_of_tendsto htend_c ?_
    filter_upwards [hprob_ev, eventually_ge_atTop 1] with n hn_prob hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
    let E : Set Ω := {ω | (n : ℝ) * (x + δ) < minWeight hd0 weight n ω}
    have hE_meas : MeasurableSet E :=
      measurableSet_lt measurable_const (measurable_minWeight hd0 (fun e => (h_dist e).1) n)
    let s : ℝ := (d : ℝ) * (n : ℝ) / Real.sqrt δ
    have hs_pos : 0 < s := div_pos (by positivity) (Real.sqrt_pos.2 hδ)
    have ⟨hsq_int, hsq_bound⟩ := integrable_sq_minWeight_and_bound hd0 h_dist n
    have hpoint : minWeight hd0 weight n ≤ᵐ[μ]
        fun ω => (n : ℝ) * (x + δ) + (1 / (2 * s)) * (minWeight hd0 weight n ω) ^ 2 +
          E.indicator (fun _ => s / 2) ω := by
      refine ae_of_all _ fun ω => ?_
      by_cases hmem : ω ∈ E
      · simp only [Set.indicator_of_mem hmem]
        have hamgm : minWeight hd0 weight n ω ≤
            (1 / (2 * s)) * (minWeight hd0 weight n ω) ^ 2 + s / 2 := by
          have hsq : 0 ≤ (minWeight hd0 weight n ω - s) ^ 2 := sq_nonneg _
          have h1 : 2 * s * minWeight hd0 weight n ω ≤ (minWeight hd0 weight n ω) ^ 2 + s ^ 2 := by
            nlinarith
          have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * s by positivity)
          have hL : 2 * s * minWeight hd0 weight n ω / (2 * s) = minWeight hd0 weight n ω := by
            field_simp [hs_pos.ne']
          have hR : ((minWeight hd0 weight n ω) ^ 2 + s ^ 2) / (2 * s) =
              (1 / (2 * s)) * (minWeight hd0 weight n ω) ^ 2 + s / 2 := by
            field_simp [hs_pos.ne']
          linarith
        have hnn : 0 ≤ (n : ℝ) * (x + δ) := by positivity
        linarith
      · simp only [Set.indicator_of_notMem hmem, add_zero]
        have hle : minWeight hd0 weight n ω ≤ (n : ℝ) * (x + δ) := not_lt.1 hmem
        have hnn : 0 ≤ (1 / (2 * s)) * (minWeight hd0 weight n ω) ^ 2 := by positivity
        linarith
    have hint_rhs : Integrable (fun ω => (n : ℝ) * (x + δ) +
        (1 / (2 * s)) * (minWeight hd0 weight n ω) ^ 2 + E.indicator (fun _ => s / 2) ω) μ :=
      ((integrable_const _).add (hsq_int.const_mul _)).add ((integrable_const _).indicator hE_meas)
    have hmono := integral_mono_ae (integrable_minWeight hd0 h_dist n) hint_rhs hpoint
    have hadd1 := integral_add
      ((integrable_const ((n : ℝ) * (x + δ))).add (hsq_int.const_mul (1 / (2 * s))))
      ((integrable_const (s / 2)).indicator hE_meas)
    have hadd2 := integral_add (integrable_const ((n : ℝ) * (x + δ))) (hsq_int.const_mul (1 / (2 * s)))
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_indicator_const _ hE_meas, smul_eq_mul] at hmono
    have hterm1 : (1 / (2 * s)) * ∫ ω, (minWeight hd0 weight n ω) ^ 2 ∂μ ≤
        (d : ℝ) * (n : ℝ) * Real.sqrt δ := by
      calc (1 / (2 * s)) * ∫ ω, (minWeight hd0 weight n ω) ^ 2 ∂μ
          ≤ (1 / (2 * s)) * (2 * (d : ℝ) ^ 2 * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_bound (by positivity)
        _ = (d : ℝ) * (n : ℝ) * Real.sqrt δ := by
            dsimp only [s]
            have hsq_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
            field_simp [hd_pos.ne', hn_pos.ne', hsq_ne]
    have hterm2 : μ.real E * (s / 2) ≤ (1 / 2) * (d : ℝ) * (n : ℝ) * Real.sqrt δ := by
      calc μ.real E * (s / 2)
          ≤ δ * (s / 2) := mul_le_mul_of_nonneg_right hn_prob (by positivity)
        _ = (1 / 2) * (d : ℝ) * (n : ℝ) * Real.sqrt δ := by
            dsimp only [s]
            have hsq_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
            have hsq_sq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
            calc δ * ((d : ℝ) * (n : ℝ) / Real.sqrt δ / 2)
                = (Real.sqrt δ * Real.sqrt δ) * ((d : ℝ) * (n : ℝ) / Real.sqrt δ / 2) := by
                  rw [hsq_sq]
              _ = (1 / 2) * (d : ℝ) * (n : ℝ) * Real.sqrt δ := by field_simp [hsq_ne]
    rw [div_le_iff₀ hn_pos]
    have hcomb : ∫ ω, minWeight hd0 weight n ω ∂μ ≤
        (n : ℝ) * (x + δ) + (d : ℝ) * (n : ℝ) * Real.sqrt δ +
          (1 / 2) * (d : ℝ) * (n : ℝ) * Real.sqrt δ :=
      hmono.trans (add_le_add (add_le_add le_rfl hterm1) hterm2)
    linarith only [hcomb]
  -- Let δ → 0⁺ to get hsub.lim ≤ x, contradicting hxc
  have hle_x : hsub.lim ≤ x := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := min (1 / 2) (min (ε / 2) ((ε / (3 * (d : ℝ))) ^ 2))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h1 := hbound_delta δ hδ_pos hδ_lt1
    have hδ_half : δ ≤ ε / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hsqrt_le : Real.sqrt δ ≤ ε / (3 * (d : ℝ)) := by
      have hle_sq : δ ≤ (ε / (3 * (d : ℝ))) ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      calc Real.sqrt δ ≤ Real.sqrt ((ε / (3 * (d : ℝ))) ^ 2) := Real.sqrt_le_sqrt hle_sq
        _ = ε / (3 * (d : ℝ)) := Real.sqrt_sq (by positivity)
    have h32 : (3 / 2) * (d : ℝ) * Real.sqrt δ ≤ ε / 2 := by
      calc (3 / 2) * (d : ℝ) * Real.sqrt δ
          ≤ (3 / 2) * (d : ℝ) * (ε / (3 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = ε / 2 := by field_simp [hd_pos.ne']
    linarith
  linarith

lemma lowerRate_strictAnti_Ioc (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hbc : b ≤ (subadditive_integral_minWeight hd h_indep h_dist).lim) :
    lowerRate hd h_indep h_dist b < lowerRate hd h_indep h_dist a := by
  let c := (subadditive_integral_minWeight hd h_indep h_dist).lim
  have hac : a < c := lt_of_lt_of_le hab hbc
  have hpos_a : 0 < lowerRate hd h_indep h_dist a := lowerRate_pos_of_lt hd h_indep h_dist ha hac
  have hconv := lowerRate_convexOn hd h_indep h_dist
  let t : ℝ := (b - a) / (c - a)
  have ht0 : 0 < t := div_pos (sub_pos.2 hab) (sub_pos.2 hac)
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.2 hac)).2 (by linarith)
  have hc0 : 0 < c := lt_trans ha hac
  have hstep := hconv.2 ha hc0 (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
  have hpt : (1 - t) • a + t • c = b := by
    simp only [smul_eq_mul]; dsimp only [t]; field_simp [(sub_pos.2 hac).ne']; ring
  rw [hpt] at hstep
  have hIc : lowerRate hd h_indep h_dist c = 0 :=
    lowerRate_eq_zero_of_ge hd h_indep h_dist le_rfl
  simp only [smul_eq_mul, hIc, mul_zero, add_zero] at hstep
  nlinarith

lemma ae_tendsto_d_ge_two (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => minAverage weight n ω) atTop
      (nhds (subadditive_integral_minWeight hd h_indep h_dist).lim) := by
  let c := (subadditive_integral_minWeight hd h_indep h_dist).lim
  have hc_pos : 0 < c := limit_constant_pos hd h_indep h_dist
  have hd0 : 0 < d := by omega
  refine ae_tendsto_of_exp_tails fun ε hε => ?_
  let x₁ := max (c / 2) (c - ε)
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hx₁_lt : x₁ < c := max_lt (by linarith) (by linarith)
  let x₂ := c + ε
  have hx₂_gt : c < x₂ := by linarith
  have hI1_pos : 0 < lowerRate hd h_indep h_dist x₁ := lowerRate_pos_of_lt hd h_indep h_dist hx₁_pos hx₁_lt
  let r := min (lowerRate hd h_indep h_dist x₁) ε / 4
  have hr_pos : 0 < r := by positivity
  refine ⟨r, hr_pos, ?_⟩
  have hlow_ev : ∀ᶠ n : ℕ in atTop,
      scaledLog n (μ (minAverage weight n ⁻¹' Iic x₁)) < ((-2 * r : ℝ) : EReal) := by
    have ht := tendsto_scaledLog_Iic hd h_indep h_dist hx₁_pos
    have hlt : -(lowerRate hd h_indep h_dist x₁ : EReal) < ((-2 * r : ℝ) : EReal) := by
      rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
      dsimp only [r]
      linarith [min_le_left (lowerRate hd h_indep h_dist x₁) ε]
    exact ht.eventually (gt_mem_nhds hlt)
  have hhigh_ev : ∀ᶠ n : ℕ in atTop,
      scaledLog n (μ (minAverage weight n ⁻¹' Ici x₂)) < ((-2 * r : ℝ) : EReal) := by
    have hup := upper_tail_limsup hd h_indep h_dist hx₂_gt
    have hlt : -((x₂ - c : ℝ) : EReal) < ((-2 * r : ℝ) : EReal) := by
      rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
      dsimp only [x₂, r]
      linarith [min_le_right (lowerRate hd h_indep h_dist x₁) ε]
    exact eventually_lt_of_limsup_lt (lt_of_le_of_lt hup hlt) (by isBoundedDefault)
  have hto_exp : ∀ {n : ℕ} {p : ℝ≥0∞}, 1 ≤ n → p ≤ 1 → scaledLog n p < ((-2 * r : ℝ) : EReal) →
      p ≤ ENNReal.ofReal (Real.exp (-2 * r * (n : ℝ))) := by
    intro n p hn hp1 hlt
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [scaledLog_of_pos hp0, EReal.coe_lt_coe_iff] at hlt
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      have hp_nt : p ≠ ⊤ := (lt_of_le_of_lt hp1 ENNReal.one_lt_top).ne
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_nt
      have hlog : Real.log p.toReal < -2 * r * (n : ℝ) := by
        have := mul_lt_mul_of_pos_left hlt hn_pos
        rw [mul_inv_cancel_left₀ hn_pos.ne'] at this
        linarith
      have htr : p.toReal ≤ Real.exp (-2 * r * (n : ℝ)) := by
        have hlt' := Real.exp_lt_exp.2 hlog
        rw [Real.exp_log hp_pos] at hlt'
        exact hlt'.le
      rw [← ENNReal.ofReal_toReal hp_nt]
      exact ENNReal.ofReal_le_ofReal htr
  filter_upwards [hlow_ev, hhigh_ev, eventually_ge_atTop (max 1 (Nat.ceil (Real.log 2 / r) + 1))]
    with n hnL hnH hn_big
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_big
  have h1 := hto_exp hn1 prob_le_one hnL
  have h2 := hto_exp hn1 prob_le_one hnH
  have hsub_ev : {ω | ε ≤ |minAverage weight n ω - c|} ⊆
      (minAverage weight n ⁻¹' Iic x₁) ∪ (minAverage weight n ⁻¹' Ici x₂) := by
    intro ω hω
    rcases le_abs.1 (show ε ≤ |minAverage weight n ω - c| from hω) with h | h
    · right; dsimp only [x₂]; show c + ε ≤ minAverage weight n ω; linarith
    · left
      show minAverage weight n ω ≤ x₁
      exact le_trans (by linarith) (le_max_right _ _)
  have hn_log : Real.log 2 ≤ r * (n : ℝ) := by
    have h1' : Nat.ceil (Real.log 2 / r) + 1 ≤ n := le_trans (le_max_right _ _) hn_big
    have h2' : Real.log 2 / r ≤ (Nat.ceil (Real.log 2 / r) : ℝ) := Nat.le_ceil _
    have h3' : (Nat.ceil (Real.log 2 / r) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1'
    have : Real.log 2 / r ≤ (n : ℝ) := by linarith
    rwa [div_le_iff₀ hr_pos, mul_comm] at this
  calc μ {ω | ε ≤ |minAverage weight n ω - c|}
      ≤ μ ((minAverage weight n ⁻¹' Iic x₁) ∪ (minAverage weight n ⁻¹' Ici x₂)) := measure_mono hsub_ev
    _ ≤ μ (minAverage weight n ⁻¹' Iic x₁) + μ (minAverage weight n ⁻¹' Ici x₂) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-2 * r * (n : ℝ))) +
          ENNReal.ofReal (Real.exp (-2 * r * (n : ℝ))) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp (-2 * r * (n : ℝ))) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-r * (n : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc 2 * Real.exp (-2 * r * (n : ℝ))
            = Real.exp (Real.log 2) * Real.exp (-2 * r * (n : ℝ)) := by
              rw [Real.exp_log (by norm_num)]
          _ = Real.exp (Real.log 2 + (-2 * r * (n : ℝ))) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (-r * (n : ℝ)) := Real.exp_le_exp.2 (by linarith)

lemma upper_tail_liminf (hd : 2 ≤ d) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx : (subadditive_integral_minWeight hd h_indep h_dist).lim < x) :
    -((x - (subadditive_integral_minWeight hd h_indep h_dist).lim : ℝ) : EReal) ≤
      liminf (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici x))) atTop := by
  let c := (subadditive_integral_minWeight hd h_indep h_dist).lim
  have hc_pos : 0 < c := limit_constant_pos hd h_indep h_dist
  have hd0 : 0 < d := by omega
  have hr : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd0
  have hdelta : ∀ δ : ℝ, 0 < δ → δ < c →
      ((-(x - c + δ) : ℝ) : EReal) ≤
        liminf (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici x))) atTop := by
    intro δ hδ hδc
    -- Find R : ℕ such that μ {∀ k, (c - δ)*k - R ≤ minWeight k} ≥ 1/2
    let A : ℕ → Set Ω := fun R =>
      {ω | ∀ k : ℕ, (c - δ) * (k : ℝ) - (R : ℝ) ≤ minWeight hd0 weight k ω}
    have hA_mono : Monotone A := by
      intro R₁ R₂ hR ω hω k
      have h1 := hω k
      have h2 : (R₁ : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hR
      linarith
    have hA_union : ∀ᵐ ω ∂μ, ω ∈ ⋃ R : ℕ, A R := by
      filter_upwards [ae_tendsto_d_ge_two hd h_indep h_dist, all_edges_ae_pos hd0 h_dist] with ω hconv hpos
      rw [mem_iUnion]
      have hev := (Metric.tendsto_atTop.1 hconv) δ hδ
      rcases hev with ⟨K, hK⟩
      refine ⟨Nat.ceil ((c - δ) * (K : ℝ)), fun k => ?_⟩
      by_cases hk : K ≤ k
      · by_cases hk0 : k = 0
        · subst hk0; simp [minWeight_zero]
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
          have h1 := hK k hk
          rw [Real.dist_eq, abs_lt] at h1
          have h2 : c - δ < minWeight hd0 weight k ω / (k : ℝ) := by
            rw [← minAverage_eq_minWeight_div hd0 weight hk1 ω]; linarith [h1.1]
          have h3 : (c - δ) * (k : ℝ) < minWeight hd0 weight k ω := (lt_div_iff₀ hk_pos).1 h2
          have hR_nn : (0 : ℝ) ≤ (Nat.ceil ((c - δ) * (K : ℝ)) : ℝ) := Nat.cast_nonneg _
          linarith
      · push Not at hk
        have hmw_nn : 0 ≤ minWeight hd0 weight k ω :=
          minWeight_nonneg_of_nonneg hd0 (fun e => (hpos e).le) k
        have hle_R : (c - δ) * (k : ℝ) ≤ (Nat.ceil ((c - δ) * (K : ℝ)) : ℝ) := by
          have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.le
          have h1 : (c - δ) * (k : ℝ) ≤ (c - δ) * (K : ℝ) :=
            mul_le_mul_of_nonneg_left hkK (by linarith)
          exact h1.trans (Nat.le_ceil _)
        linarith
    have hmeas_union : μ (⋃ R : ℕ, A R) = 1 := by
      rw [← measure_univ (μ := μ)]
      exact measure_congr (Filter.eventuallyEq_set.2 (hA_union.mono fun _ h => by simp [h]))
    have htend_A : Tendsto (fun R => μ (A R)) atTop (𝓝 1) := by
      rw [← hmeas_union]; exact tendsto_measure_iUnion_atTop hA_mono
    have hlt_one : ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
    obtain ⟨R, hR⟩ := (htend_A.eventually (lt_mem_nhds hlt_one)).exists
    -- Use finite-edge events E_fin i and W_big i for each n ≥ 1
    let c₀ : ℝ := (1 / 2 : ℝ) ^ d * Real.exp (-((d : ℝ) * ((R : ℝ) + c)))
    have hc₀_pos : 0 < c₀ := by positivity
    refine liminf_scaledLog_ge_of_exp_lower hc₀_pos (fun _ => prob_le_one) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    let thrW : ℝ := (x - c + δ) * (n : ℝ) + (d : ℝ) * ((R : ℝ) + c)
    have hthrW_nn : 0 ≤ thrW := by
      dsimp only [thrW]
      have : 0 < x - c + δ := by linarith
      positivity
    let κ := Fin d ⊕ Fin d
    let blk : κ → Finset (Edge d) := fun idx =>
      match idx with
      | Sum.inl i => {rootEdge i}
      | Sum.inr i => (edgesUpTo d n).image (prependEdge [i])
    have hdisj_blk : Pairwise fun a b : κ => Disjoint (blk a) (blk b) := by
      intro a b hab
      cases a with
      | inl i =>
        cases b with
        | inl j =>
          have hij : i ≠ j := fun h => hab (congrArg Sum.inl h)
          rw [Finset.disjoint_singleton]
          intro h; exact hij (by simpa [rootEdge] using h)
        | inr j =>
          by_cases hij : i = j
          · subst hij
            exact Finset.disjoint_singleton_left.2 (rootEdge_not_mem_image_prepend i _)
          · exact (disjoint_lift_branch hij (edgesUpTo d n) (edgesUpTo d n)).mono
              (fun e he => Finset.mem_singleton.1 he ▸ Finset.mem_insert_self _ _)
              (Finset.subset_insert _ _)
      | inr i =>
        cases b with
        | inl j =>
          by_cases hij : i = j
          · subst hij
            exact Finset.disjoint_singleton_right.2 (rootEdge_not_mem_image_prepend i _)
          · exact (disjoint_lift_branch hij (edgesUpTo d n) (edgesUpTo d n)).mono
              (Finset.subset_insert _ _)
              (fun e he => Finset.mem_singleton.1 he ▸ Finset.mem_insert_self _ _)
        | inr j =>
          have hij : i ≠ j := fun h => hab (congrArg Sum.inr h)
          exact (disjoint_lift_branch hij (edgesUpTo d n) (edgesUpTo d n)).mono
            (Finset.subset_insert _ _) (Finset.subset_insert _ _)
    -- Measurable indicator for the finite event E_fin
    let goodFin : (edgesUpTo d n → ℝ) → Prop := fun f =>
      ∀ k : Fin (n + 1), (c - δ) * (k.1 : ℝ) - (R : ℝ) ≤
        minWeightOfFinset hd0 k.1 (fun e => f ⟨e.1, mem_edgesUpTo.2
          (le_trans (mem_edgesUpTo.1 e.2) (Nat.le_of_lt_succ k.2))⟩)
    have hgoodFin_meas : MeasurableSet {f : edgesUpTo d n → ℝ | goodFin f} := by
      have heq : {f : edgesUpTo d n → ℝ | goodFin f} =
          ⋂ k : Fin (n + 1), {f : edgesUpTo d n → ℝ | (c - δ) * (k.1 : ℝ) - (R : ℝ) ≤
            minWeightOfFinset hd0 k.1 (fun e => f ⟨e.1, mem_edgesUpTo.2
              (le_trans (mem_edgesUpTo.1 e.2) (Nat.le_of_lt_succ k.2))⟩)} := by
        ext f; simp [goodFin]
      rw [heq]
      refine MeasurableSet.iInter fun k => ?_
      exact measurableSet_le measurable_const
        ((measurable_minWeightOfFinset hd0 k.1).comp (measurable_pi_lambda _ fun e => measurable_pi_apply _))
    let g_fn : ∀ idx : κ, (blk idx → ℝ) → ℝ := fun idx f =>
      match idx with
      | Sum.inl i => f ⟨rootEdge i, Finset.mem_singleton_self _⟩
      | Sum.inr i =>
          if goodFin (fun e => f ⟨prependEdge [i] e.1, Finset.mem_image_of_mem _ e.2⟩) then 1 else 0
    have hg_fn : ∀ idx : κ, Measurable (g_fn idx) := by
      intro idx
      cases idx with
      | inl i => exact measurable_pi_apply _
      | inr i =>
        have hproj : Measurable fun f : blk (Sum.inr i) → ℝ =>
            (fun e : edgesUpTo d n => f ⟨prependEdge [i] e.1, Finset.mem_image_of_mem _ e.2⟩) :=
          measurable_pi_lambda _ fun e => measurable_pi_apply _
        exact Measurable.ite (hproj hgoodFin_meas) measurable_const measurable_const
    have hind := iIndepFun_disjoint_blocks h_indep (fun e => (h_dist e).1) blk hdisj_blk g_fn hg_fn
    let Z : κ → Ω → ℝ := fun idx ω => g_fn idx (fun e : blk idx => weight e.1 ω)
    let sets : κ → Set ℝ := fun idx =>
      match idx with
      | Sum.inl _ => Ici thrW
      | Sum.inr _ => {1}
    have hsets_m : ∀ idx ∈ (Finset.univ : Finset κ), MeasurableSet (sets idx) := by
      intro idx _
      cases idx with
      | inl _ => exact measurableSet_Ici
      | inr _ => exact measurableSet_singleton 1
    have hprod := hind.measure_inter_preimage_eq_mul Finset.univ hsets_m
    have hsub_ev : (⋂ idx ∈ (Finset.univ : Finset κ), Z idx ⁻¹' sets idx) ⊆
        minAverage weight n ⁻¹' Ici x := by
      intro ω hω
      simp only [mem_iInter, Finset.mem_univ, true_implies, mem_preimage] at hω
      simp only [mem_preimage, mem_Ici, minAverage_eq_minWeight_div hd0 weight hn ω,
        le_div_iff₀ hn_pos]
      obtain ⟨active, s, hact_ne, hcard_sum, hmw_ge⟩ := rooted_decompose_minWeight hd0 weight hn ω
      have hact_card_ge1 : (1 : ℝ) ≤ (active.card : ℝ) := by
        have : 1 ≤ active.card := Finset.card_pos.2 hact_ne
        exact_mod_cast this
      have hact_card_le : (active.card : ℝ) ≤ (d : ℝ) := by
        have : active.card ≤ d := by
          calc active.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
            _ = d := Fintype.card_fin d
        exact_mod_cast this
      have hterm_ge : ∀ i ∈ active,
          thrW + ((c - δ) * (s i : ℝ) - (R : ℝ)) ≤
            weight (rootEdge i) ω + minWeight hd0 (shiftWeight weight [i]) (s i) ω := by
        intro i hi
        have hW : thrW ≤ weight (rootEdge i) ω := hω (Sum.inl i)
        have hE1 : Z (Sum.inr i) ω = 1 := hω (Sum.inr i)
        have hgood : goodFin (fun e => weight (prependEdge [i] e.1) ω) := by
          dsimp only [Z, g_fn] at hE1
          by_contra hbad
          rw [if_neg hbad] at hE1
          norm_num at hE1
        have hsi_le : s i ≤ n := by
          have : s i + 1 ≤ ∑ j ∈ active, (s j + 1) :=
            Finset.single_le_sum (f := fun j => s j + 1) (fun _ _ => Nat.zero_le _) hi
          omega
        have hk := hgood ⟨s i, Nat.lt_succ_of_le hsi_le⟩
        have hmw_eq : minWeightOfFinset hd0 (s i)
            (fun e => weight (prependEdge [i] e.1) ω) =
            minWeight hd0 (shiftWeight weight [i]) (s i) ω :=
          (minWeight_shift_eq_ofFinset hd0 weight [i] (s i) ω).symm
        rw [hmw_eq] at hk
        linarith
      have hsum_s : (∑ i ∈ active, (s i : ℝ)) = (n : ℝ) - (active.card : ℝ) := by
        have h1 : ∑ i ∈ active, (s i + 1) = n := hcard_sum
        have h2 : (∑ i ∈ active, ((s i : ℝ) + 1)) = (n : ℝ) := by exact_mod_cast h1
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
        linarith
      have htotal_ge : (active.card : ℝ) * thrW + (c - δ) * ((n : ℝ) - (active.card : ℝ)) -
          (active.card : ℝ) * (R : ℝ) ≤ minWeight hd0 weight n ω := by
        calc (active.card : ℝ) * thrW + (c - δ) * ((n : ℝ) - (active.card : ℝ)) -
              (active.card : ℝ) * (R : ℝ)
            = ∑ i ∈ active, (thrW + ((c - δ) * (s i : ℝ) - (R : ℝ))) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.sum_const, ← Finset.mul_sum, hsum_s, nsmul_eq_mul, nsmul_eq_mul]
              ring
          _ ≤ ∑ i ∈ active, (weight (rootEdge i) ω + minWeight hd0 (shiftWeight weight [i]) (s i) ω) :=
              Finset.sum_le_sum hterm_ge
          _ ≤ minWeight hd0 weight n ω := hmw_ge
      have hthr_ge : thrW ≤ (active.card : ℝ) * thrW := le_mul_of_one_le_left hthrW_nn hact_card_ge1
      have hrem_nn : 0 ≤ ((d : ℝ) - (active.card : ℝ)) * ((R : ℝ) + c) := by
        have : (0 : ℝ) ≤ (R : ℝ) + c := by positivity
        nlinarith
      dsimp only [thrW] at hthr_ge htotal_ge
      nlinarith
    have hle_m := measure_mono (μ := μ) hsub_ev
    rw [hprod, Fintype.prod_sum_type] at hle_m
    have hprod_W : ∏ i : Fin d, μ (Z (Sum.inl i) ⁻¹' sets (Sum.inl i)) =
        ENNReal.ofReal (Real.exp (-thrW)) := by
      have hterm : ∀ i : Fin d, μ (Z (Sum.inl i) ⁻¹' sets (Sum.inl i)) =
          ENNReal.ofReal (Real.exp (-(1 / (d : ℝ) * thrW))) := fun i =>
        map_exp_Ici hr hthrW_nn (h_dist _).1 (h_dist _).2
      rw [Finset.prod_congr rfl (fun i _ => hterm i), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
      congr 2
      field_simp [hd_pos.ne']
    have hprod_E : ENNReal.ofReal ((1 / 2 : ℝ) ^ d) ≤
        ∏ i : Fin d, μ (Z (Sum.inr i) ⁻¹' sets (Sum.inr i)) := by
      have hterm : ∀ i : Fin d, ENNReal.ofReal (1 / 2) ≤ μ (Z (Sum.inr i) ⁻¹' sets (Sum.inr i)) := by
        intro i
        have hid := identDistrib_injective_tuple h_indep h_dist
          (fun e : edgesUpTo d n => prependEdge [i] e.1) (fun e : edgesUpTo d n => e.1)
          (fun _ _ h => Subtype.ext (prependEdge_injective [i] h)) Subtype.val_injective
          (fun f : edgesUpTo d n → ℝ => if goodFin f then (1 : ℝ) else 0)
          (Measurable.ite hgoodFin_meas measurable_const measurable_const)
        have heq_id := hid.measure_mem_eq (measurableSet_singleton (1 : ℝ))
        have hZ_eq : Z (Sum.inr i) = fun ω =>
            if goodFin (fun e => weight (prependEdge [i] e.1) ω) then (1 : ℝ) else 0 := rfl
        rw [hZ_eq, show sets (Sum.inr i) = {1} from rfl, heq_id]
        have hA_sub : A R ⊆ (fun ω => if goodFin (fun e => weight e.1 ω) then (1 : ℝ) else 0) ⁻¹' {1} := by
          intro ω hω
          simp only [mem_preimage, mem_singleton_iff]
          have hgood : goodFin (fun e => weight e.1 ω) := by
            intro k
            have h1 := hω k.1
            rwa [minWeight_eq_ofFinset hd0 weight k.1 ω] at h1
          rw [if_pos hgood]
        exact hR.le.trans (measure_mono hA_sub)
      calc ENNReal.ofReal ((1 / 2 : ℝ) ^ d)
          = ∏ _i : Fin d, ENNReal.ofReal (1 / 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by norm_num)]
        _ ≤ ∏ i : Fin d, μ (Z (Sum.inr i) ⁻¹' sets (Sum.inr i)) :=
            Finset.prod_le_prod' fun i _ => hterm i
    calc ENNReal.ofReal (c₀ * Real.exp ((n : ℝ) * -(x - c + δ)))
        = ENNReal.ofReal (Real.exp (-thrW)) * ENNReal.ofReal ((1 / 2 : ℝ) ^ d) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          congr 1
          dsimp only [c₀, thrW]
          rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ ≤ (∏ i : Fin d, μ (Z (Sum.inl i) ⁻¹' sets (Sum.inl i))) *
            (∏ i : Fin d, μ (Z (Sum.inr i) ⁻¹' sets (Sum.inr i))) := by
          rw [hprod_W]; gcongr
      _ ≤ μ (minAverage weight n ⁻¹' Ici x) := hle_m
  -- Let δ → 0⁺
  set L := liminf (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici x))) atTop
  rw [← EReal.coe_neg]
  cases hL : L using EReal.rec with
  | top => exact le_top
  | bot =>
    have h1 := hdelta (c / 2) (by positivity) (by linarith)
    rw [hL] at h1
    exact (not_le_of_gt (EReal.bot_lt_coe _) h1).elim
  | coe s =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ := min (c / 2) ε
    have h1 := hdelta δ (lt_min (by positivity) hε) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    rw [hL, EReal.coe_le_coe_iff] at h1
    have hδ_le : δ ≤ ε := min_le_right _ _
    linarith

lemma liminf_scaledLog_of_diff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B C : ℕ → Set Ω} {rA rB : ℝ}
    (hr : rA < rB)
    (hsub : ∀ n, B n ⊆ A n ∪ C n)
    (htA : Tendsto (fun n => scaledLog n (μ (A n))) atTop (𝓝 (rA : EReal)))
    (htB : Tendsto (fun n => scaledLog n (μ (B n))) atTop (𝓝 (rB : EReal))) :
    (rB : EReal) ≤ liminf (fun n => scaledLog n (μ (C n))) atTop := by
  let gap := rB - rA
  have hgap : 0 < gap := sub_pos.2 hr
  have hltA : (rA : EReal) < ((rA + gap / 4 : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.2 (by linarith)
  have hgtB : ((rB - gap / 4 : ℝ) : EReal) < (rB : EReal) :=
    EReal.coe_lt_coe_iff.2 (by linarith)
  have hev_diff : ∀ᶠ n : ℕ in atTop, μ (B n) / 2 ≤ μ (C n) := by
    filter_upwards [htA.eventually (gt_mem_nhds hltA), htB.eventually (lt_mem_nhds hgtB),
      eventually_ge_atTop (max 1 (Nat.ceil (Real.log 2 / (gap / 2)) + 1))] with n hnA hnB hn_big
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_big
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
    have hA_le_half : μ (A n) ≤ μ (B n) / 2 := by
      by_cases hA0 : μ (A n) = 0
      · simp [hA0]
      · have hB0 : μ (B n) ≠ 0 := by
          intro h0; rw [h0] at hnB; simp [scaledLog] at hnB
        rw [scaledLog_of_pos hA0, EReal.coe_lt_coe_iff] at hnA
        rw [scaledLog_of_pos hB0, EReal.coe_lt_coe_iff] at hnB
        have hpA : 0 < (μ (A n)).toReal := ENNReal.toReal_pos hA0 (measure_ne_top μ _)
        have hpB : 0 < (μ (B n)).toReal := ENNReal.toReal_pos hB0 (measure_ne_top μ _)
        have hlogA : Real.log (μ (A n)).toReal < (n : ℝ) * (rA + gap / 4) := by
          have := mul_lt_mul_of_pos_left hnA hn_pos
          rwa [mul_inv_cancel_left₀ hn_pos.ne'] at this
        have hlogB : (n : ℝ) * (rB - gap / 4) < Real.log (μ (B n)).toReal := by
          have := mul_lt_mul_of_pos_left hnB hn_pos
          rwa [mul_inv_cancel_left₀ hn_pos.ne'] at this
        have hn_log : Real.log 2 < (n : ℝ) * (gap / 2) := by
          have h1 : Nat.ceil (Real.log 2 / (gap / 2)) + 1 ≤ n := le_trans (le_max_right _ _) hn_big
          have h2 : Real.log 2 / (gap / 2) ≤ (Nat.ceil (Real.log 2 / (gap / 2)) : ℝ) := Nat.le_ceil _
          have h3 : (Nat.ceil (Real.log 2 / (gap / 2)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
          have : Real.log 2 / (gap / 2) < (n : ℝ) := by linarith
          rwa [div_lt_iff₀ (by positivity)] at this
        have hlog_cmp : Real.log (μ (A n)).toReal < Real.log ((μ (B n)).toReal / 2) := by
          rw [Real.log_div hpB.ne' (by norm_num)]
          have hdiff : (n : ℝ) * (rB - gap / 4) - (n : ℝ) * (rA + gap / 4) = (n : ℝ) * (gap / 2) := by
            dsimp only [gap]; ring
          linarith
        have htr : (μ (A n)).toReal ≤ (μ (B n)).toReal / 2 :=
          ((Real.log_lt_log_iff hpA (by positivity)).1 hlog_cmp).le
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A n)),
          ← ENNReal.ofReal_toReal (ENNReal.div_ne_top (measure_ne_top μ (B n)) (by norm_num)),
          ENNReal.toReal_div, ENNReal.toReal_ofNat]
        exact ENNReal.ofReal_le_ofReal htr
    have hunion := (measure_mono (μ := μ) (hsub n)).trans (measure_union_le _ _)
    have hhalf : μ (B n) = μ (B n) / 2 + μ (B n) / 2 := (ENNReal.add_halves _).symm
    have hne_top : μ (B n) / 2 ≠ ⊤ := ENNReal.div_ne_top (measure_ne_top μ _) (by norm_num)
    have h2 : μ (B n) / 2 + μ (B n) / 2 ≤ μ (B n) / 2 + μ (C n) :=
      hhalf ▸ hunion.trans (add_le_add hA_le_half le_rfl)
    exact (ENNReal.add_le_add_iff_left hne_top).1 h2
  have hge_eps : ∀ ε : ℝ, 0 < ε →
      ((rB - ε : ℝ) : EReal) ≤ liminf (fun n => scaledLog n (μ (C n))) atTop := by
    intro ε hε
    let δ : ℝ := min (ε / 2) (gap / 4)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hlt_rB : ((rB - δ : ℝ) : EReal) < (rB : EReal) :=
      EReal.coe_lt_coe_iff.2 (by linarith)
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev_diff, htB.eventually (lt_mem_nhds hlt_rB),
      eventually_ge_atTop (max 1 (Nat.ceil (Real.log 2 / δ) + 1))] with n hdiff hnB hn_big
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_big
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
    have hB0 : μ (B n) ≠ 0 := by
      intro h0; rw [h0] at hnB; simp [scaledLog] at hnB
    have hB2 : μ (B n) / 2 ≠ 0 := by
      intro h0
      rcases ENNReal.div_eq_zero_iff.1 h0 with h | h
      · exact hB0 h
      · norm_num at h
    have hC0 : μ (C n) ≠ 0 := by
      intro h0; rw [h0] at hdiff; exact hB2 (le_antisymm hdiff zero_le)
    rw [scaledLog_of_pos hB0, EReal.coe_lt_coe_iff] at hnB
    have hmono := scaledLog_mono (n := n) hdiff prob_le_one
    rw [scaledLog_of_pos hB2, scaledLog_of_pos hC0, EReal.coe_le_coe_iff] at hmono
    rw [scaledLog_of_pos hC0, EReal.coe_le_coe_iff]
    have hlog2_le : (n : ℝ)⁻¹ * Real.log 2 ≤ δ := by
      have h1 : Nat.ceil (Real.log 2 / δ) + 1 ≤ n := le_trans (le_max_right _ _) hn_big
      have h2 : Real.log 2 / δ ≤ (Nat.ceil (Real.log 2 / δ) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (Real.log 2 / δ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      have h4 : Real.log 2 / δ ≤ (n : ℝ) := by linarith
      have h5 : Real.log 2 ≤ δ * (n : ℝ) := by rwa [div_le_iff₀ hδ, mul_comm] at h4
      rw [inv_mul_eq_div, div_le_iff₀ hn_pos]
      exact h5
    have hdiv : (n : ℝ)⁻¹ * Real.log (μ (B n) / 2).toReal =
        (n : ℝ)⁻¹ * Real.log (μ (B n)).toReal - (n : ℝ)⁻¹ * Real.log 2 := by
      rw [ENNReal.toReal_div, ENNReal.toReal_ofNat,
        Real.log_div (ENNReal.toReal_pos hB0 (measure_ne_top μ _)).ne' (by norm_num)]
      ring
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith
  set L := liminf (fun n => scaledLog n (μ (C n))) atTop
  cases hL : L using EReal.rec with
  | top => exact le_top
  | bot =>
    have h1 := hge_eps 1 zero_lt_one
    rw [hL] at h1
    exact (not_le_of_gt (EReal.bot_lt_coe _) h1).elim
  | coe s =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := hge_eps ε hε
    rw [hL, EReal.coe_le_coe_iff] at h1
    linarith

lemma case_d_ge_two {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (weight : Edge d → Ω → ℝ) (h_indep : iIndepFun weight μ)
    (h_dist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) :
    ∃ (I : ℝ → EReal) (c : ℝ), GoodRate I ∧ LargeDeviations μ (minAverage weight) I ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => minAverage weight n ω) atTop (nhds c)) := by
  have hd0 : 0 < d := by omega
  let c := (subadditive_integral_minWeight hd h_indep h_dist).lim
  have hc_pos : 0 < c := limit_constant_pos hd h_indep h_dist
  let f : ℝ → ℝ := fun x => if x ≤ c then lowerRate hd h_indep h_dist x else x - c
  let I : ℝ → EReal := rateOfReal f
  have hIc_low : lowerRate hd h_indep h_dist c = 0 :=
    lowerRate_eq_zero_of_ge hd h_indep h_dist le_rfl
  have hf_eq_low : ∀ x, x ≤ c → f x = lowerRate hd h_indep h_dist x := fun x hx => if_pos hx
  have hf_eq_high : ∀ x, c ≤ x → f x = x - c := by
    intro x hx
    by_cases hle : x ≤ c
    · have hxc : x = c := le_antisymm hle hx
      subst hxc
      simp [f, hIc_low]
    · simp [f, hle]
  have hf_cont : ContinuousOn f (Ioi 0) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hcont_low := (lowerRate_continuousOn hd h_indep h_dist).continuousAt (isOpen_Ioi.mem_nhds hx0)
    have hcont_high : ContinuousAt (fun y : ℝ => y - c) x := continuousAt_id.sub continuousAt_const
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_trichotomy x c with hlt | rfl | hgt
    · refine hcont_low.congr ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
      exact (hf_eq_low y (le_of_lt (mem_Iio.1 hy))).symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      rcases Metric.continuousAt_iff.1 hcont_low ε hε with ⟨δ₁, hδ₁, h1⟩
      refine ⟨min δ₁ ε, lt_min hδ₁ hε, fun y hy => ?_⟩
      have hfc : f c = 0 := by simp [hf_eq_high c le_rfl]
      rw [hfc, Real.dist_eq, sub_zero]
      by_cases hyc : y ≤ c
      · rw [hf_eq_low y hyc]
        have h1' := h1 (lt_of_lt_of_le hy (min_le_left _ _))
        rwa [lowerRate_eq_zero_of_ge hd h_indep h_dist le_rfl, Real.dist_eq, sub_zero] at h1'
      · push Not at hyc
        rw [hf_eq_high y hyc.le, abs_of_pos (sub_pos.2 hyc)]
        have hy_eps : |y - c| < ε := by
          rw [← Real.dist_eq]; exact lt_of_lt_of_le hy (min_le_right _ _)
        rwa [abs_of_pos (sub_pos.2 hyc)] at hy_eps
    · refine hcont_high.congr ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
      exact (hf_eq_high y (le_of_lt (mem_Ioi.1 hy))).symm
  refine ⟨I, c, ?_, ?_, ae_tendsto_d_ge_two hd h_indep h_dist⟩
  · -- GoodRate I
    refine goodRate_of_rateOfReal ?_ hf_cont ?_ ?_
    · intro x hx
      by_cases hxc : x ≤ c
      · rw [hf_eq_low x hxc]; exact lowerRate_nonneg hd h_indep h_dist hx
      · push Not at hxc; rw [hf_eq_high x hxc.le]; linarith
    · refine (lowerRate_tendsto_atTop_zero hd h_indep h_dist).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hc_pos)] with x hx
      exact (hf_eq_low x (le_of_lt (mem_Iio.1 hx))).symm
    · have hsub_t : Tendsto (fun x : ℝ => x - c) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      refine hsub_t.congr' ?_
      filter_upwards [eventually_ge_atTop c] with x hx
      exact (hf_eq_high x hx).symm
  · -- LargeDeviations
    have hupper_Iic : ∀ x, 0 < x → x < c →
        limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Iic x))) atTop ≤ -I x := by
      intro x hx0 hxc
      have hIx : -I x = -(lowerRate hd h_indep h_dist x : EReal) := by
        simp [I, rateOfReal, hx0, hf_eq_low x hxc.le]
      rw [hIx, (tendsto_scaledLog_Iic hd h_indep h_dist hx0).limsup_eq]
    have hupper_Ici : ∀ x, c < x →
        limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici x))) atTop ≤ -I x := by
      intro x hxc
      have hx0 : 0 < x := lt_trans hc_pos hxc
      have hIx : -I x = -((x - c : ℝ) : EReal) := by
        simp [I, rateOfReal, hx0, hf_eq_high x hxc.le]
      rw [hIx]
      exact upper_tail_limsup hd h_indep h_dist hxc
    have hballs : ∀ x > 0, ∀ a b : ℝ, a < x → x < b →
        -I x ≤ liminf (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ioo a b))) atTop := by
      intro x hx0 a b ha hb
      rcases lt_trichotomy x c with hxc | rfl | hcx
      · -- Case 0 < x < c
        let a' := (max 0 a + x) / 2
        let b' := (x + min b c) / 2
        have ha'_pos : 0 < a' := by
          dsimp only [a']; linarith [le_max_left (0 : ℝ) a]
        have ha_lt_a' : a < a' := by
          dsimp only [a']; linarith [le_max_right (0 : ℝ) a]
        have ha'_lt_x : a' < x := by
          dsimp only [a']; linarith [max_lt hx0 ha]
        have hx_lt_b' : x < b' := by
          dsimp only [b']; linarith [lt_min hb hxc]
        have hb'_lt_b : b' < b := by
          dsimp only [b']; linarith [min_le_left b c]
        have hb'_le_c : b' ≤ c := by
          dsimp only [b']; linarith [min_le_right b c]
        have hstrict : lowerRate hd h_indep h_dist b' < lowerRate hd h_indep h_dist a' :=
          lowerRate_strictAnti_Ioc hd h_indep h_dist ha'_pos (lt_trans ha'_lt_x hx_lt_b') hb'_le_c
        have ht_a' : Tendsto (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Iic a')))
            atTop (𝓝 ((-(lowerRate hd h_indep h_dist a') : ℝ) : EReal)) := by
          rw [EReal.coe_neg]; exact tendsto_scaledLog_Iic hd h_indep h_dist ha'_pos
        have ht_b' : Tendsto (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Iic b')))
            atTop (𝓝 ((-(lowerRate hd h_indep h_dist b') : ℝ) : EReal)) := by
          rw [EReal.coe_neg]; exact tendsto_scaledLog_Iic hd h_indep h_dist (lt_trans hx0 hx_lt_b')
        have hsub : ∀ n, minAverage weight n ⁻¹' Iic b' ⊆
            (minAverage weight n ⁻¹' Iic a') ∪ (minAverage weight n ⁻¹' Ioo a b) := by
          intro n ω hω
          by_cases hle : minAverage weight n ω ≤ a'
          · exact Or.inl hle
          · right; push Not at hle
            exact ⟨lt_trans ha_lt_a' hle, lt_of_le_of_lt hω hb'_lt_b⟩
        have hle_lim := liminf_scaledLog_of_diff (by linarith) hsub ht_a' ht_b'
        have hmono_I : -I x ≤ ((-(lowerRate hd h_indep h_dist b') : ℝ) : EReal) := by
          have hIx : -I x = ((-(lowerRate hd h_indep h_dist x) : ℝ) : EReal) := by
            simp [I, rateOfReal, hx0, hf_eq_low x hxc.le]
          rw [hIx, EReal.coe_le_coe_iff, neg_le_neg_iff]
          exact lowerRate_antitone hd h_indep h_dist hx0 (lt_trans hx0 hx_lt_b') hx_lt_b'.le
        exact hmono_I.trans hle_lim
      · -- Case x = c
        have hIc : -I c = 0 := by simp [I, rateOfReal, hc_pos, hf_eq_high c le_rfl]
        rw [hIc]
        have hprob1 : Tendsto (fun n => μ (minAverage weight n ⁻¹' Ioo a b)) atTop (𝓝 1) := by
          have hae := ae_tendsto_d_ge_two hd h_indep h_dist
          have hlim_ind : ∀ᵐ ω ∂μ, Tendsto (fun n =>
              (minAverage weight n ⁻¹' Ioo a b).indicator (fun _ => (1 : ℝ)) ω) atTop (𝓝 1) := by
            filter_upwards [hae] with ω hω
            have hev := hω.eventually (isOpen_Ioo.mem_nhds ⟨ha, hb⟩)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hev] with n hn
            exact (Set.indicator_of_mem (show ω ∈ minAverage weight n ⁻¹' Ioo a b from hn)
              (fun _ => (1 : ℝ))).symm
          have ht_int : Tendsto (fun n => ∫ ω, (minAverage weight n ⁻¹' Ioo a b).indicator
              (fun _ => (1 : ℝ)) ω ∂μ) atTop (𝓝 (∫ _ω, (1 : ℝ) ∂μ)) := by
            refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
              (integrable_const 1) ?_ hlim_ind
            · intro n
              exact ((integrable_const (1 : ℝ)).indicator
                (measurable_minAverage hd0 (fun e => (h_dist e).1) n measurableSet_Ioo)).aestronglyMeasurable
            · intro n; refine ae_of_all _ fun ω => ?_
              by_cases h : ω ∈ minAverage weight n ⁻¹' Ioo a b <;> simp [h]
          rw [integral_const, probReal_univ, smul_eq_mul, mul_one] at ht_int
          have htr1 : Tendsto (fun n => μ.real (minAverage weight n ⁻¹' Ioo a b)) atTop (𝓝 1) := by
            refine ht_int.congr fun n => ?_
            rw [integral_indicator_const _ (measurable_minAverage hd0 (fun e => (h_dist e).1) n measurableSet_Ioo),
              smul_eq_mul, mul_one]
          have hof := (ENNReal.continuous_ofReal.tendsto 1).comp htr1
          rw [ENNReal.ofReal_one] at hof
          refine hof.congr fun n => ?_
          exact ENNReal.ofReal_toReal (measure_ne_top μ _)
        refine liminf_scaledLog_ge_of_exp_lower (c := 1 / 2) (by norm_num) (fun _ => prob_le_one) ?_
        have hlt1 : ENNReal.ofReal (1 / 2) < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
        filter_upwards [hprob1.eventually (lt_mem_nhds hlt1)] with n hn
        simpa using hn.le
      · -- Case c < x
        let a' := (max a c + x) / 2
        let b' := (x + b) / 2
        have ha_lt_a' : a < a' := by
          dsimp only [a']; linarith [le_max_left a c, max_lt ha hcx]
        have hc_lt_a' : c < a' := by
          dsimp only [a']; linarith [le_max_right a c, max_lt ha hcx]
        have ha'_lt_x : a' < x := by
          dsimp only [a']; linarith [max_lt ha hcx]
        have hx_lt_b' : x < b' := by dsimp only [b']; linarith
        have hb'_lt_b : b' < b := by dsimp only [b']; linarith
        have hc_lt_b' : c < b' := lt_trans hc_lt_a' (lt_trans ha'_lt_x hx_lt_b')
        have ht_a' : Tendsto (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici a')))
            atTop (𝓝 ((-(a' - c) : ℝ) : EReal)) := by
          rw [EReal.coe_neg]
          exact tendsto_of_le_liminf_of_limsup_le
            (upper_tail_liminf hd h_indep h_dist hc_lt_a')
            (upper_tail_limsup hd h_indep h_dist hc_lt_a')
        have ht_b' : Tendsto (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici b')))
            atTop (𝓝 ((-(b' - c) : ℝ) : EReal)) := by
          rw [EReal.coe_neg]
          exact tendsto_of_le_liminf_of_limsup_le
            (upper_tail_liminf hd h_indep h_dist hc_lt_b')
            (upper_tail_limsup hd h_indep h_dist hc_lt_b')
        have hsub : ∀ n, minAverage weight n ⁻¹' Ici a' ⊆
            (minAverage weight n ⁻¹' Ici b') ∪ (minAverage weight n ⁻¹' Ioo a b) := by
          intro n ω hω
          by_cases hge : b' ≤ minAverage weight n ω
          · exact Or.inl hge
          · right; push Not at hge
            exact ⟨lt_of_lt_of_le ha_lt_a' hω, lt_trans hge hb'_lt_b⟩
        have hle_lim := liminf_scaledLog_of_diff (by linarith) hsub ht_b' ht_a'
        have hmono_I : -I x ≤ ((-(a' - c) : ℝ) : EReal) := by
          have hIx : -I x = ((-(x - c) : ℝ) : EReal) := by
            simp only [I, rateOfReal, if_pos hx0, hf_eq_high x hcx.le, EReal.coe_neg]
          rw [hIx, EReal.coe_le_coe_iff]
          linarith
        exact hmono_I.trans hle_lim
    exact ⟨ldp_lower_of_balls (fun x hx => by simp [I, rateOfReal, not_lt.2 hx]) hballs,
      ldp_upper_of_tails hc_pos (by simp [I, rateOfReal, hc_pos, hf_eq_high c le_rfl])
        (fun n hn => minAverage_Iic_zero_null hd0 h_dist hn) hupper_Iic hupper_Ici⟩

end StrictPositivityAndLDP

end CaseDGeTwo

end OMA.P_mo_225299

theorem OMA.solution : type_of% @OMA.S_mo_225299.main := by
  intro d hd Ω _ μ _ weight h_indep h_dist
  by_cases hd1 : d = 1
  · subst hd1
    simp only [Nat.cast_one] at h_dist
    exact OMA.P_mo_225299.case_d_eq_one μ weight h_indep h_dist
  · exact OMA.P_mo_225299.case_d_ge_two (by omega) μ weight h_indep h_dist

