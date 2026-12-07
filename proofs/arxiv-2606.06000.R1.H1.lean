import OMAReductions.R_arxiv_2606_06000_R1

-- Credit: @dynamicwebpaige

open Topology Uniformity

private lemma rightUniformContinuous_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {h : G → ℝ} :
    @UniformContinuous G ℝ (IsTopologicalGroup.rightUniformSpace G) _ h ↔
      ∀ ε > 0, ∃ W ∈ 𝓝 (1 : G), ∀ x y : G, y * x⁻¹ ∈ W → |h x - h y| < ε := by
  let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  rw [UniformContinuous, Metric.uniformity_basis_dist.tendsto_right_iff]
  constructor
  · intro huc ε hε
    have hmem : (Prod.map h h) ⁻¹' {p : ℝ × ℝ | dist p.1 p.2 < ε} ∈ 𝓤 G := huc ε hε
    rw [uniformity_eq_comap_nhds_one' G, Filter.mem_comap] at hmem
    rcases hmem with ⟨W, hW, hsub⟩
    refine ⟨W, hW, fun x y hxy => ?_⟩
    have hxy' : (x, y) ∈ (Prod.map h h) ⁻¹' {p : ℝ × ℝ | dist p.1 p.2 < ε} := hsub hxy
    simpa [Set.mem_preimage, Prod.map_apply, Real.dist_eq] using hxy'
  · intro hεW ε hε
    rcases hεW ε hε with ⟨W, hW, hsub⟩
    rw [uniformity_eq_comap_nhds_one' G, Filter.eventually_comap]
    refine Filter.mem_of_superset hW (fun u hu ⟨x, y⟩ hxy => ?_)
    simpa [Real.dist_eq] using hsub x y (hxy ▸ hu)

private lemma mem_closure_pi_of_approx {G : Type*} {S : Set (G → ℝ)} {f : G → ℝ}
    (h : ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ g ∈ S, ∀ x ∈ F, |g x - f x| < ε) :
    f ∈ closure S := by
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi, Filter.mem_pi'] at hU
  rcases hU with ⟨F, t, ht, hsub⟩
  have hball : ∀ x : G, ∃ δ > 0, ∀ r : ℝ, |r - f x| < δ → r ∈ t x := by
    intro x
    rcases Metric.mem_nhds_iff.mp (ht x) with ⟨δ, hδ, hδsub⟩
    exact ⟨δ, hδ, fun r hr => hδsub (by simpa [Metric.mem_ball, Real.dist_eq] using hr)⟩
  choose δ hδ_pos hδ_sub using hball
  let ε : ℝ := if hF : F.Nonempty then F.inf' hF δ else 1
  have hε : 0 < ε := by
    dsimp [ε]
    split_ifs with hF
    · exact (Finset.lt_inf'_iff hF).mpr (fun x _ => hδ_pos x)
    · norm_num
  rcases h F ε hε with ⟨g, hgS, hgapx⟩
  refine ⟨g, hsub ?_, hgS⟩
  intro x hx
  have hF : F.Nonempty := ⟨x, hx⟩
  have hεle : ε ≤ δ x := by
    dsimp [ε]
    rw [dif_pos hF]
    exact Finset.inf'_le δ hx
  exact hδ_sub x (g x) (lt_of_lt_of_le (hgapx x hx) hεle)

private lemma exists_rat_approx_unit {r ε : ℝ} (hr : |r| ≤ 1) (hε : 0 < ε) :
    ∃ q : ℚ, |q| ≤ 1 ∧ |(q : ℝ) - r| < ε := by
  have hr' : -1 ≤ r ∧ r ≤ 1 := abs_le.mp hr
  have hlt : max (-1 : ℝ) (r - ε / 2) < min (1 : ℝ) (r + ε / 2) := by
    apply max_lt
    · exact lt_min (by norm_num) (by linarith)
    · exact lt_min (by linarith) (by linarith)
  rcases exists_rat_btwn hlt with ⟨q, hq1, hq2⟩
  have hq1' : -1 < (q : ℝ) ∧ r - ε / 2 < (q : ℝ) := max_lt_iff.mp hq1
  have hq2' : (q : ℝ) < 1 ∧ (q : ℝ) < r + ε / 2 := lt_min_iff.mp hq2
  refine ⟨q, ?_, ?_⟩
  · have hqabs : |(q : ℝ)| ≤ 1 := abs_le.mpr ⟨hq1'.1.le, hq2'.1.le⟩
    exact_mod_cast hqabs
  · rw [abs_lt]
    constructor <;> linarith

private lemma abs_clamp_le_one (x : ℝ) : |max (-1 : ℝ) (min 1 x)| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clamp_eq_self_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    max (-1 : ℝ) (min 1 x) = x := by
  have hx' : -1 ≤ x ∧ x ≤ 1 := abs_le.mp hx
  rw [min_eq_right hx'.2, max_eq_right hx'.1]

private lemma abs_clamp_sub_le (a b : ℝ) :
    |max (-1 : ℝ) (min 1 a) - max (-1 : ℝ) (min 1 b)| ≤ |a - b| := by
  have hmin : |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
    rw [abs_sub_le_iff]
    constructor
    · by_cases h : b ≤ 1
      · rw [min_eq_right h]
        have : min (1 : ℝ) a ≤ a := min_le_right _ _
        linarith [le_abs_self (a - b)]
      · have h' : 1 < b := lt_of_not_ge h
        rw [min_eq_left h'.le]
        have : min (1 : ℝ) a ≤ 1 := min_le_left _ _
        linarith [abs_nonneg (a - b)]
    · by_cases h : a ≤ 1
      · rw [min_eq_right h]
        have : min (1 : ℝ) b ≤ b := min_le_right _ _
        linarith [neg_le_abs (a - b)]
      · have h' : 1 < a := lt_of_not_ge h
        rw [min_eq_left h'.le]
        have : min (1 : ℝ) b ≤ 1 := min_le_left _ _
        linarith [abs_nonneg (a - b)]
  have hmax : ∀ u v : ℝ, |max (-1 : ℝ) u - max (-1) v| ≤ |u - v| := by
    intro u v
    rw [abs_sub_le_iff]
    constructor
    · by_cases h : -1 ≤ u
      · rw [max_eq_right h]
        have : v ≤ max (-1 : ℝ) v := le_max_right _ _
        linarith [le_abs_self (u - v)]
      · have h' : u < -1 := lt_of_not_ge h
        rw [max_eq_left h'.le]
        have : -1 ≤ max (-1 : ℝ) v := le_max_left _ _
        linarith [abs_nonneg (u - v)]
    · by_cases h : -1 ≤ v
      · rw [max_eq_right h]
        have : u ≤ max (-1 : ℝ) u := le_max_right _ _
        linarith [neg_le_abs (u - v)]
      · have h' : v < -1 := lt_of_not_ge h
        rw [max_eq_left h'.le]
        have : -1 ≤ max (-1 : ℝ) u := le_max_left _ _
        linarith [abs_nonneg (u - v)]
  exact (hmax _ _).trans hmin

private lemma abs_sup'_sub_sup'_lt {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f g : α → ℝ} {c : ℝ} (h : ∀ x ∈ s, |f x - g x| < c) :
    |s.sup' hs f - s.sup' hs g| < c := by
  rw [abs_sub_lt_iff]
  constructor
  · have : s.sup' hs f < s.sup' hs g + c := by
      rw [Finset.sup'_lt_iff]
      intro x hx
      have hgx : g x ≤ s.sup' hs g := Finset.le_sup' g hx
      have hfg := (abs_sub_lt_iff.mp (h x hx)).1
      linarith
    linarith
  · have : s.sup' hs g < s.sup' hs f + c := by
      rw [Finset.sup'_lt_iff]
      intro x hx
      have hfx : f x ≤ s.sup' hs f := Finset.le_sup' f hx
      have hgf := (abs_sub_lt_iff.mp (h x hx)).2
      linarith
    linarith

private lemma abs_inf'_sub_inf'_le {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f g : α → ℝ} {c : ℝ} (h : ∀ x ∈ s, |f x - g x| ≤ c) :
    |s.inf' hs f - s.inf' hs g| ≤ c := by
  rw [abs_sub_le_iff]
  constructor
  · have : s.inf' hs f - c ≤ s.inf' hs g := by
      rw [Finset.le_inf'_iff]
      intro x hx
      have hfx : s.inf' hs f ≤ f x := Finset.inf'_le f hx
      have hfg := (abs_sub_le_iff.mp (h x hx)).1
      linarith
    linarith
  · have : s.inf' hs g - c ≤ s.inf' hs f := by
      rw [Finset.le_inf'_iff]
      intro x hx
      have hgx : s.inf' hs g ≤ g x := Finset.inf'_le g hx
      have hgf := (abs_sub_le_iff.mp (h x hx)).2
      linarith
    linarith

private lemma dist_eq_mul_inv_one {G : Type*} [Group G] [TopologicalSpace G]
    (d : OMA.S_arxiv_2606_06000.RightPseudometric G) (x y : G) :
    d.dist x y = d.dist (y * x⁻¹) 1 := by
  rw [d.symm x y, ← d.rightInvariant (y * x⁻¹) 1 x, inv_mul_cancel_right, one_mul]

private lemma abs_dist_sub_dist_le {G : Type*} [Group G] [TopologicalSpace G]
    (d : OMA.S_arxiv_2606_06000.RightPseudometric G) (z w x : G) :
    |d.dist z x - d.dist w x| ≤ d.dist z w := by
  rw [abs_sub_le_iff]
  have h1 := d.triangle z w x
  have h2 := d.triangle w z x
  rw [d.symm w z] at h2
  constructor <;> linarith

private lemma compact_totallyBounded (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] :
    @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ := by
  let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  exact isCompact_univ.totallyBounded

private lemma discrete_infinite_ambitable (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [Infinite G] :
    OMA.S_arxiv_2606_06000.Ambitable G := by
  intro _d
  classical
  let κ : Cardinal := Cardinal.mk G
  let Idx : Type := κ.ord.ToType
  have hκ_inf : Cardinal.aleph0 ≤ κ := Cardinal.aleph0_le_mk G
  let T : Type := Finset G × (G →₀ ℚ)
  have hT_card : Cardinal.mk T ≤ Cardinal.mk Idx := by
    have hIdx : Cardinal.mk Idx = κ := Cardinal.mk_ord_toType κ
    have hFinset : Cardinal.mk (Finset G) = κ := Cardinal.mk_finset_of_infinite G
    have hFinsupp : Cardinal.mk (G →₀ ℚ) = κ := by
      rw [Cardinal.mk_finsupp_of_infinite G ℚ]
      have hQ : Cardinal.mk ℚ ≤ κ := (Cardinal.mk_le_aleph0 (α := ℚ)).trans hκ_inf
      exact max_eq_left hQ
    rw [hIdx]
    show Cardinal.mk (Finset G × (G →₀ ℚ)) ≤ κ
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hFinset, hFinsupp,
      Cardinal.mul_eq_self hκ_inf]
  obtain ⟨inj⟩ := (Cardinal.le_def T Idx).mp hT_card
  have : Nonempty T := ⟨(∅, 0)⟩
  let enum : Idx → T := Function.invFun inj
  have henum : Function.Surjective enum := Function.invFun_surjective inj.injective
  have hex : ∀ (α : Idx) (prev : ∀ β : Idx, β < α → G),
      ∃ g : G, ∀ (β : Idx) (hβ : β < α), ∀ x ∈ (enum α).1, ∀ y ∈ (enum β).1,
        x * g ≠ y * prev β hβ := by
    intro α prev
    let S : Type := Σ (β : Set.Iio α), (enum α).1 × (enum β.1).1
    let bad : S → G := fun ⟨β, x, y⟩ => x.1⁻¹ * y.1 * prev β.1 β.2
    have hIio : Cardinal.mk (Set.Iio α) < κ := by
      simpa [Idx, κ] using Cardinal.mk_Iio_lt α (by simp [Idx])
    have hS_lt : Cardinal.mk S < κ := by
      by_cases hκ_eq : κ = Cardinal.aleph0
      · have hIio_fin : Finite (Set.Iio α) := by
          rw [← Cardinal.lt_aleph0_iff_finite]
          rwa [← hκ_eq]
        have : Finite (Set.Iio α) := hIio_fin
        have : Finite S := inferInstance
        rw [hκ_eq]
        exact Cardinal.lt_aleph0_of_finite S
      · have hκ_gt : Cardinal.aleph0 < κ := lt_of_le_of_ne hκ_inf (Ne.symm hκ_eq)
        have hsum : Cardinal.mk S ≤ Cardinal.mk (Set.Iio α) * Cardinal.aleph0 := by
          rw [Cardinal.mk_sigma]
          calc
            Cardinal.sum (fun β : Set.Iio α => Cardinal.mk ((enum α).1 × (enum β.1).1))
              ≤ Cardinal.sum (fun _ : Set.Iio α => Cardinal.aleph0) := by
                refine Cardinal.sum_le_sum _ _ (fun β => ?_)
                exact (Cardinal.lt_aleph0_of_finite _).le
            _ = Cardinal.mk (Set.Iio α) * Cardinal.aleph0 := by
                rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
        exact hsum.trans_lt (Cardinal.mul_lt_of_lt hκ_inf hIio hκ_gt)
    have hne_univ : Set.range bad ≠ Set.univ := by
      intro huniv
      have hle : κ ≤ Cardinal.mk S := by
        calc
          κ = Cardinal.mk G := rfl
          _ = Cardinal.mk (Set.univ : Set G) := (Cardinal.mk_univ (α := G)).symm
          _ = Cardinal.mk (Set.range bad) := by rw [huniv]
          _ ≤ Cardinal.mk S := Cardinal.mk_range_le
      exact not_lt_of_ge hle hS_lt
    rcases Set.ne_univ_iff_exists_notMem _ |>.mp hne_univ with ⟨g, hg⟩
    refine ⟨g, fun β hβ x hx y hy heq => hg ?_⟩
    refine ⟨⟨⟨β, hβ⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩, ?_⟩
    dsimp [bad]
    rw [mul_assoc, ← heq, inv_mul_cancel_left]
  let a : Idx → G := WellFounded.fix wellFounded_lt (fun α prev => Classical.choose (hex α prev))
  have ha_lt : ∀ (α β : Idx), β < α → ∀ x ∈ (enum α).1, ∀ y ∈ (enum β).1,
      x * a α ≠ y * a β := by
    intro α β hβ x hx y hy
    have hfix : a α = Classical.choose (hex α (fun γ _ => a γ)) :=
      WellFounded.fix_eq wellFounded_lt (fun γ prev => Classical.choose (hex γ prev)) α
    rw [hfix]
    exact Classical.choose_spec (hex α (fun γ _ => a γ)) β hβ x hx y hy
  have ha_uniq : ∀ {α β : Idx} {x y : G}, x ∈ (enum α).1 → y ∈ (enum β).1 →
      x * a α = y * a β → α = β ∧ x = y := by
    intro α β x y hx hy heq
    have hαβ : α = β := by
      rcases lt_trichotomy α β with hlt | rfl | hgt
      · exact False.elim (ha_lt β α hlt y hy x hx heq.symm)
      · rfl
      · exact False.elim (ha_lt α β hgt x hx y hy heq)
    subst hαβ
    exact ⟨rfl, mul_right_cancel heq⟩
  let h : G → ℝ := fun z =>
    if hz : ∃ α : Idx, ∃ x ∈ (enum α).1, x * a α = z then
      max (-1 : ℝ) (min 1 (((enum hz.choose).2 hz.choose_spec.choose : ℚ) : ℝ))
    else 0
  have hh_val : ∀ (α : Idx) {x : G}, x ∈ (enum α).1 →
      h (x * a α) = max (-1 : ℝ) (min 1 (((enum α).2 x : ℚ) : ℝ)) := by
    intro α x hx
    have hz : ∃ β : Idx, ∃ y ∈ (enum β).1, y * a β = x * a α := ⟨α, x, hx, rfl⟩
    dsimp [h]
    rw [dif_pos hz]
    have hspec := hz.choose_spec.choose_spec
    rcases ha_uniq hspec.1 hx hspec.2 with ⟨hα, hx'⟩
    rw [hx', hα]
  refine ⟨h, ⟨1, fun z => ?_⟩, ?_, ?_⟩
  · dsimp [h]
    split_ifs
    · exact abs_clamp_le_one _
    · norm_num
  · rw [rightUniformContinuous_iff]
    intro ε hε
    refine ⟨({1} : Set G), (isOpen_discrete ({1} : Set G)).mem_nhds rfl, fun x y hxy => ?_⟩
    have h1 : y * x⁻¹ = 1 := Set.mem_singleton_iff.mp hxy
    have hyx : y = x := eq_of_mul_inv_eq_one h1
    subst hyx
    simpa using hε
  · intro f hf
    apply mem_closure_pi_of_approx
    intro F ε hε
    have hrat : ∀ x : G, ∃ q : ℚ, |q| ≤ 1 ∧ |(q : ℝ) - f x| < ε :=
      fun x => exists_rat_approx_unit (hf.1 x) hε
    choose qf hqf_le hqf_apx using hrat
    let qfs : G →₀ ℚ := Finsupp.onFinset F (fun x => if x ∈ F then qf x else 0) (by
      intro x hx
      by_contra hxF
      simp [hxF] at hx)
    rcases henum (F, qfs) with ⟨α, hα⟩
    refine ⟨fun x => h (x * a α), ⟨a α, rfl⟩, fun x hx => ?_⟩
    have hxα : x ∈ (enum α).1 := by
      rw [hα]
      exact hx
    dsimp only
    rw [hh_val α hxα, hα]
    have hqval : qfs x = qf x := by
      simp [qfs, hx]
    rw [hqval]
    have hq_real : |((qf x : ℚ) : ℝ)| ≤ 1 := by exact_mod_cast hqf_le x
    rw [clamp_eq_self_of_abs_le_one hq_real]
    exact hqf_apx x

private lemma locallyCompact_separable_noncompact_ambitable (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TopologicalSpace.SeparableSpace G] (hnc : ¬ CompactSpace G) :
    OMA.S_arxiv_2606_06000.Ambitable G := by
  intro d
  classical
  obtain ⟨U₀, hU₀_comp, hU₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let U : Set G := U₀ ∩ U₀⁻¹
  have hU_comp : IsCompact U := hU₀_comp.inter hU₀_comp.inv
  have hU₀_inv_nhds : U₀⁻¹ ∈ 𝓝 (1 : G) := by
    have hcont : Filter.Tendsto (fun x : G => x⁻¹) (𝓝 (1 : G)) (𝓝 (1 : G)) := by
      simpa using (continuous_inv.tendsto (1 : G))
    exact hcont hU₀_nhds
  have hU_nhds : U ∈ 𝓝 (1 : G) := Filter.inter_mem hU₀_nhds hU₀_inv_nhds
  have h1_mem_U : (1 : G) ∈ U := mem_of_mem_nhds hU_nhds
  have h1_int : (1 : G) ∈ interior U := mem_interior_iff_mem_nhds.mpr hU_nhds
  have hdisj : Disjoint ({1} : Set G) (interior U)ᶜ :=
    Set.disjoint_singleton_left.mpr (by simpa using h1_int)
  obtain ⟨φ, hφ_one_on, hφ_zero_on, hφ_supp, hφ_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton isOpen_interior.isClosed_compl hdisj
  have hφ_one : φ 1 = 1 := hφ_one_on rfl
  have hφ_zero : ∀ z : G, z ∉ U → φ z = 0 := by
    intro z hz
    apply hφ_zero_on
    intro hz_int
    exact hz (interior_subset hz_int)
  have hφ_uc : ∀ ε > 0, ∃ W ∈ 𝓝 (1 : G), ∀ z w : G, w * z⁻¹ ∈ W → |φ z - φ w| < ε := by
    have huc : @UniformContinuous G ℝ (IsTopologicalGroup.rightUniformSpace G) _ φ := by
      let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
      exact hφ_supp.uniformContinuous_of_continuous φ.continuous
    exact rightUniformContinuous_iff.mp huc
  have hd_nhds : ∀ ε > 0, {u : G | d.dist u 1 < ε} ∈ 𝓝 (1 : G) := by
    intro ε hε
    have hcont : Continuous (fun u : G => d.dist u 1) :=
      d.continuous_dist.comp (continuous_id.prodMk continuous_const)
    have hopen : IsOpen {u : G | d.dist u 1 < ε} := isOpen_lt hcont continuous_const
    exact hopen.mem_nhds (by simpa [d.self 1] using hε)
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense G
  have : Countable D := hD_count.to_subtype
  have hD_ne : D.Nonempty := hD_dense.nonempty
  let T : Type := {F : Finset D // F.Nonempty} × (D →₀ ℚ)
  have : Countable (D →₀ ℚ) :=
    Function.Injective.countable (Finsupp.graph_injective D ℚ)
  have : Countable T := inferInstance
  have : Nonempty T := by
    rcases hD_ne with ⟨d₀, hd₀⟩
    exact ⟨(⟨{⟨d₀, hd₀⟩}, Finset.singleton_nonempty _⟩, 0)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat T
  let FD : ℕ → Finset D := fun n => (enum n).1.1
  let hFD_ne : ∀ n, (FD n).Nonempty := fun n => (enum n).1.2
  let χ : ℕ → G → ℝ := fun n z => (FD n).sup' (hFD_ne n) (fun x : D => φ (z * x.1⁻¹))
  let ψ : ℕ → G → ℝ := fun n z =>
    max (-1 : ℝ) (min 1 ((FD n).inf' (hFD_ne n)
      (fun x : D => max (-1 : ℝ) (min 1 (((enum n).2 x : ℚ) : ℝ)) + d.dist z x.1)))
  let hn : ℕ → G → ℝ := fun n z => χ n z * ψ n z
  let S : ℕ → Set G := fun n => ⋃ x ∈ FD n, (fun u : G => u * x.1) '' U
  let S2 : ℕ → Set G := fun n =>
    ⋃ x ∈ FD n, (fun p : G × G => p.1 * p.2 * x.1) '' (U ×ˢ U)
  have hS_sub_S2 : ∀ n, S n ⊆ S2 n := by
    intro n z hz
    simp only [S, S2, Set.mem_iUnion, Set.mem_image, Set.mem_prod] at hz ⊢
    rcases hz with ⟨x, hx, u, hu, rfl⟩
    exact ⟨x, hx, (1, u), ⟨h1_mem_U, hu⟩, by simp⟩
  have hS2_comp : ∀ n, IsCompact (S2 n) := by
    intro n
    refine (FD n).finite_toSet.isCompact_biUnion (fun x _ => ?_)
    have hcont : Continuous (fun p : G × G => p.1 * p.2 * x.1) := by fun_prop
    exact (hU_comp.prod hU_comp).image hcont
  have hχ_bounds : ∀ n z, 0 ≤ χ n z ∧ χ n z ≤ 1 := by
    intro n z
    constructor
    · rcases hFD_ne n with ⟨x₀, hx₀⟩
      exact (hφ_Icc (z * x₀.1⁻¹)).1.trans (Finset.le_sup' (fun x : D => φ (z * x.1⁻¹)) hx₀)
    · exact Finset.sup'_le _ _ (fun x _ => (hφ_Icc (z * x.1⁻¹)).2)
  have hχ_eq_one : ∀ n {y : D}, y ∈ FD n → χ n y.1 = 1 := by
    intro n y hy
    apply le_antisymm (hχ_bounds n y.1).2
    have hle : φ (y.1 * y.1⁻¹) ≤ χ n y.1 :=
      Finset.le_sup' (fun x : D => φ (y.1 * x.1⁻¹)) hy
    simpa [hφ_one] using hle
  have hχ_zero_outside : ∀ n z, z ∉ S n → χ n z = 0 := by
    intro n z hz
    apply le_antisymm
    · refine Finset.sup'_le _ _ (fun x hx => ?_)
      have hnotU : z * x.1⁻¹ ∉ U := by
        intro hmem
        apply hz
        simp only [S, Set.mem_iUnion, Set.mem_image]
        exact ⟨x, hx, z * x.1⁻¹, hmem, inv_mul_cancel_right z x.1⟩
      rw [hφ_zero _ hnotU]
    · exact (hχ_bounds n z).1
  have hψ_abs : ∀ n z, |ψ n z| ≤ 1 := fun n z => abs_clamp_le_one _
  have hhn_abs : ∀ n z, |hn n z| ≤ 1 := by
    intro n z
    dsimp [hn]
    rw [abs_mul]
    have hχa : |χ n z| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_bounds n z).1], (hχ_bounds n z).2⟩
    nlinarith [abs_nonneg (χ n z), abs_nonneg (ψ n z), hψ_abs n z]
  have hhn_zero_outside : ∀ n z, z ∉ S n → hn n z = 0 := by
    intro n z hz
    simp [hn, hχ_zero_outside n z hz]
  have hψ_lip : ∀ n z w, |ψ n z - ψ n w| ≤ d.dist z w := by
    intro n z w
    refine (abs_clamp_sub_le _ _).trans ?_
    refine abs_inf'_sub_inf'_le (hFD_ne n) (fun x _ => ?_)
    have hsub : (max (-1 : ℝ) (min 1 (((enum n).2 x : ℚ) : ℝ)) + d.dist z x.1) -
        (max (-1 : ℝ) (min 1 (((enum n).2 x : ℚ) : ℝ)) + d.dist w x.1) =
        d.dist z x.1 - d.dist w x.1 := by ring
    rw [hsub]
    exact abs_dist_sub_dist_le d z w x.1
  have hex_shift : ∀ (n : ℕ) (prev : ∀ j : ℕ, j < n → G),
      ∃ g : G, ∀ (j : ℕ) (hj : j < n), ∀ p ∈ S2 n, ∀ q ∈ S2 j, p * g ≠ q * prev j hj := by
    intro n prev
    let K : Set G := ⋃ j : Fin n,
      (fun pq : G × G => pq.1⁻¹ * pq.2 * prev j.1 j.2) '' (S2 n ×ˢ S2 j.1)
    have hK_comp : IsCompact K := by
      refine isCompact_iUnion (fun j => ?_)
      have hcont : Continuous (fun pq : G × G => pq.1⁻¹ * pq.2 * prev j.1 j.2) := by fun_prop
      exact ((hS2_comp n).prod (hS2_comp j.1)).image hcont
    have hK_ne_univ : K ≠ Set.univ := by
      intro huniv
      apply hnc
      rw [← isCompact_univ_iff, ← huniv]
      exact hK_comp
    rcases Set.ne_univ_iff_exists_notMem _ |>.mp hK_ne_univ with ⟨g, hg⟩
    refine ⟨g, fun j hj p hp q hq heq => hg ?_⟩
    simp only [K, Set.mem_iUnion, Set.mem_image, Set.mem_prod]
    refine ⟨⟨j, hj⟩, (p, q), ⟨hp, hq⟩, ?_⟩
    rw [mul_assoc, ← heq, inv_mul_cancel_left]
  let a : ℕ → G := WellFounded.fix Nat.lt_wfRel.wf (fun n prev => Classical.choose (hex_shift n prev))
  have ha_disj_lt : ∀ (n j : ℕ), j < n → ∀ p ∈ S2 n, ∀ q ∈ S2 j, p * a n ≠ q * a j := by
    intro n j hj p hp q hq
    have hfix : a n = Classical.choose (hex_shift n (fun k _ => a k)) :=
      WellFounded.fix_eq Nat.lt_wfRel.wf (fun k prev => Classical.choose (hex_shift k prev)) n
    rw [hfix]
    exact Classical.choose_spec (hex_shift n (fun k _ => a k)) j hj p hp q hq
  have ha_uniq : ∀ {m n : ℕ} {p q : G}, p ∈ S2 m → q ∈ S2 n → p * a m = q * a n → m = n := by
    intro m n p q hp hq heq
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact False.elim (ha_disj_lt n m hlt q hq p hp heq.symm)
    · rfl
    · exact False.elim (ha_disj_lt m n hgt p hp q hq heq)
  let h : G → ℝ := fun z =>
    if hz : ∃ n : ℕ, z * (a n)⁻¹ ∈ S n then hn hz.choose (z * (a hz.choose)⁻¹) else 0
  have hh_eq_of_S2 : ∀ {n : ℕ} {z : G}, z * (a n)⁻¹ ∈ S2 n → h z = hn n (z * (a n)⁻¹) := by
    intro n z hz2
    by_cases hz : ∃ m : ℕ, z * (a m)⁻¹ ∈ S m
    · dsimp [h]
      rw [dif_pos hz]
      have hm_eq : hz.choose = n :=
        ha_uniq (hS_sub_S2 _ hz.choose_spec) hz2
          (by rw [inv_mul_cancel_right, inv_mul_cancel_right])
      rw [hm_eq]
    · dsimp [h]
      rw [dif_neg hz]
      have hnotS : z * (a n)⁻¹ ∉ S n := fun hmem => hz ⟨n, hmem⟩
      rw [hhn_zero_outside n _ hnotS]
  have hh_uc : @UniformContinuous G ℝ (IsTopologicalGroup.rightUniformSpace G) _ h := by
    rw [rightUniformContinuous_iff]
    intro ε hε
    rcases hφ_uc (ε / 2) (by linarith) with ⟨W₁, hW₁_nhds, hW₁⟩
    let W₂ : Set G := {u : G | d.dist u 1 < ε / 2}
    have hW₂_nhds : W₂ ∈ 𝓝 (1 : G) := hd_nhds (ε / 2) (by linarith)
    let W₀ : Set G := U ∩ W₁ ∩ W₂
    have hW₀_nhds : W₀ ∈ 𝓝 (1 : G) := Filter.inter_mem (Filter.inter_mem hU_nhds hW₁_nhds) hW₂_nhds
    have hW₀_inv_nhds : W₀⁻¹ ∈ 𝓝 (1 : G) := by
      have hcont : Filter.Tendsto (fun x : G => x⁻¹) (𝓝 (1 : G)) (𝓝 (1 : G)) := by
        simpa using (continuous_inv.tendsto (1 : G))
      exact hcont hW₀_nhds
    let W : Set G := W₀ ∩ W₀⁻¹
    refine ⟨W, Filter.inter_mem hW₀_nhds hW₀_inv_nhds, fun z w hzw => ?_⟩
    have hzw_U : w * z⁻¹ ∈ U := hzw.1.1.1
    have hzw_W1 : w * z⁻¹ ∈ W₁ := hzw.1.1.2
    have hzw_W2 : d.dist (w * z⁻¹) 1 < ε / 2 := hzw.1.2
    have hwz_U : z * w⁻¹ ∈ U := by
      have : (w * z⁻¹)⁻¹ ∈ W₀ := hzw.2
      simpa [mul_inv_rev] using this.1.1
    have h_step : ∀ n : ℕ, |hn n (z * (a n)⁻¹) - hn n (w * (a n)⁻¹)| < ε := by
      intro n
      have hχ_lt : |χ n (z * (a n)⁻¹) - χ n (w * (a n)⁻¹)| < ε / 2 := by
        refine abs_sup'_sub_sup'_lt (hFD_ne n) (fun x _ => ?_)
        apply hW₁
        have heq : (w * (a n)⁻¹ * x.1⁻¹) * (z * (a n)⁻¹ * x.1⁻¹)⁻¹ = w * z⁻¹ := by
          simp [mul_inv_rev, mul_assoc]
        rw [heq]
        exact hzw_W1
      have hψ_lt : |ψ n (z * (a n)⁻¹) - ψ n (w * (a n)⁻¹)| < ε / 2 := by
        have h1 := hψ_lip n (z * (a n)⁻¹) (w * (a n)⁻¹)
        rw [dist_eq_mul_inv_one] at h1
        have heq : (w * (a n)⁻¹) * (z * (a n)⁻¹)⁻¹ = w * z⁻¹ := by
          simp [mul_inv_rev, mul_assoc]
        rw [heq] at h1
        exact lt_of_le_of_lt h1 hzw_W2
      have hdiff : hn n (z * (a n)⁻¹) - hn n (w * (a n)⁻¹) =
          (χ n (z * (a n)⁻¹) - χ n (w * (a n)⁻¹)) * ψ n (z * (a n)⁻¹) +
            χ n (w * (a n)⁻¹) * (ψ n (z * (a n)⁻¹) - ψ n (w * (a n)⁻¹)) := by
        dsimp [hn]; ring
      calc
        |hn n (z * (a n)⁻¹) - hn n (w * (a n)⁻¹)|
          ≤ |(χ n (z * (a n)⁻¹) - χ n (w * (a n)⁻¹)) * ψ n (z * (a n)⁻¹)| +
              |χ n (w * (a n)⁻¹) * (ψ n (z * (a n)⁻¹) - ψ n (w * (a n)⁻¹))| := by
            rw [hdiff]; exact abs_add_le _ _
        _ = |χ n (z * (a n)⁻¹) - χ n (w * (a n)⁻¹)| * |ψ n (z * (a n)⁻¹)| +
              |χ n (w * (a n)⁻¹)| * |ψ n (z * (a n)⁻¹) - ψ n (w * (a n)⁻¹)| := by
            rw [abs_mul, abs_mul]
        _ ≤ |χ n (z * (a n)⁻¹) - χ n (w * (a n)⁻¹)| * 1 +
              1 * |ψ n (z * (a n)⁻¹) - ψ n (w * (a n)⁻¹)| := by
            have hχw : |χ n (w * (a n)⁻¹)| ≤ 1 :=
              abs_le.mpr ⟨by linarith [(hχ_bounds n (w * (a n)⁻¹)).1],
                (hχ_bounds n (w * (a n)⁻¹)).2⟩
            gcongr
            exact hψ_abs n _
        _ < ε / 2 * 1 + 1 * (ε / 2) := by linarith
        _ = ε := by ring
    by_cases hz : ∃ n : ℕ, z * (a n)⁻¹ ∈ S n
    · rcases hz with ⟨n, hzn⟩
      have hw2 : w * (a n)⁻¹ ∈ S2 n := by
        simp only [S, S2, Set.mem_iUnion, Set.mem_image, Set.mem_prod] at hzn ⊢
        rcases hzn with ⟨x, hx, u, hu, heq⟩
        refine ⟨x, hx, (w * z⁻¹, u), ⟨hzw_U, hu⟩, ?_⟩
        rw [mul_assoc, heq, ← mul_assoc, inv_mul_cancel_right]
      rw [hh_eq_of_S2 (hS_sub_S2 n hzn), hh_eq_of_S2 hw2]
      exact h_step n
    · by_cases hw : ∃ n : ℕ, w * (a n)⁻¹ ∈ S n
      · rcases hw with ⟨n, hwn⟩
        have hz2 : z * (a n)⁻¹ ∈ S2 n := by
          simp only [S, S2, Set.mem_iUnion, Set.mem_image, Set.mem_prod] at hwn ⊢
          rcases hwn with ⟨x, hx, u, hu, heq⟩
          refine ⟨x, hx, (z * w⁻¹, u), ⟨hwz_U, hu⟩, ?_⟩
          rw [mul_assoc, heq, ← mul_assoc, inv_mul_cancel_right]
        rw [hh_eq_of_S2 hz2, hh_eq_of_S2 (hS_sub_S2 n hwn)]
        exact h_step n
      · have hhz : h z = 0 := by dsimp [h]; rw [dif_neg hz]
        have hhw : h w = 0 := by dsimp [h]; rw [dif_neg hw]
        rw [hhz, hhw]
        simpa using hε
  refine ⟨h, ⟨1, fun z => ?_⟩, hh_uc, ?_⟩
  · dsimp [h]
    split_ifs
    · exact hhn_abs _ _
    · norm_num
  · intro f hf
    apply mem_closure_pi_of_approx
    intro F ε hε
    by_cases hF : F.Nonempty
    · rcases rightUniformContinuous_iff.mp hh_uc (ε / 3) (by linarith) with ⟨W₁, hW₁_nhds, hW₁⟩
      let W₂ : Set G := {u : G | d.dist u 1 < ε / 3}
      have hW₂_nhds : W₂ ∈ 𝓝 (1 : G) := hd_nhds (ε / 3) (by linarith)
      let W : Set G := W₁ ∩ W₂
      have hW_nhds : W ∈ 𝓝 (1 : G) := Filter.inter_mem hW₁_nhds hW₂_nhds
      have hpick_ex : ∀ x : G, ∃ y : D, y.1 * x⁻¹ ∈ W := by
        intro x
        have hpre : (fun y : G => y * x⁻¹) ⁻¹' W ∈ 𝓝 x := by
          have hcont : Filter.Tendsto (fun y : G => y * x⁻¹) (𝓝 x) (𝓝 (x * x⁻¹)) :=
            (continuous_mul_const x⁻¹).tendsto x
          rw [mul_inv_cancel] at hcont
          exact hcont hW_nhds
        rcases hD_dense.inter_nhds_nonempty hpre with ⟨y, hyD, hypre⟩
        exact ⟨⟨y, hyD⟩, hypre⟩
      choose pick hpick using hpick_ex
      let FD' : Finset D := F.image pick
      have hFD'_ne : FD'.Nonempty := hF.image pick
      have hrat : ∀ y : D, ∃ q : ℚ, |q| ≤ 1 ∧ |(q : ℝ) - f y.1| < ε / 3 :=
        fun y => exists_rat_approx_unit (hf.1 y.1) (by linarith)
      choose qf hqf_le hqf_apx using hrat
      let qfs : D →₀ ℚ := Finsupp.onFinset FD' (fun y => if y ∈ FD' then qf y else 0) (by
        intro y hy
        by_contra hyF
        simp [hyF] at hy)
      rcases henum (⟨FD', hFD'_ne⟩, qfs) with ⟨n, hn_eq⟩
      refine ⟨fun x => h (x * a n), ⟨a n, rfl⟩, fun x hx => ?_⟩
      let y : D := pick x
      have hy_mem : y ∈ FD' := Finset.mem_image_of_mem pick hx
      have hy_FD : y ∈ FD n := by
        dsimp [FD]
        rw [hn_eq]
        exact hy_mem
      have h1 : |h (x * a n) - h (y.1 * a n)| < ε / 3 := by
        apply hW₁
        have heq : (y.1 * a n) * (x * a n)⁻¹ = y.1 * x⁻¹ := by
          simp [mul_inv_rev, mul_assoc]
        rw [heq]
        exact (hpick x).1
      have h3 : |f y.1 - f x| < ε / 3 := by
        calc
          |f y.1 - f x| ≤ d.dist y.1 x := hf.2 y.1 x
          _ = d.dist (y.1 * x⁻¹) 1 := by
            rw [d.symm, dist_eq_mul_inv_one]
          _ < ε / 3 := (hpick x).2
      have h2 : |h (y.1 * a n) - f y.1| < ε / 3 := by
        have hy_S : y.1 * a n * (a n)⁻¹ ∈ S n := by
          rw [mul_inv_cancel_right]
          simp only [S, Set.mem_iUnion, Set.mem_image]
          exact ⟨y, hy_FD, 1, h1_mem_U, one_mul y.1⟩
        rw [hh_eq_of_S2 (hS_sub_S2 n hy_S), mul_inv_cancel_right]
        dsimp [hn]
        rw [hχ_eq_one n hy_FD, one_mul]
        dsimp [ψ]
        set M : ℝ := (FD n).inf' (hFD_ne n)
          (fun u : D => max (-1 : ℝ) (min 1 (((enum n).2 u : ℚ) : ℝ)) + d.dist y.1 u.1)
        have hq_eq : ∀ u ∈ FD n,
            max (-1 : ℝ) (min 1 (((enum n).2 u : ℚ) : ℝ)) = ((qf u : ℚ) : ℝ) := by
          intro u hu
          have hu' : u ∈ FD' := by
            dsimp [FD] at hu
            rw [hn_eq] at hu
            exact hu
          have hval : (enum n).2 u = qf u := by
            rw [hn_eq]
            simp [qfs, hu']
          rw [hval]
          exact clamp_eq_self_of_abs_le_one (by exact_mod_cast hqf_le u)
        have hM_upper : M < f y.1 + ε / 3 := by
          have hle : M ≤ max (-1 : ℝ) (min 1 (((enum n).2 y : ℚ) : ℝ)) + d.dist y.1 y.1 :=
            Finset.inf'_le _ hy_FD
          rw [hq_eq y hy_FD, d.self y.1, add_zero] at hle
          have hapx := (abs_lt.mp (hqf_apx y)).2
          linarith
        have hM_lower : f y.1 - ε / 3 < M := by
          rw [Finset.lt_inf'_iff]
          intro u hu
          rw [hq_eq u hu]
          have hlip := (abs_le.mp (hf.2 y.1 u.1)).2
          have hapx := (abs_lt.mp (hqf_apx u)).1
          linarith
        have hfy_bounds : -1 ≤ f y.1 ∧ f y.1 ≤ 1 := abs_le.mp (hf.1 y.1)
        rw [abs_sub_lt_iff]
        constructor
        · have hmax_lt : max (-1 : ℝ) (min 1 M) < f y.1 + ε / 3 :=
            max_lt (by linarith) ((min_le_right _ _).trans_lt hM_upper)
          linarith
        · have hlt_min : f y.1 - ε / 3 < min (1 : ℝ) M :=
            lt_min (by linarith) hM_lower
          have hlt_max : f y.1 - ε / 3 < max (-1 : ℝ) (min 1 M) :=
            hlt_min.trans_le (le_max_right _ _)
          linarith
      calc
        |h (x * a n) - f x|
          = |(h (x * a n) - h (y.1 * a n)) + ((h (y.1 * a n) - f y.1) + (f y.1 - f x))| := by
            ring_nf
        _ ≤ |h (x * a n) - h (y.1 * a n)| + |(h (y.1 * a n) - f y.1) + (f y.1 - f x)| :=
            abs_add_le _ _
        _ ≤ |h (x * a n) - h (y.1 * a n)| + (|h (y.1 * a n) - f y.1| + |f y.1 - f x|) := by
            linarith [abs_add_le (h (y.1 * a n) - f y.1) (f y.1 - f x)]
        _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
        _ = ε := by ring
    · refine ⟨fun x => h (x * 1), ⟨1, rfl⟩, fun x hx => False.elim (hF ⟨x, hx⟩)⟩

theorem OMA.solution : OMA.R_arxiv_2606_06000_R1.H1 := by
  intro G _ _ _ _ h
  rcases h with hcomp | hdisc | ⟨hlc, hsep⟩
  · have : CompactSpace G := hcomp
    exact Or.inl (compact_totallyBounded G)
  · have : DiscreteTopology G := hdisc
    by_cases hfin : Finite G
    · have : Finite G := hfin
      exact Or.inl (compact_totallyBounded G)
    · have : Infinite G := not_finite_iff_infinite.mp hfin
      exact Or.inr (discrete_infinite_ambitable G)
  · have : LocallyCompactSpace G := hlc
    have : TopologicalSpace.SeparableSpace G := hsep
    by_cases hcomp : CompactSpace G
    · have : CompactSpace G := hcomp
      exact Or.inl (compact_totallyBounded G)
    · exact Or.inr (locallyCompact_separable_noncompact_ambitable G hcomp)
