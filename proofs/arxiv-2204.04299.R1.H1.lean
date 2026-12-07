-- Credit: @dynamicwebpaige

import OMAReductions.R_arxiv_2204_04299_R1

namespace OMA.P_arxiv_2204_04299_R1_H1

open OMA.S_arxiv_2204_04299 OMA.R_arxiv_2204_04299_R1
open scoped Classical

/-! ### Basic graph and degree utilities -/

private lemma ncard_neighborSet_eq_card_neighborFinset {V : Type} [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    (G.neighborSet v).ncard = (G.neighborFinset v).card := by
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]

private lemma disjoint_iff_not_adj {V : Type} (A B : SimpleGraph V) :
    Disjoint A B ↔ ∀ u v, ¬ (A.Adj u v ∧ B.Adj u v) := by
  rw [disjoint_iff]
  constructor
  · intro h u v ⟨hu, hv⟩
    have hinf : (A ⊓ B).Adj u v := ⟨hu, hv⟩
    rw [h] at hinf
    exact hinf
  · intro h
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    exact h u v

private lemma existsUnique_adj_iff_card_eq_one {V : Type} [Fintype V]
    (M : SimpleGraph V) (v : V) :
    (∃! w : V, M.Adj v w) ↔ (M.neighborFinset v).card = 1 := by
  constructor
  · rintro ⟨w, hw, huniq⟩
    rw [Finset.card_eq_one]
    refine ⟨w, ?_⟩
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨huniq u, fun h => h ▸ hw⟩
  · intro h
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h
    refine ⟨w, ?_, ?_⟩
    · exact (SimpleGraph.mem_neighborFinset M v w).mp (by rw [hw]; simp)
    · intro u hu
      have hmem : u ∈ M.neighborFinset v := (SimpleGraph.mem_neighborFinset M v u).mpr hu
      rw [hw, Finset.mem_singleton] at hmem
      exact hmem

/-! ### Part 1: Forward direction (all even n, all graphic d, all k) -/

private lemma part_forward :
    ∀ n : ℕ, Even n → ∀ d : Fin n → ℕ, IsGraphic d → ∀ k : ℕ,
      (∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G k) →
        (∀ i, k ≤ d i) ∧ IsGraphic (fun i => d i - k) := by
  intro n _ d _ k ⟨G, hG, M, hM_one, hM_disj⟩
  let f : Fin n → Fin k → Fin n := fun v i => Classical.choose ((hM_one i).2 v)
  have hf_adj : ∀ v i, (M i).Adj v (f v i) :=
    fun v i => (Classical.choose_spec ((hM_one i).2 v)).1
  have hf_uniq : ∀ v i w, (M i).Adj v w → w = f v i :=
    fun v i w h => (Classical.choose_spec ((hM_one i).2 v)).2 w h
  have hf_inj : ∀ v, Function.Injective (f v) := by
    intro v i j hij
    by_contra hne
    have hdisj := (disjoint_iff_not_adj (M i) (M j)).mp (hM_disj hne)
    exact hdisj v (f v i) ⟨hf_adj v i, hij ▸ hf_adj v j⟩
  let S : Fin n → Finset (Fin n) := fun v => Finset.univ.image (f v)
  have hS_card : ∀ v, (S v).card = k := by
    intro v
    rw [Finset.card_image_of_injective _ (hf_inj v), Finset.card_fin]
  have hS_sub : ∀ v, S v ⊆ G.neighborFinset v := by
    intro v w hw
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨i, rfl⟩
    exact (SimpleGraph.mem_neighborFinset G v _).mpr ((hM_one i).1 (hf_adj v i))
  constructor
  · intro v
    rw [← hG v, ncard_neighborSet_eq_card_neighborFinset, ← hS_card v]
    exact Finset.card_le_card (hS_sub v)
  · let G' : SimpleGraph (Fin n) :=
      { Adj := fun u w => G.Adj u w ∧ ∀ i : Fin k, ¬ (M i).Adj u w
        symm := ⟨fun _ _ ⟨hGw, hMw⟩ => ⟨hGw.symm, fun i h => hMw i h.symm⟩⟩
        loopless := ⟨fun u ⟨hGu, _⟩ => G.loopless.irrefl u hGu⟩ }
    refine ⟨G', ?_⟩
    intro v
    have hN' : G'.neighborFinset v = G.neighborFinset v \ S v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, S, Finset.mem_image,
        Finset.mem_univ, true_and, not_exists, G']
      constructor
      · rintro ⟨hGw, hMw⟩
        exact ⟨hGw, fun i hfi => hMw i (hfi ▸ hf_adj v i)⟩
      · rintro ⟨hGw, hne⟩
        exact ⟨hGw, fun i hMi => hne i (hf_uniq v i w hMi).symm⟩
    rw [ncard_neighborSet_eq_card_neighborFinset, hN']
    have hadd := Finset.card_sdiff_add_card_eq_card (hS_sub v)
    have hGv : (G.neighborFinset v).card = d v := by
      rw [← ncard_neighborSet_eq_card_neighborFinset, hG v]
    have hSv : (S v).card = k := hS_card v
    dsimp only
    omega

/-! ### Part 2a: k = 0 -/

private lemma part_k_zero {n : ℕ} {d : Fin n → ℕ} (hd : IsGraphic d) :
    ∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G 0 := by
  obtain ⟨G, hG⟩ := hd
  exact ⟨G, hG, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-! ### Part 2b: k = 1 (Kundu's 1-factor theorem via Kleitman-Wang and lexicographic induction) -/

private def twoSwitch {V : Type} (G : SimpleGraph V) (v x y z : V)
    (hvx : v ≠ x) (hyz : y ≠ z) : SimpleGraph V where
  Adj a b :=
    (G.Adj a b ∧ s(a, b) ≠ s(v, y) ∧ s(a, b) ≠ s(x, z)) ∨
      s(a, b) = s(v, x) ∨ s(a, b) = s(y, z)
  symm := by
    constructor
    intro a b h
    have hsw : s(b, a) = s(a, b) := Sym2.eq_swap
    rw [hsw]
    rcases h with ⟨hab, h1, h2⟩ | h | h
    · exact Or.inl ⟨hab.symm, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  loopless := by
    constructor
    intro a h
    rcases h with ⟨haa, _, _⟩ | h | h
    · exact G.loopless.irrefl a haa
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hvx rfl
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hyz rfl

private lemma card_insert_erase_eq {V : Type} (s : Finset V) {a b : V}
    (hb : b ∈ s) (ha : a ∉ s) :
    (insert a (s.erase b)).card = s.card := by
  have hna : a ∉ s.erase b := fun h => ha (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hna, Finset.card_erase_of_mem hb]
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨b, hb⟩
  omega

private lemma twoSwitch_neighborFinset_v {V : Type} [Fintype V] (G : SimpleGraph V)
    {v x y z : V} (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z) (hyz : y ≠ z) :
    (twoSwitch G v x y z hvx hyz).neighborFinset v = insert x ((G.neighborFinset v).erase y) := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
  simp only [twoSwitch, ne_eq, Sym2.eq_iff, hvx, hvy, hvz, true_and, false_and, or_false]
  tauto

private lemma twoSwitch_neighborFinset_x {V : Type} [Fintype V] (G : SimpleGraph V)
    {v x y z : V} (hvx : v ≠ x) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (twoSwitch G v x y z hvx hyz).neighborFinset x = insert v ((G.neighborFinset x).erase z) := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
  simp only [twoSwitch, ne_eq, Sym2.eq_iff, hvx.symm, hxy, hxz, true_and, false_and, or_false,
    false_or]
  tauto

private lemma twoSwitch_neighborFinset_y {V : Type} [Fintype V] (G : SimpleGraph V)
    {v x y z : V} (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) (hyz : y ≠ z) :
    (twoSwitch G v x y z hvx hyz).neighborFinset y = insert z ((G.neighborFinset y).erase v) := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
  simp only [twoSwitch, ne_eq, Sym2.eq_iff, hvy.symm, hxy.symm, hyz, true_and, false_and, or_false,
    false_or]
  tauto

private lemma twoSwitch_neighborFinset_z {V : Type} [Fintype V] (G : SimpleGraph V)
    {v x y z : V} (hvx : v ≠ x) (hvz : v ≠ z) (hxz : x ≠ z) (hyz : y ≠ z) :
    (twoSwitch G v x y z hvx hyz).neighborFinset z = insert y ((G.neighborFinset z).erase x) := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
  simp only [twoSwitch, ne_eq, Sym2.eq_iff, hvz.symm, hxz.symm, hyz.symm, true_and, false_and,
    or_false, false_or]
  tauto

private lemma twoSwitch_neighborFinset_other {V : Type} [Fintype V] (G : SimpleGraph V)
    {v x y z u : V} (hvx : v ≠ x) (hyz : y ≠ z)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z) :
    (twoSwitch G v x y z hvx hyz).neighborFinset u = G.neighborFinset u := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset]
  simp only [twoSwitch, ne_eq, Sym2.eq_iff, huv, hux, huy, huz, false_and, or_false, not_false_eq_true,
    and_true]

private lemma twoSwitch_card_neighborFinset {V : Type} [Fintype V] (G : SimpleGraph V)
    {v x y z : V} (hvy_adj : G.Adj v y) (hxz_adj : G.Adj x z)
    (hnvx : ¬ G.Adj v x) (hnyz : ¬ G.Adj y z)
    (hvx : v ≠ x) (hvz : v ≠ z) (hxy : x ≠ y) (hyz : y ≠ z) :
    ∀ u : V, ((twoSwitch G v x y z hvx hyz).neighborFinset u).card = (G.neighborFinset u).card := by
  have hvy : v ≠ y := G.ne_of_adj hvy_adj
  have hxz : x ≠ z := G.ne_of_adj hxz_adj
  intro u
  by_cases huv : u = v
  · subst huv
    rw [twoSwitch_neighborFinset_v G hvx hvy hvz hyz]
    exact card_insert_erase_eq _ ((SimpleGraph.mem_neighborFinset G u y).mpr hvy_adj)
      (by simpa [SimpleGraph.mem_neighborFinset] using hnvx)
  by_cases hux : u = x
  · subst hux
    rw [twoSwitch_neighborFinset_x G hvx hxy hxz hyz]
    exact card_insert_erase_eq _ ((SimpleGraph.mem_neighborFinset G u z).mpr hxz_adj)
      (by simpa [SimpleGraph.mem_neighborFinset] using fun h => hnvx h.symm)
  by_cases huy : u = y
  · subst huy
    rw [twoSwitch_neighborFinset_y G hvx hvy hxy hyz]
    exact card_insert_erase_eq _ ((SimpleGraph.mem_neighborFinset G u v).mpr hvy_adj.symm)
      (by simpa [SimpleGraph.mem_neighborFinset] using hnyz)
  by_cases huz : u = z
  · subst huz
    rw [twoSwitch_neighborFinset_z G hvx hvz hxz hyz]
    exact card_insert_erase_eq _ ((SimpleGraph.mem_neighborFinset G u x).mpr hxz_adj.symm)
      (by simpa [SimpleGraph.mem_neighborFinset] using fun h => hnyz h.symm)
  rw [twoSwitch_neighborFinset_other G hvx hyz huv hux huy huz]

private lemma twoSwitch_card_inter {V : Type} [Fintype V] (G : SimpleGraph V)
    {v x y z : V} (T : Finset V) (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z) (hyz : y ≠ z)
    (hnvx : ¬ G.Adj v x) (hxT : x ∈ T) (hyT : y ∉ T) :
    ((twoSwitch G v x y z hvx hyz).neighborFinset v ∩ T).card =
      (G.neighborFinset v ∩ T).card + 1 := by
  rw [twoSwitch_neighborFinset_v G hvx hvy hvz hyz]
  have hEq : insert x ((G.neighborFinset v).erase y) ∩ T = insert x (G.neighborFinset v ∩ T) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨_, hw⟩, hwT⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hw, hwT⟩
    · rintro (rfl | ⟨hw, hwT⟩)
      · exact ⟨Or.inl rfl, hxT⟩
      · exact ⟨Or.inr ⟨fun h => hyT (h ▸ hwT), hw⟩, hwT⟩
  rw [hEq, Finset.card_insert_of_notMem]
  simp [SimpleGraph.mem_neighborFinset, hnvx]

private lemma kleitman_wang_aux {V : Type} [Fintype V] (d : V → ℕ)
    (v : V) (T : Finset V) (hT_sub : T ⊆ Finset.univ.erase v) (hT_card : T.card = d v)
    (hT_top : ∀ a ∈ T, ∀ b ∈ Finset.univ.erase v \ T, d b ≤ d a) :
    ∀ m : ℕ, ∀ G : SimpleGraph V, (∀ u, (G.neighborFinset u).card = d u) →
      T.card - (G.neighborFinset v ∩ T).card = m →
      ∃ G' : SimpleGraph V, (∀ u, (G'.neighborFinset u).card = d u) ∧ G'.neighborFinset v = T := by
  intro m
  induction m with
  | zero =>
    intro G hG hm
    have hle : T.card ≤ (G.neighborFinset v ∩ T).card := by omega
    have hEq1 : G.neighborFinset v ∩ T = T :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right hle
    have hsub : T ⊆ G.neighborFinset v := hEq1 ▸ Finset.inter_subset_left
    have hEq2 : T = G.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hG v, hT_card])
    exact ⟨G, hG, hEq2.symm⟩
  | succ k ih =>
    intro G hG hm
    have hlt : (G.neighborFinset v ∩ T).card < T.card := by omega
    have hx_ex : ∃ x ∈ T, x ∉ G.neighborFinset v := by
      by_contra h
      push Not at h
      have hsub : T ⊆ G.neighborFinset v ∩ T := fun a ha => Finset.mem_inter.mpr ⟨h a ha, ha⟩
      have := Finset.card_le_card hsub
      omega
    have hy_ex : ∃ y ∈ G.neighborFinset v, y ∉ T := by
      by_contra h
      push Not at h
      have hsub : G.neighborFinset v ⊆ G.neighborFinset v ∩ T :=
        fun a ha => Finset.mem_inter.mpr ⟨ha, h a ha⟩
      have h1 := Finset.card_le_card hsub
      have h2 := hG v
      omega
    rcases hx_ex with ⟨x, hxT, hxN⟩
    rcases hy_ex with ⟨y, hyN, hyT⟩
    have hnvx : ¬ G.Adj v x := by simpa [SimpleGraph.mem_neighborFinset] using hxN
    have hvy_adj : G.Adj v y := (SimpleGraph.mem_neighborFinset G v y).mp hyN
    have hvx : v ≠ x := (Finset.mem_erase.mp (hT_sub hxT)).1.symm
    have hvy : v ≠ y := G.ne_of_adj hvy_adj
    have hxy : x ≠ y := fun h => hyT (h ▸ hxT)
    have hdyx : d y ≤ d x := hT_top x hxT y (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvy.symm, Finset.mem_univ y⟩, hyT⟩)
    let A : Finset V := (G.neighborFinset x).erase y
    let B : Finset V := ((G.neighborFinset y).erase v).erase x
    have hv_mem_y : v ∈ G.neighborFinset y := (SimpleGraph.mem_neighborFinset G y v).mpr hvy_adj.symm
    have hBA : B.card < A.card := by
      by_cases hxy_adj : G.Adj x y
      · have hy_mem_x : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hxy_adj
        have hx_mem_yv : x ∈ (G.neighborFinset y).erase v :=
          Finset.mem_erase.mpr ⟨hvx.symm, (SimpleGraph.mem_neighborFinset G y x).mpr hxy_adj.symm⟩
        have hA : A.card = d x - 1 := by
          rw [Finset.card_erase_of_mem hy_mem_x, hG x]
        have hB : B.card = ((G.neighborFinset y).erase v).card - 1 :=
          Finset.card_erase_of_mem hx_mem_yv
        have hyv : ((G.neighborFinset y).erase v).card = d y - 1 := by
          rw [Finset.card_erase_of_mem hv_mem_y, hG y]
        have hyv_pos : 0 < ((G.neighborFinset y).erase v).card :=
          Finset.card_pos.mpr ⟨x, hx_mem_yv⟩
        omega
      · have hy_not_x : y ∉ G.neighborFinset x := by
          simpa [SimpleGraph.mem_neighborFinset] using hxy_adj
        have hx_not_yv : x ∉ (G.neighborFinset y).erase v := by
          intro h
          exact hxy_adj ((SimpleGraph.mem_neighborFinset G y x).mp (Finset.mem_of_mem_erase h)).symm
        have hA : A.card = d x := by
          dsimp only [A]
          rw [Finset.erase_eq_of_notMem hy_not_x, hG x]
        have hB : B.card = d y - 1 := by
          dsimp only [B]
          rw [Finset.erase_eq_of_notMem hx_not_yv, Finset.card_erase_of_mem hv_mem_y, hG y]
        have hdy_pos : 0 < d y := by
          rw [← hG y]
          exact Finset.card_pos.mpr ⟨v, hv_mem_y⟩
        omega
    have hz_ex : ∃ z ∈ A, z ∉ B := by
      by_contra h
      push Not at h
      have := Finset.card_le_card h
      omega
    rcases hz_ex with ⟨z, hzA, hzB⟩
    have hzy : z ≠ y := (Finset.mem_erase.mp hzA).1
    have hxz_adj : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp (Finset.mem_of_mem_erase hzA)
    have hxz : x ≠ z := G.ne_of_adj hxz_adj
    have hvz : v ≠ z := fun h => hnvx (h ▸ hxz_adj.symm)
    have hnyz : ¬ G.Adj y z := by
      intro hyz_adj
      apply hzB
      exact Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_erase.mpr ⟨hvz.symm, (SimpleGraph.mem_neighborFinset G y z).mpr hyz_adj⟩⟩
    let G₁ : SimpleGraph V := twoSwitch G v x y z hvx hzy.symm
    have hG₁_deg : ∀ u, (G₁.neighborFinset u).card = d u := by
      intro u
      rw [twoSwitch_card_neighborFinset G hvy_adj hxz_adj hnvx hnyz hvx hvz hxy hzy.symm u, hG u]
    have hG₁_inter : (G₁.neighborFinset v ∩ T).card = (G.neighborFinset v ∩ T).card + 1 :=
      twoSwitch_card_inter G T hvx hvy hvz hzy.symm hnvx hxT hyT
    exact ih G₁ hG₁_deg (by omega)

private lemma kleitman_wang {V : Type} [Fintype V] (d : V → ℕ)
    (G : SimpleGraph V) (hG : ∀ u, (G.neighborFinset u).card = d u)
    (v : V) (T : Finset V) (hT_sub : T ⊆ Finset.univ.erase v) (hT_card : T.card = d v)
    (hT_top : ∀ a ∈ T, ∀ b ∈ Finset.univ.erase v \ T, d b ≤ d a) :
    ∃ G' : SimpleGraph V, (∀ u, (G'.neighborFinset u).card = d u) ∧ G'.neighborFinset v = T :=
  kleitman_wang_aux d v T hT_sub hT_card hT_top (T.card - (G.neighborFinset v ∩ T).card) G hG rfl

private lemma exists_top_subset {V : Type} (score : V → ℕ) (U : Finset V) :
    ∀ r ≤ U.card, ∃ T ⊆ U, T.card = r ∧ ∀ a ∈ T, ∀ b ∈ U \ T, score b ≤ score a := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨∅, Finset.empty_subset U, rfl, by simp⟩
  | succ r ih =>
    intro hr
    obtain ⟨T, hTU, hTcard, hTtop⟩ := ih (Nat.le_of_succ_le hr)
    have hne : (U \ T).Nonempty := by
      rw [← Finset.card_pos]
      have hadd := Finset.card_sdiff_add_card_eq_card hTU
      omega
    obtain ⟨w, hw, hwmax⟩ := Finset.exists_max_image (U \ T) score hne
    have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1
    have hwT : w ∉ T := (Finset.mem_sdiff.mp hw).2
    refine ⟨insert w T, Finset.insert_subset hwU hTU, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hwT, hTcard]
    · intro a ha b hb
      have hbUT : b ∈ U \ T := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hb).1, fun hbT => (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_of_mem hbT)⟩
      rcases Finset.mem_insert.mp ha with rfl | haT
      · exact hwmax b hbUT
      · exact hTtop a haT b hbUT

private lemma score_mono {V : Type} (d f : V → ℕ) (B : ℕ)
    (hf : ∀ u, f u ≤ 1) (hB : ∀ u, d u < B) {a b : V}
    (h : (d b - f b) * B + d b ≤ (d a - f a) * B + d a) :
    d b - f b ≤ d a - f a ∧ d b ≤ d a := by
  have h1 : d b - f b ≤ d a - f a := by
    by_contra hlt
    push Not at hlt
    have hstep : (d a - f a + 1) * B ≤ (d b - f b) * B := Nat.mul_le_mul_right B hlt
    rw [add_mul, one_mul] at hstep
    have hBa := hB a
    omega
  have h2 : d b ≤ d a := by
    by_cases heq : d b - f b = d a - f a
    · rw [heq] at h
      omega
    · have hfb := hf b
      omega
  exact ⟨h1, h2⟩

private lemma induce_card_neighborFinset {V : Type} [Fintype V]
    (G : SimpleGraph V) (v : V) (u : {x : V // x ≠ v}) :
    ((G.induce {x : V | x ≠ v}).neighborFinset u).card =
      (G.neighborFinset u.1).card - if u.1 ∈ G.neighborFinset v then 1 else 0 := by
  have hmap : ((G.induce {x : V | x ≠ v}).neighborFinset u).map
      ⟨Subtype.val, Subtype.val_injective⟩ = (G.neighborFinset u.1).erase v := by
    ext x
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
      Function.Embedding.coeFn_mk, Finset.mem_erase]
    constructor
    · rintro ⟨⟨y, hy⟩, hadj, rfl⟩
      exact ⟨hy, hadj⟩
    · rintro ⟨hxv, hadj⟩
      exact ⟨⟨x, hxv⟩, hadj, rfl⟩
  have hcard : ((G.induce {x : V | x ≠ v}).neighborFinset u).card =
      ((G.neighborFinset u.1).erase v).card := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
  rw [hcard]
  by_cases hmem : u.1 ∈ G.neighborFinset v
  · have hv_mem : v ∈ G.neighborFinset u.1 :=
      (SimpleGraph.mem_neighborFinset G u.1 v).mpr ((SimpleGraph.mem_neighborFinset G v u.1).mp hmem).symm
    rw [if_pos hmem, Finset.card_erase_of_mem hv_mem]
  · have hv_not : v ∉ G.neighborFinset u.1 := fun h =>
      hmem ((SimpleGraph.mem_neighborFinset G v u.1).mpr ((SimpleGraph.mem_neighborFinset G u.1 v).mp h).symm)
    rw [if_neg hmem, Finset.erase_eq_of_notMem hv_not, Nat.sub_zero]

private def attach {V : Type} (v : V) (S : Finset V) (hv : v ∉ S)
    (H : SimpleGraph {x : V // x ≠ v}) : SimpleGraph V where
  Adj a b :=
    if ha : a = v then b ∈ S
    else if hb : b = v then a ∈ S
    else H.Adj ⟨a, ha⟩ ⟨b, hb⟩
  symm := by
    constructor
    intro a b h
    by_cases ha : a = v
    · by_cases hb : b = v
      · simp only [ha, dite_true] at h
        rw [hb] at h
        exact (hv h).elim
      · simp only [ha, dite_true] at h
        simp only [hb, dite_false, ha, dite_true]
        exact h
    · by_cases hb : b = v
      · simp only [ha, dite_false, hb, dite_true] at h
        simp only [hb, dite_true]
        exact h
      · simp only [ha, hb, dite_false] at h ⊢
        exact h.symm
  loopless := by
    constructor
    intro a h
    by_cases ha : a = v
    · subst ha
      simp only [dite_true] at h
      exact hv h
    · simp only [ha, dite_false] at h
      exact H.loopless.irrefl ⟨a, ha⟩ h

private lemma attach_mono {V : Type} (v : V) {S₁ S₂ : Finset V} (hv₁ : v ∉ S₁) (hv₂ : v ∉ S₂)
    (hS : S₁ ⊆ S₂) {H₁ H₂ : SimpleGraph {x : V // x ≠ v}} (hH : H₁ ≤ H₂) :
    attach v S₁ hv₁ H₁ ≤ attach v S₂ hv₂ H₂ := by
  intro a b hab
  dsimp only [attach] at hab ⊢
  split_ifs at hab ⊢
  · exact hS hab
  · exact hS hab
  · exact hH hab

private lemma attach_card_neighborFinset_self {V : Type} [Fintype V]
    (v : V) (S : Finset V) (hv : v ∉ S) (H : SimpleGraph {x : V // x ≠ v}) :
    ((attach v S hv H).neighborFinset v).card = S.card := by
  have hEq : (attach v S hv H).neighborFinset v = S := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp [attach]
  rw [hEq]

private lemma attach_card_neighborFinset_ne {V : Type} [Fintype V]
    (v : V) (S : Finset V) (hv : v ∉ S) (H : SimpleGraph {x : V // x ≠ v})
    {u : V} (hu : u ≠ v) :
    ((attach v S hv H).neighborFinset u).card =
      (H.neighborFinset ⟨u, hu⟩).card + if u ∈ S then 1 else 0 := by
  let mapped : Finset V := (H.neighborFinset ⟨u, hu⟩).map ⟨Subtype.val, Subtype.val_injective⟩
  have hv_not_mapped : v ∉ mapped := by
    simp only [mapped, Finset.mem_map, Function.Embedding.coeFn_mk]
    rintro ⟨⟨x, hx⟩, _, hxv⟩
    exact hx hxv
  have hmapped_card : mapped.card = (H.neighborFinset ⟨u, hu⟩).card :=
    Finset.card_map _
  by_cases huS : u ∈ S
  · have hEq : (attach v S hv H).neighborFinset u = insert v mapped := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, mapped, Finset.mem_map, SimpleGraph.mem_neighborFinset,
        Function.Embedding.coeFn_mk, attach, hu, dite_false]
      by_cases hw : w = v
      · subst hw
        simp [huS]
      · simp only [hw, dite_false, false_or]
        constructor
        · intro hadj
          exact ⟨⟨w, hw⟩, hadj, rfl⟩
        · rintro ⟨⟨x, hx⟩, hadj, hxw⟩
          subst hxw
          exact hadj
    rw [hEq, Finset.card_insert_of_notMem hv_not_mapped, hmapped_card, if_pos huS]
  · have hEq : (attach v S hv H).neighborFinset u = mapped := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp only [mapped, Finset.mem_map, SimpleGraph.mem_neighborFinset,
        Function.Embedding.coeFn_mk, attach, hu, dite_false]
      by_cases hw : w = v
      · subst hw
        simp only [dite_true, huS, false_iff, not_exists, not_and]
        rintro ⟨x, hx⟩ _ hxv
        exact hx hxv
      · simp only [hw, dite_false]
        constructor
        · intro hadj
          exact ⟨⟨w, hw⟩, hadj, rfl⟩
        · rintro ⟨⟨x, hx⟩, hadj, hxw⟩
          subst hxw
          exact hadj
    rw [hEq, hmapped_card, if_neg huS, add_zero]

private lemma card_subtype_ne {V : Type} [Fintype V] (v : V) :
    Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun x : V => x ≠ v) = Finset.univ.erase v := by
    ext x
    simp
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma kundu_01_aux : ∀ n : ℕ, ∀ {V : Type} [Fintype V], Fintype.card V = n →
    ∀ d f : V → ℕ, (∀ v, f v ≤ 1) → (∀ v, f v ≤ d v) →
      (∃ G₁ : SimpleGraph V, ∀ v, (G₁.neighborSet v).ncard = d v) →
      (∃ G₀ : SimpleGraph V, ∀ v, (G₀.neighborSet v).ncard = d v - f v) →
      ∃ G M : SimpleGraph V, M ≤ G ∧
        (∀ v, (G.neighborSet v).ncard = d v) ∧ (∀ v, (M.neighborSet v).ncard = f v) := by
  intro n
  induction n with
  | zero =>
    intro V _ hcard d f _ _ _ _
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨⊥, ⊥, le_rfl, fun v => isEmptyElim v, fun v => isEmptyElim v⟩
  | succ n ih =>
    intro V _ hcard d f hf hfd ⟨G₁, hG₁⟩ ⟨G₀, hG₀⟩
    have hG₁_fin : ∀ v, (G₁.neighborFinset v).card = d v := fun v => by
      rw [← ncard_neighborSet_eq_card_neighborFinset, hG₁ v]
    have hG₀_fin : ∀ v, (G₀.neighborFinset v).card = d v - f v := fun v => by
      rw [← ncard_neighborSet_eq_card_neighborFinset, hG₀ v]
    let B : ℕ := Finset.univ.sup d + 1
    have hB : ∀ u, d u < B := fun u => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ u))
    let score : V → ℕ := fun u => (d u - f u) * B + d u
    by_cases hzero : ∃ v : V, f v = 0
    · rcases hzero with ⟨v, hfv⟩
      let U : Finset V := Finset.univ.erase v
      have hdv_le : d v ≤ U.card := by
        rw [← hG₁_fin v]
        refine Finset.card_le_card (fun u hu => Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩)
        exact (G₁.ne_of_adj ((SimpleGraph.mem_neighborFinset G₁ v u).mp hu)).symm
      obtain ⟨T, hTU, hTcard, hTtop⟩ := exists_top_subset score U (d v) hdv_le
      have hv_not_T : v ∉ T := fun hvT => (Finset.mem_erase.mp (hTU hvT)).1 rfl
      have hTtop_d : ∀ a ∈ T, ∀ b ∈ U \ T, d b ≤ d a :=
        fun a ha b hb => (score_mono d f B hf hB (hTtop a ha b hb)).2
      have hTtop_df : ∀ a ∈ T, ∀ b ∈ U \ T, d b - f b ≤ d a - f a :=
        fun a ha b hb => (score_mono d f B hf hB (hTtop a ha b hb)).1
      obtain ⟨G₁', hG₁'_deg, hG₁'_v⟩ := kleitman_wang d G₁ hG₁_fin v T hTU hTcard hTtop_d
      obtain ⟨G₀', hG₀'_deg, hG₀'_v⟩ := kleitman_wang (fun u => d u - f u) G₀ hG₀_fin v T hTU
        (by rw [hTcard, hfv, Nat.sub_zero]) hTtop_df
      let V' := {x : V // x ≠ v}
      have hcard' : Fintype.card V' = n := by
        rw [card_subtype_ne, hcard]
        omega
      let d' : V' → ℕ := fun u => d u.1 - if u.1 ∈ T then 1 else 0
      let f' : V' → ℕ := fun u => f u.1
      have hf' : ∀ u, f' u ≤ 1 := fun u => hf u.1
      have hfd' : ∀ u, f' u ≤ d' u := by
        intro u
        dsimp only [f', d']
        by_cases huT : u.1 ∈ T
        · rw [if_pos huT]
          have hmem : u.1 ∈ G₀'.neighborFinset v := hG₀'_v.symm ▸ huT
          have hv_mem : v ∈ G₀'.neighborFinset u.1 :=
            (SimpleGraph.mem_neighborFinset G₀' u.1 v).mpr
              ((SimpleGraph.mem_neighborFinset G₀' v u.1).mp hmem).symm
          have hpos : 0 < d u.1 - f u.1 := by
            rw [← hG₀'_deg u.1]
            exact Finset.card_pos.mpr ⟨v, hv_mem⟩
          omega
        · rw [if_neg huT, Nat.sub_zero]
          exact hfd u.1
      have hG₁'_sub : ∃ H₁ : SimpleGraph V', ∀ u, (H₁.neighborSet u).ncard = d' u := by
        refine ⟨G₁'.induce {x : V | x ≠ v}, fun u => ?_⟩
        rw [ncard_neighborSet_eq_card_neighborFinset, induce_card_neighborFinset, hG₁'_deg u.1, hG₁'_v]
      have hG₀'_sub : ∃ H₀ : SimpleGraph V', ∀ u, (H₀.neighborSet u).ncard = d' u - f' u := by
        refine ⟨G₀'.induce {x : V | x ≠ v}, fun u => ?_⟩
        rw [ncard_neighborSet_eq_card_neighborFinset, induce_card_neighborFinset, hG₀'_deg u.1, hG₀'_v]
        exact Nat.sub_right_comm (d u.1) (f u.1) (if u.1 ∈ T then 1 else 0)
      obtain ⟨H, N, hNH, hHdeg, hNdeg⟩ := ih hcard' d' f' hf' hfd' hG₁'_sub hG₀'_sub
      let G : SimpleGraph V := attach v T hv_not_T H
      let M : SimpleGraph V := attach v ∅ (Finset.notMem_empty v) N
      refine ⟨G, M, attach_mono v _ _ (Finset.empty_subset T) hNH, ?_, ?_⟩
      · intro u
        rw [ncard_neighborSet_eq_card_neighborFinset]
        by_cases huv : u = v
        · subst huv
          rw [attach_card_neighborFinset_self, hTcard]
        · rw [attach_card_neighborFinset_ne v T hv_not_T H huv,
            ← ncard_neighborSet_eq_card_neighborFinset, hHdeg ⟨u, huv⟩]
          dsimp only [d']
          by_cases huT : u ∈ T
          · rw [if_pos huT]
            have hmem : u ∈ G₁'.neighborFinset v := hG₁'_v.symm ▸ huT
            have hv_mem : v ∈ G₁'.neighborFinset u :=
              (SimpleGraph.mem_neighborFinset G₁' u v).mpr
                ((SimpleGraph.mem_neighborFinset G₁' v u).mp hmem).symm
            have hpos : 0 < d u := by
              rw [← hG₁'_deg u]
              exact Finset.card_pos.mpr ⟨v, hv_mem⟩
            omega
          · rw [if_neg huT, Nat.sub_zero, add_zero]
      · intro u
        rw [ncard_neighborSet_eq_card_neighborFinset]
        by_cases huv : u = v
        · subst huv
          rw [attach_card_neighborFinset_self, Finset.card_empty, hfv]
        · rw [attach_card_neighborFinset_ne v ∅ (Finset.notMem_empty v) N huv,
            ← ncard_neighborSet_eq_card_neighborFinset, hNdeg ⟨u, huv⟩]
          simp [f']
    · push Not at hzero
      have hf1 : ∀ u, f u = 1 := fun u => by
        have hle := hf u
        have hne := hzero u
        omega
      have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      let v : V := Classical.arbitrary V
      have hdv_pos : 1 ≤ d v := by
        have := hfd v
        rw [hf1 v] at this
        exact this
      let U : Finset V := Finset.univ.erase v
      have hdv_le : d v ≤ U.card := by
        rw [← hG₁_fin v]
        refine Finset.card_le_card (fun u hu => Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩)
        exact (G₁.ne_of_adj ((SimpleGraph.mem_neighborFinset G₁ v u).mp hu)).symm
      obtain ⟨T₀, hT₀U, hT₀card, hT₀top⟩ := exists_top_subset score U (d v - 1) (by omega)
      have hne_rem : (U \ T₀).Nonempty := by
        rw [← Finset.card_pos]
        have hadd := Finset.card_sdiff_add_card_eq_card hT₀U
        omega
      obtain ⟨w, hw, hwmax⟩ := Finset.exists_max_image (U \ T₀) score hne_rem
      have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1
      have hwT₀ : w ∉ T₀ := (Finset.mem_sdiff.mp hw).2
      have hw_ne_v : w ≠ v := (Finset.mem_erase.mp hwU).1
      let T : Finset V := insert w T₀
      have hTU : T ⊆ U := Finset.insert_subset hwU hT₀U
      have hv_not_T : v ∉ T := fun hvT => (Finset.mem_erase.mp (hTU hvT)).1 rfl
      have hTcard : T.card = d v := by
        rw [Finset.card_insert_of_notMem hwT₀, hT₀card]
        omega
      have hTtop : ∀ a ∈ T, ∀ b ∈ U \ T, score b ≤ score a := by
        intro a ha b hb
        have hbUT₀ : b ∈ U \ T₀ := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp hb).1, fun hbT₀ => (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_of_mem hbT₀)⟩
        rcases Finset.mem_insert.mp ha with rfl | haT₀
        · exact hwmax b hbUT₀
        · exact hT₀top a haT₀ b hbUT₀
      have hTtop_d : ∀ a ∈ T, ∀ b ∈ U \ T, d b ≤ d a :=
        fun a ha b hb => (score_mono d f B hf hB (hTtop a ha b hb)).2
      have hT₀top_df : ∀ a ∈ T₀, ∀ b ∈ U \ T₀, d b - f b ≤ d a - f a :=
        fun a ha b hb => (score_mono d f B hf hB (hT₀top a ha b hb)).1
      obtain ⟨G₁', hG₁'_deg, hG₁'_v⟩ := kleitman_wang d G₁ hG₁_fin v T hTU hTcard hTtop_d
      obtain ⟨G₀', hG₀'_deg, hG₀'_v⟩ := kleitman_wang (fun u => d u - f u) G₀ hG₀_fin v T₀ hT₀U
        (by rw [hT₀card, hf1 v]) hT₀top_df
      let V' := {x : V // x ≠ v}
      have hcard' : Fintype.card V' = n := by
        rw [card_subtype_ne, hcard]
        omega
      let d' : V' → ℕ := fun u => d u.1 - if u.1 ∈ T then 1 else 0
      let f' : V' → ℕ := fun u => if u.1 = w then 0 else 1
      have hf' : ∀ u, f' u ≤ 1 := fun u => by
        dsimp only [f']
        split_ifs <;> omega
      have hfd' : ∀ u, f' u ≤ d' u := by
        intro u
        dsimp only [f', d']
        by_cases huw : u.1 = w
        · rw [if_pos huw]
          exact Nat.zero_le _
        · rw [if_neg huw]
          by_cases huT : u.1 ∈ T
          · rw [if_pos huT]
            have huT₀ : u.1 ∈ T₀ := by
              rcases Finset.mem_insert.mp huT with h | h
              · exact (huw h).elim
              · exact h
            have hmem : u.1 ∈ G₀'.neighborFinset v := hG₀'_v.symm ▸ huT₀
            have hv_mem : v ∈ G₀'.neighborFinset u.1 :=
              (SimpleGraph.mem_neighborFinset G₀' u.1 v).mpr
                ((SimpleGraph.mem_neighborFinset G₀' v u.1).mp hmem).symm
            have hpos : 0 < d u.1 - f u.1 := by
              rw [← hG₀'_deg u.1]
              exact Finset.card_pos.mpr ⟨v, hv_mem⟩
            have hfu := hf1 u.1
            omega
          · rw [if_neg huT, Nat.sub_zero]
            have hfu := hf1 u.1
            have hle := hfd u.1
            omega
      have hG₁'_sub : ∃ H₁ : SimpleGraph V', ∀ u, (H₁.neighborSet u).ncard = d' u := by
        refine ⟨G₁'.induce {x : V | x ≠ v}, fun u => ?_⟩
        rw [ncard_neighborSet_eq_card_neighborFinset, induce_card_neighborFinset, hG₁'_deg u.1, hG₁'_v]
      have hG₀'_sub : ∃ H₀ : SimpleGraph V', ∀ u, (H₀.neighborSet u).ncard = d' u - f' u := by
        refine ⟨G₀'.induce {x : V | x ≠ v}, fun u => ?_⟩
        rw [ncard_neighborSet_eq_card_neighborFinset, induce_card_neighborFinset, hG₀'_deg u.1, hG₀'_v]
        dsimp only [d', f']
        rw [hf1 u.1]
        by_cases huw : u.1 = w
        · have huT : u.1 ∈ T := huw ▸ Finset.mem_insert_self w T₀
          have huT₀ : u.1 ∉ T₀ := huw ▸ hwT₀
          rw [if_pos huw, if_pos huT, if_neg huT₀]
        · by_cases huT₀ : u.1 ∈ T₀
          · have huT : u.1 ∈ T := Finset.mem_insert_of_mem huT₀
            rw [if_neg huw, if_pos huT, if_pos huT₀]
          · have huT : u.1 ∉ T := by
              intro h
              rcases Finset.mem_insert.mp h with h1 | h2
              · exact huw h1
              · exact huT₀ h2
            rw [if_neg huw, if_neg huT, if_neg huT₀]
            omega
      obtain ⟨H, N, hNH, hHdeg, hNdeg⟩ := ih hcard' d' f' hf' hfd' hG₁'_sub hG₀'_sub
      have hv_not_w : v ∉ ({w} : Finset V) := by
        simp [hw_ne_v.symm]
      have hw_sub_T : ({w} : Finset V) ⊆ T :=
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self w T₀)
      let G : SimpleGraph V := attach v T hv_not_T H
      let M : SimpleGraph V := attach v {w} hv_not_w N
      refine ⟨G, M, attach_mono v _ _ hw_sub_T hNH, ?_, ?_⟩
      · intro u
        rw [ncard_neighborSet_eq_card_neighborFinset]
        by_cases huv : u = v
        · subst huv
          rw [attach_card_neighborFinset_self, hTcard]
        · rw [attach_card_neighborFinset_ne v T hv_not_T H huv,
            ← ncard_neighborSet_eq_card_neighborFinset, hHdeg ⟨u, huv⟩]
          dsimp only [d']
          by_cases huT : u ∈ T
          · rw [if_pos huT]
            have hmem : u ∈ G₁'.neighborFinset v := hG₁'_v.symm ▸ huT
            have hv_mem : v ∈ G₁'.neighborFinset u :=
              (SimpleGraph.mem_neighborFinset G₁' u v).mpr
                ((SimpleGraph.mem_neighborFinset G₁' v u).mp hmem).symm
            have hpos : 0 < d u := by
              rw [← hG₁'_deg u]
              exact Finset.card_pos.mpr ⟨v, hv_mem⟩
            omega
          · rw [if_neg huT, Nat.sub_zero, add_zero]
      · intro u
        rw [ncard_neighborSet_eq_card_neighborFinset]
        by_cases huv : u = v
        · subst huv
          rw [attach_card_neighborFinset_self, Finset.card_singleton, hf1 v]
        · rw [attach_card_neighborFinset_ne v {w} hv_not_w N huv,
            ← ncard_neighborSet_eq_card_neighborFinset, hNdeg ⟨u, huv⟩, hf1 u]
          dsimp only [f']
          by_cases huw : u = w
          · simp [huw]
          · simp [huw]

private lemma part_k_one {n : ℕ} {d : Fin n → ℕ} (hd : IsGraphic d)
    (h1 : ∀ i, 1 ≤ d i) (hsub : IsGraphic (fun i => d i - 1)) :
    ∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G 1 := by
  obtain ⟨G, M, hMG, hG, hM⟩ :=
    kundu_01_aux n (Fintype.card_fin n) d (fun _ => 1) (fun _ => le_rfl) h1 hd hsub
  refine ⟨G, hG, fun _ => M, ?_, ?_⟩
  · intro _
    refine ⟨hMG, fun v => (existsUnique_adj_iff_card_eq_one M v).mpr ?_⟩
    rw [← ncard_neighborSet_eq_card_neighborFinset, hM v]
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim

/-! ### Part 2c: Regular sequences (explicit 1-factorization of complete graphs of even order) -/

private lemma zmod_two_mul_cancel {p : ℕ} (hp : Odd p) {a b : ZMod p}
    (h : (2 : ZMod p) * a = (2 : ZMod p) * b) : a = b := by
  rcases hp with ⟨t, rfl⟩
  have hinv : ((t + 1 : ℕ) : ZMod (2 * t + 1)) * (2 : ZMod (2 * t + 1)) = 1 := by
    have hcast : (((t + 1) * 2 : ℕ) : ZMod (2 * t + 1)) = 1 := by
      have hnat : (t + 1) * 2 = (2 * t + 1) + 1 := by omega
      rw [hnat, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    simpa [Nat.cast_mul] using hcast
  have hmul := congrArg (fun x => ((t + 1 : ℕ) : ZMod (2 * t + 1)) * x) h
  rw [← mul_assoc, hinv, one_mul, ← mul_assoc, hinv, one_mul] at hmul
  exact hmul

private def oneFactorZMod (p : ℕ) (c : ZMod p) : SimpleGraph (ZMod p ⊕ Unit) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => x ≠ y ∧ x + y = 2 * c
    | Sum.inl x, Sum.inr () => x = c
    | Sum.inr (), Sum.inl y => y = c
    | Sum.inr (), Sum.inr () => False
  symm := by
    constructor
    intro u v h
    cases u with
    | inl x =>
      cases v with
      | inl y => exact ⟨h.1.symm, by rw [add_comm]; exact h.2⟩
      | inr u => cases u; exact h
    | inr u =>
      cases u
      cases v with
      | inl y => exact h
      | inr w => cases w; exact h
  loopless := by
    constructor
    intro u h
    cases u with
    | inl x => exact h.1 rfl
    | inr w => cases w; exact h

private lemma oneFactorZMod_unique_adj {p : ℕ} (hp : Odd p) (c : ZMod p)
    (u : ZMod p ⊕ Unit) : ∃! v : ZMod p ⊕ Unit, (oneFactorZMod p c).Adj u v := by
  cases u with
  | inr a =>
    cases a
    refine ⟨Sum.inl c, rfl, ?_⟩
    intro v hv
    cases v with
    | inl y => exact congrArg Sum.inl hv
    | inr b => cases b; exact hv.elim
  | inl x =>
    by_cases hxc : x = c
    · refine ⟨Sum.inr (), hxc, ?_⟩
      intro v hv
      cases v with
      | inr b => cases b; rfl
      | inl y =>
        exfalso
        rcases hv with ⟨hne, hsum⟩
        apply hne
        subst hxc
        rw [two_mul] at hsum
        exact (add_left_cancel hsum).symm
    · refine ⟨Sum.inl (2 * c - x), ⟨?_, by ring⟩, ?_⟩
      · intro heq
        apply hxc
        apply zmod_two_mul_cancel hp
        have h2 : (2 : ZMod p) * x = x + x := two_mul x
        have h3 : x + x = 2 * c := by
          calc
            x + x = x + (2 * c - x) := by rw [← heq]
            _ = 2 * c := by ring
        rw [h2, h3]
      · intro v hv
        cases v with
        | inr b => cases b; exact (hxc hv).elim
        | inl y =>
          congr 1
          have hsum : x + y = 2 * c := hv.2
          calc
            y = x + y - x := by ring
            _ = 2 * c - x := by rw [hsum]

private lemma oneFactorZMod_disjoint {p : ℕ} (hp : Odd p) {c₁ c₂ : ZMod p} (hne : c₁ ≠ c₂) :
    Disjoint (oneFactorZMod p c₁) (oneFactorZMod p c₂) := by
  rw [disjoint_iff_not_adj]
  intro u v ⟨h1, h2⟩
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      exact hne (zmod_two_mul_cancel hp (h1.2.symm.trans h2.2))
    | inr b =>
      cases b
      change x = c₁ at h1
      change x = c₂ at h2
      exact hne (h1.symm.trans h2)
  | inr a =>
    cases a
    cases v with
    | inl y =>
      change y = c₁ at h1
      change y = c₂ at h2
      exact hne (h1.symm.trans h2)
    | inr b =>
      cases b
      exact h1

private def regularGraphZMod (p r : ℕ) : SimpleGraph (ZMod p ⊕ Unit) where
  Adj u v := ∃ i : Fin r, (oneFactorZMod p (i.val : ZMod p)).Adj u v
  symm := ⟨fun _ _ ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  loopless := ⟨fun u ⟨i, hi⟩ => (oneFactorZMod p (i.val : ZMod p)).loopless.irrefl u hi⟩

private lemma natCast_zmod_inj_fin {p r : ℕ} (hrp : r ≤ p) :
    Function.Injective (fun i : Fin r => (i.val : ZMod p)) := by
  intro i j hij
  have hi : i.val < p := lt_of_lt_of_le i.isLt hrp
  have hj : j.val < p := lt_of_lt_of_le j.isLt hrp
  have hval : ((i.val : ZMod p)).val = ((j.val : ZMod p)).val := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
  exact Fin.ext hval

private lemma regularGraphZMod_card_neighborFinset {p r : ℕ} [NeZero p]
    (hp : Odd p) (hrp : r ≤ p) (u : ZMod p ⊕ Unit) :
    ((regularGraphZMod p r).neighborFinset u).card = r := by
  let g : Fin r → ZMod p ⊕ Unit :=
    fun i => Classical.choose (oneFactorZMod_unique_adj hp (i.val : ZMod p) u)
  have hg_adj : ∀ i, (oneFactorZMod p (i.val : ZMod p)).Adj u (g i) :=
    fun i => (Classical.choose_spec (oneFactorZMod_unique_adj hp (i.val : ZMod p) u)).1
  have hg_uniq : ∀ i v, (oneFactorZMod p (i.val : ZMod p)).Adj u v → v = g i :=
    fun i v hv => (Classical.choose_spec (oneFactorZMod_unique_adj hp (i.val : ZMod p) u)).2 v hv
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hcne : (i.val : ZMod p) ≠ (j.val : ZMod p) :=
      fun h => hne (natCast_zmod_inj_fin hrp h)
    have hdisj := (disjoint_iff_not_adj _ _).mp (oneFactorZMod_disjoint hp hcne)
    exact hdisj u (g i) ⟨hg_adj i, hij ▸ hg_adj j⟩
  have hEq : (regularGraphZMod p r).neighborFinset u = Finset.univ.image g := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, regularGraphZMod]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, (hg_uniq i v hi).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, hg_adj i⟩
  rw [hEq, Finset.card_image_of_injective _ hg_inj, Finset.card_fin]

private lemma part_regular {n : ℕ} (hn : Even n) {d : Fin n → ℕ} (hd : IsGraphic d)
    {k r : ℕ} (hr : ∀ i, d i = r) (hk : ∀ i, k ≤ d i) :
    ∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G k := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨⊥, fun i => Fin.elim0 i, fun _ => ⊥, ?_, ?_⟩
    · intro _
      exact ⟨le_rfl, fun v => Fin.elim0 v⟩
    · intro _ _ _
      exact disjoint_bot_left
  · rcases hn with ⟨m, hm⟩
    have hm_pos : 1 ≤ m := by omega
    let p : ℕ := n - 1
    have hp_odd : Odd p := ⟨m - 1, by omega⟩
    have : NeZero p := ⟨by omega⟩
    let v₀ : Fin n := ⟨0, by omega⟩
    have hkr : k ≤ r := by
      have := hk v₀
      rw [hr v₀] at this
      exact this
    have hrp : r ≤ p := by
      obtain ⟨Gex, hGex⟩ := hd
      have hsub : Gex.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := fun u hu =>
        Finset.mem_erase.mpr ⟨(Gex.ne_of_adj ((SimpleGraph.mem_neighborFinset Gex v₀ u).mp hu)).symm,
          Finset.mem_univ u⟩
      have hcard := Finset.card_le_card hsub
      rw [← ncard_neighborSet_eq_card_neighborFinset, hGex v₀, hr v₀,
        Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    have hcard_eq : Fintype.card (Fin n) = Fintype.card (ZMod p ⊕ Unit) := by
      simp only [Fintype.card_fin, Fintype.card_sum, ZMod.card, Fintype.card_unit, p]
      omega
    let e : Fin n ≃ ZMod p ⊕ Unit := Fintype.equivOfCardEq hcard_eq
    let G : SimpleGraph (Fin n) := (regularGraphZMod p r).comap e
    let M : Fin k → SimpleGraph (Fin n) := fun j => (oneFactorZMod p (j.val : ZMod p)).comap e
    refine ⟨G, ?_, M, ?_, ?_⟩
    · intro v
      rw [ncard_neighborSet_eq_card_neighborFinset]
      have hEq : G.neighborFinset v =
          ((regularGraphZMod p r).neighborFinset (e v)).map e.symm.toEmbedding := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply,
          SimpleGraph.comap_adj, G]
        constructor
        · intro hadj
          exact ⟨e w, hadj, e.symm_apply_apply w⟩
        · rintro ⟨y, hadj, rfl⟩
          simpa using hadj
      rw [hEq, Finset.card_map, regularGraphZMod_card_neighborFinset hp_odd hrp (e v), hr v]
    · intro j
      constructor
      · intro a b hab
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hkr⟩, hab⟩
      · intro v
        obtain ⟨y, hy, huniq⟩ := oneFactorZMod_unique_adj hp_odd (j.val : ZMod p) (e v)
        refine ⟨e.symm y, ?_, ?_⟩
        · simpa [M] using hy
        · intro w hw
          have hew : e w = y := huniq (e w) hw
          exact (e.symm_apply_eq.mpr hew.symm).symm
    · intro i j hij
      rw [disjoint_iff_not_adj]
      intro a b ⟨hi, hj⟩
      have hkp : k ≤ p := le_trans hkr hrp
      have hcne : (i.val : ZMod p) ≠ (j.val : ZMod p) :=
        fun h => hij (natCast_zmod_inj_fin hkp h)
      exact (disjoint_iff_not_adj _ _).mp (oneFactorZMod_disjoint hp_odd hcne) (e a) (e b) ⟨hi, hj⟩

private lemma h1_proof : OMA.R_arxiv_2204_04299_R1.H1 := by
  refine ⟨part_forward, ?_⟩
  intro n hn d hd k hcase hk hsub
  rcases hcase with hk1 | ⟨r, hr⟩
  · have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · exact part_k_zero hd
    · exact part_k_one hd hk hsub
  · exact part_regular hn hd hr hk

end OMA.P_arxiv_2204_04299_R1_H1

theorem OMA.solution : OMA.R_arxiv_2204_04299_R1.H1 :=
  OMA.P_arxiv_2204_04299_R1_H1.h1_proof
