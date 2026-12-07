-- Credit: @dynamicwebpaige

import OMAReductions.R_wp_woodall_s_conjecture_R1

namespace OMA.P_wp_woodall_s_conjecture_R1_H1

open OMA.S_wp_woodall_s_conjecture
open OMA.R_wp_woodall_s_conjecture_R1

/-! ### Part 0: Base helpers -/

private lemma woodall_k_zero {V : Type} [Fintype V] [DecidableEq V] (E : Finset (V × V)) :
    ∃ J : Fin 0 → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j) :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

private lemma woodall_dicut_free {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (k : ℕ) (hfree : ∀ S : Finset V, ¬ IsDicutSet E S) :
    ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
  refine ⟨fun _ => ∅, ?_, ?_⟩
  · intro _
    exact ⟨Finset.empty_subset E, fun S hS => False.elim (hfree S hS)⟩
  · intro _ _ _
    exact Finset.disjoint_empty_left ∅

private lemma no_proper_nonempty_of_card_le_one {V : Type} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V ≤ 1) (S : Finset V) (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    False := by
  obtain ⟨x, hx⟩ := hne
  have hex : ∃ y : V, y ∉ S := by
    by_contra h
    push Not at h
    exact hnu (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨y, hy⟩ := hex
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hgt : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨x, y, hxy⟩
  omega

private lemma no_dicut_of_card_le_one {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (hcard : Fintype.card V ≤ 1) :
    ∀ S : Finset V, ¬ IsDicutSet E S :=
  fun S hS => no_proper_nonempty_of_card_le_one hcard S hS.1 hS.2.1

/-! ### Part 1: Regime 1 (k <= 2, Woodall 1978 via Robbins 1939) -/

private def mgCrossing {ι V : Type} [DecidableEq V]
    (A : Finset ι) (src dst : ι → V) (S : Finset V) : Finset ι :=
  A.filter fun a => (src a ∈ S ∧ dst a ∉ S) ∨ (src a ∉ S ∧ dst a ∈ S)

private def IsTwoEdgeConn {ι V : Type} [Fintype V] [DecidableEq V]
    (A : Finset ι) (src dst : ι → V) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (mgCrossing A src dst S).card

private def orientTail {ι V : Type} [DecidableEq ι]
    (src dst : ι → V) (R : Finset ι) (a : ι) : V :=
  if a ∈ R then dst a else src a

private def orientHead {ι V : Type} [DecidableEq ι]
    (src dst : ι → V) (R : Finset ι) (a : ι) : V :=
  if a ∈ R then src a else dst a

private def IsStrongOrient {ι V : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (A : Finset ι) (src dst : ι → V) (R : Finset ι) : Prop :=
  R ⊆ A ∧
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    ∃ a ∈ A, orientTail src dst R a ∈ S ∧ orientHead src dst R a ∉ S

private lemma twoEdgeConn_of_dicut_ge_two {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V))
    (hcut : ∀ S : Finset V, IsDicutSet E S → 2 ≤ (dicutEdges E S).card) :
    IsTwoEdgeConn E Prod.fst Prod.snd := by
  intro S hne hnu
  let outS := dicutEdges E S
  let inS := dicutEdges E Sᶜ
  have hunion : mgCrossing E Prod.fst Prod.snd S = outS ∪ inS := by
    ext a
    simp only [mgCrossing, outS, inS, dicutEdges, Finset.mem_union, Finset.mem_filter,
      Finset.mem_compl]
    tauto
  have hdisj : Disjoint outS inS := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [outS, inS, dicutEdges, Finset.mem_filter, Finset.mem_compl] at ha1 ha2
    exact ha2.2.1 ha1.2.1
  have hcard : (mgCrossing E Prod.fst Prod.snd S).card = outS.card + inS.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  rw [hcard]
  by_cases hin : inS = ∅
  · have hdicut : IsDicutSet E S := by
      refine ⟨hne, hnu, ?_⟩
      intro a ha ha1 ha2
      have hmem : a ∈ inS := by
        simp only [inS, dicutEdges, Finset.mem_filter, Finset.mem_compl]
        exact ⟨ha, ha1, not_not.mpr ha2⟩
      rw [hin] at hmem
      exact Finset.notMem_empty a hmem
    have h2 : 2 ≤ outS.card := hcut S hdicut
    omega
  · by_cases hout : outS = ∅
    · have hSc_ne : Sᶜ.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
        exact hnu h
      have hSc_nu : Sᶜ ≠ Finset.univ := by
        intro h
        obtain ⟨x, hx⟩ := hne
        have hx' : x ∈ Sᶜ := h ▸ Finset.mem_univ x
        exact (Finset.mem_compl.mp hx') hx
      have hdicut : IsDicutSet E Sᶜ := by
        refine ⟨hSc_ne, hSc_nu, ?_⟩
        intro a ha ha1 ha2
        rw [Finset.mem_compl, not_not] at ha1
        rw [Finset.mem_compl] at ha2
        have hmem : a ∈ outS := by
          simp only [outS, dicutEdges, Finset.mem_filter]
          exact ⟨ha, ha1, ha2⟩
        rw [hout] at hmem
        exact Finset.notMem_empty a hmem
      have h2 : 2 ≤ inS.card := hcut Sᶜ hdicut
      omega
    · have h1 : 0 < outS.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hout)
      have h2 : 0 < inS.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hin)
      omega

private lemma exists_orientable_cycle {ι V : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (A : Finset ι) (src dst : ι → V)
    (hcard : 2 ≤ Fintype.card V)
    (hloop : ∀ a ∈ A, src a ≠ dst a)
    (h2ec : IsTwoEdgeConn A src dst) :
    ∃ (C : Finset V) (EC RC : Finset ι),
      2 ≤ C.card ∧ EC ⊆ A ∧ (∀ a ∈ EC, src a ∈ C ∧ dst a ∈ C) ∧ RC ⊆ EC ∧
      ∀ S : Finset V, (∃ u ∈ C, u ∈ S) → (∃ v ∈ C, v ∉ S) →
        ∃ a ∈ EC, orientTail src dst RC a ∈ S ∧ orientHead src dst RC a ∉ S := by
  classical
  have hdeg : ∀ v : V, 2 ≤ (A.filter fun a => src a = v ∨ dst a = v).card := by
    intro v
    have hnu : ({v} : Finset V) ≠ Finset.univ := by
      intro h
      have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ] at hc
      omega
    have h2 := h2ec {v} (Finset.singleton_nonempty v) hnu
    have heq : mgCrossing A src dst {v} = A.filter (fun a => src a = v ∨ dst a = v) := by
      ext a
      simp only [mgCrossing, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, h⟩
        exact ⟨ha, by tauto⟩
      · rintro ⟨ha, h | h⟩
        · exact ⟨ha, Or.inl ⟨h, fun hd => hloop a ha (h.trans hd.symm)⟩⟩
        · exact ⟨ha, Or.inr ⟨fun hs => hloop a ha (hs.trans h.symm), h⟩⟩
    rwa [← heq]
  by_cases hpar : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧
      ((src a = src b ∧ dst a = dst b) ∨ (src a = dst b ∧ dst a = src b))
  · obtain ⟨a, ha, b, hb, hab, hpair⟩ := hpar
    let u := src a
    let v := dst a
    have huv : u ≠ v := hloop a ha
    let C : Finset V := {u, v}
    let EC : Finset ι := {a, b}
    have hC_card : 2 ≤ C.card := by
      rw [Finset.card_pair huv]
    have hEC_sub : EC ⊆ A := by
      intro x hx
      simp only [EC, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hEC_ends : ∀ x ∈ EC, src x ∈ C ∧ dst x ∈ C := by
      intro x hx
      simp only [EC, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [C, u, v]
      · rcases hpair with ⟨hsb, hdb⟩ | ⟨hsb, hdb⟩
        · simp [C, u, v, ← hsb, ← hdb]
        · simp [C, u, v, ← hsb, ← hdb]
    rcases hpair with ⟨hsb, hdb⟩ | ⟨hsb, hdb⟩
    · refine ⟨C, EC, {b}, hC_card, hEC_sub, hEC_ends, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_singleton] at hx
        simp [EC, hx]
      · intro S ⟨x, hxC, hxS⟩ ⟨y, hyC, hyS⟩
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hxC hyC
        rcases hxC with rfl | rfl <;> rcases hyC with rfl | rfl
        · exact absurd hxS hyS
        · refine ⟨a, by simp [EC], ?_, ?_⟩
          · simp [orientTail, hab, u, hxS]
          · simp [orientHead, hab, v, hyS]
        · refine ⟨b, by simp [EC], ?_, ?_⟩
          · simp [orientTail, ← hdb, v, hxS]
          · simp [orientHead, ← hsb, u, hyS]
        · exact absurd hxS hyS
    · refine ⟨C, EC, ∅, hC_card, hEC_sub, hEC_ends, Finset.empty_subset EC, ?_⟩
      intro S ⟨x, hxC, hxS⟩ ⟨y, hyC, hyS⟩
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hxC hyC
      rcases hxC with rfl | rfl <;> rcases hyC with rfl | rfl
      · exact absurd hxS hyS
      · refine ⟨a, by simp [EC], ?_, ?_⟩
        · simp [orientTail, u, hxS]
        · simp [orientHead, v, hyS]
      · refine ⟨b, by simp [EC], ?_, ?_⟩
        · change src b ∈ S
          rw [← hdb]
          exact hxS
        · change dst b ∉ S
          rw [← hsb]
          exact hyS
      · exact absurd hxS hyS
  · let adj : V → V → Prop := fun u v =>
      ∃ a ∈ A, (src a = u ∧ dst a = v) ∨ (src a = v ∧ dst a = u)
    have hadj_irrefl : ∀ v : V, ¬ adj v v := by
      rintro v ⟨a, ha, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact hloop a ha (h1.trans h2.symm)
      · exact hloop a ha (h1.trans h2.symm)
    have hex_other : ∀ u v : V, ∃ w : V, adj v w ∧ w ≠ u := by
      intro u v
      let inc := A.filter fun a => src a = v ∨ dst a = v
      let other : ι → V := fun a => if src a = v then dst a else src a
      have hinj : Set.InjOn other (inc : Set ι) := by
        intro a1 ha1 a2 ha2 heq
        simp only [Finset.mem_coe, inc, Finset.mem_filter] at ha1 ha2
        by_contra hne
        apply hpar
        refine ⟨a1, ha1.1, a2, ha2.1, hne, ?_⟩
        dsimp only [other] at heq
        by_cases h1 : src a1 = v <;> by_cases h2 : src a2 = v
        · simp only [h1, h2, ↓reduceIte] at heq
          exact Or.inl ⟨h1.trans h2.symm, heq⟩
        · simp only [h1, h2, ↓reduceIte] at heq
          have hd2 : dst a2 = v := ha2.2.resolve_left h2
          exact Or.inr ⟨h1.trans hd2.symm, heq⟩
        · simp only [h1, h2, ↓reduceIte] at heq
          have hd1 : dst a1 = v := ha1.2.resolve_left h1
          exact Or.inr ⟨heq, hd1.trans h2.symm⟩
        · simp only [h1, h2, ↓reduceIte] at heq
          have hd1 : dst a1 = v := ha1.2.resolve_left h1
          have hd2 : dst a2 = v := ha2.2.resolve_left h2
          exact Or.inl ⟨heq, hd1.trans hd2.symm⟩
      have hcard_img : 2 ≤ (inc.image other).card := by
        rw [Finset.card_image_of_injOn hinj]
        exact hdeg v
      have hex_ne : ∃ w ∈ inc.image other, w ≠ u := by
        by_contra h
        push Not at h
        have hsub : inc.image other ⊆ {u} := by
          intro w hw
          exact Finset.mem_singleton.mpr (h w hw)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle
        omega
      obtain ⟨w, hw, hwu⟩ := hex_ne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
      simp only [inc, Finset.mem_filter] at ha
      refine ⟨other a, ?_, hwu⟩
      by_cases hs : src a = v
      · exact ⟨a, ha.1, Or.inl ⟨hs, by simp [other, hs]⟩⟩
      · have hd : dst a = v := ha.2.resolve_left hs
        exact ⟨a, ha.1, Or.inr ⟨by simp [other, hs], hd⟩⟩
    have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let v0 : V := Classical.arbitrary V
    obtain ⟨v1, hv01, _⟩ := hex_other v0 v0
    let D := {p : V × V // adj p.1 p.2}
    let d0 : D := ⟨(v0, v1), hv01⟩
    let step : D → D := fun d =>
      ⟨(d.1.2, Classical.choose (hex_other d.1.1 d.1.2)),
        (Classical.choose_spec (hex_other d.1.1 d.1.2)).1⟩
    let f : ℕ → V := fun t => (step^[t] d0).1.1
    have hf_snd : ∀ t : ℕ, (step^[t] d0).1.2 = f (t + 1) := by
      intro t
      change (step^[t] d0).1.2 = (step^[t + 1] d0).1.1
      rw [Function.iterate_succ_apply']
    have hf_adj : ∀ t : ℕ, adj (f t) (f (t + 1)) := by
      intro t
      have h := (step^[t] d0).2
      rwa [hf_snd t] at h
    have hf_ne2 : ∀ t : ℕ, f (t + 2) ≠ f t := by
      intro t
      have h := (Classical.choose_spec (hex_other (step^[t] d0).1.1 (step^[t] d0).1.2)).2
      change (step (step^[t] d0)).1.2 ≠ f t at h
      rw [← Function.iterate_succ_apply' step t d0, hf_snd (t + 1)] at h
      exact h
    have hex_rep : ∃ m : ℕ, 0 < m ∧ ∃ s : ℕ, f (s + m) = f s := by
      obtain ⟨t1, t2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨t2 - t1, by omega, t1, ?_⟩
        have hadd : t1 + (t2 - t1) = t2 := by omega
        rw [hadd]
        exact heq.symm
      · refine ⟨t1 - t2, by omega, t2, ?_⟩
        have hadd : t2 + (t1 - t2) = t1 := by omega
        rw [hadd]
        exact heq
    let m : ℕ := Nat.find hex_rep
    have hm_spec : 0 < m ∧ ∃ s : ℕ, f (s + m) = f s := Nat.find_spec hex_rep
    obtain ⟨hm_pos, s, hs⟩ := hm_spec
    have hm_min : ∀ d : ℕ, 0 < d → d < m → ∀ t : ℕ, f (t + d) ≠ f t := by
      intro d hd hdm t hEq
      exact Nat.find_min hex_rep hdm ⟨hd, t, hEq⟩
    have hm_ge3 : 3 ≤ m := by
      have hne1 : m ≠ 1 := by
        intro h1
        rw [h1] at hs
        have h := hf_adj s
        rw [hs] at h
        exact hadj_irrefl (f s) h
      have hne2 : m ≠ 2 := by
        intro h2
        rw [h2] at hs
        exact hf_ne2 s hs
      omega
    let c : Fin m → V := fun i => f (s + i.val)
    have hc_inj : Function.Injective c := by
      intro i j hij
      by_contra hne
      have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · have hadd : s + i.val + (j.val - i.val) = s + j.val := by omega
        have hbad : f (s + i.val + (j.val - i.val)) = f (s + i.val) := by
          rw [hadd]; exact hij.symm
        exact hm_min (j.val - i.val) (by omega) (by omega) (s + i.val) hbad
      · have hadd : s + j.val + (i.val - j.val) = s + i.val := by omega
        have hbad : f (s + j.val + (i.val - j.val)) = f (s + j.val) := by
          rw [hadd]; exact hij
        exact hm_min (i.val - j.val) (by omega) (by omega) (s + j.val) hbad
    let nxt : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hc_adj : ∀ i : Fin m, adj (c i) (c (nxt i)) := by
      intro i
      by_cases hlt : i.val + 1 < m
      · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt hlt
        change adj (f (s + i.val)) (f (s + (i.val + 1) % m))
        rw [hmod, ← Nat.add_assoc]
        exact hf_adj (s + i.val)
      · have heq : i.val + 1 = m := by omega
        have hmod : (i.val + 1) % m = 0 := by rw [heq, Nat.mod_self]
        have hidx : s + m = s + i.val + 1 := by omega
        change adj (f (s + i.val)) (f (s + (i.val + 1) % m))
        rw [hmod, Nat.add_zero, ← hs, hidx]
        exact hf_adj (s + i.val)
    let arc : Fin m → ι := fun i => Classical.choose (hc_adj i)
    have harc_mem : ∀ i : Fin m, arc i ∈ A := fun i => (Classical.choose_spec (hc_adj i)).1
    have harc_ends : ∀ i : Fin m,
        (src (arc i) = c i ∧ dst (arc i) = c (nxt i)) ∨
        (src (arc i) = c (nxt i) ∧ dst (arc i) = c i) :=
      fun i => (Classical.choose_spec (hc_adj i)).2
    have hnxt_ne : ∀ i : Fin m, nxt i ≠ i := by
      intro i h
      have hv := congrArg Fin.val h
      dsimp only [nxt] at hv
      by_cases hlt : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have heq : i.val + 1 = m := by omega
        rw [heq, Nat.mod_self] at hv; omega
    have harc_inj : Function.Injective arc := by
      intro i j hij
      have h1 := harc_ends i
      have h2 := harc_ends j
      rw [hij] at h1
      have hcases : i = j ∨ (i = nxt j ∧ nxt i = j) := by
        rcases h1 with ⟨hs1, hd1⟩ | ⟨hs1, hd1⟩ <;> rcases h2 with ⟨hs2, hd2⟩ | ⟨hs2, hd2⟩
        · exact Or.inl (hc_inj (hs1.symm.trans hs2))
        · exact Or.inr ⟨hc_inj (hs1.symm.trans hs2), hc_inj (hd1.symm.trans hd2)⟩
        · exact Or.inr ⟨hc_inj (hd1.symm.trans hd2), hc_inj (hs1.symm.trans hs2)⟩
        · exact Or.inl (hc_inj (hd1.symm.trans hd2))
      rcases hcases with rfl | ⟨hA, hB⟩
      · rfl
      · exfalso
        have hvA := congrArg Fin.val hA
        have hvB := congrArg Fin.val hB
        dsimp only [nxt] at hvA hvB
        by_cases hj : j.val + 1 < m <;> by_cases hi : i.val + 1 < m
        · rw [Nat.mod_eq_of_lt hj] at hvA
          rw [Nat.mod_eq_of_lt hi] at hvB
          omega
        · rw [Nat.mod_eq_of_lt hj] at hvA
          have hi' : i.val + 1 = m := by omega
          rw [hi', Nat.mod_self] at hvB
          omega
        · have hj' : j.val + 1 = m := by omega
          rw [hj', Nat.mod_self] at hvA
          rw [Nat.mod_eq_of_lt hi] at hvB
          omega
        · have hj' : j.val + 1 = m := by omega
          have hi' : i.val + 1 = m := by omega
          rw [hj', Nat.mod_self] at hvA
          rw [hi', Nat.mod_self] at hvB
          omega
    let C : Finset V := Finset.univ.image c
    let EC : Finset ι := Finset.univ.image arc
    let RC : Finset ι := (Finset.univ.filter fun i : Fin m => src (arc i) ≠ c i).image arc
    have hC_card : 2 ≤ C.card := by
      rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
      omega
    have hEC_sub : EC ⊆ A := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact harc_mem i
    have hEC_ends : ∀ a ∈ EC, src a ∈ C ∧ dst a ∈ C := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      rcases harc_ends i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ Finset.mem_image_of_mem c (Finset.mem_univ i),
               h2 ▸ Finset.mem_image_of_mem c (Finset.mem_univ (nxt i))⟩
      · exact ⟨h1 ▸ Finset.mem_image_of_mem c (Finset.mem_univ (nxt i)),
               h2 ▸ Finset.mem_image_of_mem c (Finset.mem_univ i)⟩
    have hRC_sub : RC ⊆ EC := Finset.image_subset_image (Finset.filter_subset _ _)
    have hRC_mem : ∀ i : Fin m, arc i ∈ RC ↔ src (arc i) ≠ c i := by
      intro i
      simp only [RC, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, hij⟩
        have hji : j = i := harc_inj hij
        exact hji ▸ hj
      · intro h
        exact ⟨i, h, rfl⟩
    have horient : ∀ i : Fin m,
        orientTail src dst RC (arc i) = c i ∧ orientHead src dst RC (arc i) = c (nxt i) := by
      intro i
      rcases harc_ends i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hnot : arc i ∉ RC := by rw [hRC_mem]; exact not_not.mpr h1
        simp [orientTail, orientHead, hnot, h1, h2]
      · have hne_c : c (nxt i) ≠ c i := fun h => hnxt_ne i (hc_inj h)
        have hmem : arc i ∈ RC := by rw [hRC_mem, h1]; exact hne_c
        simp [orientTail, orientHead, hmem, h1, h2]
    refine ⟨C, EC, RC, hC_card, hEC_sub, hEC_ends, hRC_sub, ?_⟩
    intro S ⟨u, huC, huS⟩ ⟨v, hvC, hvS⟩
    obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp huC
    obtain ⟨j0, _, rfl⟩ := Finset.mem_image.mp hvC
    let g : ℕ → Fin m := fun t => ⟨(i0.val + t) % m, Nat.mod_lt _ (by omega)⟩
    have hg0 : g 0 = i0 := Fin.ext (by simp [g, Nat.mod_eq_of_lt i0.isLt])
    have hex_out : ∃ t : ℕ, c (g t) ∉ S := by
      refine ⟨j0.val + m - i0.val, ?_⟩
      have hgj : g (j0.val + m - i0.val) = j0 := by
        apply Fin.ext
        dsimp only [g]
        have hadd : i0.val + (j0.val + m - i0.val) = j0.val + m := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt j0.isLt]
      rwa [hgj]
    let t := Nat.find hex_out
    have ht_out : c (g t) ∉ S := Nat.find_spec hex_out
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, hg0] at ht_out
      exact ht_out huS
    have ht_in : c (g (t - 1)) ∈ S := by
      by_contra hnot
      exact Nat.find_min hex_out (by omega : t - 1 < t) hnot
    have hnxt_g : nxt (g (t - 1)) = g t := by
      apply Fin.ext
      dsimp only [nxt, g]
      rw [Nat.mod_add_mod]
      congr 1
      omega
    refine ⟨arc (g (t - 1)), Finset.mem_image_of_mem arc (Finset.mem_univ _), ?_, ?_⟩
    · rw [(horient (g (t - 1))).1]
      exact ht_in
    · rw [(horient (g (t - 1))).2, hnxt_g]
      exact ht_out

private lemma robbins_theorem {ι : Type} [DecidableEq ι] :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (A : Finset ι) (src dst : ι → V),
        IsTwoEdgeConn A src dst → ∃ R : Finset ι, IsStrongOrient A src dst R := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ hcard A src dst h2ec
    by_cases hle : n ≤ 1
    · refine ⟨∅, Finset.empty_subset A, ?_⟩
      intro S hne hnu
      exact False.elim (no_proper_nonempty_of_card_le_one (by omega) S hne hnu)
    · have hge2 : 2 ≤ Fintype.card V := by omega
      let A0 := A.filter fun a => src a ≠ dst a
      have hA0_sub : A0 ⊆ A := Finset.filter_subset _ _
      have hA0_2ec : IsTwoEdgeConn A0 src dst := by
        intro S hne hnu
        have heq : mgCrossing A0 src dst S = mgCrossing A src dst S := by
          ext a
          simp only [mgCrossing, A0, Finset.mem_filter]
          constructor
          · rintro ⟨⟨ha, _⟩, h⟩; exact ⟨ha, h⟩
          · rintro ⟨ha, h⟩
            refine ⟨⟨ha, ?_⟩, h⟩
            intro heq
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h2 (heq ▸ h1)
            · exact h1 (heq.symm ▸ h2)
        rw [heq]
        exact h2ec S hne hnu
      have hA0_loop : ∀ a ∈ A0, src a ≠ dst a := fun a ha => (Finset.mem_filter.mp ha).2
      obtain ⟨C, EC, RC, hC_card, hEC_sub, hEC_ends, hRC_sub, hRC_strong⟩ :=
        exists_orientable_cycle A0 src dst hge2 hA0_loop hA0_2ec
      let V' := Option {v : V // v ∉ C}
      let q : V → V' := fun v => if hv : v ∈ C then none else some ⟨v, hv⟩
      have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
      have hq_surj : Function.Surjective q := by
        intro y
        cases y with
        | none =>
          obtain ⟨c, hc⟩ := hC_ne
          exact ⟨c, dif_pos hc⟩
        | some x =>
          exact ⟨x.1, dif_neg x.2⟩
      have hcard_V' : Fintype.card V' < n := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset V)) (p := fun v => v ∈ C)
        have hC_eq : (Finset.univ.filter fun v : V => v ∈ C) = C := by
          ext v; simp
        have hcompl_eq : (Finset.univ.filter fun v : V => v ∉ C).card =
            Fintype.card {v : V // v ∉ C} := (Fintype.card_subtype _).symm
        rw [hC_eq, hcompl_eq, Finset.card_univ] at hsum
        have hopt : Fintype.card V' = Fintype.card {v : V // v ∉ C} + 1 := Fintype.card_option
        omega
      let A' := A0.filter fun a => q (src a) ≠ q (dst a)
      have hA'_sub : A' ⊆ A0 := Finset.filter_subset _ _
      have hA'_2ec : IsTwoEdgeConn A' (q ∘ src) (q ∘ dst) := by
        intro S' hS'_ne hS'_nu
        let T : Finset V := Finset.univ.filter fun v => q v ∈ S'
        have hT_ne : T.Nonempty := by
          obtain ⟨y, hy⟩ := hS'_ne
          obtain ⟨v, rfl⟩ := hq_surj y
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hy⟩⟩
        have hT_nu : T ≠ Finset.univ := by
          have hex : ∃ y : V', y ∉ S' := by
            by_contra h
            push Not at h
            exact hS'_nu (Finset.eq_univ_iff_forall.mpr h)
          obtain ⟨y, hy⟩ := hex
          obtain ⟨v, rfl⟩ := hq_surj y
          intro hTU
          have hv : v ∈ T := hTU ▸ Finset.mem_univ v
          exact hy (Finset.mem_filter.mp hv).2
        have heq : mgCrossing A' (q ∘ src) (q ∘ dst) S' = mgCrossing A0 src dst T := by
          ext a
          simp only [mgCrossing, A', T, Function.comp_apply, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨⟨ha, _⟩, h⟩; exact ⟨ha, h⟩
          · rintro ⟨ha, h⟩
            refine ⟨⟨ha, ?_⟩, h⟩
            intro hqeq
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h2 (hqeq ▸ h1)
            · exact h1 (hqeq.symm ▸ h2)
        rw [heq]
        exact hA0_2ec T hT_ne hT_nu
      obtain ⟨R', hR'_sub, hR'_strong⟩ :=
        ih (Fintype.card V') hcard_V' V' rfl A' (q ∘ src) (q ∘ dst) hA'_2ec
      have hdisj_A'_EC : Disjoint A' EC := by
        rw [Finset.disjoint_left]
        intro a ha' haEC
        have hne_q := (Finset.mem_filter.mp ha').2
        obtain ⟨hsC, hdC⟩ := hEC_ends a haEC
        have hqs : q (src a) = none := dif_pos hsC
        have hqd : q (dst a) = none := dif_pos hdC
        exact hne_q (hqs.trans hqd.symm)
      let R := R' ∪ RC
      have hR_sub : R ⊆ A := by
        intro a ha
        rcases Finset.mem_union.mp ha with ha1 | ha2
        · exact hA0_sub (hA'_sub (hR'_sub ha1))
        · exact hA0_sub (hEC_sub (hRC_sub ha2))
      refine ⟨R, hR_sub, ?_⟩
      intro S hSne hSnu
      by_cases hsplit : (∃ u ∈ C, u ∈ S) ∧ (∃ v ∈ C, v ∉ S)
      · obtain ⟨a, haEC, htail, hhead⟩ := hRC_strong S hsplit.1 hsplit.2
        have ha_not_R' : a ∉ R' := fun h =>
          Finset.disjoint_left.mp hdisj_A'_EC (hR'_sub h) haEC
        have hmem_iff : a ∈ R ↔ a ∈ RC := by
          simp [R, ha_not_R']
        refine ⟨a, hA0_sub (hEC_sub haEC), ?_, ?_⟩
        · simpa [orientTail, hmem_iff] using htail
        · simpa [orientHead, hmem_iff] using hhead
      · let S' : Finset V' := S.image q
        have hq_mem : ∀ v : V, q v ∈ S' ↔ v ∈ S := by
          intro v
          constructor
          · intro h
            obtain ⟨w, hwS, hwq⟩ := Finset.mem_image.mp h
            by_cases hvC : v ∈ C
            · have hqv : q v = none := dif_pos hvC
              rw [hqv] at hwq
              have hwC : w ∈ C := by
                by_contra hnot
                have : q w = some ⟨w, hnot⟩ := dif_neg hnot
                rw [this] at hwq
                cases hwq
              by_contra hvnot
              exact hsplit ⟨⟨w, hwC, hwS⟩, ⟨v, hvC, hvnot⟩⟩
            · have hqv : q v = some ⟨v, hvC⟩ := dif_neg hvC
              rw [hqv] at hwq
              by_cases hwC : w ∈ C
              · have : q w = none := dif_pos hwC
                rw [this] at hwq
                cases hwq
              · have : q w = some ⟨w, hwC⟩ := dif_neg hwC
                rw [this] at hwq
                have hwv : w = v := congrArg Subtype.val (Option.some.inj hwq)
                exact hwv ▸ hwS
          · intro hvS
            exact Finset.mem_image_of_mem q hvS
        have hS'_ne : S'.Nonempty := by
          obtain ⟨v, hv⟩ := hSne
          exact ⟨q v, (hq_mem v).mpr hv⟩
        have hS'_nu : S' ≠ Finset.univ := by
          have hex : ∃ v : V, v ∉ S := by
            by_contra h
            push Not at h
            exact hSnu (Finset.eq_univ_iff_forall.mpr h)
          obtain ⟨v, hv⟩ := hex
          intro hU
          have hmem : q v ∈ S' := hU ▸ Finset.mem_univ (q v)
          exact hv ((hq_mem v).mp hmem)
        obtain ⟨a, haA', htail, hhead⟩ := hR'_strong S' hS'_ne hS'_nu
        have ha_not_RC : a ∉ RC := fun h =>
          Finset.disjoint_left.mp hdisj_A'_EC haA' (hRC_sub h)
        have hmem_iff : a ∈ R ↔ a ∈ R' := by
          simp [R, ha_not_RC]
        have htail' : q (orientTail src dst R' a) ∈ S' := by
          by_cases h : a ∈ R' <;> simpa [orientTail, Function.comp_apply, h] using htail
        have hhead' : q (orientHead src dst R' a) ∉ S' := by
          by_cases h : a ∈ R' <;> simpa [orientHead, Function.comp_apply, h] using hhead
        refine ⟨a, hA0_sub (hA'_sub haA'), ?_, ?_⟩
        · simpa [orientTail, hmem_iff] using (hq_mem _).mp htail'
        · simpa [orientHead, hmem_iff] using fun h => hhead' ((hq_mem _).mpr h)

private lemma regime1_k_le_two {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (k : ℕ)
    (hcut : ∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card)
    (hk : k ≤ 2) :
    ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
  interval_cases k
  · exact woodall_k_zero E
  · refine ⟨fun _ => E, ?_, ?_⟩
    · intro _
      refine ⟨Finset.Subset.refl E, ?_⟩
      intro S hS
      have h1 : 1 ≤ (dicutEdges E S).card := hcut S hS
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (dicutEdges E S).card)
      exact ⟨a, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).1, ha⟩⟩
    · intro i j hij
      exact False.elim (hij (Subsingleton.elim i j))
  · have h2ec : IsTwoEdgeConn E Prod.fst Prod.snd := twoEdgeConn_of_dicut_ge_two E hcut
    obtain ⟨R, hRsub, hRstrong⟩ :=
      robbins_theorem (Fintype.card V) V rfl E Prod.fst Prod.snd h2ec
    let J : Fin 2 → Finset (V × V) := fun i => if i.val = 0 then E \ R else R
    refine ⟨J, ?_, ?_⟩
    · intro i
      fin_cases i
      · refine ⟨Finset.sdiff_subset, ?_⟩
        intro S hS
        obtain ⟨a, haE, htail, hhead⟩ := hRstrong S hS.1 hS.2.1
        have ha_not_R : a ∉ R := by
          intro haR
          simp only [orientTail, orientHead, haR, ↓reduceIte] at htail hhead
          exact hS.2.2 a haE hhead htail
        simp only [orientTail, orientHead, ha_not_R, ↓reduceIte] at htail hhead
        exact ⟨a, Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨haE, ha_not_R⟩,
           Finset.mem_filter.mpr ⟨haE, htail, hhead⟩⟩⟩
      · refine ⟨hRsub, ?_⟩
        intro S hS
        have hSc_ne : Sᶜ.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
          exact hS.2.1 h
        have hSc_nu : Sᶜ ≠ Finset.univ := by
          intro h
          obtain ⟨x, hx⟩ := hS.1
          have hx' : x ∈ Sᶜ := h ▸ Finset.mem_univ x
          exact (Finset.mem_compl.mp hx') hx
        obtain ⟨a, haE, htail, hhead⟩ := hRstrong Sᶜ hSc_ne hSc_nu
        rw [Finset.mem_compl] at htail hhead
        rw [not_not] at hhead
        have ha_R : a ∈ R := by
          by_contra ha_not_R
          simp only [orientTail, orientHead, ha_not_R, ↓reduceIte] at htail hhead
          exact hS.2.2 a haE htail hhead
        simp only [orientTail, orientHead, ha_R, ↓reduceIte] at htail hhead
        exact ⟨a, Finset.mem_inter.mpr ⟨ha_R, Finset.mem_filter.mpr ⟨haE, hhead, htail⟩⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Finset.sdiff_disjoint
      · exact Finset.sdiff_disjoint.symm
      · exact absurd rfl hij

/-! ### Part 2: Regime 3 (Complete bipartite source-sink digraphs) -/

private lemma mod_add_cancel_lt {m j r1 r2 : ℕ} (hr1 : r1 < m) (hr2 : r2 < m)
    (h : (j + r1) % m = (j + r2) % m) : r1 = r2 := by
  have hmod : Nat.ModEq m (j + r1) (j + r2) := h
  have h1 : Nat.ModEq m r1 r2 := Nat.ModEq.add_left_cancel' j hmod
  change r1 % m = r2 % m at h1
  rwa [Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at h1

private lemma regime3_complete_bipartite {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (k : ℕ)
    (hcut : ∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card)
    (A : Finset V) (hE : E = A ×ˢ Aᶜ) :
    ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
  by_cases hAne : A.Nonempty
  · by_cases hBne : Aᶜ.Nonempty
    · obtain ⟨a0, ha0⟩ := hAne
      obtain ⟨b0, hb0⟩ := hBne
      have hab0 : a0 ≠ b0 := by
        intro h
        exact (Finset.mem_compl.mp hb0) (h ▸ ha0)
      have hk_le_B : k ≤ Aᶜ.card := by
        have hS : IsDicutSet E {a0} := by
          refine ⟨Finset.singleton_nonempty a0, ?_, ?_⟩
          · intro h
            have hb : b0 ∈ ({a0} : Finset V) := h ▸ Finset.mem_univ b0
            exact hab0 (Finset.mem_singleton.mp hb).symm
          · intro a ha _ ha2
            rw [hE, Finset.mem_product] at ha
            have ha2eq : a.2 = a0 := Finset.mem_singleton.mp ha2
            exact (Finset.mem_compl.mp ha.2) (ha2eq ▸ ha0)
        have hsub : dicutEdges E {a0} ⊆ ({a0} : Finset V) ×ˢ Aᶜ := by
          intro a ha
          simp only [dicutEdges, Finset.mem_filter, hE, Finset.mem_product] at ha
          exact Finset.mem_product.mpr ⟨ha.2.1, ha.1.2⟩
        have hle := hcut {a0} hS
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_product, Finset.card_singleton, one_mul] at hcard
        omega
      have hk_le_A : k ≤ A.card := by
        let S0 := Finset.univ.erase b0
        have hS : IsDicutSet E S0 := by
          refine ⟨⟨a0, Finset.mem_erase.mpr ⟨hab0, Finset.mem_univ a0⟩⟩, ?_, ?_⟩
          · intro h
            have hb : b0 ∈ S0 := h ▸ Finset.mem_univ b0
            exact (Finset.mem_erase.mp hb).1 rfl
          · intro a ha ha1 _
            rw [hE, Finset.mem_product] at ha
            have ha1eq : a.1 = b0 := by
              by_contra hne
              exact ha1 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a.1⟩)
            exact (Finset.mem_compl.mp hb0) (ha1eq ▸ ha.1)
        have hsub : dicutEdges E S0 ⊆ A ×ˢ ({b0} : Finset V) := by
          intro a ha
          simp only [dicutEdges, Finset.mem_filter, hE, Finset.mem_product] at ha
          refine Finset.mem_product.mpr ⟨ha.1.1, Finset.mem_singleton.mpr ?_⟩
          by_contra hne
          exact ha.2.2 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a.2⟩)
        have hle := hcut S0 hS
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_product, Finset.card_singleton, mul_one] at hcard
        omega
      have hdicut_dich : ∀ S : Finset V, IsDicutSet E S →
          (A ⊆ S ∧ ∃ b ∈ Aᶜ, b ∉ S) ∨ (S ⊆ A ∧ ∃ a ∈ A, a ∈ S) := by
        intro S hS
        by_cases hAS : A ⊆ S
        · left
          refine ⟨hAS, ?_⟩
          have hex : ∃ b : V, b ∉ S := by
            by_contra h
            push Not at h
            exact hS.2.1 (Finset.eq_univ_iff_forall.mpr h)
          obtain ⟨b, hb⟩ := hex
          exact ⟨b, Finset.mem_compl.mpr (fun hbA => hb (hAS hbA)), hb⟩
        · right
          rw [Finset.not_subset] at hAS
          obtain ⟨a1, ha1A, ha1S⟩ := hAS
          have hSA : S ⊆ A := by
            intro x hxS
            by_contra hxA
            have hxB : x ∈ Aᶜ := Finset.mem_compl.mpr hxA
            have hmemE : (a1, x) ∈ E := by rw [hE]; exact Finset.mem_product.mpr ⟨ha1A, hxB⟩
            exact hS.2.2 (a1, x) hmemE ha1S hxS
          obtain ⟨a, haS⟩ := hS.1
          exact ⟨hSA, a, hSA haS, haS⟩
      let m := A.card
      let n := Aᶜ.card
      have hm_pos : 0 < m := Finset.card_pos.mpr ⟨a0, ha0⟩
      have hn_pos : 0 < n := Finset.card_pos.mpr ⟨b0, hb0⟩
      let eA : Fin m ≃ {x : V // x ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
      let eB : Fin n ≃ {x : V // x ∈ Aᶜ} := (Fintype.equivFinOfCardEq (Fintype.card_coe Aᶜ)).symm
      let fA : Fin m → V := fun i => (eA i).1
      let fB : Fin n → V := fun j => (eB j).1
      have hfA_inj : Function.Injective fA := fun i1 i2 h => eA.injective (Subtype.ext h)
      have hfB_inj : Function.Injective fB := fun j1 j2 h => eB.injective (Subtype.ext h)
      have hfA_mem : ∀ i : Fin m, fA i ∈ A := fun i => (eA i).2
      have hfB_mem : ∀ j : Fin n, fB j ∈ Aᶜ := fun j => (eB j).2
      have hfA_surj : ∀ a ∈ A, ∃ i : Fin m, fA i = a := fun a ha =>
        ⟨eA.symm ⟨a, ha⟩, by simp [fA]⟩
      have hfB_surj : ∀ b ∈ Aᶜ, ∃ j : Fin n, fB j = b := fun b hb =>
        ⟨eB.symm ⟨b, hb⟩, by simp [fB]⟩
      by_cases hmn : m ≤ n
      · let J : Fin k → Finset (V × V) := fun r =>
          Finset.univ.image fun j : Fin n =>
            (fA ⟨(j.val + r.val) % m, Nat.mod_lt _ hm_pos⟩, fB j)
        refine ⟨J, ?_, ?_⟩
        · intro r
          refine ⟨?_, ?_⟩
          · intro p hp
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
            rw [hE]
            exact Finset.mem_product.mpr ⟨hfA_mem _, hfB_mem j⟩
          · intro S hS
            rcases hdicut_dich S hS with ⟨hAS, b, hbB, hbS⟩ | ⟨hSA, a, haA, haS⟩
            · obtain ⟨j, rfl⟩ := hfB_surj b hbB
              let p := (fA ⟨(j.val + r.val) % m, Nat.mod_lt _ hm_pos⟩, fB j)
              refine ⟨p, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
              · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
              · refine Finset.mem_filter.mpr ⟨?_, hAS (hfA_mem _), hbS⟩
                rw [hE]
                exact Finset.mem_product.mpr ⟨hfA_mem _, hfB_mem j⟩
            · obtain ⟨i, rfl⟩ := hfA_surj a haA
              let jval := (i.val + m - r.val) % m
              have hjlt : jval < n := lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hmn
              let j : Fin n := ⟨jval, hjlt⟩
              have hmod : (j.val + r.val) % m = i.val := by
                change ((i.val + m - r.val) % m + r.val) % m = i.val
                rw [Nat.mod_add_mod]
                have hadd : i.val + m - r.val + r.val = i.val + m := by omega
                rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
              have hfin : (⟨(j.val + r.val) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = i :=
                Fin.ext hmod
              have hpJ : (fA i, fB j) ∈ J r := by
                rw [← hfin]
                exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
              have hbnotS : fB j ∉ S := fun h =>
                (Finset.mem_compl.mp (hfB_mem j)) (hSA h)
              refine ⟨(fA i, fB j), Finset.mem_inter.mpr ⟨hpJ, ?_⟩⟩
              refine Finset.mem_filter.mpr ⟨?_, haS, hbnotS⟩
              rw [hE]
              exact Finset.mem_product.mpr ⟨hfA_mem i, hfB_mem j⟩
        · intro r1 r2 hne
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨j2, _, hEq⟩ := Finset.mem_image.mp hp2
          have hj : j2 = j1 := hfB_inj (congrArg Prod.snd hEq)
          subst hj
          have hi := congrArg Fin.val (hfA_inj (congrArg Prod.fst hEq))
          dsimp only at hi
          have hr : r2.val = r1.val :=
            mod_add_cancel_lt (by omega) (by omega) hi
          exact hne (Fin.ext hr.symm)
      · have hnm : n ≤ m := by omega
        let J : Fin k → Finset (V × V) := fun r =>
          Finset.univ.image fun i : Fin m =>
            (fA i, fB ⟨(i.val + r.val) % n, Nat.mod_lt _ hn_pos⟩)
        refine ⟨J, ?_, ?_⟩
        · intro r
          refine ⟨?_, ?_⟩
          · intro p hp
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
            rw [hE]
            exact Finset.mem_product.mpr ⟨hfA_mem i, hfB_mem _⟩
          · intro S hS
            rcases hdicut_dich S hS with ⟨hAS, b, hbB, hbS⟩ | ⟨hSA, a, haA, haS⟩
            · obtain ⟨j, rfl⟩ := hfB_surj b hbB
              let ival := (j.val + n - r.val) % n
              have hilt : ival < m := lt_of_lt_of_le (Nat.mod_lt _ hn_pos) hnm
              let i : Fin m := ⟨ival, hilt⟩
              have hmod : (i.val + r.val) % n = j.val := by
                change ((j.val + n - r.val) % n + r.val) % n = j.val
                rw [Nat.mod_add_mod]
                have hadd : j.val + n - r.val + r.val = j.val + n := by omega
                rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
              have hfin : (⟨(i.val + r.val) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = j :=
                Fin.ext hmod
              have hpJ : (fA i, fB j) ∈ J r := by
                rw [← hfin]
                exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
              refine ⟨(fA i, fB j), Finset.mem_inter.mpr ⟨hpJ, ?_⟩⟩
              refine Finset.mem_filter.mpr ⟨?_, hAS (hfA_mem i), hbS⟩
              rw [hE]
              exact Finset.mem_product.mpr ⟨hfA_mem i, hfB_mem j⟩
            · obtain ⟨i, rfl⟩ := hfA_surj a haA
              let p := (fA i, fB ⟨(i.val + r.val) % n, Nat.mod_lt _ hn_pos⟩)
              have hbnotS : p.2 ∉ S := fun h =>
                (Finset.mem_compl.mp (hfB_mem _)) (hSA h)
              refine ⟨p, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
              · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
              · refine Finset.mem_filter.mpr ⟨?_, haS, hbnotS⟩
                rw [hE]
                exact Finset.mem_product.mpr ⟨hfA_mem i, hfB_mem _⟩
        · intro r1 r2 hne
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨i2, _, hEq⟩ := Finset.mem_image.mp hp2
          have hi : i2 = i1 := hfA_inj (congrArg Prod.fst hEq)
          subst hi
          have hj := congrArg Fin.val (hfB_inj (congrArg Prod.snd hEq))
          dsimp only at hj
          have hr : r2.val = r1.val :=
            mod_add_cancel_lt (by omega) (by omega) hj
          exact hne (Fin.ext hr.symm)
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      have hE0 : E = ∅ := by rw [hE, hBne, Finset.product_empty]
      by_cases hcard : Fintype.card V ≤ 1
      · exact woodall_dicut_free E k (no_dicut_of_card_le_one E hcard)
      · have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        let v0 : V := Classical.arbitrary V
        have hS : IsDicutSet E {v0} := by
          refine ⟨Finset.singleton_nonempty v0, ?_, ?_⟩
          · intro h
            have hc := congrArg Finset.card h
            rw [Finset.card_singleton, Finset.card_univ] at hc
            omega
          · intro a ha; rw [hE0] at ha; exact False.elim (Finset.notMem_empty a ha)
        have hk0 : k = 0 := by
          have hle := hcut {v0} hS
          simp [dicutEdges, hE0] at hle
          exact hle
        subst hk0
        exact woodall_k_zero E
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    have hE0 : E = ∅ := by rw [hE, hAne, Finset.empty_product]
    by_cases hcard : Fintype.card V ≤ 1
    · exact woodall_dicut_free E k (no_dicut_of_card_le_one E hcard)
    · have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      let v0 : V := Classical.arbitrary V
      have hS : IsDicutSet E {v0} := by
        refine ⟨Finset.singleton_nonempty v0, ?_, ?_⟩
        · intro h
          have hc := congrArg Finset.card h
          rw [Finset.card_singleton, Finset.card_univ] at hc
          omega
        · intro a ha; rw [hE0] at ha; exact False.elim (Finset.notMem_empty a ha)
      have hk0 : k = 0 := by
        have hle := hcut {v0} hS
        simp [dicutEdges, hE0] at hle
        exact hle
      subst hk0
      exact woodall_k_zero E

/-! ### Part 3: Regime 4 (Transitive tournaments) -/

private lemma regime4_transitive_tournament {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (k : ℕ)
    (hcut : ∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card)
    (e : Fin (Fintype.card V) ≃ V)
    (hE : ∀ a : V × V, a ∈ E ↔ (e.symm a.1).val < (e.symm a.2).val) :
    ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
  let n := Fintype.card V
  by_cases hn : n ≤ 1
  · exact woodall_dicut_free E k (no_dicut_of_card_le_one E hn)
  · have hn2 : 2 ≤ n := by omega
    have hk_le : k ≤ n - 1 := by
      let v0 := e ⟨0, by omega⟩
      have hS0 : IsDicutSet E {v0} := by
        refine ⟨Finset.singleton_nonempty v0, ?_, ?_⟩
        · intro h
          have h1 : e ⟨1, by omega⟩ ∈ ({v0} : Finset V) := h ▸ Finset.mem_univ _
          have heq := e.injective (Finset.mem_singleton.mp h1)
          have hval := congrArg Fin.val heq
          dsimp only at hval
          omega
        · intro a ha _ ha2
          have hlt := (hE a).mp ha
          have ha2eq : a.2 = v0 := Finset.mem_singleton.mp ha2
          rw [ha2eq] at hlt
          simp only [v0, Equiv.symm_apply_apply] at hlt
          omega
      have hsub : dicutEdges E {v0} ⊆ ({v0} : Finset V) ×ˢ (Finset.univ.erase v0) := by
        intro a ha
        simp only [dicutEdges, Finset.mem_filter, Finset.mem_singleton] at ha
        exact Finset.mem_product.mpr
          ⟨Finset.mem_singleton.mpr ha.2.1,
           Finset.mem_erase.mpr ⟨ha.2.2, Finset.mem_univ a.2⟩⟩
      have hle := hcut {v0} hS0
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_singleton, one_mul,
          Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ] at hcard
      omega
    have hdicut_init : ∀ S : Finset V, IsDicutSet E S →
        ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ ∀ i : Fin n, e i ∈ S ↔ i.val < m := by
      intro S hS
      let T : Finset (Fin n) := Finset.univ.filter fun i => e i ∉ S
      have hTne : T.Nonempty := by
        have hex : ∃ v : V, v ∉ S := by
          by_contra h
          push Not at h
          exact hS.2.1 (Finset.eq_univ_iff_forall.mpr h)
        obtain ⟨v, hv⟩ := hex
        refine ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rwa [Equiv.apply_symm_apply]
      let mfin := T.min' hTne
      have hm_mem : e mfin ∉ S := (Finset.mem_filter.mp (Finset.min'_mem T hTne)).2
      have hiff : ∀ i : Fin n, e i ∈ S ↔ i.val < mfin.val := by
        intro i
        constructor
        · intro hiS
          by_contra hge
          have hle : mfin ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact hm_mem hiS
          · have harc : (e mfin, e i) ∈ E := by
              rw [hE]
              simpa only [Equiv.symm_apply_apply] using Fin.lt_def.mp hlt
            exact hS.2.2 (e mfin, e i) harc hm_mem hiS
        · intro hlt
          by_contra hinot
          have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hinot⟩
          have hle := Finset.min'_le T i hiT
          have hval : mfin.val ≤ i.val := Fin.le_iff_val_le_val.mp hle
          omega
      have hm_pos : 1 ≤ mfin.val := by
        by_contra h0
        obtain ⟨v, hvS⟩ := hS.1
        have hlt := (hiff (e.symm v)).mp (by rwa [Equiv.apply_symm_apply])
        omega
      exact ⟨mfin.val, hm_pos, mfin.isLt, hiff⟩
    let D : Fin (n - 1) → Finset (V × V) := fun r =>
      if r.val = 0 then
        Finset.univ.image fun i : Fin (n - 1) =>
          (e ⟨i.val, by omega⟩, e ⟨i.val + 1, by omega⟩)
      else if r.val + 2 < n then
        {(e ⟨0, by omega⟩, e ⟨r.val + 1, by omega⟩),
         (e ⟨r.val, by omega⟩, e ⟨n - 1, by omega⟩)}
      else
        {(e ⟨0, by omega⟩, e ⟨n - 1, by omega⟩)}
    have hD_sub : ∀ r : Fin (n - 1), D r ⊆ E := by
      intro r a ha
      dsimp only [D] at ha
      split_ifs at ha with hr0 hrmid
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        rw [hE]
        simp only [Equiv.symm_apply_apply]
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> (rw [hE]; simp only [Equiv.symm_apply_apply]; omega)
      · simp only [Finset.mem_singleton] at ha
        subst ha
        rw [hE]
        simp only [Equiv.symm_apply_apply]
        omega
    have hD_hit : ∀ (r : Fin (n - 1)) (S : Finset V), IsDicutSet E S →
        (D r ∩ dicutEdges E S).Nonempty := by
      intro r S hS
      obtain ⟨m, hm1, hmn, hiff⟩ := hdicut_init S hS
      have hmk : ∀ (i j : Fin n), (e i, e j) ∈ D r → i.val < m → ¬ j.val < m →
          (D r ∩ dicutEdges E S).Nonempty := by
        intro i j hmem hi hj
        refine ⟨(e i, e j), Finset.mem_inter.mpr ⟨hmem, Finset.mem_filter.mpr
          ⟨hD_sub r hmem, (hiff i).mpr hi, fun h => hj ((hiff j).mp h)⟩⟩⟩
      by_cases hr0 : r.val = 0
      · have hmem : (e ⟨m - 1, by omega⟩, e ⟨m, by omega⟩) ∈ D r := by
          dsimp only [D]
          rw [if_pos hr0]
          have heq : (⟨(m - 1) + 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [← heq]
          exact Finset.mem_image_of_mem
            (fun i : Fin (n - 1) => (e ⟨i.val, by omega⟩, e ⟨i.val + 1, by omega⟩))
            (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin (n - 1)))
        exact hmk ⟨m - 1, by omega⟩ ⟨m, by omega⟩ hmem (by dsimp only; omega) (by dsimp only; omega)
      · by_cases hrmid : r.val + 2 < n
        · by_cases hle : m ≤ r.val + 1
          · have hmem : (e ⟨0, by omega⟩, e ⟨r.val + 1, by omega⟩) ∈ D r := by
              dsimp only [D]
              rw [if_neg hr0, if_pos hrmid]
              simp
            exact hmk ⟨0, by omega⟩ ⟨r.val + 1, by omega⟩ hmem
              (by dsimp only; omega) (by dsimp only; omega)
          · have hmem : (e ⟨r.val, by omega⟩, e ⟨n - 1, by omega⟩) ∈ D r := by
              dsimp only [D]
              rw [if_neg hr0, if_pos hrmid]
              simp
            exact hmk ⟨r.val, by omega⟩ ⟨n - 1, by omega⟩ hmem
              (by dsimp only; omega) (by dsimp only; omega)
        · have hmem : (e ⟨0, by omega⟩, e ⟨n - 1, by omega⟩) ∈ D r := by
            dsimp only [D]
            rw [if_neg hr0, if_neg hrmid]
            simp
          exact hmk ⟨0, by omega⟩ ⟨n - 1, by omega⟩ hmem
            (by dsimp only; omega) (by dsimp only; omega)
    have hD_coords : ∀ (r : Fin (n - 1)) (a : V × V), a ∈ D r →
        let p := (e.symm a.1).val
        let q := (e.symm a.2).val
        (r.val = 0 ∧ q = p + 1) ∨
        (r.val ≠ 0 ∧ r.val + 2 < n ∧ ((p = 0 ∧ q = r.val + 1) ∨ (p = r.val ∧ q = n - 1))) ∨
        (r.val ≠ 0 ∧ ¬ r.val + 2 < n ∧ p = 0 ∧ q = n - 1) := by
      intro r a ha
      dsimp only [D] at ha
      by_cases hr0 : r.val = 0
      · rw [if_pos hr0] at ha
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        left
        refine ⟨hr0, ?_⟩
        simp only [Equiv.symm_apply_apply]
      · rw [if_neg hr0] at ha
        by_cases hrmid : r.val + 2 < n
        · rw [if_pos hrmid] at ha
          right; left
          refine ⟨hr0, hrmid, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · left; simp only [Equiv.symm_apply_apply, true_and]
          · right; simp only [Equiv.symm_apply_apply, and_self]
        · rw [if_neg hrmid] at ha
          right; right
          simp only [Finset.mem_singleton] at ha
          subst ha
          refine ⟨hr0, hrmid, ?_, ?_⟩ <;> simp only [Equiv.symm_apply_apply]
    have hD_disj : ∀ r1 r2 : Fin (n - 1), r1 ≠ r2 → Disjoint (D r1) (D r2) := by
      intro r1 r2 hne
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have h1 := hD_coords r1 a ha1
      have h2 := hD_coords r2 a ha2
      have hval : r1.val ≠ r2.val := fun h => hne (Fin.ext h)
      have hr1lt : r1.val < n - 1 := r1.isLt
      have hr2lt : r2.val < n - 1 := r2.isLt
      rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b, (⟨h1p, h1q⟩ | ⟨h1p, h1q⟩)⟩ | ⟨h1a, h1b, h1p, h1q⟩ <;>
        rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b, (⟨h2p, h2q⟩ | ⟨h2p, h2q⟩)⟩ | ⟨h2a, h2b, h2p, h2q⟩ <;>
        omega
    let J : Fin k → Finset (V × V) := fun i => D ⟨i.val, by omega⟩
    refine ⟨J, ?_, ?_⟩
    · intro i
      exact ⟨hD_sub ⟨i.val, by omega⟩, hD_hit ⟨i.val, by omega⟩⟩
    · intro i j hij
      apply hD_disj
      intro heq
      have hv : i.val = j.val := congrArg (fun x : Fin (n - 1) => x.val) heq
      exact hij (Fin.ext hv)

/-! ### Assembly of H1 -/

private lemma h1_proof : OMA.R_wp_woodall_s_conjecture_R1.H1 := by
  intro V _ _ E k hcut hcase
  rcases hcase with hk | hfree | ⟨A, hE⟩ | ⟨e, hE⟩
  · exact regime1_k_le_two E k hcut hk
  · exact woodall_dicut_free E k hfree
  · exact regime3_complete_bipartite E k hcut A hE
  · exact regime4_transitive_tournament E k hcut e hE

end OMA.P_wp_woodall_s_conjecture_R1_H1

theorem OMA.solution : OMA.R_wp_woodall_s_conjecture_R1.H1 :=
  OMA.P_wp_woodall_s_conjecture_R1_H1.h1_proof
