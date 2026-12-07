-- Credit: @dynamicwebpaige

import OMAReductions.R_arxiv_2312_08911_R1

namespace OMA.P_arxiv_2312_08911_R1_H1

open OMA.S_arxiv_2312_08911 OMA.R_arxiv_2312_08911_R1

/-! ### Section 1: General decidability reductions -/

private lemma computablePred_forall_lt_not {α : Type*} [Primcodable α]
    {P : α × ℕ → Prop} (hP : ComputablePred P) {b : α → ℕ} (hb : Computable b) :
    ComputablePred fun a => ∀ n < b a, ¬ P (a, n) := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hP
  let recStep : α → ℕ → Bool := fun a m =>
    Nat.rec true (fun y ih => cond ih (!(f (a, y))) false) m
  let g : α → Bool := fun a => recStep a (b a)
  have hg : Computable g :=
    Computable.nat_rec hb (Computable.const true)
      (Computable.cond (Computable.snd.comp Computable.snd)
        (Primrec.not.to_comp.comp
          (hf.comp (Computable.fst.pair (Computable.fst.comp Computable.snd))))
        (Computable.const false)).to₂
  have hg_iff : ∀ a m, recStep a m = true ↔ ∀ y < m, f (a, y) = false := by
    intro a m
    induction m with
    | zero => simp [recStep]
    | succ m ih =>
      simp only [Nat.lt_succ_iff]
      change cond (recStep a m) (!(f (a, m))) false = true ↔ _
      constructor
      · intro h y hy
        cases hrec : recStep a m with
        | false =>
          rw [hrec] at h
          simp at h
        | true =>
          rw [hrec] at h
          simp only [Bool.cond_true, Bool.not_eq_true'] at h
          rcases hy.lt_or_eq with hlt | rfl
          · exact (ih.mp hrec) y hlt
          · exact h
      · intro h
        have hm : recStep a m = true := ih.mpr fun y hy => h y (le_of_lt hy)
        have hfm : f (a, m) = false := h m le_rfl
        rw [hm, hfm]
        rfl
  refine ComputablePred.computable_iff.mpr ⟨g, hg, ?_⟩
  funext a
  apply propext
  rw [hg_iff a (b a)]
  refine forall₂_congr fun y _ => ?_
  rw [hfeq]
  exact Iff.of_eq (Bool.not_eq_true (f (a, y)))

private lemma domino_iff_forall_not_seeded {G : Type*} [Group G] {d : ℕ}
    (s : Fin d → G) (input : DominoInput d) :
    Domino s input ↔ ∀ a < input.1, ¬ SeededDomino s (input, a) := by
  unfold Domino SeededDomino
  constructor
  · intro h a _ ⟨x, hx, _⟩
    exact h ⟨x, hx⟩
  · intro h ⟨x, hx⟩
    exact h (x 1).val (x 1).isLt ⟨x, hx, rfl⟩

private lemma domino_iff_forall_not_recurrent {G : Type*} [Group G] [Infinite G] {d : ℕ}
    (s : Fin d → G) (input : DominoInput d) :
    Domino s input ↔ ∀ a < input.1, ¬ RecurrentDomino s (input, a) := by
  unfold Domino RecurrentDomino
  constructor
  · intro h a _ ⟨x, hx, _⟩
    exact h ⟨x, hx⟩
  · intro h ⟨x, hx⟩
    obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber x
    have hset : {g : G | (x g).val = a.val} = x ⁻¹' {a} := by
      ext g
      simp [Fin.ext_iff]
    exact h a.val a.isLt ⟨x, hx, hset ▸ Set.infinite_coe_iff.mp ha⟩

private lemma computablePred_domino_of_seeded {G : Type*} [Group G] {d : ℕ}
    (s : Fin d → G) (h : ComputablePred (SeededDomino s)) :
    ComputablePred (Domino s) :=
  (computablePred_forall_lt_not h Computable.fst).of_eq fun input =>
    (domino_iff_forall_not_seeded s input).symm

private lemma computablePred_domino_of_recurrent {G : Type*} [Group G] [Infinite G] {d : ℕ}
    (s : Fin d → G) (h : ComputablePred (RecurrentDomino s)) :
    ComputablePred (Domino s) :=
  (computablePred_forall_lt_not h Computable.fst).of_eq fun input =>
    (domino_iff_forall_not_recurrent s input).symm

/-! ### Section 2: Finite-rank free subgroup and coset-product decomposition -/

private lemma freeGroup_lift_eq_one_of_not_mem {B : Type*} [DecidableEq B]
    (b : B) (w : FreeGroup B) (hb : b ∉ w.toWord.map Prod.fst) :
    FreeGroup.lift (fun x : B => if x = b then Multiplicative.ofAdd (1 : ℤ) else 1) w = 1 := by
  rw [← FreeGroup.mk_toWord (x := w), FreeGroup.lift_mk]
  refine List.prod_eq_one ?_
  intro y hy
  rw [List.mem_map] at hy
  rcases hy with ⟨p, hp, rfl⟩
  have hne : p.1 ≠ b := by
    intro hEq
    exact hb (List.mem_map.mpr ⟨p, hp, hEq⟩)
  cases p.2 <;> simp [hne]

private lemma finite_generators_of_fg {B : Type*} (hfg : Group.FG (FreeGroup B)) :
    Finite B := by
  classical
  obtain ⟨T, hT⟩ := hfg.1
  let B₀ : Finset B := T.biUnion fun w => (w.toWord.map Prod.fst).toFinset
  have hmem : ∀ b : B, b ∈ B₀ := by
    intro b
    by_contra hb
    let φ : FreeGroup B →* Multiplicative ℤ :=
      FreeGroup.lift fun x : B => if x = b then Multiplicative.ofAdd (1 : ℤ) else 1
    have hker : Subgroup.closure (T : Set (FreeGroup B)) ≤ φ.ker := by
      rw [Subgroup.closure_le]
      intro w hw
      have hnot : b ∉ w.toWord.map Prod.fst := by
        intro hbw
        exact hb (Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hbw⟩)
      exact freeGroup_lift_eq_one_of_not_mem b w hnot
    have htop : FreeGroup.of b ∈ φ.ker := by
      apply hker
      rw [hT]
      trivial
    have h1 : φ (FreeGroup.of b) = 1 := htop
    simp [φ] at h1
  let : Fintype B := ⟨B₀, hmem⟩
  exact Finite.of_fintype B

private lemma exists_coset_decomp (G : Type) [Group G] [Infinite G] {d : ℕ}
    (s : Fin d → G) (hs : Subgroup.closure (Set.range s) = ⊤) (hvf : VirtuallyFree G) :
    ∃ (k m : ℕ) (_ : 0 < k) (_ : 0 < m) (r₀ : Fin m)
      (Φ : FreeGroup (Fin k) × Fin m ≃ G)
      (step : Fin m → Fin d → FreeGroup (Fin k))
      (nextR : Fin m → Fin d → Fin m),
      Φ (1, r₀) = 1 ∧
      ∀ (w : FreeGroup (Fin k)) (r : Fin m) (i : Fin d),
        Φ (w, r) * s i = Φ (w * step r i, nextR r i) := by
  classical
  rcases hvf with ⟨H, hfi, hfree⟩
  have hGfg : Group.FG G := by
    refine ⟨⟨Finset.univ.image s, ?_⟩⟩
    simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hs
  have hHfg : Group.FG H := H.fg_of_index_ne_zero
  let B := IsFreeGroup.Generators H
  let eH : H ≃* FreeGroup B := IsFreeGroup.toFreeGroup H
  have hFfg : Group.FG (FreeGroup B) := by
    obtain ⟨S, hS⟩ := hHfg.1
    refine ⟨⟨S.image eH, ?_⟩⟩
    rw [Finset.coe_image]
    change Subgroup.closure (⇑eH.toMonoidHom '' (S : Set H)) = ⊤
    rw [← MonoidHom.map_closure, hS]
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := eH.surjective y
    exact ⟨x, trivial, rfl⟩
  have hBfin : Finite B := finite_generators_of_fg hFfg
  let : Fintype B := Fintype.ofFinite B
  let k : ℕ := Fintype.card B
  let eB : B ≃ Fin k := Fintype.equivFin B
  let eF : H ≃* FreeGroup (Fin k) := eH.trans (FreeGroup.freeGroupCongr eB)
  let : Fintype (G ⧸ H) := H.fintypeQuotientOfFiniteIndex
  let m : ℕ := Fintype.card (G ⧸ H)
  let q₀ : G ⧸ H := QuotientGroup.mk (1 : G)
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨q₀⟩
  let eR : (G ⧸ H) ≃ Fin m := Fintype.equivFin (G ⧸ H)
  let repLeft : G ⧸ H → G := fun q => if q = q₀ then 1 else Quotient.out q
  have hrepLeft_mk : ∀ q : G ⧸ H, QuotientGroup.mk (repLeft q) = q := by
    intro q
    by_cases hq : q = q₀
    · subst hq
      simp [repLeft, q₀]
    · simp only [repLeft, hq, ↓reduceIte]
      exact Quotient.out_eq q
  have hrepLeft_one : repLeft q₀ = 1 := by simp [repLeft]
  let rep : G ⧸ H → G := fun q => (repLeft q)⁻¹
  have hrep_one : rep q₀ = 1 := by simp [rep, hrepLeft_one]
  let Φ' : H × (G ⧸ H) ≃ G :=
    { toFun := fun p => (p.1 : G) * rep p.2
      invFun := fun g =>
        (⟨g * repLeft (QuotientGroup.mk g⁻¹), by
          have hq : QuotientGroup.mk (repLeft (QuotientGroup.mk g⁻¹)) =
              (QuotientGroup.mk g⁻¹ : G ⧸ H) :=
            hrepLeft_mk (QuotientGroup.mk g⁻¹)
          have hmem : (repLeft (QuotientGroup.mk g⁻¹))⁻¹ * g⁻¹ ∈ H :=
            QuotientGroup.eq.mp hq
          simpa [mul_inv_rev] using H.inv_mem hmem⟩, QuotientGroup.mk g⁻¹)
      left_inv := by
        rintro ⟨⟨h, hh⟩, q⟩
        have hq : (QuotientGroup.mk ((h : G) * rep q)⁻¹ : G ⧸ H) = q := by
          have hq_eq : (QuotientGroup.mk ((h : G) * rep q)⁻¹ : G ⧸ H) =
              QuotientGroup.mk (repLeft q) := by
            rw [QuotientGroup.eq]
            have hcalc : (((h : G) * rep q)⁻¹)⁻¹ * repLeft q = h := by
              simp [rep, mul_assoc]
            rw [hcalc]
            exact hh
          exact hq_eq.trans (hrepLeft_mk q)
        ext
        · dsimp
          rw [hq]
          simp [rep, mul_assoc]
        · exact hq
      right_inv := by
        intro g
        simp [rep, mul_assoc] }
  let Φ : FreeGroup (Fin k) × Fin m ≃ G :=
    (eF.symm.toEquiv.prodCongr eR.symm).trans Φ'
  have hk : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    have hsub : Subsingleton (FreeGroup (Fin k)) := by
      refine ⟨fun x y => ?_⟩
      apply FreeGroup.toWord_injective
      have hx : x.toWord = [] := by
        cases hw : x.toWord with
        | nil => rfl
        | cons p _ =>
          have := p.1.isLt
          omega
      have hy : y.toWord = [] := by
        cases hw : y.toWord with
        | nil => rfl
        | cons p _ =>
          have := p.1.isLt
          omega
      rw [hx, hy]
    have hfin : Finite (FreeGroup (Fin k) × Fin m) := inferInstance
    have hGfin : Finite G := Finite.of_equiv _ Φ
    exact not_finite G
  let r₀ : Fin m := eR q₀
  have hΦ_one : Φ (1, r₀) = 1 := by
    change (eF.symm 1 : G) * rep (eR.symm (eR q₀)) = 1
    simp [map_one, hrep_one]
  let step : Fin m → Fin d → FreeGroup (Fin k) :=
    fun r i => (Φ.symm (rep (eR.symm r) * s i)).1
  let nextR : Fin m → Fin d → Fin m :=
    fun r i => (Φ.symm (rep (eR.symm r) * s i)).2
  have hΦ_mul : ∀ (w : FreeGroup (Fin k)) (r : Fin m) (i : Fin d),
      Φ (w, r) * s i = Φ (w * step r i, nextR r i) := by
    intro w r i
    have hstep : Φ (step r i, nextR r i) = rep (eR.symm r) * s i := by
      exact Φ.apply_symm_apply (rep (eR.symm r) * s i)
    have hstep' : (eF.symm (step r i) : G) * rep (eR.symm (nextR r i)) =
        rep (eR.symm r) * s i := hstep
    change (eF.symm w : G) * rep (eR.symm r) * s i =
      (eF.symm (w * step r i) : G) * rep (eR.symm (nextR r i))
    rw [mul_assoc, ← hstep', ← mul_assoc, map_mul, Subgroup.coe_mul]
  exact ⟨k, m, hk, hm, r₀, Φ, step, nextR, hΦ_one, hΦ_mul⟩

/-! ### Section 3: Base-A encoding of finite tuples -/

private def digit (A c j : ℕ) : ℕ := (c / A ^ j) % A

private def encodeTuple {N A : ℕ} (f : Fin N → Fin A) : ℕ :=
  ∑ j : Fin N, (f j).val * A ^ j.val

private lemma encodeTuple_lt {N A : ℕ} (f : Fin N → Fin A) :
    encodeTuple f < A ^ N := by
  induction N with
  | zero => simp [encodeTuple]
  | succ N ih =>
    unfold encodeTuple
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have hmul : ∑ i : Fin N, (f i.succ).val * (A * A ^ i.val) =
        A * encodeTuple (fun i : Fin N => f i.succ) := by
      unfold encodeTuple
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hmul]
    have h0 : (f 0).val < A := (f 0).isLt
    have htail : encodeTuple (fun i : Fin N => f i.succ) < A ^ N := ih (fun i => f i.succ)
    have h1 : encodeTuple (fun i : Fin N => f i.succ) + 1 ≤ A ^ N := htail
    calc
      (f 0).val + A * encodeTuple (fun i : Fin N => f i.succ)
          < A + A * encodeTuple (fun i : Fin N => f i.succ) := Nat.add_lt_add_right h0 _
      _ = A * (encodeTuple (fun i : Fin N => f i.succ) + 1) := by ring
      _ ≤ A * A ^ N := Nat.mul_le_mul_left A h1

private lemma digit_encodeTuple {N A : ℕ} (hA : 0 < A) (f : Fin N → Fin A) (j : Fin N) :
    digit A (encodeTuple f) j.val = (f j).val := by
  induction N with
  | zero => exact j.elim0
  | succ N ih =>
    have hdecomp : encodeTuple f = (f 0).val + A * encodeTuple (fun i : Fin N => f i.succ) := by
      unfold encodeTuple
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    refine Fin.cases ?_ ?_ j
    · simp only [digit, hdecomp, Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (f 0).isLt
    · intro i
      simp only [digit, hdecomp, Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hA,
        Nat.div_eq_of_lt (f 0).isLt, zero_add]
      exact ih (fun x => f x.succ) i

/-! ### Section 4: Reduced words and tree structure on FreeGroup (Fin k) -/

private def flipDir {k : ℕ} (d : Fin k × Bool) : Fin k × Bool := (d.1, !d.2)

private def genDir {k : ℕ} (d : Fin k × Bool) : FreeGroup (Fin k) :=
  if d.2 then FreeGroup.of d.1 else (FreeGroup.of d.1)⁻¹

private lemma flipDir_flipDir {k : ℕ} (d : Fin k × Bool) : flipDir (flipDir d) = d := by
  rcases d with ⟨j, b⟩
  cases b <;> rfl

private lemma flipDir_ne {k : ℕ} (d : Fin k × Bool) : flipDir d ≠ d := by
  rcases d with ⟨j, b⟩
  cases b <;> simp [flipDir]

private lemma genDir_eq_mk {k : ℕ} (d : Fin k × Bool) :
    genDir d = FreeGroup.mk [d] := by
  rcases d with ⟨j, b⟩
  cases b
  · simp [genDir, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  · simp [genDir, FreeGroup.of]

private lemma genDir_flipDir {k : ℕ} (d : Fin k × Bool) :
    genDir (flipDir d) = (genDir d)⁻¹ := by
  rcases d with ⟨j, b⟩
  cases b <;> simp [flipDir, genDir]

private lemma mul_genDir_flipDir {k : ℕ} (w : FreeGroup (Fin k)) (d : Fin k × Bool) :
    w * genDir d * genDir (flipDir d) = w := by
  rw [genDir_flipDir, mul_inv_cancel_right]

private lemma not_flipDir_iff {k : ℕ} (a b : Fin k × Bool) :
    (a.1 = b.1 → a.2 = b.2) ↔ b ≠ flipDir a := by
  rcases a with ⟨i, ba⟩
  rcases b with ⟨j, bb⟩
  simp only [flipDir, ne_eq, Prod.mk.injEq, not_and]
  constructor
  · intro h hij hbb
    have hba := h hij.symm
    cases ba <;> cases bb <;> simp at hba hbb
  · intro h hij
    have hne := h hij.symm
    cases ba <;> cases bb <;> simp_all

private lemma isReduced_left_of_append {k : ℕ} {L₁ L₂ : List (Fin k × Bool)}
    (h : FreeGroup.IsReduced (L₁ ++ L₂)) : FreeGroup.IsReduced L₁ :=
  List.IsChain.left_of_append h

private lemma isReduced_right_of_append {k : ℕ} {L₁ L₂ : List (Fin k × Bool)}
    (h : FreeGroup.IsReduced (L₁ ++ L₂)) : FreeGroup.IsReduced L₂ :=
  List.IsChain.right_of_append h

private lemma isReduced_of_cons {k : ℕ} {a : Fin k × Bool} {L : List (Fin k × Bool)}
    (h : FreeGroup.IsReduced (a :: L)) : FreeGroup.IsReduced L :=
  (List.isChain_cons.mp h).2

private lemma list_ofFn_succ_eq_append {α : Type*} (f : ℕ → α) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 1) => f i.val) =
      (List.ofFn fun i : Fin n => f i.val) ++ [f n] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_ofFn]
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
    · have hin : i = n := by simp at h1; omega
      subst hin
      rw [List.getElem_append_right (by simp)]
      simp

private lemma isChain_append_singleton {α : Type*} {R : α → α → Prop}
    {u : List α} {a b : α} (hu : (u ++ [a]).IsChain R) (hab : R a b) :
    (u ++ [a, b]).IsChain R := by
  induction u with
  | nil =>
    simpa using List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton b⟩
  | cons x u ih =>
    cases u with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hu ⊢
      exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hu).1,
        List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton b⟩⟩
    | cons y u' =>
      simp only [List.cons_append] at hu ⊢
      exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hu).1,
        ih (List.isChain_cons_cons.mp hu).2⟩

private lemma isReduced_append_singleton {k : ℕ} {u : List (Fin k × Bool)}
    {a b : Fin k × Bool} (hu : FreeGroup.IsReduced (u ++ [a])) (hab : b ≠ flipDir a) :
    FreeGroup.IsReduced (u ++ [a, b]) :=
  isChain_append_singleton hu ((not_flipDir_iff a b).mpr hab)

private lemma not_flipDir_of_isReduced_append {k : ℕ} {u : List (Fin k × Bool)}
    {a b : Fin k × Bool} (h : FreeGroup.IsReduced (u ++ [a, b])) :
    b ≠ flipDir a := by
  have h2 : FreeGroup.IsReduced [a, b] := isReduced_right_of_append h
  exact (not_flipDir_iff a b).mp (List.isChain_cons_cons.mp h2).1

private lemma toWord_mul_genDir_cases {k : ℕ} (w : FreeGroup (Fin k)) (d : Fin k × Bool) :
    (w * genDir d).toWord = w.toWord ++ [d] ∨
    w.toWord = (w * genDir d).toWord ++ [flipDir d] := by
  have hred : FreeGroup.IsReduced w.toWord := FreeGroup.isReduced_toWord
  cases hL : w.toWord with
  | nil =>
    left
    have hw1 : w = 1 := FreeGroup.toWord_eq_nil_iff.mp hL
    rw [hw1, one_mul, genDir_eq_mk, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
    rfl
  | cons x xs =>
    have hne : w.toWord ≠ [] := by simp [hL]
    set u := w.toWord.dropLast
    set a := w.toWord.getLast hne
    have hdecomp : w.toWord = u ++ [a] := (List.dropLast_append_getLast hne).symm
    have hred_ua : FreeGroup.IsReduced (u ++ [a]) := hdecomp ▸ hred
    have hred_u : FreeGroup.IsReduced u := isReduced_left_of_append hred_ua
    have hmul : w * genDir d = FreeGroup.mk (u ++ [a, d]) := by
      rw [← FreeGroup.mk_toWord (x := w), genDir_eq_mk, FreeGroup.mul_mk, hdecomp]
      simp [List.append_assoc]
    by_cases ha : a = flipDir d
    · right
      have hstep : FreeGroup.Red.Step (u ++ [a, d]) u := by
        rw [ha]
        rcases d with ⟨j, b⟩
        simpa [flipDir] using (FreeGroup.Red.Step.not_rev (L₁ := u) (L₂ := []) (x := j) (b := b))
      have hword : (w * genDir d).toWord = u := by
        rw [hmul, FreeGroup.toWord_mk, FreeGroup.reduce.Step.eq hstep, hred_u.reduce_eq]
      rw [hword, ← hL, hdecomp, ha]
    · left
      have hred_uad : FreeGroup.IsReduced (u ++ [a, d]) :=
        isReduced_append_singleton hred_ua (fun h => ha (by rw [h, flipDir_flipDir]))
      rw [hmul, FreeGroup.toWord_mk, hred_uad.reduce_eq, ← hL, hdecomp]
      simp [List.append_assoc]

private lemma toWord_mul_genDir_of_isReduced {k : ℕ} {L : List (Fin k × Bool)}
    {d : Fin k × Bool} (hred : FreeGroup.IsReduced (L ++ [d])) :
    (FreeGroup.mk L * genDir d).toWord = L ++ [d] := by
  rw [genDir_eq_mk, FreeGroup.mul_mk, FreeGroup.toWord_mk, hred.reduce_eq]

private lemma toWord_mul_genDir_of_isReduced' {k : ℕ} {w : FreeGroup (Fin k)}
    {d : Fin k × Bool} (hred : FreeGroup.IsReduced (w.toWord ++ [d])) :
    (w * genDir d).toWord = w.toWord ++ [d] := by
  simpa [FreeGroup.mk_toWord] using toWord_mul_genDir_of_isReduced hred

private lemma toWord_mk_of_isReduced {k : ℕ} {L : List (Fin k × Bool)}
    (hred : FreeGroup.IsReduced L) : (FreeGroup.mk L).toWord = L := by
  rw [FreeGroup.toWord_mk, hred.reduce_eq]

private lemma isReduced_of_forall_adj {k : ℕ} (L : List (Fin k × Bool))
    (h : ∀ i (hi : i + 1 < L.length), L[i + 1] ≠ flipDir L[i]) :
    FreeGroup.IsReduced L := by
  rw [FreeGroup.IsReduced, List.isChain_iff_getElem]
  intro i hi
  exact (not_flipDir_iff L[i] L[i + 1]).mpr (h i hi)

/-! ### Section 5: Tree-SFT pruning and greedy extension -/

private def allDirs (k : ℕ) : List (Fin k × Bool) :=
  (List.finRange k).flatMap fun j => [(j, true), (j, false)]

private lemma mem_allDirs {k : ℕ} (d : Fin k × Bool) : d ∈ allDirs k := by
  rcases d with ⟨j, b⟩
  unfold allDirs
  rw [List.mem_flatMap]
  refine ⟨j, List.mem_finRange j, ?_⟩
  cases b <;> simp

private lemma length_allDirs (k : ℕ) : (allDirs k).length = 2 * k := by
  unfold allDirs
  rw [List.length_flatMap]
  have hmap : (List.finRange k).map (fun j : Fin k => ([(j, true), (j, false)]).length) =
      List.replicate k 2 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [hmap, List.sum_replicate, smul_eq_mul]
  ring

private def listMemBool {α : Type*} [DecidableEq α] (l : List α) (x : α) : Bool :=
  l.any fun y => decide (y = x)

private lemma listMemBool_eq_true {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    listMemBool l x = true ↔ x ∈ l := by
  simp only [listMemBool, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private def initStates (M : ℕ) (valid : ℕ → Bool) : List ℕ :=
  (List.range M).filter valid

private def pruneStep (k : ℕ) (compat : Fin k × Bool → ℕ → ℕ → Bool) (V : List ℕ) : List ℕ :=
  V.filter fun c => (allDirs k).all fun d => V.any fun c' => compat d c c'

private def coreStates (k M : ℕ) (valid : ℕ → Bool)
    (compat : Fin k × Bool → ℕ → ℕ → Bool) : List ℕ :=
  (pruneStep k compat)^[M] (initStates M valid)

private def IsValidTreeTiling {k : ℕ} (M : ℕ) (valid : ℕ → Bool)
    (compat : Fin k × Bool → ℕ → ℕ → Bool) (Y : FreeGroup (Fin k) → ℕ) : Prop :=
  (∀ w, Y w < M ∧ valid (Y w) = true) ∧
  (∀ w d, compat d (Y w) (Y (w * genDir d)) = true)

private lemma iterate_pruneStep_subset {k : ℕ} (compat : Fin k × Bool → ℕ → ℕ → Bool)
    (V : List ℕ) (t : ℕ) :
    ∀ c ∈ (pruneStep k compat)^[t] V, c ∈ V := by
  induction t with
  | zero => intro c hc; exact hc
  | succ t ih =>
    intro c hc
    rw [Function.iterate_succ_apply'] at hc
    exact ih c (List.mem_of_mem_filter hc)

private lemma iterate_pruneStep_nodup {k : ℕ} (compat : Fin k × Bool → ℕ → ℕ → Bool)
    (V : List ℕ) (hV : V.Nodup) (t : ℕ) :
    ((pruneStep k compat)^[t] V).Nodup := by
  induction t with
  | zero => exact hV
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.filter _

private lemma coreStates_subset_init {k M : ℕ} {valid : ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool} :
    ∀ c ∈ coreStates k M valid compat, c < M ∧ valid c = true := by
  intro c hc
  have h0 : c ∈ initStates M valid := iterate_pruneStep_subset compat _ M c hc
  simpa [initStates, List.mem_filter, List.mem_range] using h0

private lemma coreStates_nodup {k M : ℕ} {valid : ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool} :
    (coreStates k M valid compat).Nodup :=
  iterate_pruneStep_nodup compat _ (List.nodup_range.filter _) M

private lemma coreStates_length_le {k M : ℕ} {valid : ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool} :
    (coreStates k M valid compat).length ≤ M := by
  have hle : ∀ t, ((pruneStep k compat)^[t] (initStates M valid)).length ≤
      (initStates M valid).length := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (List.length_filter_le _ _).trans ih
  exact (hle M).trans ((List.length_filter_le _ _).trans (by simp))

private lemma iterate_eq_of_step_eq {α : Type*} (f : α → α) (x : α) {t : ℕ}
    (h : f (f^[t] x) = f^[t] x) : ∀ n, t ≤ n → f^[n] x = f^[t] x := by
  intro n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right t r), h]

private lemma filter_length_lt_of_ne {α : Type*} (l : List α) (p : α → Bool)
    (hne : l.filter p ≠ l) : (l.filter p).length < l.length := by
  have hle : (l.filter p).length ≤ l.length := List.length_filter_le p l
  refine Nat.lt_of_le_of_ne hle ?_
  intro heq
  exact hne (List.Sublist.eq_of_length (List.filter_sublist) heq)

private lemma coreStates_fixpoint {k M : ℕ} (valid : ℕ → Bool)
    (compat : Fin k × Bool → ℕ → ℕ → Bool) :
    pruneStep k compat (coreStates k M valid compat) = coreStates k M valid compat := by
  by_contra hne
  let V : ℕ → List ℕ := fun t => (pruneStep k compat)^[t] (initStates M valid)
  have hstep_ne : ∀ t ≤ M, pruneStep k compat (V t) ≠ V t := by
    intro t ht heq
    have hM : V M = V t := iterate_eq_of_step_eq (pruneStep k compat) _ heq M ht
    exact hne (by change pruneStep k compat (V M) = V M; rw [hM, heq])
  have hdec : ∀ t ≤ M + 1, (V t).length + t ≤ (V 0).length := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have htM : t ≤ M := Nat.le_of_succ_le_succ ht
      have hlt : (V (t + 1)).length < (V t).length := by
        rw [show V (t + 1) = pruneStep k compat (V t) from Function.iterate_succ_apply' _ _ _]
        exact filter_length_lt_of_ne (V t) _ (hstep_ne t htM)
      have hprev := ih (Nat.le_succ_of_le htM)
      omega
  have hinit : (V 0).length ≤ M :=
    (List.length_filter_le valid (List.range M)).trans (by simp)
  have hbad := hdec (M + 1) le_rfl
  omega

private lemma coreStates_has_neighbor {k M : ℕ} {valid : ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool} {c : ℕ}
    (hc : c ∈ coreStates k M valid compat) (d : Fin k × Bool) :
    ∃ c' ∈ coreStates k M valid compat, compat d c c' = true := by
  rw [← coreStates_fixpoint valid compat] at hc
  unfold pruneStep at hc
  rw [List.mem_filter] at hc
  have hall := List.all_eq_true.mp hc.2 d (mem_allDirs d)
  simpa [List.any_eq_true] using hall

private lemma mem_coreStates_of_tiling {k M : ℕ} {valid : ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool} {Y : FreeGroup (Fin k) → ℕ}
    (hY : IsValidTreeTiling M valid compat Y) :
    ∀ w, Y w ∈ coreStates k M valid compat := by
  suffices h : ∀ t w, Y w ∈ (pruneStep k compat)^[t] (initStates M valid) from h M
  intro t
  induction t with
  | zero =>
    intro w
    simpa [initStates, List.mem_filter, List.mem_range] using hY.1 w
  | succ t ih =>
    intro w
    rw [Function.iterate_succ_apply']
    unfold pruneStep
    rw [List.mem_filter]
    refine ⟨ih w, List.all_eq_true.mpr fun d _ => ?_⟩
    exact List.any_eq_true.mpr ⟨Y (w * genDir d), ih (w * genDir d), hY.2 w d⟩

private lemma greedy_tree_extension {k M : ℕ} {valid : ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool}
    (hsymm : ∀ d c₁ c₂, compat (flipDir d) c₂ c₁ = compat d c₁ c₂)
    (P : FreeGroup (Fin k) → Prop) (Y₀ : FreeGroup (Fin k) → ℕ)
    (hP1 : P 1)
    (hP_pref : ∀ w d, (w * genDir d).toWord = w.toWord ++ [d] → P (w * genDir d) → P w)
    (hY₀_mem : ∀ w, P w → Y₀ w ∈ coreStates k M valid compat)
    (hY₀_edge : ∀ w d, (w * genDir d).toWord = w.toWord ++ [d] → P (w * genDir d) →
      compat d (Y₀ w) (Y₀ (w * genDir d)) = true) :
    ∃ Y : FreeGroup (Fin k) → ℕ,
      IsValidTreeTiling M valid compat Y ∧ ∀ w, P w → Y w = Y₀ w := by
  classical
  let V := coreStates k M valid compat
  let pickNext : (c : ℕ) → c ∈ V → (d : Fin k × Bool) → {c' : ℕ // c' ∈ V ∧ compat d c c' = true} :=
    fun c hc d =>
      let hex := coreStates_has_neighbor hc d
      ⟨hex.choose, hex.choose_spec⟩
  let build : ℕ → FreeGroup (Fin k) → {c : ℕ // c ∈ V} :=
    Nat.rec
      (fun _ => ⟨Y₀ 1, hY₀_mem 1 hP1⟩)
      (fun _ ih w =>
        if hPw : P w then
          ⟨Y₀ w, hY₀_mem w hPw⟩
        else if hnil : w.toWord = [] then
          ⟨Y₀ 1, hY₀_mem 1 hP1⟩
        else
          let u := w.toWord.dropLast
          let d := w.toWord.getLast hnil
          let cp := ih (FreeGroup.mk u)
          let nxt := pickNext cp.1 cp.2 d
          ⟨nxt.1, nxt.2.1⟩)
  let Y : FreeGroup (Fin k) → ℕ := fun w => (build w.norm w).1
  have hY_mem : ∀ w, Y w ∈ V := fun w => (build w.norm w).2
  have hY_eq : ∀ w, P w → Y w = Y₀ w := by
    intro w hPw
    unfold Y
    cases hn : w.norm with
    | zero =>
      have hw1 : w = 1 := FreeGroup.norm_eq_zero.mp hn
      subst hw1
      rfl
    | succ n =>
      dsimp only [build]
      rw [dif_pos hPw]
  have hY_parent_edge : ∀ w d, (w * genDir d).toWord = w.toWord ++ [d] →
      compat d (Y w) (Y (w * genDir d)) = true := by
    intro w d hwd
    set w' := w * genDir d
    have hw'_len : w'.norm = w.norm + 1 := by
      change w'.toWord.length = w.toWord.length + 1
      rw [hwd, List.length_append, List.length_singleton]
    by_cases hPw' : P w'
    · have hPw : P w := hP_pref w d hwd hPw'
      rw [hY_eq w hPw, hY_eq w' hPw']
      exact hY₀_edge w d hwd hPw'
    · have hY'_eq : Y w' = (build (w.norm + 1) w').1 := by
        simp only [Y, hw'_len]
      have hne : w'.toWord ≠ [] := by rw [hwd]; simp
      have hdrop : w'.toWord.dropLast = w.toWord := by
        rw [hwd]
        simp
      have hlast : w'.toWord.getLast hne = d := by
        simp [hwd]
      have hp_eq : FreeGroup.mk w'.toWord.dropLast = w := by
        rw [hdrop, FreeGroup.mk_toWord]
      have hcp : (build w.norm (FreeGroup.mk w'.toWord.dropLast)).1 = Y w := by
        rw [hp_eq]
      rw [hY'_eq]
      dsimp only [build]
      rw [dif_neg hPw', dif_neg hne]
      rw [← hlast, ← hcp]
      exact (pickNext (build w.norm (FreeGroup.mk w'.toWord.dropLast)).1
        (build w.norm (FreeGroup.mk w'.toWord.dropLast)).2 (w'.toWord.getLast hne)).2.2
  refine ⟨Y, ⟨fun w => coreStates_subset_init (Y w) (hY_mem w), fun w d => ?_⟩, hY_eq⟩
  rcases toWord_mul_genDir_cases w d with h1 | h2
  · exact hY_parent_edge w d h1
  · have hback : w = (w * genDir d) * genDir (flipDir d) := (mul_genDir_flipDir w d).symm
    have h2' : ((w * genDir d) * genDir (flipDir d)).toWord =
        (w * genDir d).toWord ++ [flipDir d] := by
      rw [← hback]
      exact h2
    have hed := hY_parent_edge (w * genDir d) (flipDir d) h2'
    rw [← hback, hsymm] at hed
    exact hed

private lemma exists_tiling_iff {k M : ℕ} {valid : ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool}
    (hsymm : ∀ d c₁ c₂, compat (flipDir d) c₂ c₁ = compat d c₁ c₂) :
    (∃ Y : FreeGroup (Fin k) → ℕ, IsValidTreeTiling M valid compat Y) ↔
      coreStates k M valid compat ≠ [] := by
  constructor
  · rintro ⟨Y, hY⟩ hnil
    have h1 := mem_coreStates_of_tiling hY 1
    rw [hnil] at h1
    simp at h1
  · intro hne
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨Y, hY, _⟩ := greedy_tree_extension hsymm (fun w => w = 1) (fun _ => c) rfl
      (fun w d hwd h1 => by
        have hlen : (w * genDir d).toWord.length = 0 := by rw [h1]; rfl
        rw [hwd, List.length_append, List.length_singleton] at hlen
        omega)
      (fun _ _ => hc)
      (fun w d hwd h1 => by
        have hlen : (w * genDir d).toWord.length = 0 := by rw [h1]; rfl
        rw [hwd, List.length_append, List.length_singleton] at hlen
        omega)
    exact ⟨Y, hY⟩

private lemma exists_seeded_tiling_iff {k M : ℕ} {valid : ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool}
    (hsymm : ∀ d c₁ c₂, compat (flipDir d) c₂ c₁ = compat d c₁ c₂)
    (seedPred : ℕ → Bool) :
    (∃ Y : FreeGroup (Fin k) → ℕ, IsValidTreeTiling M valid compat Y ∧ seedPred (Y 1) = true) ↔
      ∃ c ∈ coreStates k M valid compat, seedPred c = true := by
  constructor
  · rintro ⟨Y, hY, hs⟩
    exact ⟨Y 1, mem_coreStates_of_tiling hY 1, hs⟩
  · rintro ⟨c, hc, hs⟩
    obtain ⟨Y, hY, hY1⟩ := greedy_tree_extension hsymm (fun w => w = 1) (fun _ => c) rfl
      (fun w d hwd h1 => by
        have hlen : (w * genDir d).toWord.length = 0 := by rw [h1]; rfl
        rw [hwd, List.length_append, List.length_singleton] at hlen
        omega)
      (fun _ _ => hc)
      (fun w d hwd h1 => by
        have hlen : (w * genDir d).toWord.length = 0 := by rw [h1]; rfl
        rw [hwd, List.length_append, List.length_singleton] at hlen
        omega)
    exact ⟨Y, hY, by rw [hY1 1 rfl]; exact hs⟩

/-! ### Section 6: Directed graph Gamma, reachability, and recurrent tilings -/

private def gammaVerts (k : ℕ) (V : List ℕ) : List (ℕ × (Fin k × Bool)) :=
  V.flatMap fun c => (allDirs k).map fun d => (c, d)

private lemma mem_gammaVerts {k : ℕ} {V : List ℕ} {u : ℕ × (Fin k × Bool)} :
    u ∈ gammaVerts k V ↔ u.1 ∈ V := by
  rcases u with ⟨c, d⟩
  unfold gammaVerts
  simp [List.mem_flatMap, mem_allDirs]

private lemma length_gammaVerts (k : ℕ) (V : List ℕ) :
    (gammaVerts k V).length = V.length * (2 * k) := by
  unfold gammaVerts
  rw [List.length_flatMap]
  have hmap : V.map (fun c => ((allDirs k).map fun d => (c, d)).length) =
      List.replicate V.length (2 * k) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [length_allDirs]
  rw [hmap, List.sum_replicate, smul_eq_mul]

private def gammaEdgeBool {k : ℕ} (compat : Fin k × Bool → ℕ → ℕ → Bool)
    (u v : ℕ × (Fin k × Bool)) : Bool :=
  decide (v.2 ≠ flipDir u.2) && compat v.2 u.1 v.1

private def GammaEdge {k : ℕ} (V : List ℕ) (compat : Fin k × Bool → ℕ → ℕ → Bool)
    (u v : ℕ × (Fin k × Bool)) : Prop :=
  u.1 ∈ V ∧ v.1 ∈ V ∧ v.2 ≠ flipDir u.2 ∧ compat v.2 u.1 v.1 = true

private def stepReach {k : ℕ} (V_Γ : List (ℕ × (Fin k × Bool)))
    (compat : Fin k × Bool → ℕ → ℕ → Bool)
    (S : List (ℕ × (Fin k × Bool))) : List (ℕ × (Fin k × Bool)) :=
  V_Γ.filter fun v => listMemBool S v || S.any fun x => gammaEdgeBool compat x v

private def reachableFrom (k M : ℕ) (V : List ℕ)
    (compat : Fin k × Bool → ℕ → ℕ → Bool)
    (u : ℕ × (Fin k × Bool)) : List (ℕ × (Fin k × Bool)) :=
  let V_Γ := gammaVerts k V
  (stepReach V_Γ compat)^[M * (2 * k)] (V_Γ.filter fun v => decide (v = u))

private lemma mem_stepReach {k : ℕ} {V : List ℕ}
    {compat : Fin k × Bool → ℕ → ℕ → Bool}
    {S : List (ℕ × (Fin k × Bool))} (hS : ∀ x ∈ S, x.1 ∈ V)
    {v : ℕ × (Fin k × Bool)} :
    v ∈ stepReach (gammaVerts k V) compat S ↔
      v ∈ S ∨ ∃ x ∈ S, GammaEdge V compat x v := by
  unfold stepReach
  rw [List.mem_filter, Bool.or_eq_true, listMemBool_eq_true, List.any_eq_true, mem_gammaVerts]
  constructor
  · rintro ⟨hvV, hvS | ⟨x, hxS, hedge⟩⟩
    · exact Or.inl hvS
    · right
      simp only [gammaEdgeBool, Bool.and_eq_true, decide_eq_true_eq] at hedge
      exact ⟨x, hxS, hS x hxS, hvV, hedge.1, hedge.2⟩
  · rintro (hvS | ⟨x, hxS, _, hvV, hne, hcomp⟩)
    · exact ⟨hS v hvS, Or.inl hvS⟩
    · refine ⟨hvV, Or.inr ⟨x, hxS, ?_⟩⟩
      simp [gammaEdgeBool, hne, hcomp]

private lemma mem_reachableFrom_iff {k M : ℕ} {V : List ℕ}
    {compat : Fin k × Bool → ℕ → ℕ → Bool}
    (hVlen : V.length ≤ M)
    {u : ℕ × (Fin k × Bool)} (hu : u.1 ∈ V) (v : ℕ × (Fin k × Bool)) :
    v ∈ reachableFrom k M V compat u ↔
      Relation.ReflTransGen (GammaEdge V compat) u v := by
  let V_Γ := gammaVerts k V
  let S : ℕ → List (ℕ × (Fin k × Bool)) :=
    fun t => (stepReach V_Γ compat)^[t] (V_Γ.filter fun x => decide (x = u))
  have hS_sub : ∀ t, ∀ x ∈ S t, x.1 ∈ V := by
    intro t
    induction t with
    | zero =>
      intro x hx
      exact mem_gammaVerts.mp (List.mem_of_mem_filter hx)
    | succ t _ =>
      intro x hx
      rw [show S (t + 1) = stepReach V_Γ compat (S t) from Function.iterate_succ_apply' _ _ _] at hx
      exact mem_gammaVerts.mp (List.mem_of_mem_filter hx)
  have hS_mono : ∀ t, ∀ x ∈ S t, x ∈ S (t + 1) := by
    intro t x hx
    rw [show S (t + 1) = stepReach V_Γ compat (S t) from Function.iterate_succ_apply' _ _ _]
    exact (mem_stepReach (hS_sub t)).mpr (Or.inl hx)
  have hS_sound : ∀ t, ∀ x ∈ S t, Relation.ReflTransGen (GammaEdge V compat) u x := by
    intro t
    induction t with
    | zero =>
      intro x hx
      have hx' : x = u := by
        simpa [S, List.mem_filter] using (List.mem_filter.mp hx).2
      subst hx'
      exact Relation.ReflTransGen.refl
    | succ t ih =>
      intro x hx
      rw [show S (t + 1) = stepReach V_Γ compat (S t) from Function.iterate_succ_apply' _ _ _] at hx
      rcases (mem_stepReach (hS_sub t)).mp hx with hxS | ⟨y, hyS, hyx⟩
      · exact ih x hxS
      · exact (ih y hyS).tail hyx
  have hS_finset_sub : ∀ t, (S t).toFinset ⊆ V_Γ.toFinset := by
    intro t x hx
    rw [List.mem_toFinset] at hx ⊢
    exact mem_gammaVerts.mpr (hS_sub t x hx)
  have hS_finset_mono : ∀ t, (S t).toFinset ⊆ (S (t + 1)).toFinset := by
    intro t x hx
    rw [List.mem_toFinset] at hx ⊢
    exact hS_mono t x hx
  have hS_finset_eq_of_eq : ∀ t, (S (t + 1)).toFinset = (S t).toFinset →
      ∀ n, t ≤ n → (S n).toFinset = (S t).toFinset := by
    intro t heq n hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction r with
    | zero => simp
    | succ r ih =>
      have hprev : (S (t + r)).toFinset = (S t).toFinset := ih (Nat.le_add_right t r)
      ext x
      rw [← hprev, List.mem_toFinset, List.mem_toFinset, ← Nat.add_assoc]
      rw [show S (t + r + 1) = stepReach V_Γ compat (S (t + r)) from
        Function.iterate_succ_apply' _ _ _]
      rw [mem_stepReach (hS_sub (t + r))]
      constructor
      · rintro (hx | ⟨y, hy, hyx⟩)
        · exact hx
        · have hy_t : y ∈ S t := by
            rw [← List.mem_toFinset, ← hprev, List.mem_toFinset]
            exact hy
          have hx_t1 : x ∈ S (t + 1) := by
            rw [show S (t + 1) = stepReach V_Γ compat (S t) from
              Function.iterate_succ_apply' _ _ _]
            exact (mem_stepReach (hS_sub t)).mpr (Or.inr ⟨y, hy_t, hyx⟩)
          have hx_t : x ∈ S t := by
            rw [← List.mem_toFinset, ← heq, List.mem_toFinset]
            exact hx_t1
          rw [← List.mem_toFinset, hprev, List.mem_toFinset]
          exact hx_t
      · exact Or.inl
  have hfix : (S (M * (2 * k) + 1)).toFinset = (S (M * (2 * k))).toFinset := by
    by_contra hne
    have hstrict : ∀ t ≤ M * (2 * k), (S t).toFinset.card < (S (t + 1)).toFinset.card := by
      intro t ht
      have hne_t : (S (t + 1)).toFinset ≠ (S t).toFinset := by
        intro heq
        have h1 := hS_finset_eq_of_eq t heq (M * (2 * k)) ht
        have h2 := hS_finset_eq_of_eq t heq (M * (2 * k) + 1) (Nat.le_succ_of_le ht)
        exact hne (h2.trans h1.symm)
      exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hS_finset_mono t, hne_t.symm⟩)
    have hgrow : ∀ t ≤ M * (2 * k) + 1, (S 0).toFinset.card + t ≤ (S t).toFinset.card := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have htM : t ≤ M * (2 * k) := Nat.le_of_succ_le_succ ht
        have hlt := hstrict t htM
        have hprev := ih (Nat.le_succ_of_le htM)
        omega
    have hu0 : u ∈ (S 0).toFinset := by
      rw [List.mem_toFinset]
      exact List.mem_filter.mpr ⟨mem_gammaVerts.mpr hu, by simp⟩
    have hcard0 : 1 ≤ (S 0).toFinset.card := Finset.one_le_card.mpr ⟨u, hu0⟩
    have hbound : (S (M * (2 * k) + 1)).toFinset.card ≤ M * (2 * k) := by
      calc
        (S (M * (2 * k) + 1)).toFinset.card ≤ V_Γ.toFinset.card :=
          Finset.card_le_card (hS_finset_sub _)
        _ ≤ V_Γ.length := List.toFinset_card_le V_Γ
        _ = V.length * (2 * k) := length_gammaVerts k V
        _ ≤ M * (2 * k) := Nat.mul_le_mul_right (2 * k) hVlen
    have hbad := hgrow (M * (2 * k) + 1) le_rfl
    omega
  constructor
  · exact hS_sound (M * (2 * k)) v
  · intro hreach
    have hu_in : u ∈ S (M * (2 * k)) := by
      have hu0 : u ∈ (S 0).toFinset := by
        rw [List.mem_toFinset]
        exact List.mem_filter.mpr ⟨mem_gammaVerts.mpr hu, by simp⟩
      have hsub : ∀ t, (S 0).toFinset ⊆ (S t).toFinset := by
        intro t
        induction t with
        | zero => exact Finset.Subset.rfl
        | succ t ih => exact ih.trans (hS_finset_mono t)
      exact List.mem_toFinset.mp (hsub (M * (2 * k)) hu0)
    induction hreach with
    | refl => exact hu_in
    | @tail b c _ hbc ih =>
      have hc1 : c ∈ S (M * (2 * k) + 1) := by
        rw [show S (M * (2 * k) + 1) = stepReach V_Γ compat (S (M * (2 * k))) from
          Function.iterate_succ_apply' _ _ _]
        exact (mem_stepReach (hS_sub (M * (2 * k)))).mpr (Or.inr ⟨b, ih, hbc⟩)
      change c ∈ S (M * (2 * k))
      rw [← List.mem_toFinset, ← hfix, List.mem_toFinset]
      exact hc1

private def hasRecurrentWitness (k M : ℕ) (V : List ℕ)
    (compat : Fin k × Bool → ℕ → ℕ → Bool) (target : ℕ → Bool) : Bool :=
  let V_Γ := gammaVerts k V
  let cond1 := V_Γ.any fun u =>
    target u.1 &&
    V_Γ.any fun u' =>
      gammaEdgeBool compat u u' && listMemBool (reachableFrom k M V compat u') u
  let cond2 := V_Γ.any fun u =>
    V_Γ.any fun u' =>
      gammaEdgeBool compat u u' && listMemBool (reachableFrom k M V compat u') u &&
      V_Γ.any fun u'' =>
        gammaEdgeBool compat u u'' && decide (u''.2 ≠ u'.2) &&
        (reachableFrom k M V compat u'').any fun w => target w.1
  cond1 || cond2

private lemma exists_path_of_reflTransGen {k : ℕ} {V : List ℕ}
    {compat : Fin k × Bool → ℕ → ℕ → Bool} {u v : ℕ × (Fin k × Bool)}
    (h : Relation.ReflTransGen (GammaEdge V compat) u v) :
    ∃ (L : List (ℕ × (Fin k × Bool))) (hlen : 0 < L.length),
      L[0] = u ∧ L[L.length - 1] = v ∧
      ∀ i (hi : i + 1 < L.length), GammaEdge V compat L[i] L[i + 1] := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[v], by simp, rfl, rfl, fun i hi => by simp at hi⟩
  | @head a b hab _ ih =>
    rcases ih with ⟨L, hlen, h0, hlast, hedges⟩
    refine ⟨a :: L, by simp, rfl, ?_, ?_⟩
    · simp only [List.length_cons, Nat.add_sub_cancel]
      cases L with
      | nil => simp at hlen
      | cons x xs =>
        simp only [List.length_cons, Nat.add_sub_cancel] at hlast
        simpa using hlast
    · intro i hi
      cases i with
      | zero =>
        simpa [h0] using hab
      | succ j =>
        exact hedges j (by simpa using hi)

private lemma exists_periodic_cycle {k : ℕ} {V : List ℕ}
    {compat : Fin k × Bool → ℕ → ℕ → Bool} {u u' : ℕ × (Fin k × Bool)}
    (huu' : GammaEdge V compat u u')
    (hreach : Relation.ReflTransGen (GammaEdge V compat) u' u) :
    ∃ (p : ℕ) (_ : 0 < p) (cyc : ℕ → ℕ × (Fin k × Bool)),
      cyc 0 = u ∧ cyc 1 = u' ∧
      (∀ t, cyc (t + p) = cyc t) ∧
      (∀ t, GammaEdge V compat (cyc t) (cyc (t + 1))) := by
  obtain ⟨L, hlen, h0, hlast, hedges⟩ := exists_path_of_reflTransGen hreach
  let p := L.length
  let C := u :: L
  have hC_len : C.length = p + 1 := by simp [C, p]
  have hC0 : C[0]'(by omega) = u := rfl
  have hC1 : C[1]'(by omega) = u' := by simpa [C] using h0
  have hCp : C[p]'(by omega) = u := by
    have hp1 : p - 1 < L.length := by omega
    have hp_eq : p = (p - 1) + 1 := by omega
    have hidx : C[(p - 1) + 1]'(by omega) = L[p - 1]'hp1 := rfl
    have hidx' : C[p]'(by omega) = L[p - 1]'hp1 := by
      simpa [← hp_eq] using hidx
    rw [hidx']
    exact hlast
  have hC_edge : ∀ i (hi : i < p), GammaEdge V compat (C[i]'(by omega)) (C[i + 1]'(by omega)) := by
    intro i hi
    cases i with
    | zero =>
      rw [hC0, hC1]
      exact huu'
    | succ j =>
      exact hedges j (by omega)
  let cyc : ℕ → ℕ × (Fin k × Bool) := fun t => C[t % p]'(by
    have hp_pos : 0 < p := hlen
    have := Nat.mod_lt t hp_pos
    omega)
  refine ⟨p, hlen, cyc, ?_, ?_, ?_, ?_⟩
  · simp [cyc, hC0]
  · by_cases hp1 : p = 1
    · have hu_eq : u' = u := by
        have hlen1 : L.length = 1 := hp1
        have h0' : L[0]'(by omega) = u' := h0
        have hl' : L[0]'(by omega) = u := by simpa [hlen1] using hlast
        exact h0'.symm.trans hl'
      simp [cyc, hp1, hC0, hu_eq]
    · have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      simp [cyc, h1p, hC1]
  · intro t
    simp [cyc, Nat.add_mod_right]
  · intro t
    dsimp only [cyc]
    set r := t % p
    have hr : r < p := Nat.mod_lt t hlen
    by_cases hlt : r + 1 < p
    · have hmod : (t + 1) % p = r + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mod_eq_of_lt hlt]
      simpa [hmod] using hC_edge r hr
    · have heq : r + 1 = p := by omega
      have hmod : (t + 1) % p = 0 := by
        by_cases hp1 : p = 1
        · simp [hp1, Nat.mod_one]
        · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
          change (r + 1) % p = 0
          rw [heq, Nat.mod_self]
      have hed := hC_edge r hr
      have hCp' : C[r + 1]'(by omega) = C[0]'(by omega) := by
        simp [heq, hCp, hC0]
      simpa [hmod, hCp'] using hed

private lemma cyc_mul_period {α : Type*} {p : ℕ} {cyc : ℕ → α}
    (hper : ∀ t, cyc (t + p) = cyc t) (m r : ℕ) :
    cyc (m * p + r) = cyc r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_right_comm, hper, ih]

private lemma recurrent_of_cond1 {k M : ℕ} {valid : ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool}
    (hsymm : ∀ d c₁ c₂, compat (flipDir d) c₂ c₁ = compat d c₁ c₂)
    {target : ℕ → Bool} {u u' : ℕ × (Fin k × Bool)}
    (htarg : target u.1 = true)
    (huu' : GammaEdge (coreStates k M valid compat) compat u u')
    (hreach : Relation.ReflTransGen (GammaEdge (coreStates k M valid compat) compat) u' u) :
    ∃ Y : FreeGroup (Fin k) → ℕ,
      IsValidTreeTiling M valid compat Y ∧
      {w : FreeGroup (Fin k) | target (Y w) = true}.Infinite := by
  classical
  let V := coreStates k M valid compat
  obtain ⟨p, hp, cyc, hcyc0, _, hper, hedge⟩ := exists_periodic_cycle huu' hreach
  let spineWord : ℕ → List (Fin k × Bool) :=
    fun t => List.ofFn fun i : Fin t => (cyc (i.val + 1)).2
  have hspine_len : ∀ t, (spineWord t).length = t := fun t => by simp [spineWord]
  have hspine_red : ∀ t, FreeGroup.IsReduced (spineWord t) := by
    intro t
    refine isReduced_of_forall_adj (spineWord t) ?_
    intro i hi
    simp only [spineWord, List.length_ofFn] at hi
    simp only [spineWord, List.getElem_ofFn]
    exact (hedge (i + 1)).2.2.1
  have hspine_succ : ∀ t, spineWord (t + 1) = spineWord t ++ [(cyc (t + 1)).2] :=
    fun t => list_ofFn_succ_eq_append (fun i => (cyc (i + 1)).2) t
  let P : FreeGroup (Fin k) → Prop := fun w => ∃ t, w.toWord = spineWord t
  let Y₀ : FreeGroup (Fin k) → ℕ :=
    fun w => if h : P w then (cyc h.choose).1 else 0
  have hspine_inj : ∀ t₁ t₂, spineWord t₁ = spineWord t₂ → t₁ = t₂ := by
    intro t₁ t₂ heq
    have := congr_arg List.length heq
    simpa [hspine_len] using this
  have hY₀_spine : ∀ t, Y₀ (FreeGroup.mk (spineWord t)) = (cyc t).1 := by
    intro t
    have hP : P (FreeGroup.mk (spineWord t)) := ⟨t, toWord_mk_of_isReduced (hspine_red t)⟩
    dsimp only [Y₀]
    rw [dif_pos hP]
    have hch : hP.choose = t := hspine_inj _ _ (hP.choose_spec.symm.trans
      (toWord_mk_of_isReduced (hspine_red t)))
    rw [hch]
  have hP1 : P 1 := ⟨0, by simp [spineWord]⟩
  have hP_pref : ∀ w d, (w * genDir d).toWord = w.toWord ++ [d] → P (w * genDir d) → P w := by
    intro w d hwd ⟨t, ht⟩
    cases t with
    | zero =>
      have := congr_arg List.length (hwd.symm.trans ht)
      simp [spineWord] at this
    | succ t =>
      have heq : w.toWord ++ [d] = spineWord t ++ [(cyc (t + 1)).2] := by
        rw [← hwd, ht, hspine_succ]
      exact ⟨t, (List.append_inj_left' heq rfl)⟩
  have hY₀_mem : ∀ w, P w → Y₀ w ∈ V := by
    intro w hPw
    dsimp only [Y₀]
    rw [dif_pos hPw]
    exact (hedge hPw.choose).1
  have hY₀_edge : ∀ w d, (w * genDir d).toWord = w.toWord ++ [d] → P (w * genDir d) →
      compat d (Y₀ w) (Y₀ (w * genDir d)) = true := by
    intro w d hwd hPw'
    rcases hPw' with ⟨t, ht⟩
    cases t with
    | zero =>
      have := congr_arg List.length (hwd.symm.trans ht)
      simp [spineWord] at this
    | succ t =>
      have heq : w.toWord ++ [d] = spineWord t ++ [(cyc (t + 1)).2] := by
        rw [← hwd, ht, hspine_succ]
      have hw : w.toWord = spineWord t := List.append_inj_left' heq rfl
      have hd : d = (cyc (t + 1)).2 := by
        have hright := List.append_inj_right' heq rfl
        simpa using hright
      have hw_mk : w = FreeGroup.mk (spineWord t) := by
        rw [← hw, FreeGroup.mk_toWord]
      have hw'_mk : w * genDir d = FreeGroup.mk (spineWord (t + 1)) := by
        rw [← ht, FreeGroup.mk_toWord]
      rw [hw'_mk, hw_mk, hY₀_spine t, hY₀_spine (t + 1), hd]
      exact (hedge t).2.2.2
  obtain ⟨Y, hY, hY_eq⟩ := greedy_tree_extension hsymm P Y₀ hP1 hP_pref hY₀_mem hY₀_edge
  refine ⟨Y, hY, ?_⟩
  let f : ℕ → FreeGroup (Fin k) := fun m => FreeGroup.mk (spineWord (m * p))
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ heq
    have hword : spineWord (m₁ * p) = spineWord (m₂ * p) := by
      have := congr_arg FreeGroup.toWord heq
      rwa [toWord_mk_of_isReduced (hspine_red _), toWord_mk_of_isReduced (hspine_red _)] at this
    have hmul : m₁ * p = m₂ * p := hspine_inj _ _ hword
    exact Nat.eq_of_mul_eq_mul_right hp hmul
  have hf_mem : ∀ m, f m ∈ {w : FreeGroup (Fin k) | target (Y w) = true} := by
    intro m
    have hPf : P (f m) := ⟨m * p, toWord_mk_of_isReduced (hspine_red (m * p))⟩
    change target (Y (f m)) = true
    rw [hY_eq (f m) hPf, hY₀_spine (m * p)]
    have hcycm : cyc (m * p) = u := by
      simpa [hcyc0] using cyc_mul_period hper m 0
    rw [hcycm]
    exact htarg
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

private lemma recurrent_of_cond2 {k M : ℕ} {valid : ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool}
    (hsymm : ∀ d c₁ c₂, compat (flipDir d) c₂ c₁ = compat d c₁ c₂)
    {target : ℕ → Bool} {u u' u'' w_end : ℕ × (Fin k × Bool)}
    (huu' : GammaEdge (coreStates k M valid compat) compat u u')
    (hreach : Relation.ReflTransGen (GammaEdge (coreStates k M valid compat) compat) u' u)
    (huu'' : GammaEdge (coreStates k M valid compat) compat u u'')
    (hne_dir : u''.2 ≠ u'.2)
    (hreach'' : Relation.ReflTransGen (GammaEdge (coreStates k M valid compat) compat) u'' w_end)
    (htarg : target w_end.1 = true) :
    ∃ Y : FreeGroup (Fin k) → ℕ,
      IsValidTreeTiling M valid compat Y ∧
      {w : FreeGroup (Fin k) | target (Y w) = true}.Infinite := by
  classical
  let V := coreStates k M valid compat
  obtain ⟨p, hp, cyc, hcyc0, hcyc1, hper, hedge⟩ := exists_periodic_cycle huu' hreach
  obtain ⟨L₂, hq, hL₂0, hL₂last, hL₂edges⟩ := exists_path_of_reflTransGen hreach''
  let q := L₂.length
  let Q := u :: L₂
  have hQ0 : Q[0]'(by simp [Q]) = u := rfl
  have hQ1 : Q[1]'(by simp [Q]; omega) = u'' := by simpa [Q] using hL₂0
  have hQq : Q[q]'(by simp [Q, q]) = w_end := by
    have hq_eq : q = (q - 1) + 1 := by omega
    have hidx : Q[(q - 1) + 1]'(by simp [Q, q]; omega) = L₂[q - 1]'(by omega) := rfl
    have hidx' : Q[q]'(by simp [Q, q]) = L₂[q - 1]'(by omega) := by
      simpa [← hq_eq] using hidx
    rw [hidx']
    exact hL₂last
  have hQ_edge : ∀ i (hi : i < q),
      GammaEdge V compat (Q[i]'(by simp [Q]; omega)) (Q[i + 1]'(by simp [Q]; omega)) := by
    intro i hi
    cases i with
    | zero =>
      rw [hQ0, hQ1]
      exact huu''
    | succ j =>
      exact hL₂edges j (by omega)
  let qAt : ℕ → ℕ × (Fin k × Bool) := fun i =>
    if hi : i ≤ q then Q[i]'(by simp [Q]; omega) else u
  have hqAt0 : qAt 0 = u := by simp [qAt, hQ0]
  have hqAt1 : qAt 1 = u'' := by
    have : 1 ≤ q := hq
    simp [qAt, this, hQ1]
  have hqAtq : qAt q = w_end := by simp [qAt, hQq]
  have hqAt_edge : ∀ i, i < q → GammaEdge V compat (qAt i) (qAt (i + 1)) := by
    intro i hi
    have h1 : i ≤ q := le_of_lt hi
    have h2 : i + 1 ≤ q := hi
    simp only [qAt, h1, h2, dite_true]
    exact hQ_edge i hi
  let spineWord : ℕ → List (Fin k × Bool) :=
    fun t => List.ofFn fun i : Fin t => (cyc (i.val + 1)).2
  let toothWord : ℕ → ℕ → List (Fin k × Bool) :=
    fun m j => spineWord ((m + 1) * p) ++ List.ofFn fun i : Fin (j + 1) => (qAt (i.val + 1)).2
  have hspine_len : ∀ t, (spineWord t).length = t := fun t => by simp [spineWord]
  have htooth_len : ∀ m j, (toothWord m j).length = (m + 1) * p + (j + 1) :=
    fun m j => by simp [toothWord, spineWord]
  have hspine_red : ∀ t, FreeGroup.IsReduced (spineWord t) := by
    intro t
    refine isReduced_of_forall_adj (spineWord t) ?_
    intro i hi
    simp only [spineWord, List.length_ofFn] at hi
    simp only [spineWord, List.getElem_ofFn]
    exact (hedge (i + 1)).2.2.1
  have hspine_succ : ∀ t, spineWord (t + 1) = spineWord t ++ [(cyc (t + 1)).2] :=
    fun t => list_ofFn_succ_eq_append (fun i => (cyc (i + 1)).2) t
  have htooth_red : ∀ m j, j < q → FreeGroup.IsReduced (toothWord m j) := by
    intro m j hj
    refine isReduced_of_forall_adj (toothWord m j) ?_
    intro i hi
    rw [htooth_len] at hi
    set K := (m + 1) * p
    have hKpos : 0 < K := Nat.mul_pos (Nat.succ_pos m) hp
    by_cases hlt : i + 1 < K
    · have hiK : i < K := by omega
      have h1 : (toothWord m j)[i]'(by rw [htooth_len]; omega) = (cyc (i + 1)).2 := by
        dsimp only [toothWord]
        rw [List.getElem_append_left (by rw [hspine_len]; exact hiK)]
        simp only [spineWord, List.getElem_ofFn]
      have h2 : (toothWord m j)[i + 1]'(by rw [htooth_len]; omega) = (cyc (i + 2)).2 := by
        dsimp only [toothWord]
        rw [List.getElem_append_left (by rw [hspine_len]; exact hlt)]
        simp only [spineWord, List.getElem_ofFn]
      rw [h1, h2]
      exact (hedge (i + 1)).2.2.1
    · by_cases heq : i + 1 = K
      · have hiK : i < K := by omega
        have h1 : (toothWord m j)[i]'(by rw [htooth_len]; omega) = u.2 := by
          have hs : (toothWord m j)[i]'(by rw [htooth_len]; omega) = (cyc K).2 := by
            dsimp only [toothWord]
            rw [List.getElem_append_left (by rw [hspine_len]; exact hiK)]
            simp only [spineWord, List.getElem_ofFn, heq]
          rw [hs]
          have hcycK : cyc K = u := by
            simpa [K, hcyc0] using cyc_mul_period hper (m + 1) 0
          rw [hcycK]
        have h2 : (toothWord m j)[i + 1]'(by rw [htooth_len]; omega) = u''.2 := by
          dsimp only [toothWord]
          rw [List.getElem_append_right (by rw [hspine_len]; omega)]
          simp only [hspine_len, List.getElem_ofFn, heq, K, Nat.sub_self, zero_add, hqAt1]
        rw [h1, h2]
        exact huu''.2.2.1
      · have hge : K ≤ i := by omega
        have h1 : (toothWord m j)[i]'(by rw [htooth_len]; omega) = (qAt (i - K + 1)).2 := by
          dsimp only [toothWord]
          rw [List.getElem_append_right (by rw [hspine_len]; exact hge)]
          simp only [hspine_len, List.getElem_ofFn, K]
        have h2 : (toothWord m j)[i + 1]'(by rw [htooth_len]; omega) = (qAt (i - K + 2)).2 := by
          dsimp only [toothWord]
          rw [List.getElem_append_right (by rw [hspine_len]; omega)]
          simp only [hspine_len, List.getElem_ofFn]
          congr 2
          omega
        rw [h1, h2]
        exact (hqAt_edge (i - K + 1) (by omega)).2.2.1
  have hspine_inj : ∀ t₁ t₂, spineWord t₁ = spineWord t₂ → t₁ = t₂ := by
    intro t₁ t₂ heq
    have := congr_arg List.length heq
    simpa [hspine_len] using this
  have hspine_ne_tooth : ∀ t m j, spineWord t ≠ toothWord m j := by
    intro t m j heq
    set K := (m + 1) * p
    have hlen : t = K + (j + 1) := by
      have := congr_arg List.length heq
      simpa [hspine_len, htooth_len, K] using this
    have hKlt : K < t := by omega
    have hget := congr_arg (fun L : List (Fin k × Bool) => L[K]?) heq
    have hlhs : (spineWord t)[K]? = some u'.2 := by
      rw [List.getElem?_eq_getElem (by rw [hspine_len]; exact hKlt)]
      simp only [spineWord, List.getElem_ofFn, Option.some.injEq]
      have hcycK1 : cyc (K + 1) = u' := by
        simpa [K, hcyc1] using cyc_mul_period hper (m + 1) 1
      rw [hcycK1]
    have hrhs : (toothWord m j)[K]? = some u''.2 := by
      rw [List.getElem?_eq_getElem (by rw [htooth_len]; omega)]
      simp [toothWord, List.getElem_append_right, hspine_len, K, hqAt1]
    rw [hlhs, hrhs] at hget
    exact hne_dir (Option.some.inj hget).symm
  have htooth_inj : ∀ m₁ j₁ m₂ j₂, toothWord m₁ j₁ = toothWord m₂ j₂ → m₁ = m₂ ∧ j₁ = j₂ := by
    intro m₁ j₁ m₂ j₂ heq
    have hm_eq : m₁ = m₂ := by
      by_contra hne
      wlog hlt : m₁ < m₂ generalizing m₁ j₁ m₂ j₂
      · exact this m₂ j₂ m₁ j₁ heq.symm (Ne.symm hne) (by omega)
      set K₁ := (m₁ + 1) * p
      set K₂ := (m₂ + 1) * p
      have hKlt : K₁ < K₂ := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hlt) hp
      have hget := congr_arg (fun L : List (Fin k × Bool) => L[K₁]?) heq
      have hlhs : (toothWord m₁ j₁)[K₁]? = some u''.2 := by
        rw [List.getElem?_eq_getElem (by rw [htooth_len]; omega)]
        simp [toothWord, List.getElem_append_right, hspine_len, K₁, hqAt1]
      have hrhs : (toothWord m₂ j₂)[K₁]? = some u'.2 := by
        rw [List.getElem?_eq_getElem (by rw [htooth_len]; omega)]
        simp only [toothWord, List.getElem_append_left, hspine_len, K₁, K₂, hKlt, spineWord,
          List.getElem_ofFn, Option.some.injEq]
        have hcycK1 : cyc (K₁ + 1) = u' := by
          simpa [K₁, hcyc1] using cyc_mul_period hper (m₁ + 1) 1
        rw [hcycK1]
      rw [hlhs, hrhs] at hget
      exact hne_dir (Option.some.inj hget)
    subst hm_eq
    have hlen := congr_arg List.length heq
    simp only [htooth_len] at hlen
    exact ⟨rfl, by omega⟩
  have htooth_zero : ∀ m, toothWord m 0 = spineWord ((m + 1) * p) ++ [(qAt 1).2] := by
    intro m
    simp [toothWord]
  have htooth_succ : ∀ m j, toothWord m (j + 1) = toothWord m j ++ [(qAt (j + 2)).2] := by
    intro m j
    unfold toothWord
    rw [List.append_assoc]
    congr 1
    exact list_ofFn_succ_eq_append (fun i => (qAt (i + 1)).2) (j + 1)
  let P : FreeGroup (Fin k) → Prop :=
    fun w => (∃ t, w.toWord = spineWord t) ∨ (∃ m, ∃ j < q, w.toWord = toothWord m j)
  let Y₀ : FreeGroup (Fin k) → ℕ := fun w =>
    if h : ∃ t, w.toWord = spineWord t then (cyc h.choose).1
    else if h' : ∃ m, ∃ j < q, w.toWord = toothWord m j then
      (qAt (h'.choose_spec.choose + 1)).1
    else 0
  have hY₀_spine : ∀ t, Y₀ (FreeGroup.mk (spineWord t)) = (cyc t).1 := by
    intro t
    have h1 : ∃ s, (FreeGroup.mk (spineWord t)).toWord = spineWord s :=
      ⟨t, toWord_mk_of_isReduced (hspine_red t)⟩
    dsimp only [Y₀]
    rw [dif_pos h1]
    have hch : h1.choose = t := hspine_inj _ _ (h1.choose_spec.symm.trans
      (toWord_mk_of_isReduced (hspine_red t)))
    rw [hch]
  have hY₀_tooth : ∀ m j, (hj : j < q) →
      Y₀ (FreeGroup.mk (toothWord m j)) = (qAt (j + 1)).1 := by
    intro m j hj
    have htw : (FreeGroup.mk (toothWord m j)).toWord = toothWord m j :=
      toWord_mk_of_isReduced (htooth_red m j hj)
    have hnot : ¬ ∃ t, (FreeGroup.mk (toothWord m j)).toWord = spineWord t := by
      rintro ⟨t, ht⟩
      exact hspine_ne_tooth t m j (ht.symm.trans htw)
    have h2 : ∃ m', ∃ j' < q, (FreeGroup.mk (toothWord m j)).toWord = toothWord m' j' :=
      ⟨m, j, hj, htw⟩
    dsimp only [Y₀]
    rw [dif_neg hnot, dif_pos h2]
    have heq := htooth_inj h2.choose h2.choose_spec.choose m j
      (h2.choose_spec.choose_spec.2.symm.trans htw)
    rw [heq.2]
  have hP1 : P 1 := Or.inl ⟨0, by simp [spineWord]⟩
  have hP_pref : ∀ w d, (w * genDir d).toWord = w.toWord ++ [d] → P (w * genDir d) → P w := by
    intro w d hwd hPw'
    rcases hPw' with ⟨t, ht⟩ | ⟨m, j, hj, ht⟩
    · cases t with
      | zero =>
        have := congr_arg List.length (hwd.symm.trans ht)
        simp [spineWord] at this
      | succ t =>
        have heq : w.toWord ++ [d] = spineWord t ++ [(cyc (t + 1)).2] := by
          rw [← hwd, ht, hspine_succ]
        exact Or.inl ⟨t, List.append_inj_left' heq rfl⟩
    · cases j with
      | zero =>
        have heq : w.toWord ++ [d] = spineWord ((m + 1) * p) ++ [(qAt 1).2] := by
          rw [← hwd, ht, htooth_zero]
        exact Or.inl ⟨(m + 1) * p, List.append_inj_left' heq rfl⟩
      | succ j =>
        have heq : w.toWord ++ [d] = toothWord m j ++ [(qAt (j + 2)).2] := by
          rw [← hwd, ht, htooth_succ]
        exact Or.inr ⟨m, j, by omega, List.append_inj_left' heq rfl⟩
  have hY₀_mem : ∀ w, P w → Y₀ w ∈ V := by
    intro w hPw
    rcases hPw with ⟨t, ht⟩ | ⟨m, j, hj, ht⟩
    · have hw : w = FreeGroup.mk (spineWord t) := by rw [← ht, FreeGroup.mk_toWord]
      rw [hw, hY₀_spine t]
      exact (hedge t).1
    · have hw : w = FreeGroup.mk (toothWord m j) := by rw [← ht, FreeGroup.mk_toWord]
      rw [hw, hY₀_tooth m j hj]
      exact (hqAt_edge j hj).2.1
  have hY₀_edge : ∀ w d, (w * genDir d).toWord = w.toWord ++ [d] → P (w * genDir d) →
      compat d (Y₀ w) (Y₀ (w * genDir d)) = true := by
    intro w d hwd hPw'
    rcases hPw' with ⟨t, ht⟩ | ⟨m, j, hj, ht⟩
    · cases t with
      | zero =>
        have := congr_arg List.length (hwd.symm.trans ht)
        simp [spineWord] at this
      | succ t =>
        have heq : w.toWord ++ [d] = spineWord t ++ [(cyc (t + 1)).2] := by
          rw [← hwd, ht, hspine_succ]
        have hw : w = FreeGroup.mk (spineWord t) := by
          rw [← List.append_inj_left' heq rfl, FreeGroup.mk_toWord]
        have hw' : w * genDir d = FreeGroup.mk (spineWord (t + 1)) := by
          rw [← ht, FreeGroup.mk_toWord]
        have hd : d = (cyc (t + 1)).2 := by
          simpa using List.append_inj_right' heq rfl
        rw [hw', hw, hY₀_spine t, hY₀_spine (t + 1), hd]
        exact (hedge t).2.2.2
    · cases j with
      | zero =>
        have heq : w.toWord ++ [d] = spineWord ((m + 1) * p) ++ [(qAt 1).2] := by
          rw [← hwd, ht, htooth_zero]
        have hw : w = FreeGroup.mk (spineWord ((m + 1) * p)) := by
          rw [← List.append_inj_left' heq rfl, FreeGroup.mk_toWord]
        have hw' : w * genDir d = FreeGroup.mk (toothWord m 0) := by
          rw [← ht, FreeGroup.mk_toWord]
        have hd : d = (qAt 1).2 := by
          simpa using List.append_inj_right' heq rfl
        rw [hw', hw, hY₀_spine ((m + 1) * p), hY₀_tooth m 0 hj, hd]
        have hcycK : cyc ((m + 1) * p) = qAt 0 := by
          rw [hqAt0]
          simpa [hcyc0] using cyc_mul_period hper (m + 1) 0
        rw [hcycK]
        exact (hqAt_edge 0 hj).2.2.2
      | succ j =>
        have heq : w.toWord ++ [d] = toothWord m j ++ [(qAt (j + 2)).2] := by
          rw [← hwd, ht, htooth_succ]
        have hw : w = FreeGroup.mk (toothWord m j) := by
          rw [← List.append_inj_left' heq rfl, FreeGroup.mk_toWord]
        have hw' : w * genDir d = FreeGroup.mk (toothWord m (j + 1)) := by
          rw [← ht, FreeGroup.mk_toWord]
        have hd : d = (qAt (j + 2)).2 := by
          simpa using List.append_inj_right' heq rfl
        rw [hw', hw, hY₀_tooth m j (by omega), hY₀_tooth m (j + 1) hj, hd]
        exact (hqAt_edge (j + 1) hj).2.2.2
  obtain ⟨Y, hY, hY_eq⟩ := greedy_tree_extension hsymm P Y₀ hP1 hP_pref hY₀_mem hY₀_edge
  refine ⟨Y, hY, ?_⟩
  let f : ℕ → FreeGroup (Fin k) := fun m => FreeGroup.mk (toothWord m (q - 1))
  have hq1 : q - 1 < q := by omega
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ heq
    have hword : toothWord m₁ (q - 1) = toothWord m₂ (q - 1) := by
      have := congr_arg FreeGroup.toWord heq
      rwa [toWord_mk_of_isReduced (htooth_red m₁ (q - 1) hq1),
        toWord_mk_of_isReduced (htooth_red m₂ (q - 1) hq1)] at this
    exact (htooth_inj _ _ _ _ hword).1
  have hf_mem : ∀ m, f m ∈ {w : FreeGroup (Fin k) | target (Y w) = true} := by
    intro m
    have hPf : P (f m) :=
      Or.inr ⟨m, q - 1, hq1, toWord_mk_of_isReduced (htooth_red m (q - 1) hq1)⟩
    change target (Y (f m)) = true
    rw [hY_eq (f m) hPf, hY₀_tooth m (q - 1) hq1, show q - 1 + 1 = q by omega, hqAtq]
    exact htarg
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

private lemma gammaPath_along_suffix {k M : ℕ} {valid : ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool} {Y : FreeGroup (Fin k) → ℕ}
    (hY : IsValidTreeTiling M valid compat Y)
    (w : FreeGroup (Fin k)) (d₀ : Fin k × Bool) (suf : List (Fin k × Bool))
    (hlast : ∃ u, w.toWord = u ++ [d₀])
    (hred : FreeGroup.IsReduced (w.toWord ++ suf)) :
    ∀ (d_last : Fin k × Bool),
      (w.toWord ++ suf).getLast (by
        rcases hlast with ⟨u, hu⟩
        rw [hu]
        simp) = d_last →
      Relation.ReflTransGen (GammaEdge (coreStates k M valid compat) compat)
        (Y w, d₀) (Y (w * FreeGroup.mk suf), d_last) := by
  induction suf generalizing w d₀ with
  | nil =>
    intro d_last hdl
    rcases hlast with ⟨u, hu⟩
    have hd : d₀ = d_last := by
      simpa [hu] using hdl
    subst hd
    have hmk : w * FreeGroup.mk [] = w := by
      rw [← FreeGroup.one_eq_mk, mul_one]
    rw [hmk]
  | cons d rest ih =>
    intro d_last hdl
    rcases hlast with ⟨u, hu⟩
    have hred_d : FreeGroup.IsReduced (w.toWord ++ [d]) :=
      isReduced_left_of_append (by simpa [List.append_assoc] using hred)
    have hne : d ≠ flipDir d₀ := by
      have hred' : FreeGroup.IsReduced (u ++ [d₀, d]) := by
        simpa [hu, List.append_assoc] using hred_d
      exact not_flipDir_of_isReduced_append hred'
    have hwd : (w * genDir d).toWord = w.toWord ++ [d] :=
      toWord_mul_genDir_of_isReduced' hred_d
    have hedge : GammaEdge (coreStates k M valid compat) compat (Y w, d₀) (Y (w * genDir d), d) :=
      ⟨mem_coreStates_of_tiling hY w, mem_coreStates_of_tiling hY (w * genDir d),
        hne, hY.2 w d⟩
    have hred_next : FreeGroup.IsReduced ((w * genDir d).toWord ++ rest) := by
      rw [hwd, List.append_assoc]
      exact hred
    have hdl_next : ((w * genDir d).toWord ++ rest).getLast (by rw [hwd]; simp) = d_last := by
      have heq : (w * genDir d).toWord ++ rest = w.toWord ++ (d :: rest) := by
        rw [hwd, List.append_assoc]
        rfl
      simpa [heq] using hdl
    have htail := ih (w * genDir d) d ⟨w.toWord, hwd⟩ hred_next d_last hdl_next
    have hmul : w * FreeGroup.mk (d :: rest) = (w * genDir d) * FreeGroup.mk rest := by
      rw [mul_assoc, genDir_eq_mk, FreeGroup.mul_mk]
      rfl
    rw [hmul]
    exact Relation.ReflTransGen.head hedge htail

private lemma cond_of_recurrent {k M : ℕ} {valid : ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool} {target : ℕ → Bool}
    {Y : FreeGroup (Fin k) → ℕ}
    (hY : IsValidTreeTiling M valid compat Y)
    (hinf : {w : FreeGroup (Fin k) | target (Y w) = true}.Infinite) :
    hasRecurrentWitness k M (coreStates k M valid compat) compat target = true := by
  classical
  let V := coreStates k M valid compat
  let A : Set (FreeGroup (Fin k)) := {w : FreeGroup (Fin k) | target (Y w) = true}
  let Subtree : FreeGroup (Fin k) → Set (FreeGroup (Fin k)) :=
    fun w => {u : FreeGroup (Fin k) | w.toWord <+: u.toWord}
  have hbranch : ∀ w, (A ∩ Subtree w).Infinite →
      ∃ d : Fin k × Bool, (w * genDir d).toWord = w.toWord ++ [d] ∧
        (A ∩ Subtree (w * genDir d)).Infinite := by
    intro w hw
    by_contra hno
    push Not at hno
    have hcover : A ∩ Subtree w ⊆
        {w} ∪ ⋃ d : {d : Fin k × Bool // (w * genDir d).toWord = w.toWord ++ [d]},
          (A ∩ Subtree (w * genDir d.1)) := by
      intro u ⟨huA, huSub⟩
      by_cases huw : u = w
      · exact Or.inl huw
      · right
        rcases huSub with ⟨tail, htail⟩
        cases tail with
        | nil =>
          exfalso
          apply huw
          apply FreeGroup.toWord_injective
          simpa using htail.symm
        | cons d rest =>
          have hred_wd : FreeGroup.IsReduced (w.toWord ++ [d]) :=
            isReduced_left_of_append (by
              have hred_u : FreeGroup.IsReduced (w.toWord ++ (d :: rest)) :=
                htail ▸ FreeGroup.isReduced_toWord (x := u)
              simpa [List.append_assoc] using hred_u)
          have hwd : (w * genDir d).toWord = w.toWord ++ [d] :=
            toWord_mul_genDir_of_isReduced' hred_wd
          refine Set.mem_iUnion.mpr ⟨⟨d, hwd⟩, huA, ?_⟩
          refine ⟨rest, ?_⟩
          rw [hwd, List.append_assoc]
          exact htail
    have hfin_u : (⋃ d : {d : Fin k × Bool // (w * genDir d).toWord = w.toWord ++ [d]},
        (A ∩ Subtree (w * genDir d.1))).Finite :=
      Set.finite_iUnion fun d => hno d.1 d.2
    have hfin : (A ∩ Subtree w).Finite :=
      ((Set.finite_singleton w).union hfin_u).subset hcover
    exact hw hfin
  have hinf1 : (A ∩ Subtree 1).Infinite := by
    have heq : A ∩ Subtree 1 = A := by
      ext u
      simp [Subtree]
    rw [heq]
    exact hinf
  let rayPair : ℕ → {w : FreeGroup (Fin k) // (A ∩ Subtree w).Infinite} :=
    Nat.rec ⟨1, hinf1⟩ fun _ prev =>
      let hex := hbranch prev.1 prev.2
      ⟨prev.1 * genDir hex.choose, hex.choose_spec.2⟩
  let r : ℕ → FreeGroup (Fin k) := fun n => (rayPair n).1
  let d : ℕ → Fin k × Bool := fun n => (hbranch (rayPair n).1 (rayPair n).2).choose
  have hr0 : r 0 = 1 := rfl
  have hr_succ : ∀ n, r (n + 1) = r n * genDir (d n) := fun _ => rfl
  have hr_word : ∀ n, (r (n + 1)).toWord = (r n).toWord ++ [d n] :=
    fun n => (hbranch (rayPair n).1 (rayPair n).2).choose_spec.1
  have hr_len : ∀ n, (r n).toWord.length = n := by
    intro n
    induction n with
    | zero => simp [hr0]
    | succ n ih => rw [hr_word, List.length_append, List.length_singleton, ih]
  have hr_inf : ∀ n, (A ∩ Subtree (r n)).Infinite := fun n => (rayPair n).2
  have hr_edge : ∀ n, GammaEdge V compat (Y (r (n + 1)), d n) (Y (r (n + 2)), d (n + 1)) := by
    intro n
    have hred2 : FreeGroup.IsReduced ((r n).toWord ++ [d n, d (n + 1)]) := by
      have h2 : (r (n + 2)).toWord = (r n).toWord ++ [d n, d (n + 1)] := by
        rw [hr_word (n + 1), hr_word n, List.append_assoc]
        rfl
      rw [← h2]
      exact FreeGroup.isReduced_toWord
    refine ⟨mem_coreStates_of_tiling hY _, mem_coreStates_of_tiling hY _,
      not_flipDir_of_isReduced_append hred2, ?_⟩
    rw [hr_succ (n + 1)]
    exact hY.2 (r (n + 1)) (d (n + 1))
  have hr_reach : ∀ a b, a ≤ b →
      Relation.ReflTransGen (GammaEdge V compat) (Y (r (a + 1)), d a) (Y (r (b + 1)), d b) := by
    intro a b hab
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction t with
    | zero => exact Relation.ReflTransGen.refl
    | succ t ih =>
      exact (ih (Nat.le_add_right a t)).tail (hr_edge (a + t))
  unfold hasRecurrentWitness
  rw [Bool.or_eq_true]
  by_cases hray_inf : {n : ℕ | r (n + 1) ∈ A}.Infinite
  · left
    have hInfS : Infinite {n : ℕ | r (n + 1) ∈ A} := hray_inf.to_subtype
    let enc : {n : ℕ | r (n + 1) ∈ A} → Fin M × (Fin k × Bool) :=
      fun x => (⟨Y (r (x.1 + 1)), (hY.1 _).1⟩, d x.1)
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite enc
    have hne_ab : a ≠ b := Subtype.coe_ne_coe.mpr hne
    have hpair : Y (r (a + 1)) = Y (r (b + 1)) ∧ d a = d b := by
      have h1 := congr_arg (fun p => p.1.val) heq
      have h2 := congr_arg Prod.snd heq
      exact ⟨h1, h2⟩
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hne.symm heq.symm hne_ab.symm ⟨hpair.1.symm, hpair.2.symm⟩ (by omega)
    let u := (Y (r (a + 1)), d a)
    let u' := (Y (r (a + 2)), d (a + 1))
    have hu_mem : u ∈ gammaVerts k V := mem_gammaVerts.mpr (mem_coreStates_of_tiling hY _)
    have hu'_mem : u' ∈ gammaVerts k V := mem_gammaVerts.mpr (mem_coreStates_of_tiling hY _)
    have huu' : GammaEdge V compat u u' := hr_edge a
    have hreach : Relation.ReflTransGen (GammaEdge V compat) u' u := by
      have h1 := hr_reach (a + 1) b hlt
      have hequ : (Y (r (b + 1)), d b) = u := Prod.ext hpair.1.symm hpair.2.symm
      rwa [hequ] at h1
    rw [List.any_eq_true]
    refine ⟨u, hu_mem, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨ha, List.any_eq_true.mpr ⟨u', hu'_mem, ?_⟩⟩
    rw [Bool.and_eq_true, listMemBool_eq_true,
      mem_reachableFrom_iff coreStates_length_le huu'.2.1]
    exact ⟨by simp [gammaEdgeBool, huu'.2.2.1, huu'.2.2.2], hreach⟩
  · right
    have hray_fin : {n : ℕ | r (n + 1) ∈ A}.Finite := Set.not_infinite.mp hray_inf
    obtain ⟨B₀, hB₀⟩ := hray_fin.bddAbove
    let N₀ := B₀ + 1
    have hnotA : ∀ n, N₀ ≤ n → r (n + 1) ∉ A := by
      intro n hn hmem
      have := hB₀ hmem
      omega
    let Br : Set ℕ := {n : ℕ | N₀ ≤ n ∧ ∃ w ∈ A ∩ Subtree (r (n + 1)), w ∉ Subtree (r (n + 2))}
    have hBr_inf : Br.Infinite := by
      intro hBr_fin
      obtain ⟨B₁, hB₁⟩ := hBr_fin.bddAbove
      let N₁ := max N₀ (B₁ + 1)
      have hsub_all : ∀ w ∈ A ∩ Subtree (r (N₁ + 1)), ∀ t, w ∈ Subtree (r (N₁ + t + 1)) := by
        intro w hw t
        induction t with
        | zero => exact hw.2
        | succ t ih =>
          by_contra hnot
          have hmemBr : N₁ + t ∈ Br :=
            ⟨by omega, w, ⟨hw.1, ih⟩, by
              have hidx : N₁ + (t + 1) + 1 = N₁ + t + 2 := by omega
              rwa [hidx] at hnot⟩
          have := hB₁ hmemBr
          omega
      obtain ⟨w, hw⟩ := (hr_inf (N₁ + 1)).nonempty
      have hpref := hsub_all w hw w.toWord.length
      have hle := hpref.length_le
      have hlen_r := hr_len (N₁ + w.toWord.length + 1)
      omega
    have hInfBr : Infinite Br := hBr_inf.to_subtype
    let enc : Br → Fin M × (Fin k × Bool) × (Fin k × Bool) :=
      fun x => (⟨Y (r (x.1 + 1)), (hY.1 _).1⟩, d x.1, d (x.1 + 1))
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite enc
    have hne_ab : a ≠ b := Subtype.coe_ne_coe.mpr hne
    have htrip : Y (r (a + 1)) = Y (r (b + 1)) ∧ d a = d b ∧ d (a + 1) = d (b + 1) := by
      have h1 := congr_arg (fun p => p.1.val) heq
      have h2 := congr_arg (fun p => p.2.1) heq
      have h3 := congr_arg (fun p => p.2.2) heq
      exact ⟨h1, h2, h3⟩
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hne.symm heq.symm hne_ab.symm
        ⟨htrip.1.symm, htrip.2.1.symm, htrip.2.2.symm⟩ (by omega)
    rcases ha with ⟨haN, w_br, ⟨hwA, hwSub1⟩, hwNotSub2⟩
    have hw_ne : w_br ≠ r (a + 1) := by
      intro heqw
      exact hnotA a haN (heqw ▸ hwA)
    rcases hwSub1 with ⟨suf, hsuf⟩
    cases suf with
    | nil =>
      exfalso
      apply hw_ne
      apply FreeGroup.toWord_injective
      simpa using hsuf.symm
    | cons d_br rest =>
      have hred_br : FreeGroup.IsReduced ((r (a + 1)).toWord ++ [d_br]) :=
        isReduced_left_of_append (by
          have hred_w : FreeGroup.IsReduced ((r (a + 1)).toWord ++ (d_br :: rest)) :=
            hsuf ▸ FreeGroup.isReduced_toWord (x := w_br)
          simpa [List.append_assoc] using hred_w)
      have hwd_br : (r (a + 1) * genDir d_br).toWord = (r (a + 1)).toWord ++ [d_br] :=
        toWord_mul_genDir_of_isReduced' hred_br
      have hd_br_ne_next : d_br ≠ d (a + 1) := by
        intro heqd
        apply hwNotSub2
        refine ⟨rest, ?_⟩
        rw [hr_word (a + 1), ← heqd, List.append_assoc]
        exact hsuf
      have hd_br_ne_flip : d_br ≠ flipDir (d a) := by
        have hred' : FreeGroup.IsReduced ((r a).toWord ++ [d a, d_br]) := by
          simpa [hr_word a, List.append_assoc] using hred_br
        exact not_flipDir_of_isReduced_append hred'
      let u := (Y (r (a + 1)), d a)
      let u' := (Y (r (a + 2)), d (a + 1))
      let u'' := (Y (r (a + 1) * genDir d_br), d_br)
      have huu' : GammaEdge V compat u u' := hr_edge a
      have hreach_cyc : Relation.ReflTransGen (GammaEdge V compat) u' u := by
        have h1 := hr_reach (a + 1) b hlt
        have hequ : (Y (r (b + 1)), d b) = u := Prod.ext htrip.1.symm htrip.2.1.symm
        rwa [hequ] at h1
      have huu'' : GammaEdge V compat u u'' :=
        ⟨mem_coreStates_of_tiling hY _, mem_coreStates_of_tiling hY _,
          hd_br_ne_flip, hY.2 (r (a + 1)) d_br⟩
      have hne_w : w_br.toWord ≠ [] := by
        rw [← hsuf, hr_word a]
        simp
      let d_last := w_br.toWord.getLast hne_w
      have hreach_br : Relation.ReflTransGen (GammaEdge V compat) u'' (Y w_br, d_last) := by
        have hred_rest : FreeGroup.IsReduced ((r (a + 1) * genDir d_br).toWord ++ rest) := by
          rw [hwd_br, List.append_assoc]
          exact hsuf ▸ FreeGroup.isReduced_toWord (x := w_br)
        have hlast_eq : ((r (a + 1) * genDir d_br).toWord ++ rest).getLast
            (by rw [hwd_br]; simp) = d_last := by
          have heq' : (r (a + 1) * genDir d_br).toWord ++ rest = w_br.toWord := by
            rw [hwd_br, List.append_assoc]
            exact hsuf
          simp [d_last, heq']
        have hpath := gammaPath_along_suffix hY (r (a + 1) * genDir d_br) d_br rest
          ⟨(r (a + 1)).toWord, hwd_br⟩ hred_rest d_last hlast_eq
        have hmul_eq : (r (a + 1) * genDir d_br) * FreeGroup.mk rest = w_br := by
          apply FreeGroup.toWord_injective
          rw [← FreeGroup.mk_toWord (x := r (a + 1) * genDir d_br), FreeGroup.mul_mk,
            toWord_mk_of_isReduced hred_rest, hwd_br, List.append_assoc]
          exact hsuf
        rwa [hmul_eq] at hpath
      rw [List.any_eq_true]
      refine ⟨u, mem_gammaVerts.mpr huu'.1, List.any_eq_true.mpr ⟨u', mem_gammaVerts.mpr huu'.2.1, ?_⟩⟩
      rw [Bool.and_eq_true, Bool.and_eq_true, listMemBool_eq_true,
        mem_reachableFrom_iff coreStates_length_le huu'.2.1]
      refine ⟨⟨by simp [gammaEdgeBool, huu'.2.2.1, huu'.2.2.2], hreach_cyc⟩, ?_⟩
      rw [List.any_eq_true]
      refine ⟨u'', mem_gammaVerts.mpr huu''.2.1, ?_⟩
      rw [Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨by simp [gammaEdgeBool, huu''.2.2.1, huu''.2.2.2],
        by simp [u'', u', hd_br_ne_next]⟩, ?_⟩
      rw [List.any_eq_true]
      refine ⟨(Y w_br, d_last), ?_, hwA⟩
      rw [mem_reachableFrom_iff coreStates_length_le huu''.2.1]
      exact hreach_br

private lemma exists_recurrent_tiling_iff {k M : ℕ} {valid : ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool}
    (hsymm : ∀ d c₁ c₂, compat (flipDir d) c₂ c₁ = compat d c₁ c₂)
    (target : ℕ → Bool) :
    (∃ Y : FreeGroup (Fin k) → ℕ, IsValidTreeTiling M valid compat Y ∧
      {w : FreeGroup (Fin k) | target (Y w) = true}.Infinite) ↔
      hasRecurrentWitness k M (coreStates k M valid compat) compat target = true := by
  constructor
  · rintro ⟨Y, hY, hinf⟩
    exact cond_of_recurrent hY hinf
  · intro h
    let V := coreStates k M valid compat
    unfold hasRecurrentWitness at h
    rw [Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rw [List.any_eq_true] at h1
      rcases h1 with ⟨u, hu, h1⟩
      rw [Bool.and_eq_true, List.any_eq_true] at h1
      rcases h1 with ⟨htarg, u', hu', h1⟩
      rw [Bool.and_eq_true, listMemBool_eq_true] at h1
      have huV : u.1 ∈ V := mem_gammaVerts.mp hu
      have hu'V : u'.1 ∈ V := mem_gammaVerts.mp hu'
      simp only [gammaEdgeBool, Bool.and_eq_true, decide_eq_true_eq] at h1
      have huu' : GammaEdge V compat u u' := ⟨huV, hu'V, h1.1.1, h1.1.2⟩
      have hreach : Relation.ReflTransGen (GammaEdge V compat) u' u :=
        (mem_reachableFrom_iff coreStates_length_le hu'V u).mp h1.2
      exact recurrent_of_cond1 hsymm htarg huu' hreach
    · rw [List.any_eq_true] at h2
      rcases h2 with ⟨u, hu, h2⟩
      rw [List.any_eq_true] at h2
      rcases h2 with ⟨u', hu', h2⟩
      rw [Bool.and_eq_true, Bool.and_eq_true, listMemBool_eq_true, List.any_eq_true] at h2
      rcases h2 with ⟨⟨he1, hreach1⟩, u'', hu'', h2⟩
      rw [Bool.and_eq_true, Bool.and_eq_true, List.any_eq_true] at h2
      rcases h2 with ⟨⟨he2, hne_dir⟩, w_end, hreach2, htarg⟩
      have huV : u.1 ∈ V := mem_gammaVerts.mp hu
      have hu'V : u'.1 ∈ V := mem_gammaVerts.mp hu'
      have hu''V : u''.1 ∈ V := mem_gammaVerts.mp hu''
      simp only [gammaEdgeBool, Bool.and_eq_true, decide_eq_true_eq] at he1 he2 hne_dir
      have huu' : GammaEdge V compat u u' := ⟨huV, hu'V, he1.1, he1.2⟩
      have huu'' : GammaEdge V compat u u'' := ⟨huV, hu''V, he2.1, he2.2⟩
      have hr1 : Relation.ReflTransGen (GammaEdge V compat) u' u :=
        (mem_reachableFrom_iff coreStates_length_le hu'V u).mp hreach1
      have hr2 : Relation.ReflTransGen (GammaEdge V compat) u'' w_end :=
        (mem_reachableFrom_iff coreStates_length_le hu''V w_end).mp hreach2
      exact recurrent_of_cond2 hsymm huu' hr1 huu'' hne_dir hr2 htarg

/-! ### Section 7: Radius-L block coding, pure-Nat deciders, and bridge lemmas -/

private def dirToNat {k : ℕ} (d : Fin k × Bool) : ℕ :=
  2 * d.1.val + bif d.2 then 0 else 1

private def flipDirNat (n : ℕ) : ℕ :=
  if n % 2 = 0 then n + 1 else n - 1

private def vertToNat {k : ℕ} (u : ℕ × (Fin k × Bool)) : ℕ × ℕ :=
  (u.1, dirToNat u.2)

private lemma dirToNat_lt {k : ℕ} (d : Fin k × Bool) : dirToNat d < 2 * k := by
  rcases d with ⟨⟨j, hj⟩, b⟩
  cases b <;> simp only [dirToNat, cond_true, cond_false] <;> omega

private lemma dirToNat_injective {k : ℕ} : Function.Injective (@dirToNat k) := by
  intro ⟨⟨i, hi⟩, bi⟩ ⟨⟨j, hj⟩, bj⟩ h
  cases bi <;> cases bj <;> simp only [dirToNat, cond_true, cond_false] at h
  · have : i = j := by omega
    subst this
    rfl
  · omega
  · omega
  · have : i = j := by omega
    subst this
    rfl

private lemma vertToNat_injective {k : ℕ} : Function.Injective (@vertToNat k) := by
  intro ⟨c₁, d₁⟩ ⟨c₂, d₂⟩ h
  simp only [vertToNat, Prod.mk.injEq] at h
  exact Prod.ext h.1 (dirToNat_injective h.2)

private lemma dirToNat_flipDir {k : ℕ} (d : Fin k × Bool) :
    dirToNat (flipDir d) = flipDirNat (dirToNat d) := by
  rcases d with ⟨⟨j, hj⟩, b⟩
  cases b
  · change 2 * j + 0 = if (2 * j + 1) % 2 = 0 then (2 * j + 1) + 1 else (2 * j + 1) - 1
    rw [if_neg (by omega)]
    omega
  · change 2 * j + 1 = if (2 * j + 0) % 2 = 0 then (2 * j + 0) + 1 else (2 * j + 0) - 1
    rw [if_pos (by omega)]

private lemma map_dirToNat_allDirs (k : ℕ) :
    (allDirs k).map dirToNat = List.range (2 * k) := by
  have hval : (List.finRange k).map Fin.val = List.range k := by
    apply List.ext_getElem <;> simp
  have hmap : (allDirs k).map dirToNat =
      ((List.finRange k).map Fin.val).flatMap fun j => [2 * j, 2 * j + 1] := by
    unfold allDirs
    rw [List.map_flatMap, List.flatMap_map]
    simp [dirToNat]
  rw [hmap, hval]
  clear hmap hval
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, List.range_succ, List.range_succ]
    simp [List.append_assoc]

private lemma getElem?_allDirs_dirToNat {k : ℕ} (d : Fin k × Bool) :
    (allDirs k)[dirToNat d]? = some d := by
  have hlt : dirToNat d < (allDirs k).length := by
    rw [length_allDirs]
    exact dirToNat_lt d
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq]
  apply dirToNat_injective
  have h1 : ((allDirs k).map dirToNat)[dirToNat d]? =
      some (dirToNat ((allDirs k)[dirToNat d]'hlt)) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some]
  rw [map_dirToNat_allDirs, List.getElem?_range (dirToNat_lt d)] at h1
  exact (Option.some.inj h1).symm

private lemma list_filter_map {α β : Type*} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).filter p = (l.filter fun a => p (f a)).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.filter_cons, ih]
    cases p (f a) <;> rfl

private lemma listMemBool_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (x : α) :
    listMemBool (l.map f) (f x) = listMemBool l x := by
  unfold listMemBool
  rw [List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true, hf.eq_iff]

private def pruneStepNat (k : ℕ) (compat : ℕ → ℕ → ℕ → Bool) (V : List ℕ) : List ℕ :=
  V.filter fun c => (List.range (2 * k)).all fun d => V.any fun c' => compat d c c'

private def coreStatesNat (k M : ℕ) (valid : ℕ → Bool)
    (compat : ℕ → ℕ → ℕ → Bool) : List ℕ :=
  (pruneStepNat k compat)^[M] (initStates M valid)

private def gammaVertsNat (k : ℕ) (V : List ℕ) : List (ℕ × ℕ) :=
  V.flatMap fun c => (List.range (2 * k)).map fun d => (c, d)

private def gammaEdgeBoolNat (compat : ℕ → ℕ → ℕ → Bool) (u v : ℕ × ℕ) : Bool :=
  decide (v.2 ≠ flipDirNat u.2) && compat v.2 u.1 v.1

private def stepReachNat (V_Γ : List (ℕ × ℕ)) (compat : ℕ → ℕ → ℕ → Bool)
    (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  V_Γ.filter fun v => listMemBool S v || S.any fun x => gammaEdgeBoolNat compat x v

private def reachableFromNat (k M : ℕ) (V : List ℕ) (compat : ℕ → ℕ → ℕ → Bool)
    (u : ℕ × ℕ) : List (ℕ × ℕ) :=
  let V_Γ := gammaVertsNat k V
  (stepReachNat V_Γ compat)^[M * (2 * k)] (V_Γ.filter fun v => decide (v = u))

private def hasRecurrentWitnessNat (k M : ℕ) (V : List ℕ) (compat : ℕ → ℕ → ℕ → Bool)
    (target : ℕ → Bool) : Bool :=
  let V_Γ := gammaVertsNat k V
  let cond1 := V_Γ.any fun u =>
    target u.1 &&
    V_Γ.any fun u' =>
      gammaEdgeBoolNat compat u u' && listMemBool (reachableFromNat k M V compat u') u
  let cond2 := V_Γ.any fun u =>
    V_Γ.any fun u' =>
      gammaEdgeBoolNat compat u u' && listMemBool (reachableFromNat k M V compat u') u &&
      V_Γ.any fun u'' =>
        gammaEdgeBoolNat compat u u'' && decide (u''.2 ≠ u'.2) &&
        (reachableFromNat k M V compat u'').any fun w => target w.1
  cond1 || cond2

private lemma pruneStepNat_eq {k : ℕ} {compatNat : ℕ → ℕ → ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool}
    (hcompat : ∀ d c₁ c₂, compatNat (dirToNat d) c₁ c₂ = compat d c₁ c₂)
    (V : List ℕ) :
    pruneStepNat k compatNat V = pruneStep k compat V := by
  unfold pruneStepNat pruneStep
  congr 1
  funext c
  rw [← map_dirToNat_allDirs, List.all_map]
  congr 1
  funext d
  simp only [Function.comp_apply, hcompat]

private lemma coreStatesNat_eq {k M : ℕ} {validNat valid : ℕ → Bool}
    {compatNat : ℕ → ℕ → ℕ → Bool} {compat : Fin k × Bool → ℕ → ℕ → Bool}
    (hvalid : ∀ c, validNat c = valid c)
    (hcompat : ∀ d c₁ c₂, compatNat (dirToNat d) c₁ c₂ = compat d c₁ c₂) :
    coreStatesNat k M validNat compatNat = coreStates k M valid compat := by
  have hv : validNat = valid := funext hvalid
  have hp : pruneStepNat k compatNat = pruneStep k compat := funext (pruneStepNat_eq hcompat)
  unfold coreStatesNat coreStates
  rw [hv, hp]

private lemma gammaVertsNat_eq (k : ℕ) (V : List ℕ) :
    gammaVertsNat k V = (gammaVerts k V).map vertToNat := by
  unfold gammaVertsNat gammaVerts
  rw [List.map_flatMap]
  congr 1
  funext c
  rw [← map_dirToNat_allDirs, List.map_map, List.map_map]
  rfl

private lemma gammaEdgeBoolNat_eq {k : ℕ} {compatNat : ℕ → ℕ → ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool}
    (hcompat : ∀ d c₁ c₂, compatNat (dirToNat d) c₁ c₂ = compat d c₁ c₂)
    (u v : ℕ × (Fin k × Bool)) :
    gammaEdgeBoolNat compatNat (vertToNat u) (vertToNat v) = gammaEdgeBool compat u v := by
  unfold gammaEdgeBoolNat gammaEdgeBool vertToNat
  simp only [← dirToNat_flipDir, hcompat]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ne_eq, dirToNat_injective.eq_iff]

private lemma stepReachNat_eq {k : ℕ} {compatNat : ℕ → ℕ → ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool}
    (hcompat : ∀ d c₁ c₂, compatNat (dirToNat d) c₁ c₂ = compat d c₁ c₂)
    (V : List ℕ) (S : List (ℕ × (Fin k × Bool))) :
    stepReachNat (gammaVertsNat k V) compatNat (S.map vertToNat) =
      (stepReach (gammaVerts k V) compat S).map vertToNat := by
  unfold stepReachNat stepReach
  rw [gammaVertsNat_eq, list_filter_map]
  congr 1
  congr 1
  funext v
  rw [listMemBool_map_injective vertToNat_injective, List.any_map]
  congr 1
  congr 1
  funext x
  exact gammaEdgeBoolNat_eq hcompat x v

private lemma reachableFromNat_eq {k M : ℕ} {compatNat : ℕ → ℕ → ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool}
    (hcompat : ∀ d c₁ c₂, compatNat (dirToNat d) c₁ c₂ = compat d c₁ c₂)
    (V : List ℕ) (u : ℕ × (Fin k × Bool)) :
    reachableFromNat k M V compatNat (vertToNat u) =
      (reachableFrom k M V compat u).map vertToNat := by
  have hinit : ((gammaVertsNat k V).filter fun v => decide (v = vertToNat u)) =
      ((gammaVerts k V).filter fun v => decide (v = u)).map vertToNat := by
    rw [gammaVertsNat_eq, list_filter_map]
    congr 1
    congr 1
    funext v
    apply Bool.eq_iff_iff.mpr
    simp [vertToNat_injective.eq_iff]
  have hiter : ∀ t,
      (stepReachNat (gammaVertsNat k V) compatNat)^[t]
        (((gammaVerts k V).filter fun v => decide (v = u)).map vertToNat) =
      ((stepReach (gammaVerts k V) compat)^[t]
        ((gammaVerts k V).filter fun v => decide (v = u))).map vertToNat := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact stepReachNat_eq hcompat V _
  unfold reachableFromNat reachableFrom
  dsimp only
  rw [hinit, hiter]

private lemma hasRecurrentWitnessNat_eq {k M : ℕ} {compatNat : ℕ → ℕ → ℕ → Bool}
    {compat : Fin k × Bool → ℕ → ℕ → Bool}
    (hcompat : ∀ d c₁ c₂, compatNat (dirToNat d) c₁ c₂ = compat d c₁ c₂)
    (V : List ℕ) (target : ℕ → Bool) :
    hasRecurrentWitnessNat k M V compatNat target =
      hasRecurrentWitness k M V compat target := by
  have hne_dir : ∀ u₁ u₂ : ℕ × (Fin k × Bool),
      decide ((vertToNat u₁).2 ≠ (vertToNat u₂).2) = decide (u₁.2 ≠ u₂.2) := by
    intro u₁ u₂
    apply Bool.eq_iff_iff.mpr
    simp [vertToNat, dirToNat_injective.eq_iff]
  have hfst : ∀ u : ℕ × (Fin k × Bool), (vertToNat u).1 = u.1 := fun _ => rfl
  unfold hasRecurrentWitnessNat hasRecurrentWitness
  dsimp only
  rw [gammaVertsNat_eq]
  simp only [List.any_map, Function.comp_def,
    gammaEdgeBoolNat_eq hcompat, reachableFromNat_eq hcompat,
    listMemBool_map_injective vertToNat_injective, hne_dir, hfst]

private def validBlock {d N : ℕ} (localConstraints : List (Fin N × Fin N × Fin d))
    (input : DominoInput d) (c : ℕ) : Bool :=
  localConstraints.all fun t =>
    !(listMemBool input.2 (digit input.1 c t.1.val, digit input.1 c t.2.1.val, t.2.2))

private def compatBlock {k N : ℕ} (compatPairs : Fin k × Bool → List (Fin N × Fin N))
    (A : ℕ) (dir : Fin k × Bool) (c₁ c₂ : ℕ) : Bool :=
  (compatPairs dir).all fun p => decide (digit A c₁ p.1.val = digit A c₂ p.2.val)

private def decideDomino {d k N : ℕ}
    (localConstraints : List (Fin N × Fin N × Fin d))
    (compatPairs : Fin k × Bool → List (Fin N × Fin N))
    (input : DominoInput d) : Bool :=
  if input.1 = 0 then true
  else
    decide (coreStates k (input.1 ^ N) (validBlock localConstraints input)
      (compatBlock compatPairs input.1) = [])

private def decideSeeded {d k N : ℕ}
    (localConstraints : List (Fin N × Fin N × Fin d))
    (compatPairs : Fin k × Bool → List (Fin N × Fin N))
    (slot0 : Fin N)
    (p : DominoInput d × ℕ) : Bool :=
  if p.1.1 = 0 then false
  else
    (coreStates k (p.1.1 ^ N) (validBlock localConstraints p.1)
      (compatBlock compatPairs p.1.1)).any fun c =>
      decide (digit p.1.1 c slot0.val = p.2)

private def decideRecurrent {d k N : ℕ}
    (localConstraints : List (Fin N × Fin N × Fin d))
    (compatPairs : Fin k × Bool → List (Fin N × Fin N))
    (centerSlots : List (Fin N))
    (p : DominoInput d × ℕ) : Bool :=
  if p.1.1 = 0 then false
  else
    hasRecurrentWitness k (p.1.1 ^ N)
      (coreStates k (p.1.1 ^ N) (validBlock localConstraints p.1)
        (compatBlock compatPairs p.1.1))
      (compatBlock compatPairs p.1.1)
      (fun c => centerSlots.any fun j => decide (digit p.1.1 c j.val = p.2))

private def validBlockNat {d : ℕ} (localConstraints : List (ℕ × ℕ × Fin d))
    (input : DominoInput d) (c : ℕ) : Bool :=
  localConstraints.all fun t =>
    !(listMemBool input.2 (digit input.1 c t.1, digit input.1 c t.2.1, t.2.2))

private def compatBlockNat (compatPairs : List (List (ℕ × ℕ)))
    (A dir c₁ c₂ : ℕ) : Bool :=
  (compatPairs.getD dir []).all fun p => decide (digit A c₁ p.1 = digit A c₂ p.2)

private def decideDominoNat {d : ℕ} (k N : ℕ)
    (localConstraints : List (ℕ × ℕ × Fin d))
    (compatPairs : List (List (ℕ × ℕ)))
    (input : DominoInput d) : Bool :=
  if input.1 = 0 then true
  else
    decide (coreStatesNat k (input.1 ^ N) (validBlockNat localConstraints input)
      (compatBlockNat compatPairs input.1) = [])

private def decideSeededNat {d : ℕ} (k N : ℕ)
    (localConstraints : List (ℕ × ℕ × Fin d))
    (compatPairs : List (List (ℕ × ℕ)))
    (slot0 : ℕ)
    (p : DominoInput d × ℕ) : Bool :=
  if p.1.1 = 0 then false
  else
    (coreStatesNat k (p.1.1 ^ N) (validBlockNat localConstraints p.1)
      (compatBlockNat compatPairs p.1.1)).any fun c =>
      decide (digit p.1.1 c slot0 = p.2)

private def decideRecurrentNat {d : ℕ} (k N : ℕ)
    (localConstraints : List (ℕ × ℕ × Fin d))
    (compatPairs : List (List (ℕ × ℕ)))
    (centerSlots : List ℕ)
    (p : DominoInput d × ℕ) : Bool :=
  if p.1.1 = 0 then false
  else
    hasRecurrentWitnessNat k (p.1.1 ^ N)
      (coreStatesNat k (p.1.1 ^ N) (validBlockNat localConstraints p.1)
        (compatBlockNat compatPairs p.1.1))
      (compatBlockNat compatPairs p.1.1)
      (fun c => centerSlots.any fun j => decide (digit p.1.1 c j = p.2))

/-! ### Section 8: Primitive recursiveness of the three deciders -/

private lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private lemma primrec_list_any' {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec fun a => (f a).any fun b => p (a, b) := by
  have hfold : Primrec fun a => (f a).foldr (fun b acc => p (a, b) || acc) false :=
    Primrec.list_foldr hf (Primrec.const false)
      (Primrec.to₂ <| Primrec.or.comp
        (hp.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd))
  refine hfold.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp [ih]

private lemma primrec_list_all' {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec fun a => (f a).all fun b => p (a, b) := by
  have hfold : Primrec fun a => (f a).foldr (fun b acc => p (a, b) && acc) true :=
    Primrec.list_foldr hf (Primrec.const true)
      (Primrec.to₂ <| Primrec.and.comp
        (hp.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd))
  refine hfold.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp [ih]

private lemma primrec_list_filter' {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec fun a => (f a).filter fun b => p (a, b) := by
  have hfold : Primrec fun a =>
      (f a).foldr (fun b acc => bif p (a, b) then b :: acc else acc) [] :=
    Primrec.list_foldr hf (Primrec.const [])
      (Primrec.to₂ <| Primrec.cond
        (hp.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
  refine hfold.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldr_cons, List.filter_cons, ih]
    cases p (a, b) <;> rfl

private lemma primrec_decide_eq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a = g a) :=
  (Primrec.eq (α := β)).decide.comp hf hg

private lemma primrec_decide_ne {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a ≠ g a) :=
  (Primrec.not.comp (primrec_decide_eq hf hg)).of_eq fun a => by
    by_cases h : f a = g a <;> simp [h]

private lemma primrec_listMemBool {β : Type*} [Primcodable β] [DecidableEq β] :
    Primrec fun p : List β × β => listMemBool p.1 p.2 :=
  primrec_list_any' Primrec.fst
    (primrec_decide_eq Primrec.snd (Primrec.snd.comp Primrec.fst))

private lemma primrec_digit :
    Primrec fun p : (ℕ × ℕ) × ℕ => digit p.1.1 p.1.2 p.2 :=
  Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
      (primrec_nat_pow.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
    (Primrec.fst.comp Primrec.fst)

private lemma primrec_flipDirNat : Primrec flipDirNat := by
  unfold flipDirNat
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0))
    Primrec.succ
    Primrec.pred

private lemma primrec_validBlockNat {d : ℕ}
    (localConstraints : List (ℕ × ℕ × Fin d)) :
    Primrec fun p : DominoInput d × ℕ => validBlockNat localConstraints p.1 p.2 := by
  have hbody : Primrec fun q : (DominoInput d × ℕ) × (ℕ × ℕ × Fin d) =>
      !(listMemBool q.1.1.2 (digit q.1.1.1 q.1.2 q.2.1, digit q.1.1.1 q.1.2 q.2.2.1, q.2.2.2)) := by
    have hA : Primrec fun q : (DominoInput d × ℕ) × (ℕ × ℕ × Fin d) => q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hc : Primrec fun q : (DominoInput d × ℕ) × (ℕ × ℕ × Fin d) => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hdig1 : Primrec fun q : (DominoInput d × ℕ) × (ℕ × ℕ × Fin d) =>
        digit q.1.1.1 q.1.2 q.2.1 :=
      primrec_digit.comp ((hA.pair hc).pair (Primrec.fst.comp Primrec.snd))
    have hdig2 : Primrec fun q : (DominoInput d × ℕ) × (ℕ × ℕ × Fin d) =>
        digit q.1.1.1 q.1.2 q.2.2.1 :=
      primrec_digit.comp ((hA.pair hc).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    have htriple : Primrec fun q : (DominoInput d × ℕ) × (ℕ × ℕ × Fin d) =>
        (digit q.1.1.1 q.1.2 q.2.1, digit q.1.1.1 q.1.2 q.2.2.1, q.2.2.2) :=
      hdig1.pair (hdig2.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have hforb : Primrec fun q : (DominoInput d × ℕ) × (ℕ × ℕ × Fin d) => q.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    exact Primrec.not.comp (primrec_listMemBool.comp (hforb.pair htriple))
  exact primrec_list_all' (Primrec.const localConstraints) hbody

private lemma primrec_compatBlockNat (compatPairs : List (List (ℕ × ℕ))) :
    Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      compatBlockNat compatPairs p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hpairs : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) => compatPairs.getD p.1.2 [] :=
    (Primrec.list_getD []).comp (Primrec.const compatPairs) (Primrec.snd.comp Primrec.fst)
  have hbody : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      decide (digit q.1.1.1 q.1.2.1 q.2.1 = digit q.1.1.1 q.1.2.2 q.2.2) := by
    have hA : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hc1 : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hc2 : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hd1 : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        digit q.1.1.1 q.1.2.1 q.2.1 :=
      primrec_digit.comp ((hA.pair hc1).pair (Primrec.fst.comp Primrec.snd))
    have hd2 : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        digit q.1.1.1 q.1.2.2 q.2.2 :=
      primrec_digit.comp ((hA.pair hc2).pair (Primrec.snd.comp Primrec.snd))
    exact primrec_decide_eq hd1 hd2
  exact primrec_list_all' hpairs hbody

private lemma primrec_pruneStepNat (k : ℕ) (compatPairs : List (List (ℕ × ℕ))) :
    Primrec fun p : ℕ × List ℕ => pruneStepNat k (compatBlockNat compatPairs p.1) p.2 := by
  have hinner : Primrec fun q : ((ℕ × List ℕ) × ℕ) × ℕ =>
      q.1.1.2.any fun c' => compatBlockNat compatPairs q.1.1.1 q.2 q.1.2 c' := by
    have hV : Primrec fun q : ((ℕ × List ℕ) × ℕ) × ℕ => q.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hbody : Primrec fun r : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ =>
        compatBlockNat compatPairs r.1.1.1.1 r.1.2 r.1.1.2 r.2 := by
      have hA : Primrec fun r : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1 :=
        Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      have hdir : Primrec fun r : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => r.1.2 :=
        Primrec.snd.comp Primrec.fst
      have hc1 : Primrec fun r : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => r.1.1.2 :=
        Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      exact (primrec_compatBlockNat compatPairs).comp ((hA.pair hdir).pair (hc1.pair Primrec.snd))
    exact primrec_list_any' hV hbody
  have hall : Primrec fun q : (ℕ × List ℕ) × ℕ =>
      (List.range (2 * k)).all fun d => q.1.2.any fun c' =>
        compatBlockNat compatPairs q.1.1 d q.2 c' :=
    primrec_list_all' (Primrec.const (List.range (2 * k))) hinner
  exact primrec_list_filter' Primrec.snd hall

private lemma primrec_coreStatesNat {d : ℕ} (k N : ℕ)
    (localConstraints : List (ℕ × ℕ × Fin d))
    (compatPairs : List (List (ℕ × ℕ))) :
    Primrec fun input : DominoInput d =>
      coreStatesNat k (input.1 ^ N) (validBlockNat localConstraints input)
        (compatBlockNat compatPairs input.1) := by
  have hM : Primrec fun input : DominoInput d => input.1 ^ N :=
    primrec_nat_pow.comp Primrec.fst (Primrec.const N)
  have hinit : Primrec fun input : DominoInput d =>
      initStates (input.1 ^ N) (validBlockNat localConstraints input) :=
    primrec_list_filter' (Primrec.list_range.comp hM) (primrec_validBlockNat localConstraints)
  have hstep : Primrec fun p : DominoInput d × List ℕ =>
      pruneStepNat k (compatBlockNat compatPairs p.1.1) p.2 :=
    (primrec_pruneStepNat k compatPairs).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.nat_iterate hM hinit hstep.to₂

private lemma primrec_gammaVertsNat (k : ℕ) : Primrec (gammaVertsNat k) := by
  unfold gammaVertsNat
  refine Primrec.list_flatMap Primrec.id ?_
  exact Primrec.to₂ <| Primrec.list_map (Primrec.const (List.range (2 * k)))
    (Primrec.to₂ <| (Primrec.snd.comp Primrec.fst).pair Primrec.snd)

private lemma primrec_gammaEdgeBoolNat (compatPairs : List (List (ℕ × ℕ))) :
    Primrec fun p : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      gammaEdgeBoolNat (compatBlockNat compatPairs p.1) p.2.1 p.2.2 := by
  unfold gammaEdgeBoolNat
  have hu : Primrec fun p : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) => p.2.1 := Primrec.fst.comp Primrec.snd
  have hv : Primrec fun p : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) => p.2.2 := Primrec.snd.comp Primrec.snd
  have hne : Primrec fun p : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      decide (p.2.2.2 ≠ flipDirNat p.2.1.2) :=
    primrec_decide_ne (Primrec.snd.comp hv) (primrec_flipDirNat.comp (Primrec.snd.comp hu))
  have hcomp : Primrec fun p : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      compatBlockNat compatPairs p.1 p.2.2.2 p.2.1.1 p.2.2.1 :=
    (primrec_compatBlockNat compatPairs).comp
      ((Primrec.fst.pair (Primrec.snd.comp hv)).pair
        ((Primrec.fst.comp hu).pair (Primrec.fst.comp hv)))
  exact Primrec.and.comp hne hcomp

private lemma primrec_stepReachNat (compatPairs : List (List (ℕ × ℕ))) :
    Primrec fun p : (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) =>
      stepReachNat p.1.2 (compatBlockNat compatPairs p.1.1) p.2 := by
  have hVg : Primrec fun p : (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) => p.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hbody : Primrec fun q : ((ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      listMemBool q.1.2 q.2 ||
      q.1.2.any fun x => gammaEdgeBoolNat (compatBlockNat compatPairs q.1.1.1) x q.2 := by
    have hS : Primrec fun q : ((ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hmem : Primrec fun q : ((ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        listMemBool q.1.2 q.2 :=
      primrec_listMemBool.comp (hS.pair Primrec.snd)
    have hany_body : Primrec fun r : (((ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        gammaEdgeBoolNat (compatBlockNat compatPairs r.1.1.1.1) r.2 r.1.2 := by
      have hA : Primrec fun r : (((ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          r.1.1.1.1 :=
        Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      have hv : Primrec fun r : (((ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          r.1.2 :=
        Primrec.snd.comp Primrec.fst
      exact (primrec_gammaEdgeBoolNat compatPairs).comp (hA.pair (Primrec.snd.pair hv))
    have hany := primrec_list_any' hS hany_body
    exact Primrec.or.comp hmem hany
  exact primrec_list_filter' hVg hbody

private lemma primrec_reachableFromNat {d : ℕ} (k N : ℕ)
    (localConstraints : List (ℕ × ℕ × Fin d))
    (compatPairs : List (List (ℕ × ℕ))) :
    Primrec fun p : DominoInput d × (ℕ × ℕ) =>
      reachableFromNat k (p.1.1 ^ N)
        (coreStatesNat k (p.1.1 ^ N) (validBlockNat localConstraints p.1)
          (compatBlockNat compatPairs p.1.1))
        (compatBlockNat compatPairs p.1.1) p.2 := by
  have hcore := primrec_coreStatesNat k N localConstraints compatPairs
  have hVg : Primrec fun p : DominoInput d × (ℕ × ℕ) =>
      gammaVertsNat k (coreStatesNat k (p.1.1 ^ N) (validBlockNat localConstraints p.1)
        (compatBlockNat compatPairs p.1.1)) :=
    (primrec_gammaVertsNat k).comp (hcore.comp Primrec.fst)
  have hsteps : Primrec fun p : DominoInput d × (ℕ × ℕ) => p.1.1 ^ N * (2 * k) :=
    Primrec.nat_mul.comp (primrec_nat_pow.comp (Primrec.fst.comp Primrec.fst) (Primrec.const N))
      (Primrec.const (2 * k))
  have hinit : Primrec fun p : DominoInput d × (ℕ × ℕ) =>
      (gammaVertsNat k (coreStatesNat k (p.1.1 ^ N) (validBlockNat localConstraints p.1)
        (compatBlockNat compatPairs p.1.1))).filter fun v => decide (v = p.2) :=
    primrec_list_filter' hVg (primrec_decide_eq Primrec.snd (Primrec.snd.comp Primrec.fst))
  have hstep : Primrec fun q : (DominoInput d × (ℕ × ℕ)) × List (ℕ × ℕ) =>
      stepReachNat (gammaVertsNat k (coreStatesNat k (q.1.1.1 ^ N) (validBlockNat localConstraints q.1.1)
        (compatBlockNat compatPairs q.1.1.1))) (compatBlockNat compatPairs q.1.1.1) q.2 :=
    (primrec_stepReachNat compatPairs).comp
      (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair (hVg.comp Primrec.fst)).pair
        Primrec.snd)
  exact Primrec.nat_iterate hsteps hinit hstep.to₂

private lemma primrec_decideDominoNat {d : ℕ} (k N : ℕ)
    (localConstraints : List (ℕ × ℕ × Fin d))
    (compatPairs : List (List (ℕ × ℕ))) :
    Primrec (decideDominoNat k N localConstraints compatPairs) := by
  unfold decideDominoNat
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const true)
    (primrec_decide_eq (primrec_coreStatesNat k N localConstraints compatPairs) (Primrec.const []))

private lemma primrec_decideSeededNat {d : ℕ} (k N : ℕ)
    (localConstraints : List (ℕ × ℕ × Fin d))
    (compatPairs : List (List (ℕ × ℕ)))
    (slot0 : ℕ) :
    Primrec (decideSeededNat k N localConstraints compatPairs slot0) := by
  unfold decideSeededNat
  have hbody : Primrec fun q : (DominoInput d × ℕ) × ℕ =>
      decide (digit q.1.1.1 q.2 slot0 = q.1.2) :=
    primrec_decide_eq
      (primrec_digit.comp
        (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd).pair
          (Primrec.const slot0)))
      (Primrec.snd.comp Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0))
    (Primrec.const false)
    (primrec_list_any' ((primrec_coreStatesNat k N localConstraints compatPairs).comp Primrec.fst) hbody)

private lemma primrec_decideRecurrentNat {d : ℕ} (k N : ℕ)
    (localConstraints : List (ℕ × ℕ × Fin d))
    (compatPairs : List (List (ℕ × ℕ)))
    (centerSlots : List ℕ) :
    Primrec (decideRecurrentNat k N localConstraints compatPairs centerSlots) := by
  unfold decideRecurrentNat hasRecurrentWitnessNat
  have hcore := primrec_coreStatesNat k N localConstraints compatPairs
  have hVgInput : Primrec fun input : DominoInput d =>
      gammaVertsNat k (coreStatesNat k (input.1 ^ N) (validBlockNat localConstraints input)
        (compatBlockNat compatPairs input.1)) :=
    (primrec_gammaVertsNat k).comp hcore
  have hVg : Primrec fun p : DominoInput d × ℕ =>
      gammaVertsNat k (coreStatesNat k (p.1.1 ^ N) (validBlockNat localConstraints p.1)
        (compatBlockNat compatPairs p.1.1)) :=
    hVgInput.comp Primrec.fst
  have hreach := primrec_reachableFromNat k N localConstraints compatPairs
  have hedge := primrec_gammaEdgeBoolNat compatPairs
  have htarg : Primrec fun q : (DominoInput d × ℕ) × ℕ =>
      centerSlots.any fun j => decide (digit q.1.1.1 q.2 j = q.1.2) := by
    have hbody : Primrec fun r : ((DominoInput d × ℕ) × ℕ) × ℕ =>
        decide (digit r.1.1.1.1 r.1.2 r.2 = r.1.1.2) :=
      primrec_decide_eq
        (primrec_digit.comp
          (((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
            (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    exact primrec_list_any' (Primrec.const centerSlots) hbody
  have hcyclePair : Primrec fun q : DominoInput d × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      gammaEdgeBoolNat (compatBlockNat compatPairs q.1.1) q.2.1 q.2.2 &&
      listMemBool (reachableFromNat k (q.1.1 ^ N)
        (coreStatesNat k (q.1.1 ^ N) (validBlockNat localConstraints q.1)
          (compatBlockNat compatPairs q.1.1))
        (compatBlockNat compatPairs q.1.1) q.2.2) q.2.1 :=
    Primrec.and.comp
      (hedge.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
      (primrec_listMemBool.comp
        ((hreach.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))).pair
          (Primrec.fst.comp Primrec.snd)))
  have hproj_reach : Primrec fun q : (DominoInput d × ℕ) × (ℕ × ℕ) => (q.1.1, q.2) :=
    (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  have hproj_targ : Primrec fun r : ((DominoInput d × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => (r.1.1, r.2.1) :=
    (Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)
  have hcanReachTarg := primrec_list_any' (hreach.comp hproj_reach) (htarg.comp hproj_targ)
  have hproj_cyc : Primrec fun r : (DominoInput d × (ℕ × ℕ)) × (ℕ × ℕ) => (r.1.1, (r.1.2, r.2)) :=
    (Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  have hhasCycle := primrec_list_any' (hVgInput.comp Primrec.fst) (hcyclePair.comp hproj_cyc)
  have hp_br : Primrec fun r : ((DominoInput d × ℕ) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ) => r.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hu_br : Primrec fun r : ((DominoInput d × ℕ) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ) => r.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hd_br : Primrec fun r : ((DominoInput d × ℕ) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ) => r.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hbr_body := Primrec.and.comp
    (Primrec.and.comp
      (hedge.comp ((Primrec.fst.comp (Primrec.fst.comp hp_br)).pair (hu_br.pair Primrec.snd)))
      (primrec_decide_ne (Primrec.snd.comp Primrec.snd) hd_br))
    (hcanReachTarg.comp (hp_br.pair Primrec.snd))
  have hhasBranch := primrec_list_any' (hVg.comp Primrec.fst) hbr_body
  have hcond1_body := Primrec.and.comp
    (htarg.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
    (hhasCycle.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  have hcond1 := primrec_list_any' hVg hcond1_body
  have hp_c2 : Primrec fun r : ((DominoInput d × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hu_c2 : Primrec fun r : ((DominoInput d × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hcond2_inner_body := Primrec.and.comp
    (hcyclePair.comp ((Primrec.fst.comp hp_c2).pair (hu_c2.pair Primrec.snd)))
    (hhasBranch.comp (hp_c2.pair (hu_c2.pair (Primrec.snd.comp Primrec.snd))))
  have hcond2_inner := primrec_list_any' (hVg.comp Primrec.fst) hcond2_inner_body
  have hcond2 := primrec_list_any' hVg hcond2_inner
  refine (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0))
    (Primrec.const false) (Primrec.or.comp hcond1 hcond2)).of_eq ?_
  intro p
  rfl

/-! ### Section 9: Virtually free decidability and main theorem -/

private lemma heq_fin_fun_apply {α : Type*} {n m : ℕ} (h : n = m)
    {f : Fin n → α} {g : Fin m → α} (hfg : HEq f g) (i : ℕ) (h1 : i < n) (h2 : i < m) :
    f ⟨i, h1⟩ = g ⟨i, h2⟩ := by
  subst h
  exact congr_fun (eq_of_heq hfg) ⟨i, h1⟩

private lemma virtuallyFree_computablePreds (G : Type) [Group G] [Infinite G] {d : ℕ}
    (s : Fin d → G) (hs : Subgroup.closure (Set.range s) = ⊤) (hvf : VirtuallyFree G) :
    ComputablePred (Domino s) ∧
    ComputablePred (SeededDomino s) ∧
    ComputablePred (RecurrentDomino s) := by
  classical
  obtain ⟨k, m, _hk, _hm, r₀, Φ, step, nextR, hΦ_one, hΦ_mul⟩ :=
    exists_coset_decomp G s hs hvf
  let L : ℕ := (Finset.univ : Finset (Fin m × Fin d)).sup fun p => (step p.1 p.2).norm
  have hstep_le : ∀ r i, (step r i).norm ≤ L := fun r i =>
    Finset.le_sup (f := fun p : Fin m × Fin d => (step p.1 p.2).norm) (Finset.mem_univ (r, i))
  let Ball := {u : FreeGroup (Fin k) // u.norm ≤ L}
  have hBall_fin : Finite Ball := by
    let encBall : Ball → Σ n : Fin (L + 1), (Fin n.val → Fin k × Bool) :=
      fun u => ⟨⟨u.1.toWord.length, Nat.lt_succ_of_le u.2⟩, fun i => u.1.toWord[i]⟩
    have henc_inj : Function.Injective encBall := by
      intro u₁ u₂ heq
      apply Subtype.ext
      apply FreeGroup.toWord_injective
      have hlen : u₁.1.toWord.length = u₂.1.toWord.length := by
        have h1 := congr_arg (fun p => p.1.val) heq
        exact h1
      apply List.ext_getElem hlen
      intro i h1 h2
      exact heq_fin_fun_apply hlen (Sigma.ext_iff.mp heq).2 i h1 h2
    exact Finite.of_injective encBall henc_inj
  let : Fintype Ball := Fintype.ofFinite Ball
  let N : ℕ := Fintype.card (Ball × Fin m)
  let eSlot : Ball × Fin m ≃ Fin N := Fintype.equivFin (Ball × Fin m)
  let oneBall : Ball := ⟨1, by simp⟩
  let slot0 : Fin N := eSlot (oneBall, r₀)
  let centerSlots : List (Fin N) := (List.finRange m).map fun r => eSlot (oneBall, r)
  let localConstraints : List (Fin N × Fin N × Fin d) :=
    (List.finRange m).flatMap fun r =>
      (List.finRange d).map fun i =>
        (eSlot (oneBall, r), eSlot (⟨step r i, hstep_le r i⟩, nextR r i), i)
  let compatPairs : Fin k × Bool → List (Fin N × Fin N) := fun dir =>
    (Finset.univ.toList : List (Ball × Fin m)).filterMap fun p =>
      if h : (genDir dir * p.1.1).norm ≤ L then
        some (eSlot (⟨genDir dir * p.1.1, h⟩, p.2), eSlot p)
      else none
  have hmem_localConstraints : ∀ t, t ∈ localConstraints ↔
      ∃ r : Fin m, ∃ i : Fin d,
        t = (eSlot (oneBall, r), eSlot (⟨step r i, hstep_le r i⟩, nextR r i), i) := by
    intro t
    unfold localConstraints
    simp [List.mem_flatMap, List.mem_finRange, eq_comm]
  have hmem_compatPairs : ∀ dir p, p ∈ compatPairs dir ↔
      ∃ (v : Ball) (r : Fin m) (h : (genDir dir * v.1).norm ≤ L),
        p = (eSlot (⟨genDir dir * v.1, h⟩, r), eSlot (v, r)) := by
    intro dir p
    unfold compatPairs
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨⟨v, r⟩, _, hsome⟩
      by_cases h : (genDir dir * v.1).norm ≤ L
      · simp only [h, dite_true, Option.some.injEq] at hsome
        exact ⟨v, r, h, hsome.symm⟩
      · simp [h] at hsome
    · rintro ⟨v, r, h, rfl⟩
      refine ⟨(v, r), Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
      simp [h]
  have hcompat_symm : ∀ A dir c₁ c₂,
      compatBlock compatPairs A (flipDir dir) c₂ c₁ = compatBlock compatPairs A dir c₁ c₂ := by
    intro A dir c₁ c₂
    apply Bool.eq_iff_iff.mpr
    unfold compatBlock
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h p hp
      rcases (hmem_compatPairs dir p).mp hp with ⟨v, r, hv, rfl⟩
      let u : Ball := ⟨genDir dir * v.1, hv⟩
      have hu : (genDir (flipDir dir) * u.1).norm ≤ L := by
        have heq : genDir (flipDir dir) * u.1 = v.1 := by
          simp [u, genDir_flipDir, inv_mul_cancel_left]
        rw [heq]
        exact v.2
      have hp' : (eSlot (⟨genDir (flipDir dir) * u.1, hu⟩, r), eSlot (u, r)) ∈
          compatPairs (flipDir dir) :=
        (hmem_compatPairs (flipDir dir) _).mpr ⟨u, r, hu, rfl⟩
      have heq_sub : (⟨genDir (flipDir dir) * u.1, hu⟩ : Ball) = v := by
        apply Subtype.ext
        simp [u, genDir_flipDir, inv_mul_cancel_left]
      have hres := h _ hp'
      rw [heq_sub] at hres
      exact hres.symm
    · intro h p hp
      rcases (hmem_compatPairs (flipDir dir) p).mp hp with ⟨u, r, hu, rfl⟩
      let v : Ball := ⟨genDir (flipDir dir) * u.1, hu⟩
      have hv : (genDir dir * v.1).norm ≤ L := by
        have heq : genDir dir * v.1 = u.1 := by
          simp [v, genDir_flipDir, mul_inv_cancel_left]
        rw [heq]
        exact u.2
      have hp' : (eSlot (⟨genDir dir * v.1, hv⟩, r), eSlot (v, r)) ∈ compatPairs dir :=
        (hmem_compatPairs dir _).mpr ⟨v, r, hv, rfl⟩
      have heq_sub : (⟨genDir dir * v.1, hv⟩ : Ball) = u := by
        apply Subtype.ext
        simp [v, genDir_flipDir, mul_inv_cancel_left]
      have hres := h _ hp'
      rw [heq_sub] at hres
      exact hres.symm
  -- Block coding forward: valid configuration x gives valid tree tiling Y
  have hcode_fwd : ∀ (input : DominoInput d) (hA : 0 < input.1) (x : G → Fin input.1),
      AvoidsForbidden s input x →
      ∃ Y : FreeGroup (Fin k) → ℕ,
        IsValidTreeTiling (input.1 ^ N) (validBlock localConstraints input)
          (compatBlock compatPairs input.1) Y ∧
        (∀ w (u : Ball) (r : Fin m),
          digit input.1 (Y w) (eSlot (u, r)).val = (x (Φ (w * u.1, r))).val) := by
    intro input hA x hx
    let Y : FreeGroup (Fin k) → ℕ := fun w =>
      encodeTuple fun j : Fin N =>
        let p := eSlot.symm j
        x (Φ (w * p.1.1, p.2))
    have hdig : ∀ w (u : Ball) (r : Fin m),
        digit input.1 (Y w) (eSlot (u, r)).val = (x (Φ (w * u.1, r))).val := by
      intro w u r
      dsimp only [Y]
      rw [digit_encodeTuple hA]
      simp
    refine ⟨Y, ⟨fun w => ⟨encodeTuple_lt _, ?_⟩, fun w dir => ?_⟩, hdig⟩
    · unfold validBlock
      rw [List.all_eq_true]
      intro t ht
      rcases (hmem_localConstraints t).mp ht with ⟨r, i, rfl⟩
      rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, listMemBool_eq_true]
      rw [hdig w oneBall r, hdig w ⟨step r i, hstep_le r i⟩ (nextR r i)]
      have h1 : Φ (w * oneBall.1, r) = Φ (w, r) := by simp [oneBall]
      have h2 : Φ (w * step r i, nextR r i) = Φ (w, r) * s i := (hΦ_mul w r i).symm
      rw [h1, h2]
      exact hx (Φ (w, r)) i
    · unfold compatBlock
      rw [List.all_eq_true]
      intro p hp
      rcases (hmem_compatPairs dir p).mp hp with ⟨v, r, hv, rfl⟩
      rw [decide_eq_true_eq, hdig w ⟨genDir dir * v.1, hv⟩ r, hdig (w * genDir dir) v r, mul_assoc]
  -- Block coding backward: valid tree tiling Y gives valid configuration x
  have hcode_bwd : ∀ (input : DominoInput d) (hA : 0 < input.1) (Y : FreeGroup (Fin k) → ℕ),
      IsValidTreeTiling (input.1 ^ N) (validBlock localConstraints input)
        (compatBlock compatPairs input.1) Y →
      ∃ x : G → Fin input.1,
        AvoidsForbidden s input x ∧
        (∀ w r, (x (Φ (w, r))).val = digit input.1 (Y w) (eSlot (oneBall, r)).val) := by
    intro input hA Y hY
    have hconsist : ∀ (n : ℕ) (w : FreeGroup (Fin k)) (u : Ball),
        u.1.norm = n → ∀ r : Fin m,
          digit input.1 (Y w) (eSlot (u, r)).val =
          digit input.1 (Y (w * u.1)) (eSlot (oneBall, r)).val := by
      intro n
      induction n with
      | zero =>
        intro w u hu r
        have hu1 : u = oneBall := Subtype.ext (FreeGroup.norm_eq_zero.mp hu)
        subst hu1
        simp [oneBall]
      | succ n ih =>
        intro w u hu r
        cases hL : u.1.toWord with
        | nil =>
          have : u.1.norm = 0 := by simp [FreeGroup.norm, hL]
          omega
        | cons dir rest =>
          have hred_u : FreeGroup.IsReduced (dir :: rest) :=
            hL ▸ FreeGroup.isReduced_toWord (x := u.1)
          have hred_rest : FreeGroup.IsReduced rest := isReduced_of_cons hred_u
          let v : FreeGroup (Fin k) := FreeGroup.mk rest
          have hv_word : v.toWord = rest := toWord_mk_of_isReduced hred_rest
          have hv_norm : v.norm = n := by
            have hlen : u.1.toWord.length = n + 1 := hu
            rw [hL, List.length_cons] at hlen
            change v.toWord.length = n
            rw [hv_word]
            omega
          have hv_le : v.norm ≤ L := by
            have hu_le : u.1.norm ≤ L := u.2
            omega
          have hu_eq : genDir dir * v = u.1 := by
            apply FreeGroup.toWord_injective
            rw [genDir_eq_mk, FreeGroup.mul_mk, List.singleton_append, toWord_mk_of_isReduced hred_u]
            exact hL.symm
          have hv_ball : (genDir dir * (⟨v, hv_le⟩ : Ball).1).norm ≤ L := by
            rw [hu_eq]
            exact u.2
          have hpair : (eSlot (⟨genDir dir * v, hv_ball⟩, r), eSlot (⟨v, hv_le⟩, r)) ∈
              compatPairs dir :=
            (hmem_compatPairs dir _).mpr ⟨⟨v, hv_le⟩, r, hv_ball, rfl⟩
          have hstep := List.all_eq_true.mp (hY.2 w dir) _ hpair
          rw [decide_eq_true_eq] at hstep
          have hu_sub : (⟨genDir dir * v, hv_ball⟩ : Ball) = u := Subtype.ext hu_eq
          rw [hu_sub] at hstep
          rw [hstep, ih (w * genDir dir) ⟨v, hv_le⟩ hv_norm r, mul_assoc, hu_eq]
    let x : G → Fin input.1 := fun g =>
      let p := Φ.symm g
      ⟨digit input.1 (Y p.1) (eSlot (oneBall, p.2)).val, Nat.mod_lt _ hA⟩
    have hx_val : ∀ w r, (x (Φ (w, r))).val = digit input.1 (Y w) (eSlot (oneBall, r)).val := by
      intro w r
      simp [x]
    refine ⟨x, fun g i => ?_, hx_val⟩
    rcases Φ.surjective g with ⟨⟨w, r⟩, rfl⟩
    rw [hΦ_mul w r i, hx_val w r, hx_val (w * step r i) (nextR r i)]
    have hcons := hconsist (step r i).norm w ⟨step r i, hstep_le r i⟩ rfl (nextR r i)
    rw [← hcons]
    have hvalid := List.all_eq_true.mp (hY.1 w).2
      (eSlot (oneBall, r), eSlot (⟨step r i, hstep_le r i⟩, nextR r i), i)
      ((hmem_localConstraints _).mpr ⟨r, i, rfl⟩)
    rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, listMemBool_eq_true] at hvalid
    exact hvalid
  -- Bridge the Fin-indexed deciders to the pure-Nat primitive recursive deciders
  let localConstraintsNat : List (ℕ × ℕ × Fin d) :=
    localConstraints.map fun t => (t.1.val, t.2.1.val, t.2.2)
  let compatPairsNat : List (List (ℕ × ℕ)) :=
    (allDirs k).map fun dir => (compatPairs dir).map fun p => (p.1.val, p.2.val)
  let centerSlotsNat : List ℕ := centerSlots.map Fin.val
  have hvalidNat : ∀ input c,
      validBlockNat localConstraintsNat input c = validBlock localConstraints input c := by
    intro input c
    unfold validBlockNat validBlock
    simp [localConstraintsNat, List.all_map, Function.comp_def]
  have hcompatNat : ∀ A dir c₁ c₂,
      compatBlockNat compatPairsNat A (dirToNat dir) c₁ c₂ =
      compatBlock compatPairs A dir c₁ c₂ := by
    intro A dir c₁ c₂
    unfold compatBlockNat compatBlock
    have hget : compatPairsNat.getD (dirToNat dir) [] =
        (compatPairs dir).map fun p => (p.1.val, p.2.val) := by
      dsimp only [compatPairsNat]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, getElem?_allDirs_dirToNat,
        Option.map_some, Option.getD_some]
    rw [hget, List.all_map]
    rfl
  have hdom_eq : decideDominoNat k N localConstraintsNat compatPairsNat =
      decideDomino localConstraints compatPairs := by
    funext input
    unfold decideDominoNat decideDomino
    by_cases h0 : input.1 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [coreStatesNat_eq (hvalidNat input) (hcompatNat input.1)]
  have hseed_eq : decideSeededNat k N localConstraintsNat compatPairsNat slot0.val =
      decideSeeded localConstraints compatPairs slot0 := by
    funext p
    unfold decideSeededNat decideSeeded
    by_cases h0 : p.1.1 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [coreStatesNat_eq (hvalidNat p.1) (hcompatNat p.1.1)]
  have hrec_eq : decideRecurrentNat k N localConstraintsNat compatPairsNat centerSlotsNat =
      decideRecurrent localConstraints compatPairs centerSlots := by
    funext p
    unfold decideRecurrentNat decideRecurrent
    by_cases h0 : p.1.1 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [coreStatesNat_eq (hvalidNat p.1) (hcompatNat p.1.1)]
      have htarg_eq : (fun c => centerSlotsNat.any fun j => decide (digit p.1.1 c j = p.2)) =
          (fun c => centerSlots.any fun j => decide (digit p.1.1 c j.val = p.2)) := by
        funext c
        simp [centerSlotsNat, List.any_map, Function.comp_def]
      rw [htarg_eq, hasRecurrentWitnessNat_eq (hcompatNat p.1.1)]
  -- Now prove correctness of all three deciders and lift Primrec to ComputablePred
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Domino
    refine ComputablePred.computable_iff.mpr
      ⟨decideDomino localConstraints compatPairs,
        hdom_eq ▸ (primrec_decideDominoNat k N localConstraintsNat compatPairsNat).to_comp, ?_⟩
    funext input
    apply propext
    unfold decideDomino
    by_cases hA0 : input.1 = 0
    · simp only [hA0, ↓reduceIte, iff_true]
      rintro ⟨x, _⟩
      exact Fin.elim0 (hA0 ▸ x 1)
    · have hA : 0 < input.1 := Nat.pos_of_ne_zero hA0
      simp only [hA0, ↓reduceIte, decide_eq_true_eq]
      unfold Domino
      rw [← not_iff_not, not_not]
      change (∃ x : G → Fin input.1, AvoidsForbidden s input x) ↔
        coreStates k (input.1 ^ N) (validBlock localConstraints input)
          (compatBlock compatPairs input.1) ≠ []
      rw [← exists_tiling_iff (hcompat_symm input.1)]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨Y, hY, _⟩ := hcode_fwd input hA x hx
        exact ⟨Y, hY⟩
      · rintro ⟨Y, hY⟩
        obtain ⟨x, hx, _⟩ := hcode_bwd input hA Y hY
        exact ⟨x, hx⟩
  · -- 2. SeededDomino
    refine ComputablePred.computable_iff.mpr
      ⟨decideSeeded localConstraints compatPairs slot0,
        hseed_eq ▸ (primrec_decideSeededNat k N localConstraintsNat compatPairsNat slot0.val).to_comp, ?_⟩
    funext ⟨input, a⟩
    apply propext
    unfold decideSeeded
    by_cases hA0 : input.1 = 0
    · simp only [hA0, ↓reduceIte, Bool.false_eq_true, iff_false]
      rintro ⟨x, _, _⟩
      exact Fin.elim0 (hA0 ▸ x 1)
    · have hA : 0 < input.1 := Nat.pos_of_ne_zero hA0
      simp only [hA0, ↓reduceIte, List.any_eq_true]
      rw [← exists_seeded_tiling_iff (hcompat_symm input.1) (fun c => decide (digit input.1 c slot0.val = a))]
      unfold SeededDomino
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨x, hx, h1⟩
        obtain ⟨Y, hY, hdig⟩ := hcode_fwd input hA x hx
        refine ⟨Y, hY, ?_⟩
        have h := hdig 1 oneBall r₀
        simpa [slot0, oneBall, hΦ_one, h1] using h
      · rintro ⟨Y, hY, h1⟩
        obtain ⟨x, hx, hxval⟩ := hcode_bwd input hA Y hY
        refine ⟨x, hx, ?_⟩
        have h := hxval 1 r₀
        simpa [slot0, hΦ_one, h1] using h
  · -- 3. RecurrentDomino
    refine ComputablePred.computable_iff.mpr
      ⟨decideRecurrent localConstraints compatPairs centerSlots,
        hrec_eq ▸ (primrec_decideRecurrentNat k N localConstraintsNat compatPairsNat centerSlotsNat).to_comp, ?_⟩
    funext ⟨input, a⟩
    apply propext
    unfold decideRecurrent
    by_cases hA0 : input.1 = 0
    · simp only [hA0, ↓reduceIte, Bool.false_eq_true, iff_false]
      rintro ⟨x, _, _⟩
      exact Fin.elim0 (hA0 ▸ x 1)
    · have hA : 0 < input.1 := Nat.pos_of_ne_zero hA0
      simp only [hA0, ↓reduceIte]
      rw [← exists_recurrent_tiling_iff (hcompat_symm input.1)]
      have hinf_equiv : ∀ (x : G → Fin input.1),
          {g : G | (x g).val = a}.Infinite ↔
            {w : FreeGroup (Fin k) | ∃ r : Fin m, (x (Φ (w, r))).val = a}.Infinite := by
        intro x
        let Pset : Set (FreeGroup (Fin k) × Fin m) := {p | (x (Φ p)).val = a}
        let Wset : Set (FreeGroup (Fin k)) := {w | ∃ r : Fin m, (x (Φ (w, r))).val = a}
        have hG_eq : {g : G | (x g).val = a} = Φ '' Pset := by
          ext g
          simp only [Set.mem_ofPred_eq, Set.mem_image, Pset]
          constructor
          · intro hg
            exact ⟨Φ.symm g, by simpa using hg, Φ.apply_symm_apply g⟩
          · rintro ⟨p, hp, rfl⟩
            exact hp
        have hW_eq : Wset = Prod.fst '' Pset := by
          ext w
          simp [Wset, Pset]
        rw [hG_eq, Set.infinite_image_iff Φ.injective.injOn]
        constructor
        · intro hPinf
          by_contra hWfin
          have hWfin' : Wset.Finite := Set.not_infinite.mp hWfin
          have hsub : Pset ⊆ Wset ×ˢ (Set.univ : Set (Fin m)) := by
            rintro ⟨w, r⟩ hp
            exact ⟨⟨r, hp⟩, trivial⟩
          exact hPinf ((hWfin'.prod Set.finite_univ).subset hsub)
        · intro hWinf
          change Wset.Infinite at hWinf
          rw [hW_eq] at hWinf
          exact hWinf.of_image Prod.fst
      have htarg_iff : ∀ (c : ℕ),
          (centerSlots.any fun j => decide (digit input.1 c j.val = a)) = true ↔
            ∃ r : Fin m, digit input.1 c (eSlot (oneBall, r)).val = a := by
        intro c
        simp [centerSlots, List.any_eq_true, List.mem_finRange]
      unfold RecurrentDomino
      constructor
      · rintro ⟨x, hx, hinf⟩
        obtain ⟨Y, hY, hdig⟩ := hcode_fwd input hA x hx
        refine ⟨Y, hY, ?_⟩
        have hWinf := (hinf_equiv x).mp hinf
        have hset_eq : {w : FreeGroup (Fin k) |
            (centerSlots.any fun j => decide (digit input.1 (Y w) j.val = a)) = true} =
            {w : FreeGroup (Fin k) | ∃ r : Fin m, (x (Φ (w, r))).val = a} := by
          ext w
          simp only [Set.mem_ofPred_eq, htarg_iff]
          refine exists_congr fun r => ?_
          have h := hdig w oneBall r
          simp only [oneBall, mul_one] at h
          rw [h]
        rwa [hset_eq]
      · rintro ⟨Y, hY, hinf⟩
        obtain ⟨x, hx, hxval⟩ := hcode_bwd input hA Y hY
        refine ⟨x, hx, (hinf_equiv x).mpr ?_⟩
        have hset_eq : {w : FreeGroup (Fin k) | ∃ r : Fin m, (x (Φ (w, r))).val = a} =
            {w : FreeGroup (Fin k) |
              (centerSlots.any fun j => decide (digit input.1 (Y w) j.val = a)) = true} := by
          ext w
          simp only [Set.mem_ofPred_eq, htarg_iff]
          refine exists_congr fun r => ?_
          rw [hxval w r]
        rwa [hset_eq]

private lemma h1_proof : OMA.R_arxiv_2312_08911_R1.H1 := by
  intro G _ _ d s hs
  exact ⟨virtuallyFree_computablePreds G s hs,
    computablePred_domino_of_seeded s,
    computablePred_domino_of_recurrent s⟩

end OMA.P_arxiv_2312_08911_R1_H1

theorem OMA.solution : OMA.R_arxiv_2312_08911_R1.H1 :=
  OMA.P_arxiv_2312_08911_R1_H1.h1_proof
