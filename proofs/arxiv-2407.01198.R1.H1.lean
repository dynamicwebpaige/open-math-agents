import OMAReductions.R_arxiv_2407_01198_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of `arxiv-2407.01198.R1.H1` (Dirac's 1952 Topological `K₄` Theorem)

Every finite simple graph `G` with minimum degree at least `3` contains a `K₄`-subdivision
(four distinct branch vertices joined pairwise by six internally vertex-disjoint simple paths).

We prove the stronger inductive statement: every finite connected simple graph `G` on `n ≥ 4`
vertices that has an edge `a ~ b` such that every vertex `z ∉ {a, b}` has `G.degree z ≥ 3`
contains a `K₄`-subdivision.

Proof by strong induction on `n = Fintype.card V`:
1. Base case `n = 4`: the two vertices outside `{a, b}` each have degree 3, so `G = K₄`.
2. Cut-vertex `v`: pick a connected component `C` of `G - v` avoiding `{a, b}`, and recurse
   on `G[C ∪ {v}]` with an edge `v ~ u` (`u ∈ C`).
3. 2-vertex cut `{x, y}` (no cut-vertex): pick disjoint components `C₁, C₂` of `G - {x, y}`
   with `{a, b} ∩ C₁ = ∅`, recurse on `G[C₁ ∪ {x, y}] + xy`, and replace any virtual edge `xy`
   by a simple `x`–`y` path through `C₂`.
4. 3-connected (`n ≥ 5`, no 1-cut or 2-cut): every vertex has degree at least 3.
   - If `a` and `b` share two common neighbors `z₁ ≠ z₂`, a simple path between `z₁` and `z₂`
     in `G - {a, b}` completes an immediate `K₄`-subdivision on `{a, b, z₁, z₂}`.
   - Otherwise `a` and `b` share at most one common neighbor; contracting `a ~ b` produces a
     smaller connected graph satisfying the inductive hypothesis, and any `K₄`-subdivision
     in the contraction uncontracts to a `K₄`-subdivision in `G` (because `K₄` has max degree 3).
-/

namespace DiracK4

/-- A topological `K₄` (`K₄`-subdivision) in a simple graph `G`. -/
def HasK4Subdivision {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (u : Fin 4 → V) (p : ∀ (i j : Fin 4), i < j → G.Walk (u i) (u j)),
    Function.Injective u ∧
    (∀ (i j : Fin 4) (h : i < j), (p i j h).IsPath) ∧
    (∀ (i j k : Fin 4) (h : i < j), u k ∈ (p i j h).support → k = i ∨ k = j) ∧
    (∀ (i₁ j₁ : Fin 4) (h₁ : i₁ < j₁) (i₂ j₂ : Fin 4) (h₂ : i₂ < j₂),
      (i₁, j₁) ≠ (i₂, j₂) →
      ∀ w, w ∈ (p i₁ j₁ h₁).support → w ∈ (p i₂ j₂ h₂).support →
        w = u i₁ ∨ w = u j₁)

/-- Condition 3 of `HasK4Subdivision` follows automatically from injectivity of `u` and
pairwise internal disjointness of the six paths. -/
lemma hasK4Subdivision_of_disjoint {V : Type} {G : SimpleGraph V}
    (u : Fin 4 → V) (p : ∀ (i j : Fin 4), i < j → G.Walk (u i) (u j))
    (hu : Function.Injective u)
    (hpath : ∀ (i j : Fin 4) (h : i < j), (p i j h).IsPath)
    (hdisj : ∀ (i₁ j₁ : Fin 4) (h₁ : i₁ < j₁) (i₂ j₂ : Fin 4) (h₂ : i₂ < j₂),
      (i₁, j₁) ≠ (i₂, j₂) →
      ∀ w, w ∈ (p i₁ j₁ h₁).support → w ∈ (p i₂ j₂ h₂).support →
        w = u i₁ ∨ w = u j₁) :
    HasK4Subdivision G := by
  refine ⟨u, p, hu, hpath, ?_, hdisj⟩
  intro i j k hij hmem
  by_contra hk
  push Not at hk
  rcases hk with ⟨hki, hkj⟩
  rcases lt_or_gt_of_ne hki with hlt | hgt
  · have hneq : (i, j) ≠ (k, i) := by
      intro heq
      exact hki (congrArg Prod.fst heq).symm
    have hstart : u k ∈ (p k i hlt).support := SimpleGraph.Walk.start_mem_support _
    rcases hdisj i j hij k i hlt hneq (u k) hmem hstart with h1 | h2
    · exact hki (hu h1)
    · exact hkj (hu h2)
  · have hneq : (i, j) ≠ (i, k) := by
      intro heq
      exact hkj (congrArg Prod.snd heq).symm
    have hend : u k ∈ (p i k hgt).support := SimpleGraph.Walk.end_mem_support _
    rcases hdisj i j hij i k hgt hneq (u k) hmem hend with h1 | h2
    · exact hki (hu h1)
    · exact hkj (hu h2)

/-- An injective graph homomorphism preserves `HasK4Subdivision`. -/
lemma HasK4Subdivision.map_inj {V W : Type} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) (hK : HasK4Subdivision H) :
    HasK4Subdivision G := by
  obtain ⟨u, p, hu, hpath, _, hdisj⟩ := hK
  refine hasK4Subdivision_of_disjoint (f ∘ u) (fun i j h => (p i j h).map f)
    (hf.comp hu) ?_ ?_
  · intro i j h
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact (hpath i j h).support_nodup.map hf
  · intro i₁ j₁ h₁ i₂ j₂ h₂ hneq w hw1 hw2
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw1 hw2
    obtain ⟨v₁, hv₁, rfl⟩ := hw1
    obtain ⟨v₂, hv₂, hv12⟩ := hw2
    have hveq : v₂ = v₁ := hf hv12
    subst v₂
    rcases hdisj i₁ j₁ h₁ i₂ j₂ h₂ hneq v₁ hv₁ hv₂ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Along any walk from a vertex satisfying `P` to one not satisfying `P`, there is an edge
crossing from `P` to `¬ P`. -/
lemma exists_edge_leaving_set {V : Type} {G : SimpleGraph V} {s t : V}
    (P : V → Prop) (w : G.Walk s t) (hs : P s) (ht : ¬ P t) :
    ∃ a b : V, P a ∧ ¬ P b ∧ G.Adj a b := by
  induction w with
  | nil => exact absurd hs ht
  | @cons x y z hxy q ih =>
    by_cases hy : P y
    · exact ih hy ht
    · exact ⟨x, y, hs, hy, hxy⟩

/-- If `z ∈ S` and every `G`-neighbor of `z` lies in `S`, then `z` has the same degree in
`G.induce S` as in `G`. -/
lemma degree_induce_eq {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [DecidablePred (· ∈ S)] [Fintype S]
    {z : V} (hz : z ∈ S) (hclosed : ∀ y, G.Adj z y → y ∈ S) :
    (G.induce S).degree ⟨z, hz⟩ = G.degree z := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.degree]
  refine Finset.card_bij (fun (w : S) _ => w.val) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact ⟨⟨y, hclosed y hy⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hy, rfl⟩

/-- Every non-nil walk between distinct vertices decomposes as `cons`. -/
lemma exists_cons_of_ne {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hab : a ≠ b) :
    ∃ (c : V) (h : G.Adj a c) (r : G.Walk c b), p = .cons h r := by
  cases p with
  | nil => exact absurd rfl hab
  | cons h r => exact ⟨_, h, r, rfl⟩

/-- Lift a walk in an induced subgraph `G.induce T` directly into `G`. -/
def liftInduceWalk {V : Type} {G : SimpleGraph V} {T : Set V} :
    ∀ {s t : T}, (G.induce T).Walk s t → G.Walk s.val t.val
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (show G.Adj _ _ from h) (liftInduceWalk p)

lemma liftInduceWalk_support {V : Type} {G : SimpleGraph V} {T : Set V}
    {s t : T} (p : (G.induce T).Walk s t) :
    (liftInduceWalk p).support = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | @cons u v _ h p ih =>
    change (SimpleGraph.Walk.cons (show G.Adj u.val v.val from h) (liftInduceWalk p)).support = _
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons, ih]

lemma liftInduceWalk_isPath {V : Type} {G : SimpleGraph V} {T : Set V}
    {s t : T} (p : (G.induce T).Walk s t) (hp : p.IsPath) :
    (liftInduceWalk p).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, liftInduceWalk_support]
  exact hp.support_nodup.map Subtype.val_injective

/-- Concatenating two simple paths that share only their junction vertex gives a simple path. -/
lemma isPath_append_of_inter_eq {V : Type} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x, x ∈ p.support → x ∈ q.support → x = v) :
    (p.append q).IsPath :=
  OMA.R_arxiv_2407_01198_R1.isPath_append_of_inter_eq hp hq hinter

/-! ### Base case: `|V| = 4` -/

lemma k4_of_card_four {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 4)
    (a b : V) (hab : G.Adj a b)
    (hdeg : ∀ z : V, z ≠ a → z ≠ b → 3 ≤ G.degree z) :
    HasK4Subdivision G := by
  have hab_ne : a ≠ b := hab.ne
  have hcompl_card : (({a, b} : Finset V)ᶜ).card = 2 := by
    rw [Finset.card_compl, Finset.card_pair hab_ne, hcard]
  obtain ⟨c, d, hcd, hcompl_eq⟩ := Finset.card_eq_two.mp hcompl_card
  have hmem_compl : ∀ x : V, x ∈ ({a, b} : Finset V)ᶜ ↔ x ≠ a ∧ x ≠ b := by
    intro x
    simp [Finset.mem_compl, Finset.mem_singleton]
  have hc_ne : c ≠ a ∧ c ≠ b := (hmem_compl c).mp (hcompl_eq ▸ Finset.mem_insert_self c {d})
  have hd_ne : d ≠ a ∧ d ≠ b := (hmem_compl d).mp (hcompl_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
  have hadj_of_deg3 : ∀ z w : V, 3 ≤ G.degree z → z ≠ w → G.Adj z w := by
    intro z w hz hzw
    have hsub : G.neighborFinset z ⊆ ({z} : Finset V)ᶜ := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      simp [hx.ne']
    have hcard_compl : (({z} : Finset V)ᶜ).card = 3 := by
      rw [Finset.card_compl, Finset.card_singleton, hcard]
    have heq : G.neighborFinset z = ({z} : Finset V)ᶜ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_compl, SimpleGraph.card_neighborFinset_eq_degree]; exact hz)
    have hw : w ∈ G.neighborFinset z := by
      rw [heq]
      simp [hzw.symm]
    exact (SimpleGraph.mem_neighborFinset G z w).mp hw
  have hca : G.Adj c a := hadj_of_deg3 c a (hdeg c hc_ne.1 hc_ne.2) hc_ne.1
  have hcb : G.Adj c b := hadj_of_deg3 c b (hdeg c hc_ne.1 hc_ne.2) hc_ne.2
  have hcd_adj : G.Adj c d := hadj_of_deg3 c d (hdeg c hc_ne.1 hc_ne.2) hcd
  have hda : G.Adj d a := hadj_of_deg3 d a (hdeg d hd_ne.1 hd_ne.2) hd_ne.1
  have hdb : G.Adj d b := hadj_of_deg3 d b (hdeg d hd_ne.1 hd_ne.2) hd_ne.2
  let u : Fin 4 → V := ![a, b, c, d]
  have hu_inj : Function.Injective u := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢
    · exact absurd hij hab_ne
    · exact absurd hij hc_ne.1.symm
    · exact absurd hij hd_ne.1.symm
    · exact absurd hij hab_ne.symm
    · exact absurd hij hc_ne.2.symm
    · exact absurd hij hd_ne.2.symm
    · exact absurd hij hc_ne.1
    · exact absurd hij hc_ne.2
    · exact absurd hij hcd
    · exact absurd hij hd_ne.1
    · exact absurd hij hd_ne.2
    · exact absurd hij hcd.symm
  have hadj_all : ∀ i j : Fin 4, i < j → G.Adj (u i) (u j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢
    · exact hab
    · exact hca.symm
    · exact hda.symm
    · exact hcb.symm
    · exact hdb.symm
    · exact hcd_adj
  refine hasK4Subdivision_of_disjoint u (fun i j h => (hadj_all i j h).toWalk) hu_inj ?_ ?_
  · intro i j h
    exact (hadj_all i j h).isPath_toWalk
  · intro i₁ j₁ h₁ _ _ _ _ w hw1 _
    simpa [SimpleGraph.Adj.toWalk] using hw1

/-! ### Case 1: 1-vertex cut -/

lemma cut_vertex_reduction {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (a b : V) (hab : G.Adj a b)
    (hdeg : ∀ z : V, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (v : V) (hcut : ¬ (G.induce {x : V | x ≠ v}).Connected) :
    ∃ (S : Set V) (_ : DecidablePred (· ∈ S)) (_ : Fintype S),
      4 ≤ Fintype.card S ∧ Fintype.card S < Fintype.card V ∧
      (G.induce S).Connected ∧
      ∃ a' b' : S, (G.induce S).Adj a' b' ∧
        ∀ z : S, z ≠ a' → z ≠ b' → 3 ≤ (G.induce S).degree z := by
  classical
  let T : Set V := {x : V | x ≠ v}
  let Gv : SimpleGraph T := G.induce T
  have hT_nonempty : Nonempty T := by
    by_cases hav : a = v
    · exact ⟨⟨b, fun hbv => hab.ne (hav.trans hbv.symm)⟩⟩
    · exact ⟨⟨a, hav⟩⟩
  have hnot_pre : ¬ Gv.Preconnected := fun hpre => hcut ⟨hpre⟩
  rw [SimpleGraph.Preconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨s₀, t₀, hst_not⟩ := hnot_pre
  -- Choose a vertex `w₀ ∈ T` whose component `C` in `Gv` avoids both `a` and `b`.
  have hw_exists : ∃ w₀ y₀ : T, ¬ Gv.Reachable w₀ y₀ ∧
      (∀ ha : a ∈ T, ¬ Gv.Reachable w₀ ⟨a, ha⟩) ∧
      (∀ hb : b ∈ T, ¬ Gv.Reachable w₀ ⟨b, hb⟩) := by
    by_cases hav : a = v
    · have hbv : b ∈ T := fun h => hab.ne (hav.trans h.symm)
      by_cases hs : Gv.Reachable s₀ ⟨b, hbv⟩
      · refine ⟨t₀, ⟨b, hbv⟩, ?_, fun ha => absurd hav ha, ?_⟩
        · intro htb; exact hst_not (hs.trans htb.symm)
        · intro _ htb; exact hst_not (hs.trans htb.symm)
      · exact ⟨s₀, ⟨b, hbv⟩, hs, fun ha => absurd hav ha, fun _ => hs⟩
    · have haT : a ∈ T := hav
      by_cases hbv : b = v
      · by_cases hs : Gv.Reachable s₀ ⟨a, haT⟩
        · refine ⟨t₀, ⟨a, haT⟩, ?_, ?_, fun hb => absurd hbv hb⟩
          · intro hta; exact hst_not (hs.trans hta.symm)
          · intro _ hta; exact hst_not (hs.trans hta.symm)
        · exact ⟨s₀, ⟨a, haT⟩, hs, fun _ => hs, fun hb => absurd hbv hb⟩
      · have hbT : b ∈ T := hbv
        have hab_reach : Gv.Reachable ⟨a, haT⟩ ⟨b, hbT⟩ := SimpleGraph.Adj.reachable hab
        by_cases hs : Gv.Reachable s₀ ⟨a, haT⟩
        · refine ⟨t₀, ⟨a, haT⟩, ?_, ?_, ?_⟩
          · intro hta; exact hst_not (hs.trans hta.symm)
          · intro _ hta; exact hst_not (hs.trans hta.symm)
          · intro _ htb; exact hst_not (hs.trans (hab_reach.trans htb.symm))
        · refine ⟨s₀, ⟨a, haT⟩, hs, fun _ => hs, ?_⟩
          intro _ hsb; exact hs (hsb.trans hab_reach.symm)
  obtain ⟨w₀, y₀, hwy, hwa, hwb⟩ := hw_exists
  let C : Set V := {x : V | ∃ hx : x ∈ T, Gv.Reachable w₀ ⟨x, hx⟩}
  let S : Set V := {x : V | x = v ∨ x ∈ C}
  have hw_mem_C : w₀.val ∈ C := ⟨w₀.property, SimpleGraph.Reachable.refl w₀⟩
  have hy_not_S : y₀.val ∉ S := by
    rintro (hyv | ⟨hyT, hyr⟩)
    · exact y₀.property hyv
    · exact hwy hyr
  have hC_closed : ∀ z ∈ C, ∀ y : V, G.Adj z y → y ∈ S := by
    intro z ⟨hzT, hzr⟩ y hzy
    by_cases hyv : y = v
    · exact Or.inl hyv
    · exact Or.inr ⟨hyv, hzr.trans (SimpleGraph.Adj.reachable hzy)⟩
  have hC_deg : ∀ z ∈ C, 3 ≤ G.degree z := by
    intro z ⟨hzT, hzr⟩
    refine hdeg z ?_ ?_
    · rintro rfl; exact hwa hzT hzr
    · rintro rfl; exact hwb hzT hzr
  have hcard_lt : Fintype.card S < Fintype.card V := by
    have hss : S.toFinset ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro hall
      have : y₀.val ∈ S.toFinset := by rw [hall]; exact Finset.mem_univ _
      exact hy_not_S (Set.mem_toFinset.mp this)
    simpa [Set.toFinset_card] using Finset.card_lt_card hss
  -- Find an edge from `C` to `v` using connectedness of `G`.
  obtain ⟨pwy⟩ := hconn w₀.val y₀.val
  have hy_not_C : y₀.val ∉ C := fun h => hy_not_S (Or.inr h)
  obtain ⟨u, u', huC, hu'notC, huu'⟩ := exists_edge_leaving_set (· ∈ C) pwy hw_mem_C hy_not_C
  have hu'_eq_v : u' = v := by
    rcases hC_closed u huC u' huu' with rfl | hmem
    · rfl
    · exact absurd hmem hu'notC
  subst u'
  have hvS : v ∈ S := Or.inl rfl
  have huS : u ∈ S := Or.inr huC
  -- Every vertex of `C` is reachable from `u` inside `G.induce S`.
  have hC_reach : ∀ z (hz : z ∈ C), (G.induce S).Reachable ⟨u, huS⟩ ⟨z, Or.inr hz⟩ := by
    intro z hz
    obtain ⟨hzT, hzr⟩ := hz
    obtain ⟨huT, hur⟩ := huC
    have hreach_Gv : Gv.Reachable ⟨u, huT⟩ ⟨z, hzT⟩ := hur.symm.trans hzr
    obtain ⟨q⟩ := hreach_Gv
    have hq_mem : ∀ x ∈ q.support, x.val ∈ S := by
      intro x hx
      have hrx : Gv.Reachable ⟨u, huT⟩ x := (q.takeUntil x hx).reachable
      exact Or.inr ⟨x.property, hur.trans hrx⟩
    -- Lift `q` along the inclusion `q.support ⊆ S`.
    have hlift : ∀ {s t : T} (r : Gv.Walk s t)
        (hr : ∀ x ∈ r.support, x.val ∈ S),
        (G.induce S).Reachable ⟨s.val, hr s (SimpleGraph.Walk.start_mem_support r)⟩
          ⟨t.val, hr t (SimpleGraph.Walk.end_mem_support r)⟩ := by
      intro s t r
      induction r with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy r ih =>
        intro hr
        have hxS : x.val ∈ S := hr x (SimpleGraph.Walk.start_mem_support _)
        have hyS : y.val ∈ S := hr y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
        have hstep : (G.induce S).Adj ⟨x.val, hxS⟩ ⟨y.val, hyS⟩ := hxy
        exact (SimpleGraph.Adj.reachable hstep).trans
          (ih (fun w hw => hr w (List.mem_cons_of_mem _ hw)))
    exact hlift q hq_mem
  have hS_conn : (G.induce S).Connected := by
    have : Nonempty S := ⟨⟨v, hvS⟩⟩
    refine ⟨?_⟩
    intro x y
    have hto_v : ∀ z : S, (G.induce S).Reachable ⟨v, hvS⟩ z := by
      intro z
      rcases z.property with hzv | hzC
      · have : z = ⟨v, hvS⟩ := Subtype.ext hzv
        rw [this]
      · have hvu : (G.induce S).Adj ⟨v, hvS⟩ ⟨u, huS⟩ := huu'.symm
        exact (SimpleGraph.Adj.reachable hvu).trans (hC_reach z.val hzC)
    exact (hto_v x).symm.trans (hto_v y)
  have hS_deg : ∀ z : S, z ≠ ⟨v, hvS⟩ → z ≠ ⟨u, huS⟩ → 3 ≤ (G.induce S).degree z := by
    intro z hzv _
    have hzC : z.val ∈ C := z.property.resolve_left (fun h => hzv (Subtype.ext h))
    have heq : (G.induce S).degree z = G.degree z.val :=
      degree_induce_eq z.property (hC_closed z.val hzC)
    rw [heq]
    exact hC_deg z.val hzC
  have hcard_ge4 : 4 ≤ Fintype.card S := by
    have hwS : w₀.val ∈ S := Or.inr hw_mem_C
    have hdeg_w : (G.induce S).degree ⟨w₀.val, hwS⟩ = G.degree w₀.val :=
      degree_induce_eq hwS (hC_closed w₀.val hw_mem_C)
    have hlt := (G.induce S).degree_lt_card_verts ⟨w₀.val, hwS⟩
    have h3 := hC_deg w₀.val hw_mem_C
    omega
  exact ⟨S, inferInstance, inferInstance, hcard_ge4, hcard_lt, hS_conn,
    ⟨v, hvS⟩, ⟨u, huS⟩, huu'.symm, hS_deg⟩

/-! ### Case 2: 2-vertex cut (assuming no 1-vertex cut) -/

/-- Replacing a single virtual edge `x ~ y` in a simple path of `G₁` by a simple bypass path
`q_xy` in `G` whose internal vertices lie outside `S`. -/
noncomputable def replaceVirtualEdge {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} {x y : V}
    (G₁ : SimpleGraph S)
    (hG₁ : ∀ u w : S, G₁.Adj u w → G.Adj u.val w.val ∨
      (u.val = x ∧ w.val = y) ∨ (u.val = y ∧ w.val = x))
    (q_xy : G.Walk x y) :
    ∀ {s t : S}, G₁.Walk s t → G.Walk s.val t.val
  | _, _, .nil => .nil
  | s, _, @SimpleGraph.Walk.cons _ _ _ v _ h p =>
    if hG : G.Adj s.val v.val then
      .cons hG (replaceVirtualEdge G₁ hG₁ q_xy p)
    else if hxy : s.val = x ∧ v.val = y then
      (q_xy.copy hxy.1.symm hxy.2.symm).append (replaceVirtualEdge G₁ hG₁ q_xy p)
    else
      have hyx : s.val = y ∧ v.val = x := by
        rcases hG₁ s v h with h1 | h2 | h3
        · exact absurd h1 hG
        · exact absurd h2 hxy
        · exact h3
      (q_xy.reverse.copy hyx.1.symm hyx.2.symm).append (replaceVirtualEdge G₁ hG₁ q_xy p)

lemma replaceVirtualEdge_support {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (G₁ : SimpleGraph S)
    (hG₁ : ∀ u w : S, G₁.Adj u w → G.Adj u.val w.val ∨
      (u.val = x ∧ w.val = y) ∨ (u.val = y ∧ w.val = x))
    (q_xy : G.Walk x y)
    {s t : S} (p : G₁.Walk s t) :
    ∀ w ∈ (replaceVirtualEdge G₁ hG₁ q_xy p).support,
      (∃ v ∈ p.support, v.val = w) ∨
      (w ∈ q_xy.support ∧ w ≠ x ∧ w ≠ y ∧ ⟨x, hx⟩ ∈ p.support ∧ ⟨y, hy⟩ ∈ p.support) := by
  induction p with
  | nil =>
    intro w hw
    simp only [replaceVirtualEdge, SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact Or.inl ⟨_, SimpleGraph.Walk.start_mem_support _, hw.symm⟩
  | @cons s v t h p ih =>
    intro w hw
    unfold replaceVirtualEdge at hw
    split_ifs at hw with hG hxy
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact Or.inl ⟨s, SimpleGraph.Walk.start_mem_support _, rfl⟩
      · rcases ih w hw with ⟨u, hu, rfl⟩ | ⟨hq, hwx, hwy, hxmem, hymem⟩
        · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, rfl⟩
        · exact Or.inr ⟨hq, hwx, hwy, List.mem_cons_of_mem _ hxmem, List.mem_cons_of_mem _ hymem⟩
    · rw [SimpleGraph.Walk.mem_support_append_iff] at hw
      rcases hw with hwq | hwp
      · rw [SimpleGraph.Walk.support_copy] at hwq
        by_cases hwx : w = x
        · exact Or.inl ⟨s, SimpleGraph.Walk.start_mem_support _, hxy.1.trans hwx.symm⟩
        · by_cases hwy : w = y
          · exact Or.inl ⟨v, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _), hxy.2.trans hwy.symm⟩
          · refine Or.inr ⟨hwq, hwx, hwy, ?_, ?_⟩
            · have hsx : s = ⟨x, hx⟩ := Subtype.ext hxy.1
              rw [← hsx]; exact SimpleGraph.Walk.start_mem_support _
            · have hvy : v = ⟨y, hy⟩ := Subtype.ext hxy.2
              rw [← hvy]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
      · rcases ih w hwp with ⟨u, hu, rfl⟩ | ⟨hq, hwx, hwy, hxmem, hymem⟩
        · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, rfl⟩
        · exact Or.inr ⟨hq, hwx, hwy, List.mem_cons_of_mem _ hxmem, List.mem_cons_of_mem _ hymem⟩
    · have hyx : s.val = y ∧ v.val = x := by
        rcases hG₁ _ _ h with h1 | h2 | h3
        · exact absurd h1 hG
        · exact absurd h2 hxy
        · exact h3
      rw [SimpleGraph.Walk.mem_support_append_iff] at hw
      rcases hw with hwq | hwp
      · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwq
        by_cases hwx : w = x
        · exact Or.inl ⟨v, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _), hyx.2.trans hwx.symm⟩
        · by_cases hwy : w = y
          · exact Or.inl ⟨s, SimpleGraph.Walk.start_mem_support _, hyx.1.trans hwy.symm⟩
          · refine Or.inr ⟨hwq, hwx, hwy, ?_, ?_⟩
            · have hvx : v = ⟨x, hx⟩ := Subtype.ext hyx.2
              rw [← hvx]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
            · have hsy : s = ⟨y, hy⟩ := Subtype.ext hyx.1
              rw [← hsy]; exact SimpleGraph.Walk.start_mem_support _
      · rcases ih w hwp with ⟨u, hu, rfl⟩ | ⟨hq, hwx, hwy, hxmem, hymem⟩
        · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, rfl⟩
        · exact Or.inr ⟨hq, hwx, hwy, List.mem_cons_of_mem _ hxmem, List.mem_cons_of_mem _ hymem⟩

lemma replaceVirtualEdge_isPath {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (G₁ : SimpleGraph S)
    (hG₁ : ∀ u w : S, G₁.Adj u w → G.Adj u.val w.val ∨
      (u.val = x ∧ w.val = y) ∨ (u.val = y ∧ w.val = x))
    (q_xy : G.Walk x y) (hq_path : q_xy.IsPath)
    (hq_disj : ∀ w ∈ q_xy.support, w ∈ S → w = x ∨ w = y)
    {s t : S} (p : G₁.Walk s t) (hp : p.IsPath) :
    (replaceVirtualEdge G₁ hG₁ q_xy p).IsPath := by
  induction p with
  | nil => exact SimpleGraph.Walk.IsPath.nil
  | @cons s v t h p ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    rcases hp with ⟨hp_tail, hs_not_mem⟩
    have ihp := ih hp_tail
    unfold replaceVirtualEdge
    split_ifs with hG hxy
    · rw [SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨ihp, fun hs_mem => ?_⟩
      rcases replaceVirtualEdge_support hx hy G₁ hG₁ q_xy p s.val hs_mem with
        ⟨u, hu, huv⟩ | ⟨hqm, hwx, hwy, _, _⟩
      · exact hs_not_mem (Subtype.ext huv ▸ hu)
      · rcases hq_disj s.val hqm s.property with h1 | h2
        · exact hwx h1
        · exact hwy h2
    · have hsx : s = ⟨x, hx⟩ := Subtype.ext hxy.1
      refine isPath_append_of_inter_eq ((SimpleGraph.Walk.isPath_copy _ _ _).mpr hq_path) ihp ?_
      intro w hwq hwp
      rw [SimpleGraph.Walk.support_copy] at hwq
      rcases replaceVirtualEdge_support hx hy G₁ hG₁ q_xy p w hwp with
        ⟨u, hu, rfl⟩ | ⟨_, _, _, hxmem, _⟩
      · rcases hq_disj u.val hwq u.property with hux | huy
        · exfalso
          have : u = s := Subtype.ext (hux.trans hxy.1.symm)
          exact hs_not_mem (this ▸ hu)
        · exact huy.trans hxy.2.symm
      · exfalso; exact hs_not_mem (hsx ▸ hxmem)
    · have hyx : s.val = y ∧ v.val = x := by
        rcases hG₁ _ _ h with h1 | h2 | h3
        · exact absurd h1 hG
        · exact absurd h2 hxy
        · exact h3
      have hsy : s = ⟨y, hy⟩ := Subtype.ext hyx.1
      refine isPath_append_of_inter_eq ((SimpleGraph.Walk.isPath_copy _ _ _).mpr hq_path.reverse) ihp ?_
      intro w hwq hwp
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwq
      rcases replaceVirtualEdge_support hx hy G₁ hG₁ q_xy p w hwp with
        ⟨u, hu, rfl⟩ | ⟨_, _, _, _, hymem⟩
      · rcases hq_disj u.val hwq u.property with hux | huy
        · exact hux.trans hyx.2.symm
        · exfalso
          have : u = s := Subtype.ext (huy.trans hyx.1.symm)
          exact hs_not_mem (this ▸ hu)
      · exfalso; exact hs_not_mem (hsy ▸ hymem)

lemma lift_k4_replace_edge {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy_ne : x ≠ y)
    (G₁ : SimpleGraph S)
    (hG₁ : ∀ u w : S, G₁.Adj u w → G.Adj u.val w.val ∨
      (u.val = x ∧ w.val = y) ∨ (u.val = y ∧ w.val = x))
    (q_xy : G.Walk x y) (hq_path : q_xy.IsPath)
    (hq_disj : ∀ w ∈ q_xy.support, w ∈ S → w = x ∨ w = y)
    (hK : HasK4Subdivision G₁) :
    HasK4Subdivision G := by
  obtain ⟨u, p, hu, hpath, _, hdisj⟩ := hK
  let uG : Fin 4 → V := fun i => (u i).val
  let pG : ∀ (i j : Fin 4), i < j → G.Walk (uG i) (uG j) :=
    fun i j h => replaceVirtualEdge G₁ hG₁ q_xy (p i j h)
  have huG : Function.Injective uG := fun i j hij => hu (Subtype.ext hij)
  refine hasK4Subdivision_of_disjoint uG pG huG ?_ ?_
  · intro i j h
    exact replaceVirtualEdge_isPath hx hy G₁ hG₁ q_xy hq_path hq_disj (p i j h) (hpath i j h)
  · intro i₁ j₁ h₁ i₂ j₂ h₂ hneq w hw1 hw2
    rcases replaceVirtualEdge_support hx hy G₁ hG₁ q_xy (p i₁ j₁ h₁) w hw1 with
      ⟨v₁, hv₁, rfl⟩ | ⟨hwq1, hwx1, hwy1, hx1, hy1⟩
    · rcases replaceVirtualEdge_support hx hy G₁ hG₁ q_xy (p i₂ j₂ h₂) v₁.val hw2 with
        ⟨v₂, hv₂, hv12⟩ | ⟨hwq2, hwx2, hwy2, _, _⟩
      · have hveq : v₂ = v₁ := Subtype.ext hv12
        subst v₂
        rcases hdisj i₁ j₁ h₁ i₂ j₂ h₂ hneq v₁ hv₁ hv₂ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exfalso
        rcases hq_disj v₁.val hwq2 v₁.property with h1 | h2
        · exact hwx2 h1
        · exact hwy2 h2
    · rcases replaceVirtualEdge_support hx hy G₁ hG₁ q_xy (p i₂ j₂ h₂) w hw2 with
        ⟨v₂, _, rfl⟩ | ⟨_, _, _, hx2, hy2⟩
      · exfalso
        rcases hq_disj v₂.val hwq1 v₂.property with h1 | h2
        · exact hwx1 h1
        · exact hwy1 h2
      · -- Both distinct paths contain both `⟨x, hx⟩` and `⟨y, hy⟩`: impossible!
        exfalso
        have h1x := hdisj i₁ j₁ h₁ i₂ j₂ h₂ hneq ⟨x, hx⟩ hx1 hx2
        have h1y := hdisj i₁ j₁ h₁ i₂ j₂ h₂ hneq ⟨y, hy⟩ hy1 hy2
        have h2x := hdisj i₂ j₂ h₂ i₁ j₁ h₁ hneq.symm ⟨x, hx⟩ hx2 hx1
        have h2y := hdisj i₂ j₂ h₂ i₁ j₁ h₁ hneq.symm ⟨y, hy⟩ hy2 hy1
        have hxy' : (⟨x, hx⟩ : S) ≠ ⟨y, hy⟩ := fun h => hxy_ne (congrArg Subtype.val h)
        rcases h1x with h1x | h1x <;> rcases h1y with h1y | h1y
        · exact hxy' (h1x.trans h1y.symm)
        · rcases h2x with h2x | h2x <;> rcases h2y with h2y | h2y
          · exact hxy' (h2x.trans h2y.symm)
          · have hi := hu (h1x.symm.trans h2x)
            have hj := hu (h1y.symm.trans h2y)
            exact hneq (Prod.ext hi hj)
          · have h1 := hu (h1x.symm.trans h2x)
            have h2 := hu (h1y.symm.trans h2y)
            omega
          · exact hxy' (h2x.trans h2y.symm)
        · rcases h2x with h2x | h2x <;> rcases h2y with h2y | h2y
          · exact hxy' (h2x.trans h2y.symm)
          · have h1 := hu (h1x.symm.trans h2x)
            have h2 := hu (h1y.symm.trans h2y)
            omega
          · have hi := hu (h1y.symm.trans h2y)
            have hj := hu (h1x.symm.trans h2x)
            exact hneq (Prod.ext hi hj)
          · exact hxy' (h2x.trans h2y.symm)
        · exact hxy' (h1x.trans h1y.symm)

lemma two_cut_reduction {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard5 : 5 ≤ Fintype.card V)
    (hno1 : ∀ v : V, (G.induce {z : V | z ≠ v}).Connected)
    (a b : V) (hab : G.Adj a b)
    (hdeg : ∀ z : V, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (x y : V) (hxy_ne : x ≠ y)
    (hcut : ¬ (G.induce {z : V | z ≠ x ∧ z ≠ y}).Connected) :
    ∃ (S : Set V) (_ : DecidablePred (· ∈ S)) (_ : Fintype S)
      (hx : x ∈ S) (hy : y ∈ S)
      (G₁ : SimpleGraph S) (_ : DecidableRel G₁.Adj),
      4 ≤ Fintype.card S ∧ Fintype.card S < Fintype.card V ∧
      G₁.Connected ∧
      G₁.Adj ⟨x, hx⟩ ⟨y, hy⟩ ∧
      (∀ z : S, z ≠ ⟨x, hx⟩ → z ≠ ⟨y, hy⟩ → 3 ≤ G₁.degree z) ∧
      (∀ u w : S, G₁.Adj u w → G.Adj u.val w.val ∨
        (u.val = x ∧ w.val = y) ∨ (u.val = y ∧ w.val = x)) ∧
      ∃ q_xy : G.Walk x y, q_xy.IsPath ∧
        (∀ w ∈ q_xy.support, w ∈ S → w = x ∨ w = y) := by
  classical
  let T : Set V := {z : V | z ≠ x ∧ z ≠ y}
  let Gxy : SimpleGraph T := G.induce T
  have hT_card : 3 ≤ Fintype.card T := by
    have hT_eq : T.toFinset = ({x, y} : Finset V)ᶜ := by
      ext z
      simp [T, Finset.mem_compl, Finset.mem_singleton]
    have hc : Fintype.card T = (({x, y} : Finset V)ᶜ).card := by
      rw [← Set.toFinset_card, hT_eq]
    rw [hc, Finset.card_compl, Finset.card_pair hxy_ne]
    omega
  have hT_nonempty : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hnot_pre : ¬ Gxy.Preconnected := fun hpre => hcut ⟨hpre⟩
  rw [SimpleGraph.Preconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨s₀, t₀, hst_not⟩ := hnot_pre
  -- Choose `w₁, w₂ ∈ T` in different components of `Gxy` such that `w₁`'s component avoids `{a, b}`.
  have hw_exists : ∃ w₁ w₂ : T, ¬ Gxy.Reachable w₁ w₂ ∧
      (∀ ha : a ∈ T, ¬ Gxy.Reachable w₁ ⟨a, ha⟩) ∧
      (∀ hb : b ∈ T, ¬ Gxy.Reachable w₁ ⟨b, hb⟩) := by
    by_cases haT : a ∈ T
    · by_cases hbT : b ∈ T
      · have hab_r : Gxy.Reachable ⟨a, haT⟩ ⟨b, hbT⟩ := SimpleGraph.Adj.reachable hab
        by_cases hs : Gxy.Reachable s₀ ⟨a, haT⟩
        · refine ⟨t₀, ⟨a, haT⟩, ?_, ?_, ?_⟩
          · intro hta; exact hst_not (hs.trans hta.symm)
          · intro _ hta; exact hst_not (hs.trans hta.symm)
          · intro _ htb; exact hst_not (hs.trans (hab_r.trans htb.symm))
        · refine ⟨s₀, ⟨a, haT⟩, hs, fun _ => hs, ?_⟩
          intro _ hsb; exact hs (hsb.trans hab_r.symm)
      · by_cases hs : Gxy.Reachable s₀ ⟨a, haT⟩
        · refine ⟨t₀, ⟨a, haT⟩, ?_, ?_, fun hb => absurd hb hbT⟩
          · intro hta; exact hst_not (hs.trans hta.symm)
          · intro _ hta; exact hst_not (hs.trans hta.symm)
        · exact ⟨s₀, ⟨a, haT⟩, hs, fun _ => hs, fun hb => absurd hb hbT⟩
    · by_cases hbT : b ∈ T
      · by_cases hs : Gxy.Reachable s₀ ⟨b, hbT⟩
        · refine ⟨t₀, ⟨b, hbT⟩, ?_, fun ha => absurd ha haT, ?_⟩
          · intro htb; exact hst_not (hs.trans htb.symm)
          · intro _ htb; exact hst_not (hs.trans htb.symm)
        · exact ⟨s₀, ⟨b, hbT⟩, hs, fun ha => absurd ha haT, fun _ => hs⟩
      · exact ⟨s₀, t₀, hst_not, fun ha => absurd ha haT, fun hb => absurd hb hbT⟩
  obtain ⟨w₁, w₂, hw12, hwa, hwb⟩ := hw_exists
  let C₁ : Set V := {z : V | ∃ hz : z ∈ T, Gxy.Reachable w₁ ⟨z, hz⟩}
  let C₂ : Set V := {z : V | ∃ hz : z ∈ T, Gxy.Reachable w₂ ⟨z, hz⟩}
  let S : Set V := {z : V | z = x ∨ z = y ∨ z ∈ C₁}
  have hw1_C1 : w₁.val ∈ C₁ := ⟨w₁.property, SimpleGraph.Reachable.refl w₁⟩
  have hw2_C2 : w₂.val ∈ C₂ := ⟨w₂.property, SimpleGraph.Reachable.refl w₂⟩
  have hC1_disj_C2 : ∀ z, z ∈ C₁ → z ∈ C₂ → False := by
    rintro z ⟨hzT, h1⟩ ⟨_, h2⟩
    exact hw12 (h1.trans h2.symm)
  have hC2_not_S : ∀ z ∈ C₂, z ∉ S := by
    intro z hzC2 hzS
    rcases hzS with rfl | rfl | hzC1
    · exact hzC2.1.1 rfl
    · exact hzC2.1.2 rfl
    · exact hC1_disj_C2 z hzC1 hzC2
  have hC1_closed : ∀ z ∈ C₁, ∀ w : V, G.Adj z w → w ∈ S := by
    intro z ⟨hzT, hzr⟩ w hzw
    by_cases hwx : w = x
    · exact Or.inl hwx
    · by_cases hwy : w = y
      · exact Or.inr (Or.inl hwy)
      · exact Or.inr (Or.inr ⟨⟨hwx, hwy⟩, hzr.trans (SimpleGraph.Adj.reachable hzw)⟩)
  have hC2_closed : ∀ z ∈ C₂, ∀ w : V, G.Adj z w → w = x ∨ w = y ∨ w ∈ C₂ := by
    intro z ⟨hzT, hzr⟩ w hzw
    by_cases hwx : w = x
    · exact Or.inl hwx
    · by_cases hwy : w = y
      · exact Or.inr (Or.inl hwy)
      · exact Or.inr (Or.inr ⟨⟨hwx, hwy⟩, hzr.trans (SimpleGraph.Adj.reachable hzw)⟩)
  have hC1_deg : ∀ z ∈ C₁, 3 ≤ G.degree z := by
    intro z ⟨hzT, hzr⟩
    refine hdeg z ?_ ?_
    · rintro rfl; exact hwa hzT hzr
    · rintro rfl; exact hwb hzT hzr
  have hxS : x ∈ S := Or.inl rfl
  have hyS : y ∈ S := Or.inr (Or.inl rfl)
  let G₁ : SimpleGraph S := {
    Adj := fun u w => G.Adj u.val w.val ∨
      (u.val = x ∧ w.val = y) ∨ (u.val = y ∧ w.val = x)
    symm := ⟨by
      rintro u w (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
    loopless := ⟨by
      rintro u (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact G.loopless.irrefl _ h
      · exact hxy_ne (h1.symm.trans h2)
      · exact hxy_ne (h2.symm.trans h1)⟩
  }
  have hG1_deg : ∀ z : S, z ≠ ⟨x, hxS⟩ → z ≠ ⟨y, hyS⟩ → G₁.degree z = G.degree z.val := by
    intro z hzx hzy
    have hzx' : z.val ≠ x := fun h => hzx (Subtype.ext h)
    have hzy' : z.val ≠ y := fun h => hzy (Subtype.ext h)
    have hzC1 : z.val ∈ C₁ := by
      rcases z.property with h1 | h2 | h3
      · exact absurd h1 hzx'
      · exact absurd h2 hzy'
      · exact h3
    rw [SimpleGraph.degree, SimpleGraph.degree]
    refine Finset.card_bij (fun (w : S) _ => w.val) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      rcases hw with h1 | ⟨h2, _⟩ | ⟨h3, _⟩
      · exact h1
      · exact absurd h2 hzx'
      · exact absurd h3 hzy'
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact ⟨⟨w, hC1_closed z.val hzC1 w hw⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr (Or.inl hw), rfl⟩
  have hcard_lt : Fintype.card S < Fintype.card V := by
    have hss : S.toFinset ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro hall
      have : w₂.val ∈ S.toFinset := by rw [hall]; exact Finset.mem_univ _
      exact hC2_not_S w₂.val hw2_C2 (Set.mem_toFinset.mp this)
    simpa [Set.toFinset_card] using Finset.card_lt_card hss
  have hcard_ge4 : 4 ≤ Fintype.card S := by
    have hw1S : w₁.val ∈ S := Or.inr (Or.inr hw1_C1)
    have h1 : (⟨w₁.val, hw1S⟩ : S) ≠ ⟨x, hxS⟩ := fun h => w₁.property.1 (congrArg Subtype.val h)
    have h2 : (⟨w₁.val, hw1S⟩ : S) ≠ ⟨y, hyS⟩ := fun h => w₁.property.2 (congrArg Subtype.val h)
    have hd : G₁.degree ⟨w₁.val, hw1S⟩ = G.degree w₁.val := hG1_deg ⟨w₁.val, hw1S⟩ h1 h2
    have hlt := G₁.degree_lt_card_verts ⟨w₁.val, hw1S⟩
    have h3 := hC1_deg w₁.val hw1_C1
    omega
  -- Helper: using no 1-cut (`G - excl` is connected), find an edge from `C` to `target`.
  have hexists_nbr : ∀ (C : Set V) (u₀ v₀ : V) (target excl : V),
      u₀ ∈ C → v₀ ∉ C → u₀ ≠ excl → v₀ ≠ excl →
      (∀ z ∈ C, ∀ w : V, G.Adj z w → w = target ∨ w = excl ∨ w ∈ C) →
      ∃ z ∈ C, G.Adj target z := by
    intro C u₀ v₀ target excl huC hvnotC hu_ne hv_ne hcl
    obtain ⟨q⟩ := (hno1 excl) ⟨u₀, hu_ne⟩ ⟨v₀, hv_ne⟩
    obtain ⟨p₁, p₂, hp1C, hp2notC, hp12⟩ :=
      exists_edge_leaving_set (fun a : {z : V | z ≠ excl} => a.val ∈ C) q huC hvnotC
    rcases hcl p₁.val hp1C p₂.val hp12 with h_eq | h_ex | h_in
    · exact ⟨p₁.val, hp1C, h_eq ▸ hp12.symm⟩
    · exact absurd h_ex p₂.property
    · exact absurd h_in hp2notC
  -- `x` has a neighbor `z₁ ∈ C₁` (since `G - y` is connected).
  obtain ⟨z₁, hz1C1, hxz1⟩ := hexists_nbr C₁ w₁.val w₂.val x y
    hw1_C1 (fun h => hC1_disj_C2 w₂.val h hw2_C2) w₁.property.2 w₂.property.2
    (fun z hz w hzw => by
      rcases hC1_closed z hz w hzw with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3))
  -- Lift reachability in `Gxy` inside `C₁` into `G₁`.
  have hC1_reach_G1 : ∀ z (hz : z ∈ C₁),
      G₁.Reachable ⟨z₁, Or.inr (Or.inr hz1C1)⟩ ⟨z, Or.inr (Or.inr hz)⟩ := by
    intro z hz
    obtain ⟨hzT, hzr⟩ := hz
    obtain ⟨hz1T, hz1r⟩ := hz1C1
    obtain ⟨q⟩ := hz1r.symm.trans hzr
    have hlift : ∀ {s t : T} (r : Gxy.Walk s t)
        (hr : ∀ u ∈ r.support, u.val ∈ C₁),
        G₁.Reachable ⟨s.val, Or.inr (Or.inr (hr s (SimpleGraph.Walk.start_mem_support r)))⟩
          ⟨t.val, Or.inr (Or.inr (hr t (SimpleGraph.Walk.end_mem_support r)))⟩ := by
      intro s t r
      induction r with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons u v w huv r ih =>
        intro hr
        have huS : u.val ∈ S := Or.inr (Or.inr (hr u (SimpleGraph.Walk.start_mem_support _)))
        have hvS : v.val ∈ S := Or.inr (Or.inr (hr v (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))))
        have hstep : G₁.Adj ⟨u.val, huS⟩ ⟨v.val, hvS⟩ := Or.inl huv
        exact (SimpleGraph.Adj.reachable hstep).trans
          (ih (fun a ha => hr a (List.mem_cons_of_mem _ ha)))
    exact hlift q (fun u hu => ⟨u.property, hz1r.trans (q.takeUntil u hu).reachable⟩)
  have hG1_conn : G₁.Connected := by
    have : Nonempty S := ⟨⟨x, hxS⟩⟩
    refine ⟨?_⟩
    have hto_x : ∀ z : S, G₁.Reachable ⟨x, hxS⟩ z := by
      intro z
      rcases z.property with hzx | hzy | hzC1
      · have hz_eq : z = ⟨x, hxS⟩ := Subtype.ext hzx
        rw [hz_eq]
      · have hxy_adj : G₁.Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := Or.inr (Or.inl ⟨rfl, rfl⟩)
        have hz_eq : z = ⟨y, hyS⟩ := Subtype.ext hzy
        rw [hz_eq]
        exact SimpleGraph.Adj.reachable hxy_adj
      · have hxz : G₁.Adj ⟨x, hxS⟩ ⟨z₁, Or.inr (Or.inr hz1C1)⟩ := Or.inl hxz1
        exact (SimpleGraph.Adj.reachable hxz).trans (hC1_reach_G1 z.val hzC1)
    intro u w
    exact (hto_x u).symm.trans (hto_x w)
  -- Build the bypass simple path `q_xy : G.Walk x y` whose internal vertices lie in `C₂`.
  obtain ⟨vx, hvxC2, hxvx⟩ := hexists_nbr C₂ w₂.val w₁.val x y
    hw2_C2 (fun h => hC1_disj_C2 w₁.val hw1_C1 h) w₂.property.2 w₁.property.2 hC2_closed
  obtain ⟨vy, hvyC2, hyvy⟩ := hexists_nbr C₂ w₂.val w₁.val y x
    hw2_C2 (fun h => hC1_disj_C2 w₁.val hw1_C1 h) w₂.property.1 w₁.property.1
    (fun z hz w hzw => by
      rcases hC2_closed z hz w hzw with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr h3))
  obtain ⟨hvxT, hvxr⟩ := hvxC2
  obtain ⟨hvyT, hvyr⟩ := hvyC2
  obtain ⟨r_xy, hr_path⟩ := (hvxr.symm.trans hvyr).exists_isPath
  -- Lift `r_xy` to `G` and note all its vertices lie in `C₂`.
  let rG : G.Walk vx vy := liftInduceWalk r_xy
  have hrG_path : rG.IsPath := liftInduceWalk_isPath r_xy hr_path
  have hrG_C2 : ∀ w ∈ rG.support, w ∈ C₂ := by
    intro w hw
    dsimp only [rG] at hw
    rw [liftInduceWalk_support, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact ⟨u.property, hvxr.trans (r_xy.takeUntil u hu).reachable⟩
  have hx_not_rG : x ∉ rG.support := fun h => (hrG_C2 x h).1.1 rfl
  have hy_not_rG : y ∉ rG.support := fun h => (hrG_C2 y h).1.2 rfl
  let q_xy : G.Walk x y := SimpleGraph.Walk.cons hxvx (rG.concat hyvy.symm)
  have hq_path : q_xy.IsPath := by
    dsimp only [q_xy]
    rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.concat_isPath_iff]
    refine ⟨⟨hrG_path, hy_not_rG⟩, ?_⟩
    simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro (h | h)
    · exact hx_not_rG h
    · exact hxy_ne h
  have hq_disj : ∀ w ∈ q_xy.support, w ∈ S → w = x ∨ w = y := by
    intro w hw hwS
    dsimp only [q_xy] at hw
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | hw | rfl
    · exact Or.inl rfl
    · exact absurd hwS (hC2_not_S w (hrG_C2 w hw))
    · exact Or.inr rfl
  refine ⟨S, inferInstance, inferInstance, hxS, hyS, G₁, inferInstance,
    hcard_ge4, hcard_lt, hG1_conn, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_, ?_, q_xy, hq_path, hq_disj⟩
  · intro z hzx hzy
    rw [hG1_deg z hzx hzy]
    have hzC1 : z.val ∈ C₁ := by
      rcases z.property with h1 | h2 | h3
      · exact absurd (Subtype.ext h1) hzx
      · exact absurd (Subtype.ext h2) hzy
      · exact h3
    exact hC1_deg z.val hzC1
  · intro u w h
    exact h

/-! ### Case 3: 3-connected graph on `|V| ≥ 5` vertices -/

lemma min_degree_three_of_three_connected {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard5 : 5 ≤ Fintype.card V)
    (hno2 : ∀ x y : V, x ≠ y → (G.induce {z : V | z ≠ x ∧ z ≠ y}).Connected) :
    ∀ v : V, 3 ≤ G.degree v := by
  intro v
  by_contra hlt
  have hle : G.degree v ≤ 2 := by omega
  -- Cover `G.neighborFinset v` by a two-element set `{x, y}` avoiding `v`.
  have hcover : ∃ x y : V, x ≠ y ∧ v ≠ x ∧ v ≠ y ∧
      ∀ w : V, G.Adj v w → w = x ∨ w = y := by
    have hcard_compl : (({v} : Finset V)ᶜ).card ≥ 4 := by
      rw [Finset.card_compl, Finset.card_singleton]; omega
    by_cases h0 : (G.neighborFinset v).card = 0
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (({v} : Finset V)ᶜ).card)
      have hvx : v ≠ x := fun h => by simp [h] at hx
      have hcard2 : (({v, x} : Finset V)ᶜ).card ≥ 3 := by
        rw [Finset.card_compl, Finset.card_pair hvx]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (({v, x} : Finset V)ᶜ).card)
      have hvy : v ≠ y := fun h => by simp [h] at hy
      have hxy : x ≠ y := fun h => by simp [h] at hy
      refine ⟨x, y, hxy, hvx, hvy, fun w hw => ?_⟩
      exfalso
      have : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w).mpr hw
      rw [Finset.card_eq_zero.mp h0] at this
      exact Finset.notMem_empty w this
    · by_cases h1 : (G.neighborFinset v).card = 1
      · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
        have hvx : v ≠ x := by
          have : x ∈ G.neighborFinset v := hx_eq ▸ Finset.mem_singleton_self x
          exact ((SimpleGraph.mem_neighborFinset G v x).mp this).ne
        have hcard2 : (({v, x} : Finset V)ᶜ).card ≥ 3 := by
          rw [Finset.card_compl, Finset.card_pair hvx]; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (({v, x} : Finset V)ᶜ).card)
        have hvy : v ≠ y := fun h => by simp [h] at hy
        have hxy : x ≠ y := fun h => by simp [h] at hy
        refine ⟨x, y, hxy, hvx, hvy, fun w hw => Or.inl ?_⟩
        have : w ∈ ({x} : Finset V) := hx_eq ▸ (SimpleGraph.mem_neighborFinset G v w).mpr hw
        exact Finset.mem_singleton.mp this
      · have h2 : (G.neighborFinset v).card = 2 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree] at h0 h1 ⊢; omega
        obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp h2
        have hvx : v ≠ x := by
          have : x ∈ G.neighborFinset v := hxy_eq ▸ Finset.mem_insert_self x {y}
          exact ((SimpleGraph.mem_neighborFinset G v x).mp this).ne
        have hvy : v ≠ y := by
          have : y ∈ G.neighborFinset v := hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
          exact ((SimpleGraph.mem_neighborFinset G v y).mp this).ne
        refine ⟨x, y, hxy, hvx, hvy, fun w hw => ?_⟩
        have : w ∈ ({x, y} : Finset V) := hxy_eq ▸ (SimpleGraph.mem_neighborFinset G v w).mpr hw
        simpa [Finset.mem_insert, Finset.mem_singleton] using this
  obtain ⟨x, y, hxy, hvx, hvy, hnbr⟩ := hcover
  have hcard3 : (({v, x, y} : Finset V)ᶜ).card ≥ 2 := by
    have hle3 : ({v, x, y} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    rw [Finset.card_compl]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (({v, x, y} : Finset V)ᶜ).card)
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  rcases hw with ⟨hwv, hwx, hwy⟩
  obtain ⟨q⟩ := (hno2 x y hxy) ⟨v, hvx, hvy⟩ ⟨w, hwx, hwy⟩
  cases q with
  | nil => exact hwv rfl
  | @cons _ z _ hvz _ =>
    rcases hnbr z.val hvz with h1 | h2
    · exact z.property.1 h1
    · exact z.property.2 h2

lemma k4_of_two_common_neighbors {V : Type} [DecidableEq V]
    (G : SimpleGraph V)
    (x y z₁ z₂ : V) (hxy : G.Adj x y) (hz12 : z₁ ≠ z₂)
    (hxz1 : G.Adj x z₁) (hyz1 : G.Adj y z₁)
    (hxz2 : G.Adj x z₂) (hyz2 : G.Adj y z₂)
    (hconn : (G.induce {w : V | w ≠ x ∧ w ≠ y}).Connected) :
    HasK4Subdivision G := by
  let T : Set V := {w : V | w ≠ x ∧ w ≠ y}
  have hz1T : z₁ ∈ T := ⟨hxz1.ne', hyz1.ne'⟩
  have hz2T : z₂ ∈ T := ⟨hxz2.ne', hyz2.ne'⟩
  obtain ⟨q, hq_path⟩ := (hconn ⟨z₁, hz1T⟩ ⟨z₂, hz2T⟩).exists_isPath
  let p23 : G.Walk z₁ z₂ := liftInduceWalk q
  have hp23_path : p23.IsPath := liftInduceWalk_isPath q hq_path
  have hp23_avoid : ∀ w ∈ p23.support, w ≠ x ∧ w ≠ y := by
    intro w hw
    dsimp only [p23] at hw
    rw [liftInduceWalk_support, List.mem_map] at hw
    obtain ⟨a, _, rfl⟩ := hw
    exact a.property
  let u : Fin 4 → V := ![x, y, z₁, z₂]
  have hu_inj : Function.Injective u := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢
    · exact absurd hij hxy.ne
    · exact absurd hij hxz1.ne
    · exact absurd hij hxz2.ne
    · exact absurd hij hxy.ne'
    · exact absurd hij hyz1.ne
    · exact absurd hij hyz2.ne
    · exact absurd hij hxz1.ne'
    · exact absurd hij hyz1.ne'
    · exact absurd hij hz12
    · exact absurd hij hxz2.ne'
    · exact absurd hij hyz2.ne'
    · exact absurd hij hz12.symm
  have hadj5 : ∀ (i j : Fin 4), i < j → ¬ (i = 2 ∧ j = 3) → G.Adj (u i) (u j) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ h hne
    have hij : i < j := h
    interval_cases i <;> interval_cases j
    all_goals first
      | (exfalso; exact hne ⟨rfl, rfl⟩)
      | exact hxy
      | exact hxz1
      | exact hxz2
      | exact hyz1
      | exact hyz2
  let p : ∀ (i j : Fin 4), i < j → G.Walk (u i) (u j) := fun i j h =>
    if h23 : i = 2 ∧ j = 3 then
      p23.copy (by simp [u, h23.1]) (by simp [u, h23.2])
    else
      (hadj5 i j h h23).toWalk
  have hlen1_sup : ∀ (i j : Fin 4) (h : i < j), ¬ (i = 2 ∧ j = 3) →
      ∀ w ∈ (p i j h).support, w = u i ∨ w = u j := by
    intro i j h hne w hw
    dsimp only [p] at hw
    rw [dif_neg hne] at hw
    simpa [SimpleGraph.Adj.toWalk] using hw
  have hu_mem : ∀ k : Fin 4, u k = x ∨ u k = y ∨ u k = z₁ ∨ u k = z₂ := by
    intro k
    fin_cases k <;> simp [u]
  refine hasK4Subdivision_of_disjoint u p hu_inj ?_ ?_
  · intro i j h
    dsimp only [p]
    by_cases h23 : i = 2 ∧ j = 3
    · rw [dif_pos h23]
      exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr hp23_path
    · rw [dif_neg h23]
      exact (hadj5 i j h h23).isPath_toWalk
  · intro i₁ j₁ h₁ i₂ j₂ h₂ hneq w hw1 hw2
    by_cases h1 : i₁ = 2 ∧ j₁ = 3
    · have h2 : ¬ (i₂ = 2 ∧ j₂ = 3) := fun heq =>
        hneq (Prod.ext (h1.1.trans heq.1.symm) (h1.2.trans heq.2.symm))
      rcases h1 with ⟨rfl, rfl⟩
      dsimp only [p] at hw1
      rw [dif_pos ⟨rfl, rfl⟩, SimpleGraph.Walk.support_copy] at hw1
      have hav : w ≠ x ∧ w ≠ y := hp23_avoid w hw1
      have hw_end : w = u i₂ ∨ w = u j₂ := hlen1_sup i₂ j₂ h₂ h2 w hw2
      rcases hw_end with rfl | rfl
      · rcases hu_mem i₂ with h | h | h | h
        · exact absurd h hav.1
        · exact absurd h hav.2
        · exact Or.inl h
        · exact Or.inr h
      · rcases hu_mem j₂ with h | h | h | h
        · exact absurd h hav.1
        · exact absurd h hav.2
        · exact Or.inl h
        · exact Or.inr h
    · exact hlen1_sup i₁ j₁ h₁ h1 w hw1

/-! ### Edge contraction and uncontraction of `K₄`-subdivisions -/

/-- The graph obtained from `G` by contracting the edge `x ~ y`, represented on `{v : V // v ≠ y}`
with `⟨x, hxy⟩` standing for the contracted vertex `{x, y}`. -/
def contractGraph {V : Type} (G : SimpleGraph V) (x y : V) (_hxy : x ≠ y) :
    SimpleGraph {v : V // v ≠ y} where
  Adj u w := u ≠ w ∧ (G.Adj u.val w.val ∨
    (u.val = x ∧ G.Adj y w.val) ∨ (w.val = x ∧ G.Adj u.val y))
  symm := ⟨by
    rintro u w ⟨hne, h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨h1, h2.symm⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨h1, h2.symm⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

lemma contractGraph_connected {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (x y : V) (hxy : x ≠ y) (hconn : G.Connected) :
    (contractGraph G x y hxy).Connected := by
  let V' := {v : V // v ≠ y}
  let x' : V' := ⟨x, hxy⟩
  let φ : V → V' := fun v => if hv : v = y then x' else ⟨v, hv⟩
  have hstep : ∀ u v : V, G.Adj u v → (contractGraph G x y hxy).Reachable (φ u) (φ v) := by
    intro u v huv
    by_cases heq : φ u = φ v
    · rw [heq]
    · apply SimpleGraph.Adj.reachable
      refine ⟨heq, ?_⟩
      by_cases huy : u = y
      · subst u
        have hvy : v ≠ y := huv.ne'
        simp only [φ, dite_true, dif_neg hvy]
        exact Or.inr (Or.inl ⟨rfl, huv⟩)
      · by_cases hvy : v = y
        · subst v
          simp only [φ, dif_neg huy, dite_true]
          exact Or.inr (Or.inr ⟨rfl, huv⟩)
        · simp only [φ, dif_neg huy, dif_neg hvy]
          exact Or.inl huv
  have hwalk : ∀ {u v : V}, G.Walk u v → (contractGraph G x y hxy).Reachable (φ u) (φ v) := by
    intro u v w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih => exact (hstep _ _ h).trans ih
  have : Nonempty V' := ⟨x'⟩
  refine ⟨?_⟩
  intro u w
  obtain ⟨q⟩ := hconn u.val w.val
  have hu : φ u.val = u := by simp [φ, u.property]
  have hw : φ w.val = w := by simp [φ, w.property]
  rw [← hu, ← hw]
  exact hwalk q

lemma contractGraph_degree_eq {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (x y : V) (hxy : x ≠ y) [DecidableRel (contractGraph G x y hxy).Adj]
    (z : {v : V // v ≠ y}) (hzx : z.val ≠ x)
    (hnot_common : ¬ (G.Adj z.val x ∧ G.Adj z.val y)) :
    (contractGraph G x y hxy).degree z = G.degree z.val := by
  classical
  let V' := {v : V // v ≠ y}
  let x' : V' := ⟨x, hxy⟩
  let φ : V → V' := fun v => if hv : v = y then x' else ⟨v, hv⟩
  rw [SimpleGraph.degree, SimpleGraph.degree]
  have himg : (G.neighborFinset z.val).image φ = (contractGraph G x y hxy).neighborFinset z := by
    ext w
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨v, hv, rfl⟩
      by_cases hvy : v = y
      · subst hvy
        simp only [φ, dite_true]
        exact ⟨fun h => hzx (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hv⟩)⟩
      · simp only [φ, dif_neg hvy]
        exact ⟨fun h => hv.ne (congrArg Subtype.val h), Or.inl hv⟩
    · rintro ⟨hzw, h | ⟨h1, _⟩ | ⟨h1, h2⟩⟩
      · exact ⟨w.val, h, by simp [φ, w.property]⟩
      · exact absurd h1 hzx
      · refine ⟨y, h2, ?_⟩
        simp only [φ, dite_true]
        exact Subtype.ext h1.symm
  rw [← himg]
  refine Finset.card_image_of_injOn ?_
  intro v₁ hv₁ v₂ hv₂ hφ
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv₁ hv₂
  by_cases h1 : v₁ = y <;> by_cases h2 : v₂ = y
  · exact h1.trans h2.symm
  · simp only [φ, dif_pos h1, dif_neg h2] at hφ
    have : x = v₂ := congrArg Subtype.val hφ
    exfalso
    exact hnot_common ⟨this ▸ hv₂, h1 ▸ hv₁⟩
  · simp only [φ, dif_neg h1, dif_pos h2] at hφ
    have : v₁ = x := congrArg Subtype.val hφ
    exfalso
    exact hnot_common ⟨this ▸ hv₁, h2 ▸ hv₂⟩
  · simp only [φ, dif_neg h1, dif_neg h2] at hφ
    exact congrArg Subtype.val hφ

/-- Lift a walk in `contractGraph G x y hxy` avoiding the contracted vertex `⟨x, hxy⟩` directly
into `G`. -/
def liftWalkAvoiding {V : Type} {G : SimpleGraph V} {x y : V} {hxy : x ≠ y}
    {s t : {v : V // v ≠ y}} :
    (p : (contractGraph G x y hxy).Walk s t) →
    (⟨x, hxy⟩ ∉ p.support) → G.Walk s.val t.val
  | .nil, _ => .nil
  | @SimpleGraph.Walk.cons _ _ _ v _ h p, hnot =>
    have hsx : s.val ≠ x := fun hs =>
      hnot ((Subtype.ext hs : s = ⟨x, hxy⟩) ▸ SimpleGraph.Walk.start_mem_support _)
    have hvx : v.val ≠ x := fun hv =>
      hnot (List.mem_cons_of_mem _ ((Subtype.ext hv : v = ⟨x, hxy⟩) ▸ SimpleGraph.Walk.start_mem_support _))
    have hG : G.Adj s.val v.val := by
      rcases h.2 with h1 | ⟨h2, _⟩ | ⟨h3, _⟩
      · exact h1
      · exact absurd h2 hsx
      · exact absurd h3 hvx
    .cons hG (liftWalkAvoiding p (fun hm => hnot (List.mem_cons_of_mem _ hm)))

lemma liftWalkAvoiding_support {V : Type} {G : SimpleGraph V} {x y : V} {hxy : x ≠ y}
    {s t : {v : V // v ≠ y}} (p : (contractGraph G x y hxy).Walk s t)
    (hnot : ⟨x, hxy⟩ ∉ p.support) :
    (liftWalkAvoiding p hnot).support = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp [liftWalkAvoiding, ih]

lemma liftWalkAvoiding_isPath {V : Type} {G : SimpleGraph V} {x y : V} {hxy : x ≠ y}
    {s t : {v : V // v ≠ y}} (p : (contractGraph G x y hxy).Walk s t)
    (hnot : ⟨x, hxy⟩ ∉ p.support) (hp : p.IsPath) :
    (liftWalkAvoiding p hnot).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, liftWalkAvoiding_support]
  exact hp.support_nodup.map Subtype.val_injective

lemma mem_liftWalkAvoiding_ne {V : Type} {G : SimpleGraph V} {x y : V} {hxy : x ≠ y}
    {s t : {v : V // v ≠ y}} (p : (contractGraph G x y hxy).Walk s t)
    (hnot : ⟨x, hxy⟩ ∉ p.support) {w : V} (hw : w ∈ (liftWalkAvoiding p hnot).support) :
    w ≠ x ∧ w ≠ y := by
  rw [liftWalkAvoiding_support, List.mem_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  exact ⟨fun h => hnot ((Subtype.ext h : v = ⟨x, hxy⟩) ▸ hv), v.property⟩

/-- Uncontraction Case B helper: `u k = ⟨x, hxy⟩`, parameterized by `(c₁, c₂) ∈ {(x, y), (y, x)}`
such that at most one of the three paths leaving `u k` fails to attach directly to `c₁`. -/
lemma uncontract_k4_at_branch_aux {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {hxy : x ≠ y}
    (u : Fin 4 → {v : V // v ≠ y})
    (p : ∀ (i j : Fin 4), i < j → (contractGraph G x y hxy).Walk (u i) (u j))
    (hu : Function.Injective u)
    (hpath : ∀ (i j : Fin 4) (h : i < j), (p i j h).IsPath)
    (hbr : ∀ (i j k : Fin 4) (h : i < j), u k ∈ (p i j h).support → k = i ∨ k = j)
    (hdisj : ∀ (i₁ j₁ : Fin 4) (h₁ : i₁ < j₁) (i₂ j₂ : Fin 4) (h₂ : i₂ < j₂),
      (i₁, j₁) ≠ (i₂, j₂) →
      ∀ w, w ∈ (p i₁ j₁ h₁).support → w ∈ (p i₂ j₂ h₂).support →
        w = u i₁ ∨ w = u j₁)
    (k : Fin 4) (huk : u k = ⟨x, hxy⟩)
    (b : ∀ m : Fin 4, m ≠ k → {v : V // v ≠ y})
    (r : ∀ (m : Fin 4) (hm : m ≠ k), (contractGraph G x y hxy).Walk (b m hm) (u m))
    (hb_adj : ∀ (m : Fin 4) (hm : m ≠ k), G.Adj x (b m hm).val ∨ G.Adj y (b m hm).val)
    (hr_path : ∀ (m : Fin 4) (hm : m ≠ k), (r m hm).IsPath)
    (hr_notx : ∀ (m : Fin 4) (hm : m ≠ k), ⟨x, hxy⟩ ∉ (r m hm).support)
    (hr_sub : ∀ (m : Fin 4) (hm : m ≠ k) (v : {v : V // v ≠ y}),
      v ∈ (r m hm).support →
      (∀ h : k < m, v ∈ (p k m h).support) ∧ (∀ h : m < k, v ∈ (p m k h).support))
    (c₁ c₂ : V) (hc_adj : G.Adj c₁ c₂)
    (hc_eq : (c₁ = x ∧ c₂ = y) ∨ (c₁ = y ∧ c₂ = x))
    (huniq : ∀ (m₁ : Fin 4) (hm₁ : m₁ ≠ k) (m₂ : Fin 4) (hm₂ : m₂ ≠ k),
      ¬ G.Adj c₁ (b m₁ hm₁).val → ¬ G.Adj c₁ (b m₂ hm₂).val → m₁ = m₂) :
    HasK4Subdivision G := by
  classical
  have hc_mem_xy : ∀ w : V, (w ≠ x ∧ w ≠ y) → w ≠ c₁ ∧ w ≠ c₂ := by
    intro w ⟨hwx, hwy⟩
    rcases hc_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hwx, hwy⟩
    · exact ⟨hwy, hwx⟩
  have hb_c1_or_c2 : ∀ (m : Fin 4) (hm : m ≠ k),
      G.Adj c₁ (b m hm).val ∨ G.Adj c₂ (b m hm).val := by
    intro m hm
    rcases hc_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb_adj m hm
    · exact (hb_adj m hm).symm
  let uG : Fin 4 → V := fun m => if m = k then c₁ else (u m).val
  have huG_inj : Function.Injective uG := by
    intro m₁ m₂ hm
    by_cases h1 : m₁ = k <;> by_cases h2 : m₂ = k
    · exact h1.trans h2.symm
    · simp only [uG, if_pos h1, if_neg h2] at hm
      exfalso
      have hne : u m₂ ≠ ⟨x, hxy⟩ := huk ▸ fun h => h2 (hu h)
      have hne_x : (u m₂).val ≠ x := fun h => hne (Subtype.ext h)
      have hne_y : (u m₂).val ≠ y := (u m₂).property
      exact (hc_mem_xy _ ⟨hne_x, hne_y⟩).1 hm.symm
    · simp only [uG, if_neg h1, if_pos h2] at hm
      exfalso
      have hne : u m₁ ≠ ⟨x, hxy⟩ := huk ▸ fun h => h1 (hu h)
      have hne_x : (u m₁).val ≠ x := fun h => hne (Subtype.ext h)
      have hne_y : (u m₁).val ≠ y := (u m₁).property
      exact (hc_mem_xy _ ⟨hne_x, hne_y⟩).1 hm
    · simp only [uG, if_neg h1, if_neg h2] at hm
      exact hu (Subtype.ext hm)
  let qG : ∀ (m : Fin 4) (hm : m ≠ k), G.Walk c₁ (u m).val := fun m hm =>
    if hadj : G.Adj c₁ (b m hm).val then
      .cons hadj (liftWalkAvoiding (r m hm) (hr_notx m hm))
    else
      .cons hc_adj (.cons ((hb_c1_or_c2 m hm).resolve_left hadj)
        (liftWalkAvoiding (r m hm) (hr_notx m hm)))
  have hqG_path : ∀ (m : Fin 4) (hm : m ≠ k), (qG m hm).IsPath := by
    intro m hm
    have hrG_path := liftWalkAvoiding_isPath (r m hm) (hr_notx m hm) (hr_path m hm)
    have hc1_not : c₁ ∉ (liftWalkAvoiding (r m hm) (hr_notx m hm)).support := fun h =>
      (hc_mem_xy c₁ (mem_liftWalkAvoiding_ne _ _ h)).1 rfl
    have hc2_not : c₂ ∉ (liftWalkAvoiding (r m hm) (hr_notx m hm)).support := fun h =>
      (hc_mem_xy c₂ (mem_liftWalkAvoiding_ne _ _ h)).2 rfl
    unfold qG
    split_ifs with hadj
    · exact (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hrG_path, hc1_not⟩
    · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨⟨hrG_path, hc2_not⟩, ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      rintro (h | h)
      · exact hc_adj.ne h
      · exact hc1_not h
  have hqG_mem : ∀ (m : Fin 4) (hm : m ≠ k) (w : V), w ∈ (qG m hm).support →
      w = c₁ ∨ (w = c₂ ∧ ¬ G.Adj c₁ (b m hm).val) ∨
      (∃ v ∈ (r m hm).support, v.val = w ∧ w ≠ c₁ ∧ w ≠ c₂) := by
    intro m hm w hw
    unfold qG at hw
    split_ifs at hw with hadj
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact Or.inl rfl
      · have hne := hc_mem_xy w (mem_liftWalkAvoiding_ne _ _ hw)
        rw [liftWalkAvoiding_support, List.mem_map] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        exact Or.inr (Or.inr ⟨v, hv, rfl, hne.1, hne.2⟩)
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons,
        SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨rfl, hadj⟩)
      · have hne := hc_mem_xy w (mem_liftWalkAvoiding_ne _ _ hw)
        rw [liftWalkAvoiding_support, List.mem_map] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        exact Or.inr (Or.inr ⟨v, hv, rfl, hne.1, hne.2⟩)
  have hp_notx : ∀ (i j : Fin 4) (h : i < j), i ≠ k → j ≠ k →
      ⟨x, hxy⟩ ∉ (p i j h).support := by
    intro i j h hik hjk hmem
    rcases hbr i j k h (huk ▸ hmem) with rfl | rfl
    · exact hik rfl
    · exact hjk rfl
  let pG : ∀ (i j : Fin 4), i < j → G.Walk (uG i) (uG j) := fun i j h =>
    if hi : i = k then
      have hj : j ≠ k := by omega
      (qG j hj).copy (by simp [uG, hi]) (by simp [uG, hj])
    else if hj : j = k then
      (qG i hi).reverse.copy (by simp [uG, hi]) (by simp [uG, hj])
    else
      (liftWalkAvoiding (p i j h) (hp_notx i j h hi hj)).copy
        (by simp [uG, hi]) (by simp [uG, hj])
  have hpG_mem : ∀ (i j : Fin 4) (h : i < j) (w : V), w ∈ (pG i j h).support →
      (w = c₁ ∧ (i = k ∨ j = k)) ∨
      (w = c₂ ∧ ∃ m : Fin 4, ∃ hm : m ≠ k,
        ((i = k ∧ j = m) ∨ (j = k ∧ i = m)) ∧ ¬ G.Adj c₁ (b m hm).val) ∨
      (w ≠ c₁ ∧ w ≠ c₂ ∧ ∃ v ∈ (p i j h).support, v.val = w ∧ v ≠ ⟨x, hxy⟩) := by
    intro i j h w hw
    dsimp only [pG] at hw
    by_cases hi : i = k
    · rw [dif_pos hi, SimpleGraph.Walk.support_copy] at hw
      have hjk : j ≠ k := by omega
      rcases hqG_mem j hjk w hw with rfl | ⟨rfl, hnot⟩ | ⟨v, hv, rfl, h1, h2⟩
      · exact Or.inl ⟨rfl, Or.inl hi⟩
      · exact Or.inr (Or.inl ⟨rfl, j, hjk, Or.inl ⟨hi, rfl⟩, hnot⟩)
      · refine Or.inr (Or.inr ⟨h1, h2, v, ?_, rfl, fun hvx => hr_notx j hjk (hvx ▸ hv)⟩)
        subst hi
        exact (hr_sub j hjk v hv).1 h
    · by_cases hj : j = k
      · rw [dif_neg hi, dif_pos hj, SimpleGraph.Walk.support_copy,
          SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
        rcases hqG_mem i hi w hw with rfl | ⟨rfl, hnot⟩ | ⟨v, hv, rfl, h1, h2⟩
        · exact Or.inl ⟨rfl, Or.inr hj⟩
        · exact Or.inr (Or.inl ⟨rfl, i, hi, Or.inr ⟨hj, rfl⟩, hnot⟩)
        · refine Or.inr (Or.inr ⟨h1, h2, v, ?_, rfl, fun hvx => hr_notx i hi (hvx ▸ hv)⟩)
          subst hj
          exact (hr_sub i hi v hv).2 h
      · rw [dif_neg hi, dif_neg hj, SimpleGraph.Walk.support_copy] at hw
        have hne := hc_mem_xy w (mem_liftWalkAvoiding_ne _ _ hw)
        rw [liftWalkAvoiding_support, List.mem_map] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        exact Or.inr (Or.inr ⟨hne.1, hne.2, v, hv, rfl, fun hvx => hp_notx i j h hi hj (hvx ▸ hv)⟩)
  refine hasK4Subdivision_of_disjoint uG pG huG_inj ?_ ?_
  · intro i j h
    dsimp only [pG]
    by_cases hi : i = k
    · rw [dif_pos hi]
      exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hqG_path j (by omega))
    · by_cases hj : j = k
      · rw [dif_neg hi, dif_pos hj]
        exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hqG_path i hi).reverse
      · rw [dif_neg hi, dif_neg hj]
        exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr
          (liftWalkAvoiding_isPath _ _ (hpath i j h))
  · intro i₁ j₁ h₁ i₂ j₂ h₂ hneq w hw1 hw2
    rcases hpG_mem i₁ j₁ h₁ w hw1 with
      ⟨rfl, hi | hj⟩ | ⟨hw_c2, m₁, hm₁, hpair1, hbad1⟩ | ⟨hc1, hc2, v₁, hv₁, rfl, hv1x⟩
    · exact Or.inl (by simp [uG, hi])
    · exact Or.inr (by simp [uG, hj])
    · exfalso
      rw [hw_c2] at hw2
      rcases hpG_mem i₂ j₂ h₂ c₂ hw2 with
        ⟨heq, _⟩ | ⟨_, m₂, hm₂, hpair2, hbad2⟩ | ⟨_, hne2, _⟩
      · exact hc_adj.ne' heq
      · have hm_eq : m₁ = m₂ := huniq m₁ hm₁ m₂ hm₂ hbad1 hbad2
        subst hm_eq
        rcases hpair1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hneq rfl
        · omega
        · omega
        · exact hneq rfl
      · exact hne2 rfl
    · rcases hpG_mem i₂ j₂ h₂ v₁.val hw2 with
        ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, _, v₂, hv₂, hv12, _⟩
      · exact absurd heq hc1
      · exact absurd heq hc2
      · have hveq : v₂ = v₁ := Subtype.ext hv12
        subst v₂
        rcases hdisj i₁ j₁ h₁ i₂ j₂ h₂ hneq v₁ hv₁ hv₂ with rfl | rfl
        · have hi1 : i₁ ≠ k := fun h => hv1x (h ▸ huk)
          exact Or.inl (by simp [uG, hi1])
        · have hj1 : j₁ ≠ k := fun h => hv1x (h ▸ huk)
          exact Or.inr (by simp [uG, hj1])

/-- Uncontraction Case B: the contracted vertex `⟨x, hxy⟩` is one of the four branch vertices. -/
lemma uncontract_k4_at_branch {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {hxy : x ≠ y} (hxy_adj : G.Adj x y)
    (u : Fin 4 → {v : V // v ≠ y})
    (p : ∀ (i j : Fin 4), i < j → (contractGraph G x y hxy).Walk (u i) (u j))
    (hu : Function.Injective u)
    (hpath : ∀ (i j : Fin 4) (h : i < j), (p i j h).IsPath)
    (hbr : ∀ (i j k : Fin 4) (h : i < j), u k ∈ (p i j h).support → k = i ∨ k = j)
    (hdisj : ∀ (i₁ j₁ : Fin 4) (h₁ : i₁ < j₁) (i₂ j₂ : Fin 4) (h₂ : i₂ < j₂),
      (i₁, j₁) ≠ (i₂, j₂) →
      ∀ w, w ∈ (p i₁ j₁ h₁).support → w ∈ (p i₂ j₂ h₂).support →
        w = u i₁ ∨ w = u j₁)
    (k : Fin 4) (huk : u k = ⟨x, hxy⟩) :
    HasK4Subdivision G := by
  classical
  let V' := {v : V // v ≠ y}
  let x' : V' := ⟨x, hxy⟩
  let G' := contractGraph G x y hxy
  let oriented : ∀ (m : Fin 4), m ≠ k → G'.Walk x' (u m) := fun m hm =>
    if hlt : k < m then
      (p k m hlt).copy huk rfl
    else
      have hgt : m < k := lt_of_le_of_ne (not_lt.mp hlt) hm
      (p m k hgt).reverse.copy huk rfl
  have hor_path : ∀ (m : Fin 4) (hm : m ≠ k), (oriented m hm).IsPath := by
    intro m hm
    unfold oriented
    split_ifs with hlt
    · exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hpath k m hlt)
    · exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hpath m k _).reverse
  have hcons : ∀ (m : Fin 4) (hm : m ≠ k),
      ∃ (c : V') (hadj : G'.Adj x' c) (r : G'.Walk c (u m)), oriented m hm = .cons hadj r :=
    fun m hm => exists_cons_of_ne (oriented m hm) (fun h => hm (hu (huk.trans h).symm))
  let b : ∀ m : Fin 4, m ≠ k → V' := fun m hm => (hcons m hm).choose
  let hadj : ∀ (m : Fin 4) (hm : m ≠ k), G'.Adj x' (b m hm) :=
    fun m hm => (hcons m hm).choose_spec.choose
  let r : ∀ (m : Fin 4) (hm : m ≠ k), G'.Walk (b m hm) (u m) :=
    fun m hm => (hcons m hm).choose_spec.choose_spec.choose
  have hspec : ∀ (m : Fin 4) (hm : m ≠ k), oriented m hm = .cons (hadj m hm) (r m hm) :=
    fun m hm => (hcons m hm).choose_spec.choose_spec.choose_spec
  have hb_adj : ∀ (m : Fin 4) (hm : m ≠ k), G.Adj x (b m hm).val ∨ G.Adj y (b m hm).val := by
    intro m hm
    have h := (hadj m hm).2
    rcases h with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd (Subtype.ext h3.symm) (hadj m hm).1
  have hr_path : ∀ (m : Fin 4) (hm : m ≠ k), (r m hm).IsPath := fun m hm => by
    have hp := hor_path m hm
    rw [hspec m hm, SimpleGraph.Walk.cons_isPath_iff] at hp
    exact hp.1
  have hr_notx : ∀ (m : Fin 4) (hm : m ≠ k), x' ∉ (r m hm).support := fun m hm => by
    have hp := hor_path m hm
    rw [hspec m hm, SimpleGraph.Walk.cons_isPath_iff] at hp
    exact hp.2
  have hr_sub : ∀ (m : Fin 4) (hm : m ≠ k) (v : V'), v ∈ (r m hm).support →
      (∀ h : k < m, v ∈ (p k m h).support) ∧ (∀ h : m < k, v ∈ (p m k h).support) := by
    intro m hm v hv
    have hv_or : v ∈ (oriented m hm).support := by
      rw [hspec m hm]
      exact List.mem_cons_of_mem _ hv
    constructor
    · intro hlt
      unfold oriented at hv_or
      rw [dif_pos hlt, SimpleGraph.Walk.support_copy] at hv_or
      exact hv_or
    · intro hgt
      unfold oriented at hv_or
      rw [dif_neg (not_lt.mpr hgt.le), SimpleGraph.Walk.support_copy,
        SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv_or
      exact hv_or
  -- Pigeonhole on the 3 indices `m ≠ k`: either at most 1 fails `G.Adj x`, or at most 1 fails `G.Adj y`.
  let T : Finset (Fin 4) := Finset.univ.erase k
  let Bx : Finset (Fin 4) := T.filter (fun m => ∃ hm : m ≠ k, ¬ G.Adj x (b m hm).val)
  let By : Finset (Fin 4) := T.filter (fun m => ∃ hm : m ≠ k, ¬ G.Adj y (b m hm).val)
  have hT_card : T.card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hdisj_B : Disjoint Bx By := by
    rw [Finset.disjoint_left]
    intro m hmx hmy
    simp only [Bx, By, Finset.mem_filter] at hmx hmy
    obtain ⟨hm, hnx⟩ := hmx.2
    obtain ⟨_, hny⟩ := hmy.2
    rcases hb_adj m hm with hx | hy
    · exact hnx hx
    · exact hny hy
  have hsum_le : Bx.card + By.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj_B, ← hT_card]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  by_cases hBx : Bx.card ≤ 1
  · refine uncontract_k4_at_branch_aux u p hu hpath hbr hdisj k huk b r hb_adj hr_path hr_notx hr_sub
      x y hxy_adj (Or.inl ⟨rfl, rfl⟩) ?_
    intro m₁ hm₁ m₂ hm₂ hn₁ hn₂
    have h1 : m₁ ∈ Bx := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hm₁, Finset.mem_univ _⟩, ⟨hm₁, hn₁⟩⟩
    have h2 : m₂ ∈ Bx := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hm₂, Finset.mem_univ _⟩, ⟨hm₂, hn₂⟩⟩
    exact Finset.card_le_one.mp hBx m₁ h1 m₂ h2
  · have hBy : By.card ≤ 1 := by omega
    refine uncontract_k4_at_branch_aux u p hu hpath hbr hdisj k huk b r hb_adj hr_path hr_notx hr_sub
      y x hxy_adj.symm (Or.inr ⟨rfl, rfl⟩) ?_
    intro m₁ hm₁ m₂ hm₂ hn₁ hn₂
    have h1 : m₁ ∈ By := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hm₁, Finset.mem_univ _⟩, ⟨hm₁, hn₁⟩⟩
    have h2 : m₂ ∈ By := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hm₂, Finset.mem_univ _⟩, ⟨hm₂, hn₂⟩⟩
    exact Finset.card_le_one.mp hBy m₁ h1 m₂ h2

/-- Uncontraction Case C: the contracted vertex `⟨x, hxy⟩` is an internal vertex of a unique
path `p i₀ j₀ h₀`. -/
lemma uncontract_k4_internal {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {hxy : x ≠ y} (hxy_adj : G.Adj x y)
    (u : Fin 4 → {v : V // v ≠ y})
    (p : ∀ (i j : Fin 4), i < j → (contractGraph G x y hxy).Walk (u i) (u j))
    (hu : Function.Injective u)
    (hpath : ∀ (i j : Fin 4) (h : i < j), (p i j h).IsPath)
    (hdisj : ∀ (i₁ j₁ : Fin 4) (h₁ : i₁ < j₁) (i₂ j₂ : Fin 4) (h₂ : i₂ < j₂),
      (i₁, j₁) ≠ (i₂, j₂) →
      ∀ w, w ∈ (p i₁ j₁ h₁).support → w ∈ (p i₂ j₂ h₂).support →
        w = u i₁ ∨ w = u j₁)
    (hno_br : ∀ k : Fin 4, u k ≠ ⟨x, hxy⟩)
    (i₀ j₀ : Fin 4) (h₀ : i₀ < j₀) (hx_mem : ⟨x, hxy⟩ ∈ (p i₀ j₀ h₀).support) :
    HasK4Subdivision G := by
  classical
  let V' := {v : V // v ≠ y}
  let x' : V' := ⟨x, hxy⟩
  let G' := contractGraph G x y hxy
  let p₀ := p i₀ j₀ h₀
  have hp₀ : p₀.IsPath := hpath i₀ j₀ h₀
  let q₁ : G'.Walk (u i₀) x' := p₀.takeUntil x' hx_mem
  let q₂ : G'.Walk x' (u j₀) := p₀.dropUntil x' hx_mem
  have hspec_split : q₁.append q₂ = p₀ := SimpleGraph.Walk.take_spec p₀ hx_mem
  have hq1_path : q₁.IsPath := hp₀.takeUntil hx_mem
  have hq2_path : q₂.IsPath := hp₀.dropUntil hx_mem
  -- Decompose `q₁.reverse` and `q₂` at their first step from `x'`.
  obtain ⟨a₁, ha1_adj, r₁, hr1_eq⟩ := exists_cons_of_ne q₁.reverse (hno_br i₀).symm
  obtain ⟨a₂, ha2_adj, r₂, hr2_eq⟩ := exists_cons_of_ne q₂ (hno_br j₀).symm
  have hr1_path : r₁.IsPath := by
    have h := hq1_path.reverse
    rw [hr1_eq, SimpleGraph.Walk.cons_isPath_iff] at h
    exact h.1
  have hr1_notx : x' ∉ r₁.support := by
    have h := hq1_path.reverse
    rw [hr1_eq, SimpleGraph.Walk.cons_isPath_iff] at h
    exact h.2
  have hr2_path : r₂.IsPath := by
    have h := hq2_path
    rw [hr2_eq, SimpleGraph.Walk.cons_isPath_iff] at h
    exact h.1
  have hr2_notx : x' ∉ r₂.support := by
    have h := hq2_path
    rw [hr2_eq, SimpleGraph.Walk.cons_isPath_iff] at h
    exact h.2
  -- `r₁` and `r₂` are completely vertex-disjoint.
  have hr12_disj : ∀ v : V', v ∈ r₁.support → v ∈ r₂.support → False := by
    intro v hv1 hv2
    have hq1_mem : v ∈ q₁.support := by
      have : v ∈ q₁.reverse.support := by rw [hr1_eq]; exact List.mem_cons_of_mem _ hv1
      simpa using this
    have hq2_mem : v ∈ q₂.support := by rw [hr2_eq]; exact List.mem_cons_of_mem _ hv2
    have hvx : v ≠ x' := fun h => hr1_notx (h ▸ hv1)
    have hp_app : (q₁.append q₂).IsPath := hspec_split ▸ hp₀
    exact SimpleGraph.Walk.IsPath.ne_of_mem_support_of_append hp_app hvx hq1_mem hq2_mem rfl
  -- Lift `r₁.reverse` and `r₂` directly to `G`.
  have hr1r_notx : x' ∉ r₁.reverse.support := by simpa using hr1_notx
  let r1G : G.Walk (u i₀).val a₁.val := liftWalkAvoiding r₁.reverse hr1r_notx
  let r2G : G.Walk a₂.val (u j₀).val := liftWalkAvoiding r₂ hr2_notx
  have hr1G_path : r1G.IsPath := liftWalkAvoiding_isPath _ _ hr1_path.reverse
  have hr2G_path : r2G.IsPath := liftWalkAvoiding_isPath _ _ hr2_path
  have hr1G_avoid : ∀ w ∈ r1G.support, w ≠ x ∧ w ≠ y := fun _ hw => mem_liftWalkAvoiding_ne _ _ hw
  have hr2G_avoid : ∀ w ∈ r2G.support, w ≠ x ∧ w ≠ y := fun _ hw => mem_liftWalkAvoiding_ne _ _ hw
  have hr12G_disj : ∀ w : V, w ∈ r1G.support → w ∈ r2G.support → False := by
    intro w hw1 hw2
    rw [liftWalkAvoiding_support, List.mem_map] at hw1 hw2
    obtain ⟨v₁, hv₁, rfl⟩ := hw1
    obtain ⟨v₂, hv₂, hv12⟩ := hw2
    have hveq : v₂ = v₁ := Subtype.ext hv12
    subst v₂
    exact hr12_disj v₁ (by simpa using hv₁) hv₂
  -- Pick `t₁, t₂ ∈ {x, y}` adjacent to `a₁.val` and `a₂.val` in `G`.
  have ha1_G : ∃ t₁ : V, (t₁ = x ∨ t₁ = y) ∧ G.Adj a₁.val t₁ := by
    rcases ha1_adj.2 with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
    · exact ⟨x, Or.inl rfl, h1.symm⟩
    · exact ⟨y, Or.inr rfl, h2.symm⟩
    · exact absurd (Subtype.ext h3.symm) ha1_adj.1
  have ha2_G : ∃ t₂ : V, (t₂ = x ∨ t₂ = y) ∧ G.Adj t₂ a₂.val := by
    rcases ha2_adj.2 with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
    · exact ⟨x, Or.inl rfl, h1⟩
    · exact ⟨y, Or.inr rfl, h2⟩
    · exact absurd (Subtype.ext h3.symm) ha2_adj.1
  obtain ⟨t₁, ht1_xy, ha1t1⟩ := ha1_G
  obtain ⟨t₂, ht2_xy, ht2a2⟩ := ha2_G
  have hbridge : ∃ br : G.Walk a₁.val a₂.val, br.IsPath ∧
      (∀ w ∈ br.support, w = a₁.val ∨ w = a₂.val ∨ w = x ∨ w = y) := by
    have ha1_ne_t1 : a₁.val ≠ t₁ := ha1t1.ne
    have ht2_ne_a2 : t₂ ≠ a₂.val := ht2a2.ne
    have ha1_ne_a2 : a₁.val ≠ a₂.val := fun h =>
      hr12_disj a₁ (SimpleGraph.Walk.start_mem_support r₁)
        ((Subtype.ext h : a₁ = a₂) ▸ SimpleGraph.Walk.start_mem_support r₂)
    have ht1_ne_a2 : t₁ ≠ a₂.val := by
      have hav := hr2G_avoid a₂.val (SimpleGraph.Walk.start_mem_support _)
      rcases ht1_xy with rfl | rfl
      · exact hav.1.symm
      · exact hav.2.symm
    have ha1_ne_t2 : a₁.val ≠ t₂ := by
      have hav := hr1G_avoid a₁.val (SimpleGraph.Walk.end_mem_support _)
      rcases ht2_xy with rfl | rfl
      · exact hav.1
      · exact hav.2
    by_cases ht12 : t₁ = t₂
    · subst ht12
      refine ⟨.cons ha1t1 (.cons ht2a2 .nil), ?_, ?_⟩
      · simp [SimpleGraph.Walk.cons_isPath_iff, ha1_ne_t1, ht2_ne_a2, ha1_ne_a2]
      · intro w hw
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ht1_xy)
        · exact Or.inr (Or.inl rfl)
    · have ht12_adj : G.Adj t₁ t₂ := by
        rcases ht1_xy with rfl | rfl <;> rcases ht2_xy with rfl | rfl
        · exact absurd rfl ht12
        · exact hxy_adj
        · exact hxy_adj.symm
        · exact absurd rfl ht12
      refine ⟨.cons ha1t1 (.cons ht12_adj (.cons ht2a2 .nil)), ?_, ?_⟩
      · simp [SimpleGraph.Walk.cons_isPath_iff, ha1_ne_t1, ht12, ht2_ne_a2, ha1_ne_a2,
          ht1_ne_a2, ha1_ne_t2]
      · intro w hw
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ht1_xy)
        · exact Or.inr (Or.inr ht2_xy)
        · exact Or.inr (Or.inl rfl)
  obtain ⟨br, hbr_path, hbr_mem⟩ := hbridge
  let p0G : G.Walk (u i₀).val (u j₀).val := (r1G.append br).append r2G
  have hp0G_path : p0G.IsPath := by
    have h1 : (r1G.append br).IsPath := by
      refine isPath_append_of_inter_eq hr1G_path hbr_path ?_
      intro w hw1 hwbr
      rcases hbr_mem w hwbr with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hw1 (fun h => hr12G_disj _ h (SimpleGraph.Walk.start_mem_support _))
      · exact absurd rfl (hr1G_avoid _ hw1).1
      · exact absurd rfl (hr1G_avoid _ hw1).2
    refine isPath_append_of_inter_eq h1 hr2G_path ?_
    intro w hw1b hw2
    rw [SimpleGraph.Walk.mem_support_append_iff] at hw1b
    rcases hw1b with hw1 | hwbr
    · exact absurd hw2 (hr12G_disj w hw1)
    · rcases hbr_mem w hwbr with rfl | rfl | rfl | rfl
      · exact absurd hw2 (hr12G_disj _ (SimpleGraph.Walk.end_mem_support _))
      · rfl
      · exact absurd rfl (hr2G_avoid _ hw2).1
      · exact absurd rfl (hr2G_avoid _ hw2).2
  have hp0G_sub : ∀ w ∈ p0G.support, w = x ∨ w = y ∨ ∃ v ∈ p₀.support, v.val = w := by
    intro w hw
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hw
    rcases hw with (hw1 | hwbr) | hw2
    · rw [liftWalkAvoiding_support, List.mem_map] at hw1
      obtain ⟨v, hv, rfl⟩ := hw1
      have hv1 : v ∈ q₁.support := by
        have : v ∈ q₁.reverse.support := by rw [hr1_eq]; exact List.mem_cons_of_mem _ (by simpa using hv)
        simpa using this
      exact Or.inr (Or.inr ⟨v, hspec_split ▸ (SimpleGraph.Walk.mem_support_append_iff q₁ q₂).mpr (Or.inl hv1), rfl⟩)
    · rcases hbr_mem w hwbr with rfl | rfl | rfl | rfl
      · have ha1_q1 : a₁ ∈ q₁.support := by
          have : a₁ ∈ q₁.reverse.support := by
            rw [hr1_eq]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
          simpa using this
        exact Or.inr (Or.inr ⟨a₁, hspec_split ▸ (SimpleGraph.Walk.mem_support_append_iff q₁ q₂).mpr (Or.inl ha1_q1), rfl⟩)
      · have ha2_q2 : a₂ ∈ q₂.support := by
          rw [hr2_eq]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
        exact Or.inr (Or.inr ⟨a₂, hspec_split ▸ (SimpleGraph.Walk.mem_support_append_iff q₁ q₂).mpr (Or.inr ha2_q2), rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rw [liftWalkAvoiding_support, List.mem_map] at hw2
      obtain ⟨v, hv, rfl⟩ := hw2
      have hv2 : v ∈ q₂.support := by rw [hr2_eq]; exact List.mem_cons_of_mem _ hv
      exact Or.inr (Or.inr ⟨v, hspec_split ▸ (SimpleGraph.Walk.mem_support_append_iff q₁ q₂).mpr (Or.inr hv2), rfl⟩)
  -- Every other path `(i, j) ≠ (i₀, j₀)` avoids `x'`.
  have hother_notx : ∀ (i j : Fin 4) (h : i < j), (i, j) ≠ (i₀, j₀) → x' ∉ (p i j h).support := by
    intro i j h hneq hmem
    rcases hdisj i₀ j₀ h₀ i j h hneq.symm x' hx_mem hmem with h1 | h2
    · exact hno_br i₀ h1.symm
    · exact hno_br j₀ h2.symm
  let uG : Fin 4 → V := fun k => (u k).val
  let pG : ∀ (i j : Fin 4), i < j → G.Walk (uG i) (uG j) := fun i j h =>
    if heq : (i, j) = (i₀, j₀) then
      p0G.copy (by cases heq; rfl) (by cases heq; rfl)
    else
      liftWalkAvoiding (p i j h) (hother_notx i j h heq)
  refine hasK4Subdivision_of_disjoint uG pG (fun i j hij => hu (Subtype.ext hij)) ?_ ?_
  · intro i j h
    unfold pG
    split_ifs with heq
    · exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr hp0G_path
    · exact liftWalkAvoiding_isPath _ _ (hpath i j h)
  · intro i₁ j₁ h₁ i₂ j₂ h₂ hneq w hw1 hw2
    unfold pG at hw1 hw2
    split_ifs at hw1 with heq1 <;> split_ifs at hw2 with heq2
    · exact absurd (heq1.trans heq2.symm) hneq
    · rw [SimpleGraph.Walk.support_copy] at hw1
      have hav2 := mem_liftWalkAvoiding_ne _ _ hw2
      rw [liftWalkAvoiding_support, List.mem_map] at hw2
      obtain ⟨v₂, hv₂, rfl⟩ := hw2
      rcases hp0G_sub v₂.val hw1 with h1 | h2 | ⟨v₁, hv₁, hv12⟩
      · exact absurd h1 hav2.1
      · exact absurd h2 hav2.2
      · have hveq : v₁ = v₂ := Subtype.ext hv12
        subst hveq
        have hi : i₁ = i₀ := congrArg Prod.fst heq1
        have hj : j₁ = j₀ := congrArg Prod.snd heq1
        subst hi; subst hj
        rcases hdisj i₁ j₁ h₁ i₂ j₂ h₂ hneq v₁ hv₁ hv₂ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    · rw [SimpleGraph.Walk.support_copy] at hw2
      have hav1 := mem_liftWalkAvoiding_ne _ _ hw1
      rw [liftWalkAvoiding_support, List.mem_map] at hw1
      obtain ⟨v₁, hv₁, rfl⟩ := hw1
      rcases hp0G_sub v₁.val hw2 with h1 | h2 | ⟨v₂, hv₂, hv12⟩
      · exact absurd h1 hav1.1
      · exact absurd h2 hav1.2
      · have hveq : v₂ = v₁ := Subtype.ext hv12
        subst v₂
        have hi : i₂ = i₀ := congrArg Prod.fst heq2
        have hj : j₂ = j₀ := congrArg Prod.snd heq2
        subst hi; subst hj
        rcases hdisj i₁ j₁ h₁ i₂ j₂ h₂ hneq v₁ hv₁ hv₂ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    · rw [liftWalkAvoiding_support, List.mem_map] at hw1 hw2
      obtain ⟨v₁, hv₁, rfl⟩ := hw1
      obtain ⟨v₂, hv₂, hv12⟩ := hw2
      have hveq : v₂ = v₁ := Subtype.ext hv12
      subst v₂
      rcases hdisj i₁ j₁ h₁ i₂ j₂ h₂ hneq v₁ hv₁ hv₂ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- Uncontraction theorem: if `contractGraph G x y hxy` contains a `K₄`-subdivision and `G.Adj x y`,
then `G` contains a `K₄`-subdivision. -/
lemma uncontract_k4 {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {hxy : x ≠ y} (hxy_adj : G.Adj x y)
    (hK : HasK4Subdivision (contractGraph G x y hxy)) :
    HasK4Subdivision G := by
  classical
  obtain ⟨u, p, hu, hpath, hbr, hdisj⟩ := hK
  let x' : {v : V // v ≠ y} := ⟨x, hxy⟩
  by_cases hbr_x : ∃ k : Fin 4, u k = x'
  · obtain ⟨k, huk⟩ := hbr_x
    exact uncontract_k4_at_branch hxy_adj u p hu hpath hbr hdisj k huk
  · push Not at hbr_x
    by_cases hint : ∃ (i₀ j₀ : Fin 4) (h₀ : i₀ < j₀), x' ∈ (p i₀ j₀ h₀).support
    · obtain ⟨i₀, j₀, h₀, hx_mem⟩ := hint
      exact uncontract_k4_internal hxy_adj u p hu hpath hdisj hbr_x i₀ j₀ h₀ hx_mem
    · push Not at hint
      let uG : Fin 4 → V := fun k => (u k).val
      let pG : ∀ (i j : Fin 4), i < j → G.Walk (uG i) (uG j) :=
        fun i j h => liftWalkAvoiding (p i j h) (hint i j h)
      refine hasK4Subdivision_of_disjoint uG pG (fun i j hij => hu (Subtype.ext hij)) ?_ ?_
      · intro i j h
        exact liftWalkAvoiding_isPath _ _ (hpath i j h)
      · intro i₁ j₁ h₁ i₂ j₂ h₂ hneq w hw1 hw2
        rw [liftWalkAvoiding_support, List.mem_map] at hw1 hw2
        obtain ⟨v₁, hv₁, rfl⟩ := hw1
        obtain ⟨v₂, hv₂, hv12⟩ := hw2
        have hveq : v₂ = v₁ := Subtype.ext hv12
        subst v₂
        rcases hdisj i₁ j₁ h₁ i₂ j₂ h₂ hneq v₁ hv₁ hv₂ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl

/-! ### Main strong induction and Dirac's 1952 Theorem -/

lemma hasK4Subdivision_of_connected_almost_minDegree_three :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 4 ≤ n → G.Connected →
      (∃ a b : V, G.Adj a b ∧ ∀ z : V, z ≠ a → z ≠ b → 3 ≤ G.degree z) →
      HasK4Subdivision G := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ G _ hcard h4 hconn ⟨a, b, hab, hdeg⟩
    by_cases hn4 : n = 4
    · exact k4_of_card_four G (hcard.trans hn4) a b hab hdeg
    have hcard5 : 5 ≤ Fintype.card V := by omega
    by_cases h1cut : ∃ v : V, ¬ (G.induce {x : V | x ≠ v}).Connected
    · obtain ⟨v, hv⟩ := h1cut
      obtain ⟨S, _, _, hS4, hSlt, hSconn, a', b', hab', hSdeg⟩ :=
        cut_vertex_reduction G hconn a b hab hdeg v hv
      have hK_S : HasK4Subdivision (G.induce S) :=
        ih (Fintype.card S) (hcard ▸ hSlt) S (G.induce S) rfl hS4 hSconn ⟨a', b', hab', hSdeg⟩
      exact hK_S.map_inj (SimpleGraph.Embedding.induce S).toHom Subtype.val_injective
    · push Not at h1cut
      by_cases h2cut : ∃ x y : V, x ≠ y ∧ ¬ (G.induce {z : V | z ≠ x ∧ z ≠ y}).Connected
      · obtain ⟨x, y, hxy_ne, hxy_cut⟩ := h2cut
        obtain ⟨S, _, _, hxS, hyS, G₁, _, hS4, hSlt, hG1_conn, hG1_xy, hG1_deg, hG1_adj,
          q_xy, hq_path, hq_disj⟩ :=
          two_cut_reduction G hcard5 h1cut a b hab hdeg x y hxy_ne hxy_cut
        have hK_G1 : HasK4Subdivision G₁ :=
          ih (Fintype.card S) (hcard ▸ hSlt) S G₁ rfl hS4 hG1_conn
            ⟨⟨x, hxS⟩, ⟨y, hyS⟩, hG1_xy, hG1_deg⟩
        exact lift_k4_replace_edge hxS hyS hxy_ne G₁ hG1_adj q_xy hq_path hq_disj hK_G1
      · push Not at h2cut
        -- 3-connected on `≥ 5` vertices: every vertex has degree ≥ 3.
        have hall_deg3 : ∀ v : V, 3 ≤ G.degree v :=
          min_degree_three_of_three_connected G hcard5 h2cut
        let common : Finset V := G.neighborFinset a ∩ G.neighborFinset b
        by_cases h2com : 2 ≤ common.card
        · obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < common.card)
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
            at hz₁ hz₂
          exact k4_of_two_common_neighbors G a b z₁ z₂ hab hz12 hz₁.1 hz₁.2 hz₂.1 hz₂.2
            (h2cut a b hab.ne)
        · -- At most one common neighbor of `a` and `b`: contract `a ~ b`.
          classical
          let V' := {v : V // v ≠ b}
          let a' : V' := ⟨a, hab.ne⟩
          let G' := contractGraph G a b hab.ne
          have hcardV' : Fintype.card V' = Fintype.card V - 1 := by
            have h := Fintype.card_subtype_compl (fun v : V => v = b)
            simp [V', Fintype.card_unique] at h ⊢
          have hV'lt : Fintype.card V' < n := by omega
          have hV'4 : 4 ≤ Fintype.card V' := by omega
          have hG'_conn : G'.Connected := contractGraph_connected a b hab.ne hconn
          have hG'_edge : ∃ b' : V', G'.Adj a' b' ∧
              ∀ z : V', z ≠ a' → z ≠ b' → 3 ≤ G'.degree z := by
            by_cases hcom_ne : common.Nonempty
            · have hcom_one : common.card = 1 := by
                have hpos := Finset.card_pos.mpr hcom_ne
                omega
              obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcom_one
              have hc_mem : c ∈ common := hc_eq ▸ Finset.mem_singleton_self c
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
                at hc_mem
              let c' : V' := ⟨c, hc_mem.2.ne'⟩
              refine ⟨c', ⟨fun h => hc_mem.1.ne (congrArg Subtype.val h), Or.inl hc_mem.1⟩, ?_⟩
              intro z hza hzc
              have hnot_com : ¬ (G.Adj z.val a ∧ G.Adj z.val b) := by
                rintro ⟨hza_adj, hzb_adj⟩
                have hz_in : z.val ∈ common := Finset.mem_inter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset G a z.val).mpr hza_adj.symm,
                   (SimpleGraph.mem_neighborFinset G b z.val).mpr hzb_adj.symm⟩
                rw [hc_eq, Finset.mem_singleton] at hz_in
                exact hzc (Subtype.ext hz_in)
              rw [contractGraph_degree_eq a b hab.ne z (fun h => hza (Subtype.ext h)) hnot_com]
              exact hall_deg3 z.val
            · rw [Finset.not_nonempty_iff_eq_empty] at hcom_ne
              -- Pick any vertex `w ≠ a'` and take the first step of a walk from `a'` to `w`.
              have hgt1 : 1 < Fintype.card V' := by omega
              obtain ⟨w, hwa⟩ : ∃ w : V', w ≠ a' := by
                obtain ⟨u₁, u₂, h12⟩ := Fintype.one_lt_card_iff.mp hgt1
                by_cases h1 : u₁ = a'
                · exact ⟨u₂, fun h2 => h12 (h1.trans h2.symm)⟩
                · exact ⟨u₁, h1⟩
              obtain ⟨q⟩ := hG'_conn a' w
              obtain ⟨b', hab', _, _⟩ := exists_cons_of_ne q hwa.symm
              refine ⟨b', hab', ?_⟩
              intro z hza _
              have hnot_com : ¬ (G.Adj z.val a ∧ G.Adj z.val b) := by
                rintro ⟨hza_adj, hzb_adj⟩
                have hz_in : z.val ∈ common := Finset.mem_inter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset G a z.val).mpr hza_adj.symm,
                   (SimpleGraph.mem_neighborFinset G b z.val).mpr hzb_adj.symm⟩
                rw [hcom_ne] at hz_in
                exact Finset.notMem_empty _ hz_in
              rw [contractGraph_degree_eq a b hab.ne z (fun h => hza (Subtype.ext h)) hnot_com]
              exact hall_deg3 z.val
          obtain ⟨b', hab', hG'_deg⟩ := hG'_edge
          have hK' : HasK4Subdivision G' :=
            ih (Fintype.card V') hV'lt V' G' rfl hV'4 hG'_conn ⟨a', b', hab', hG'_deg⟩
          exact uncontract_k4 hab hK'

/-- Dirac's 1952 theorem: every finite simple graph of minimum degree at least 3 contains a
`K₄`-subdivision. -/
lemma dirac_k4_subdivision (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : 3 ≤ G.minDegree) :
    HasK4Subdivision G := by
  classical
  have hnonempty : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : G.minDegree = 0 := SimpleGraph.minDegree_of_subsingleton G
    omega
  obtain ⟨v₀⟩ := hnonempty
  let S : Set V := {x : V | G.Reachable v₀ x}
  let H : SimpleGraph S := G.induce S
  have hS_closed : ∀ z ∈ S, ∀ y : V, G.Adj z y → y ∈ S :=
    fun _ hz _ hzy => hz.trans (SimpleGraph.Adj.reachable hzy)
  have hH_deg : ∀ z : S, 3 ≤ H.degree z := by
    intro z
    rw [degree_induce_eq z.property (hS_closed z.val z.property)]
    exact hdeg.trans (G.minDegree_le_degree z.val)
  have hH_conn : H.Connected := by
    have hv0S : v₀ ∈ S := SimpleGraph.Reachable.refl v₀
    have : Nonempty S := ⟨⟨v₀, hv0S⟩⟩
    have hto : ∀ z : S, H.Reachable ⟨v₀, hv0S⟩ z := by
      intro z
      obtain ⟨q⟩ := z.property
      have hlift : ∀ {u w : V} (r : G.Walk u w)
          (hr : ∀ a ∈ r.support, a ∈ S),
          H.Reachable ⟨u, hr u (SimpleGraph.Walk.start_mem_support r)⟩
            ⟨w, hr w (SimpleGraph.Walk.end_mem_support r)⟩ := by
        intro u w r
        induction r with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy r ih =>
          intro hr
          have hxS : x ∈ S := hr x (SimpleGraph.Walk.start_mem_support _)
          have hyS : y ∈ S := hr y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
          exact (SimpleGraph.Adj.reachable (show H.Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from hxy)).trans
            (ih (fun a ha => hr a (List.mem_cons_of_mem _ ha)))
      exact hlift q (fun a ha => (q.takeUntil a ha).reachable)
    exact ⟨fun x y => (hto x).symm.trans (hto y)⟩
  have hv0S : v₀ ∈ S := SimpleGraph.Reachable.refl v₀
  have hH_card4 : 4 ≤ Fintype.card S := by
    have h3 := hH_deg ⟨v₀, hv0S⟩
    have hlt := H.degree_lt_card_verts ⟨v₀, hv0S⟩
    omega
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    have := hH_deg ⟨v₀, hv0S⟩
    omega : 0 < (H.neighborFinset ⟨v₀, hv0S⟩).card)
  have hv01 : H.Adj ⟨v₀, hv0S⟩ v₁ := (SimpleGraph.mem_neighborFinset H _ _).mp hv₁
  have hK_H : HasK4Subdivision H :=
    hasK4Subdivision_of_connected_almost_minDegree_three (Fintype.card S) S H rfl hH_card4
      hH_conn ⟨⟨v₀, hv0S⟩, v₁, hv01, fun z _ _ => hH_deg z⟩
  exact hK_H.map_inj (SimpleGraph.Embedding.induce S).toHom Subtype.val_injective

end DiracK4

theorem OMA.solution : OMA.R_arxiv_2407_01198_R1.H1 :=
  fun V _ _ G _ hdeg => DiracK4.dirac_k4_subdivision V G hdeg
