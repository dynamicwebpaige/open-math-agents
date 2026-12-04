import OMAReductions.R_arxiv_1905_02856_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for Conjecture 1.2 of Li and Mani (arXiv:1905.02856)

We completely prove `OMA.R_arxiv_1905_02856_R1.H1`: Conjecture 1.2 of Li and Mani holds for
every finite acyclic graph (forest) `H` on a finite vertex type `W`.

Proof overview:
1. **Leaf or isolated vertex in finite forests**: every nonempty finite acyclic graph `H`
   contains a vertex `w₀` that is either isolated or a leaf (degree `1` in its connected
   component, extracted via `SimpleGraph.IsTree.exists_vert_degree_one_of_nontrivial`).
2. **Classical Greedy Forest Embedding Lemma**: if a finite graph `G` has a nonempty vertex
   subset `S ⊆ V` in which every vertex has at least `m` neighbors in `S`, then every finite
   acyclic graph `H` on at most `m + 1` vertices embeds into `G` with image inside `S`
   (proved by induction on `|V(H)|`, embedding `H - w₀` first and choosing an unused vertex
   or unused neighbor in `S` for `w₀`).
3. **Bounded degeneracy of forest-free graphs**: consequently, every `H`-free finite graph `G`
   satisfies `IsDegenerate G (Fintype.card W - 2)` whenever `2 ≤ Fintype.card W`, and
   `IsDegenerate G (Fintype.card W - 1)` whenever `1 ≤ Fintype.card W`.
4. **Uniform Max-Cut surplus**: combining bounded degeneracy with the Balanced-Color-Class
   Max-Cut Theorem proved in `R1` (`exists_cut_of_isDegenerate_sqrt`) yields a cut of size at
   least `(1 / 2 + c / √d) * |E(G)|` for all `d ≥ 1` with explicit constant
   `c = 1 / (2 * (|W| + 1)) > 0`.
-/

namespace OMA.Proof_arxiv_1905_02856_R1_H1

open OMA.S_arxiv_1905_02856 OMA.R_arxiv_1905_02856_R1

/-! ### Section 1: Isolated vertex or leaf in every nonempty finite forest -/

private lemma reachable_induce_of_walk_support_subset {W : Type} {H : SimpleGraph W}
    {C : Set W} {a b : W} (p : H.Walk a b) (hp : ∀ z ∈ p.support, z ∈ C) :
    (H.induce C).Reachable ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w hadj rest ih =>
    have hu : u ∈ C := hp u (List.mem_cons_self ..)
    have hv : v ∈ C := hp v (List.mem_cons_of_mem _ rest.start_mem_support)
    have hadjC : (H.induce C).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    exact hadjC.reachable.trans (ih (fun z hz => hp z (List.mem_cons_of_mem _ hz)))

/-- Every nonempty finite acyclic graph has either an isolated vertex or a vertex of degree `1`. -/
private lemma exists_isolated_or_leaf_of_isAcyclic {W : Type} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) (hacyc : H.IsAcyclic) :
    ∃ w₀ : W, (∀ w : W, ¬ H.Adj w₀ w) ∨
      ∃ w₁ : W, H.Adj w₀ w₁ ∧ ∀ w : W, H.Adj w₀ w → w = w₁ := by
  classical
  by_cases hiso : ∃ w₀ : W, ∀ w : W, ¬ H.Adj w₀ w
  · obtain ⟨w₀, hw₀⟩ := hiso
    exact ⟨w₀, Or.inl hw₀⟩
  · push Not at hiso
    obtain ⟨r⟩ := ‹Nonempty W›
    let C : Set W := {w : W | H.Reachable r w}
    let HC : SimpleGraph C := H.induce C
    have hrC : r ∈ C := SimpleGraph.Reachable.refl r
    have hHC_acyc : HC.IsAcyclic := hacyc.induce C
    have hHC_conn : HC.Connected := by
      have hreach : ∀ v : C, HC.Reachable ⟨r, hrC⟩ v := by
        intro v
        rcases v.2 with ⟨p⟩
        have hp : ∀ z ∈ p.support, z ∈ C := fun z hz => ⟨p.takeUntil z hz⟩
        exact reachable_induce_of_walk_support_subset p hp
      have : Nonempty C := ⟨⟨r, hrC⟩⟩
      exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
    have hTree : HC.IsTree := ⟨hHC_conn, hHC_acyc⟩
    obtain ⟨r', hr'⟩ := hiso r
    have hr'C : r' ∈ C := hr'.reachable
    have hne : (⟨r, hrC⟩ : C) ≠ ⟨r', hr'C⟩ := by
      intro h
      exact hr'.ne (congrArg Subtype.val h)
    have : Nontrivial C := ⟨⟨⟨r, hrC⟩, ⟨r', hr'C⟩, hne⟩⟩
    obtain ⟨xC, hxC_deg⟩ := hTree.exists_vert_degree_one_of_nontrivial
    have hcard : (HC.neighborFinset xC).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hxC_deg
    obtain ⟨yC, hyC_eq⟩ := Finset.card_eq_one.mp hcard
    have hyC_mem : yC ∈ HC.neighborFinset xC := by
      rw [hyC_eq]
      exact Finset.mem_singleton_self yC
    have hAdj_xy : H.Adj xC.1 yC.1 :=
      (SimpleGraph.mem_neighborFinset HC xC yC).mp hyC_mem
    refine ⟨xC.1, Or.inr ⟨yC.1, hAdj_xy, fun w hadj => ?_⟩⟩
    have hwC : w ∈ C := xC.2.trans hadj.reachable
    have hw_mem : (⟨w, hwC⟩ : C) ∈ HC.neighborFinset xC :=
      (SimpleGraph.mem_neighborFinset HC xC ⟨w, hwC⟩).mpr hadj
    rw [hyC_eq, Finset.mem_singleton] at hw_mem
    exact congrArg Subtype.val hw_mem

/-! ### Section 2: Classical Greedy Forest Embedding Lemma -/

/-- If `S ⊆ V` is a nonempty subset of a finite graph `G` in which every vertex has at least `m`
neighbors in `S`, then every finite acyclic graph `H` on at most `m + 1` vertices embeds as a
subgraph of `G` with image contained in `S`. -/
theorem exists_embedding_into_minDegree_subset {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V) (m : ℕ)
    (hacyc : H.IsAcyclic) (hSne : S.Nonempty)
    (hmin : ∀ v ∈ S, m ≤ {u : V | u ∈ S ∧ G.Adj v u}.ncard)
    (hcard : Fintype.card W ≤ m + 1) :
    ∃ f : W ↪ V, (∀ w : W, f w ∈ S) ∧ ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v) := by
  suffices h :
      ∀ (k : ℕ) (U : Type) [Fintype U] (F : SimpleGraph U),
        Fintype.card U = k → F.IsAcyclic → k ≤ m + 1 →
        ∃ f : U ↪ V, (∀ w : U, f w ∈ S) ∧ ∀ ⦃u v : U⦄, F.Adj u v → G.Adj (f u) (f v) from
    h (Fintype.card W) W H rfl hacyc hcard
  intro k
  induction k with
  | zero =>
    intro U _ F hUcard _ _
    have hempty : IsEmpty U := Fintype.card_eq_zero_iff.mp hUcard
    exact ⟨Function.Embedding.ofIsEmpty, fun u => hempty.elim u, fun u => hempty.elim u⟩
  | succ n ih =>
    intro U _ F hUcard hFacyc hle
    classical
    have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨w₀, hw₀⟩ := exists_isolated_or_leaf_of_isAcyclic F hFacyc
    let T : Set U := {w : U | w ≠ w₀}
    let F' : SimpleGraph T := F.induce T
    have hcardT : Fintype.card T = n := by
      have h1 := Fintype.card_subtype_compl (fun w : U => w = w₀)
      have h2 : Fintype.card {w : U // w = w₀} = 1 := Fintype.card_unique
      change Fintype.card {w : U // ¬ w = w₀} = n
      omega
    obtain ⟨f', hf'S, hf'adj⟩ := ih T F' hcardT (hFacyc.induce T) (by omega)
    let used : Finset V := Finset.univ.image f'
    have hused_card : used.card = n := by
      rw [Finset.card_image_of_injective _ f'.injective, Finset.card_univ, hcardT]
    have hstep :
        ∃ v₀ : V, v₀ ∈ S ∧ v₀ ∉ used ∧ ∀ w' : T, F.Adj w₀ w'.1 → G.Adj v₀ (f' w') := by
      rcases hw₀ with hiso | ⟨w₁, hadj₀₁, huniq⟩
      · obtain ⟨s₀, hs₀⟩ := hSne
        let N₀ : Finset V := Finset.univ.filter (fun u : V => u ∈ S ∧ G.Adj s₀ u)
        have hN₀_set : (N₀ : Set V) = {u : V | u ∈ S ∧ G.Adj s₀ u} := by
          ext u
          simp [N₀]
        have hN₀_card : m ≤ N₀.card := by
          have h1 := hmin s₀ hs₀
          rwa [← hN₀_set, Set.ncard_coe_finset] at h1
        have hs₀_not_N₀ : s₀ ∉ N₀ := by
          intro hmem
          exact (Finset.mem_filter.mp hmem).2.2.ne rfl
        have hsubS : insert s₀ N₀ ⊆ S.toFinset := by
          intro u hu
          rw [Set.mem_toFinset]
          rcases Finset.mem_insert.mp hu with rfl | huN
          · exact hs₀
          · exact (Finset.mem_filter.mp huN).2.1
        have hS_card : m + 1 ≤ S.toFinset.card := by
          have h1 := Finset.card_le_card hsubS
          rw [Finset.card_insert_of_notMem hs₀_not_N₀] at h1
          omega
        have hdiff_ne : (S.toFinset \ used).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : S.toFinset ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have hle_card := Finset.card_le_card hsub
          omega
        obtain ⟨v₀, hv₀⟩ := hdiff_ne
        have hv₀S : v₀ ∈ S := Set.mem_toFinset.mp (Finset.mem_sdiff.mp hv₀).1
        have hv₀_unused : v₀ ∉ used := (Finset.mem_sdiff.mp hv₀).2
        exact ⟨v₀, hv₀S, hv₀_unused, fun w' hadj => False.elim (hiso w'.1 hadj)⟩
      · have hw₁_ne : w₁ ≠ w₀ := hadj₀₁.ne'
        let w₁' : T := ⟨w₁, hw₁_ne⟩
        let u₁ : V := f' w₁'
        have hu₁S : u₁ ∈ S := hf'S w₁'
        have hu₁_used : u₁ ∈ used := Finset.mem_image.mpr ⟨w₁', Finset.mem_univ _, rfl⟩
        have hn_pos : 1 ≤ n := by
          have : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨w₁'⟩
          omega
        let N₁ : Finset V := Finset.univ.filter (fun u : V => u ∈ S ∧ G.Adj u₁ u)
        have hN₁_set : (N₁ : Set V) = {u : V | u ∈ S ∧ G.Adj u₁ u} := by
          ext u
          simp [N₁]
        have hN₁_card : m ≤ N₁.card := by
          have h1 := hmin u₁ hu₁S
          rwa [← hN₁_set, Set.ncard_coe_finset] at h1
        have hinter_sub : N₁ ∩ used ⊆ used.erase u₁ := by
          intro x hx
          have hxN : x ∈ N₁ := (Finset.mem_inter.mp hx).1
          have hxU : x ∈ used := (Finset.mem_inter.mp hx).2
          have hxne : x ≠ u₁ := (Finset.mem_filter.mp hxN).2.2.ne'
          exact Finset.mem_erase.mpr ⟨hxne, hxU⟩
        have hinter_lt : (N₁ ∩ used).card < N₁.card := by
          have h1 := Finset.card_le_card hinter_sub
          rw [Finset.card_erase_of_mem hu₁_used, hused_card] at h1
          omega
        have hdiff_pos : 0 < (N₁ \ used).card := by
          have h1 := Finset.card_sdiff_add_card_inter N₁ used
          omega
        obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hdiff_pos
        have hv₀N : v₀ ∈ N₁ := (Finset.mem_sdiff.mp hv₀).1
        have hv₀_unused : v₀ ∉ used := (Finset.mem_sdiff.mp hv₀).2
        have hv₀S : v₀ ∈ S := (Finset.mem_filter.mp hv₀N).2.1
        have hv₀_adj : G.Adj u₁ v₀ := (Finset.mem_filter.mp hv₀N).2.2
        refine ⟨v₀, hv₀S, hv₀_unused, fun w' hadj => ?_⟩
        have hw'_eq : w' = w₁' := Subtype.ext (huniq w'.1 hadj)
        rw [hw'_eq]
        exact hv₀_adj.symm
    obtain ⟨v₀, hv₀S, hv₀_unused, hv₀_adj⟩ := hstep
    let fFun : U → V := fun w => if h : w = w₀ then v₀ else f' ⟨w, h⟩
    have hfFun_inj : Function.Injective fFun := by
      intro u v heq
      by_cases hu : u = w₀
      · by_cases hv : v = w₀
        · exact hu.trans hv.symm
        · exfalso
          apply hv₀_unused
          simp only [fFun, hu, hv, ↓reduceDIte] at heq
          rw [heq]
          exact Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
      · by_cases hv : v = w₀
        · exfalso
          apply hv₀_unused
          simp only [fFun, hu, hv, ↓reduceDIte] at heq
          rw [← heq]
          exact Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩
        · simp only [fFun, hu, hv, ↓reduceDIte] at heq
          exact congrArg Subtype.val (f'.injective heq)
    refine ⟨⟨fFun, hfFun_inj⟩, ?_, ?_⟩
    · intro w
      by_cases hw : w = w₀
      · simp [fFun, hw, hv₀S]
      · simp [fFun, hw, hf'S]
    · intro u v hadj
      by_cases hu : u = w₀
      · subst hu
        have hv : v ≠ u := hadj.ne'
        simp only [Function.Embedding.coeFn_mk, fFun, ↓reduceDIte, hv]
        exact hv₀_adj ⟨v, hv⟩ hadj
      · by_cases hv : v = w₀
        · subst hv
          simp only [Function.Embedding.coeFn_mk, fFun, hu, ↓reduceDIte]
          exact (hv₀_adj ⟨u, hu⟩ hadj.symm).symm
        · simp only [Function.Embedding.coeFn_mk, fFun, hu, hv, ↓reduceDIte]
          exact hf'adj (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hadj

/-! ### Section 3: Bounded degeneracy of forest-free graphs and proof of `H1` -/

/-- Every finite graph forbidding a finite forest `H` on `k ≥ 2` vertices is `(k - 2)`-degenerate. -/
theorem isDegenerate_sub_two_of_isAcyclic_not_containsSubgraph {V W : Type}
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hacyc : H.IsAcyclic) (hk : 2 ≤ Fintype.card W) (hfree : ¬ ContainsSubgraph G H) :
    IsDegenerate G (Fintype.card W - 2) := by
  by_contra hnot
  unfold IsDegenerate at hnot
  push Not at hnot
  obtain ⟨S, hSne, hSdeg⟩ := hnot
  have hmin : ∀ v ∈ S, Fintype.card W - 1 ≤ {u : V | u ∈ S ∧ G.Adj v u}.ncard := by
    intro v hv
    have hlt := hSdeg v hv
    omega
  obtain ⟨f, _, hfadj⟩ :=
    exists_embedding_into_minDegree_subset G H S (Fintype.card W - 1) hacyc hSne hmin (by omega)
  exact hfree ⟨f, hfadj⟩

/-- Every finite graph forbidding a nonempty finite forest `H` on `k ≥ 1` vertices is
`(k - 1)`-degenerate. -/
theorem isDegenerate_of_isAcyclic_not_containsSubgraph {V W : Type}
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hacyc : H.IsAcyclic) (hk : 1 ≤ Fintype.card W) (hfree : ¬ ContainsSubgraph G H) :
    IsDegenerate G (Fintype.card W - 1) := by
  by_contra hnot
  unfold IsDegenerate at hnot
  push Not at hnot
  obtain ⟨S, hSne, hSdeg⟩ := hnot
  have hmin : ∀ v ∈ S, Fintype.card W - 1 ≤ {u : V | u ∈ S ∧ G.Adj v u}.ncard := by
    intro v hv
    have hlt := hSdeg v hv
    omega
  obtain ⟨f, _, hfadj⟩ :=
    exists_embedding_into_minDegree_subset G H S (Fintype.card W - 1) hacyc hSne hmin (by omega)
  exact hfree ⟨f, hfadj⟩

/-- Complete proof of `OMA.R_arxiv_1905_02856_R1.H1`: Conjecture 1.2 of Li and Mani holds for
every finite acyclic graph `H`. -/
theorem proof_H1 : OMA.R_arxiv_1905_02856_R1.H1 := by
  intro W _ H hacyc
  let k : ℕ := Fintype.card W
  refine ⟨1 / (2 * ((k : ℝ) + 1)), by positivity, ?_⟩
  intro V _ G d hd _ _ hfree
  by_cases hk0 : k = 0
  · exfalso
    have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp hk0
    exact hfree ⟨Function.Embedding.ofIsEmpty, fun u => hempty.elim u⟩
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hdeg1 : IsDegenerate G (k - 1) :=
      isDegenerate_of_isAcyclic_not_containsSubgraph G H hacyc hk hfree
    have hdegk : IsDegenerate G k := isDegenerate_mono (Nat.sub_le k 1) hdeg1
    exact exists_cut_of_isDegenerate_sqrt G d k hd hk hdegk

end OMA.Proof_arxiv_1905_02856_R1_H1

theorem OMA.solution : OMA.R_arxiv_1905_02856_R1.H1 :=
  OMA.Proof_arxiv_1905_02856_R1_H1.proof_H1
