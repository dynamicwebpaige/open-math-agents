import OMAReductions.R_arxiv_2208_08809_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for the Grzelec-Wozniak Conjecture (`arxiv-2208.08809.R1.H1`)

We prove `OMA.R_arxiv_2208_08809_R1.H1`: every odd-odd connected bipartite graph `G` on `Fin n`
(`4 ≤ n`) that either has a leaf or is 2-connected admits a locally irregular 2-coloring of its
doubled edges.

Proof outline (both cases reduce to the `T`-join existence theorem from `R1` on `G - a₀`):
1. **Case 1 (leaf `a₀`)**: WLOG `a₀ ∈ A` (otherwise swap `A` and `Aᶜ`), with unique neighbor `b₀`.
   Deleting the degree-1 vertex `a₀` leaves `G' = G.induce {a₀}ᶜ` connected, and `A \ {a₀}` has
   even cardinality. Take a `T`-join `F ⊆ E(G')` for `A \ {a₀}` and set `w e = 1` on `F` and
   `w e = 0` outside `F` (so `w s(a₀, b₀) = 0`). Every edge not incident to `a₀` joins vertices of
   opposite parities in both colors, while on `{a₀, b₀}` only color `true` is used and
   `colDeg true a₀ = 2 < 3 ≤ G.degree b₀ + 1 ≤ colDeg true b₀`.
2. **Case 2 (2-connected)**: pick `a₀` maximizing `G.degree a₀` (so `2 ≤ Δ = G.degree a₀`), WLOG
   `a₀ ∈ A`. Since `G' = G.induce {a₀}ᶜ` is connected and `A \ {a₀}` has even cardinality, take a
   `T`-join `F ⊆ E(G')` for `A \ {a₀}` and set `w e = 2` on edges incident to `a₀`, `w e = 1` on
   `F`, and `w e = 0` on `E(G') \ F`. Adding weight `2` on edges at `a₀` preserves parities at all
   `v ≠ a₀`, so edges off `a₀` have opposite parities in both colors, while edges `{a₀, b}` use
   only color `false` and satisfy `colDeg false b ≤ G.degree b + 1 ≤ Δ + 1 < 2 * Δ = colDeg false a₀`.

As a bonus corollary (`hasLir2_of_isTree`), combining `R1` and `H1` proves the conjecture for
every finite tree on `Fin n` with `3 ≤ n`.
-/

namespace OMA.Proof_arxiv_2208_08809_R1_H1

open OMA.S_arxiv_2208_08809 OMA.R_arxiv_2208_08809_R1

private abbrev HasLir2 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
    (∃ i : Fin 2, c s(u, v) i = b) → colDeg G c b u ≠ colDeg G c b v

private abbrev IsBipartition {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop :=
  ∀ u v : Fin n, G.Adj u v → (u ∈ A ↔ v ∉ A)

private lemma isBipartition_compl {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
    (hbip : IsBipartition G A) : IsBipartition G Aᶜ := by
  intro u v hadj
  simp only [Finset.mem_compl, not_not]
  exact (hbip u v hadj).not_left

private lemma degree_eq_ncard_neighborSet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : G.degree v = (G.neighborSet v).ncard := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    Set.ncard_eq_toFinset_card' (G.neighborSet v)]
  congr 1

/-! ### Shared helper: `T`-join in `G - a₀` pushed forward to `G` -/

private lemma exists_tjoin_avoiding {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (a₀ : Fin n) (ha₀ : a₀ ∈ A) (hOddA : Odd A.card)
    (hconn' : (G.induce ({a₀}ᶜ : Set (Fin n))).Connected) :
    ∃ F : Finset (Sym2 (Fin n)), F ⊆ G.edgeFinset ∧ (∀ e ∈ F, a₀ ∉ e) ∧
      ∀ v : Fin n, v ≠ a₀ → (F.filter (fun e => v ∈ e)).card % 2 = if v ∈ A then 1 else 0 := by
  classical
  let G' : SimpleGraph ({a₀}ᶜ : Set (Fin n)) := G.induce ({a₀}ᶜ : Set (Fin n))
  let S' : Finset ({a₀}ᶜ : Set (Fin n)) := Finset.univ.filter (fun x => x.1 ∈ A)
  have hS'_card : S'.card = (A.erase a₀).card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hne : x.1 ≠ a₀ := Set.mem_compl_singleton_iff.mp x.2
      exact Finset.mem_erase.mpr ⟨hne, hx.2⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro v hv
      obtain ⟨hne, hvA⟩ := Finset.mem_erase.mp hv
      refine ⟨⟨v, by simpa using hne⟩, ?_, rfl⟩
      simp [S', hvA]
  have hS'_even : Even S'.card := by
    rw [hS'_card, Finset.card_erase_of_mem ha₀]
    obtain ⟨k, hk⟩ := hOddA
    refine ⟨k, ?_⟩
    omega
  obtain ⟨F', hF'_sub, hF'_deg⟩ := exists_tjoin G' hconn' S' hS'_even
  let F : Finset (Sym2 (Fin n)) := F'.image (Sym2.map Subtype.val)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    have he'_edge : e' ∈ G'.edgeSet := SimpleGraph.mem_edgeFinset.mp (hF'_sub he')
    induction e' using Sym2.ind with
    | _ x y =>
      simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, G'] using he'_edge
  · intro e he
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with
    | _ x y =>
      have hx : x.1 ≠ a₀ := Set.mem_compl_singleton_iff.mp x.2
      have hy : y.1 ≠ a₀ := Set.mem_compl_singleton_iff.mp y.2
      simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
      exact ⟨hx.symm, hy.symm⟩
  · intro v hv
    let x : ({a₀}ᶜ : Set (Fin n)) := ⟨v, by simpa using hv⟩
    have hcard_eq : (F.filter (fun e => v ∈ e)).card = (F'.filter (fun e' => x ∈ e')).card := by
      refine Eq.symm (Finset.card_bij (fun e' _ => Sym2.map Subtype.val e') ?_ ?_ ?_)
      · intro e' he'
        obtain ⟨he'F, hxe'⟩ := Finset.mem_filter.mp he'
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he'F, ?_⟩
        induction e' using Sym2.ind with
        | _ y z =>
          simp only [Sym2.map_mk, Sym2.mem_iff] at hxe' ⊢
          rcases hxe' with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective Subtype.val_injective heq
      · intro e he
        obtain ⟨heF, hve⟩ := Finset.mem_filter.mp he
        obtain ⟨e', he'F, rfl⟩ := Finset.mem_image.mp heF
        refine ⟨e', Finset.mem_filter.mpr ⟨he'F, ?_⟩, rfl⟩
        induction e' using Sym2.ind with
        | _ y z =>
          simp only [Sym2.map_mk, Sym2.mem_iff] at hve ⊢
          rcases hve with hvy | hvz
          · exact Or.inl (Subtype.ext hvy)
          · exact Or.inr (Subtype.ext hvz)
    rw [hcard_eq, hF'_deg x]
    have hxS : x ∈ S' ↔ v ∈ A := by simp [S', x]
    simp [hxS]

private lemma exists_third_vertex {n : ℕ} (hn : 4 ≤ n) (u v : Fin n) :
    ∃ z : Fin n, z ≠ u ∧ z ≠ v := by
  have hlt : ({u, v} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have h1 : ({u, v} : Finset (Fin n)).card ≤ 2 :=
      (Finset.card_insert_le u {v}).trans (by simp)
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  exact ⟨z, hz.1, hz.2⟩

/-! ### Case 1: Odd-odd connected bipartite graph with a leaf -/

private lemma hasLir2_of_leaf_mem {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (A : Finset (Fin n)) (hbip : IsBipartition G A)
    (hOddA : Odd A.card) (a₀ : Fin n) (ha₀ : a₀ ∈ A)
    (hleaf : (G.neighborSet a₀).ncard = 1) : HasLir2 G := by
  classical
  have hdeg_a₀ : G.degree a₀ = 1 := by
    rw [degree_eq_ncard_neighborSet]
    exact hleaf
  have hconn' : (G.induce ({a₀}ᶜ : Set (Fin n))).Connected :=
    hconn.induce_compl_singleton_of_degree_eq_one hdeg_a₀
  obtain ⟨b₀, hb₀_adj, hb₀_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg_a₀
  obtain ⟨F, hF_sub, hF_avoid, hF_deg⟩ := exists_tjoin_avoiding G A a₀ ha₀ hOddA hconn'
  let w : Sym2 (Fin n) → ℕ := fun e => if e ∈ F then 1 else 0
  have hw : ∀ e, w e ≤ 2 := fun e => by
    dsimp only [w]
    split_ifs <;> omega
  have hfalse_eq : ∀ v : Fin n,
      colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) false v =
        (F.filter (fun e => v ∈ e)).card := by
    intro v
    rw [colDeg_weight_false G w hw v, card_filter_mem_eq_sum_neighbors G hF_sub v]
  have hmod_false : ∀ v : Fin n, v ≠ a₀ →
      colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) false v % 2 =
        if v ∈ A then 1 else 0 := by
    intro v hv
    rw [hfalse_eq v]
    exact hF_deg v hv
  have hmod_true : ∀ v : Fin n, v ≠ a₀ →
      colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) true v % 2 =
        if v ∈ A then 1 else 0 := by
    intro v hv
    rw [← colDeg_weight_mod_two G w hw v]
    exact hmod_false v hv
  have hF_a₀ : colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) false a₀ = 0 := by
    rw [hfalse_eq a₀]
    have hempty : F.filter (fun e => a₀ ∈ e) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact hF_avoid e
    rw [hempty, Finset.card_empty]
  have hT_a₀ : colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) true a₀ = 2 := by
    have hadd := colDeg_weight_add G w hw a₀
    omega
  have hdeg_b₀ : 2 ≤ G.degree b₀ := by
    obtain ⟨z, hz_a₀, hz_b₀⟩ := exists_third_vertex hn a₀ b₀
    have hb₀_ne : b₀ ≠ a₀ := hb₀_adj.ne.symm
    obtain ⟨q⟩ := hconn' ⟨b₀, by simpa using hb₀_ne⟩ ⟨z, by simpa using hz_a₀⟩
    cases q with
    | nil => exact absurd rfl hz_b₀.symm
    | @cons _ y _ hadj _ =>
      have hy_adj : G.Adj b₀ y.1 := hadj
      have hy_ne : y.1 ≠ a₀ := Set.mem_compl_singleton_iff.mp y.2
      have hsub : ({a₀, y.1} : Finset (Fin n)) ⊆ G.neighborFinset b₀ := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rw [SimpleGraph.mem_neighborFinset]
        rcases hu with rfl | rfl
        · exact hb₀_adj.symm
        · exact hy_adj
      have hcard2 : ({a₀, y.1} : Finset (Fin n)).card = 2 :=
        Finset.card_pair hy_ne.symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact hcard2 ▸ Finset.card_le_card hsub
  have hF_b₀_le : colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) false b₀ ≤
      G.degree b₀ - 1 := by
    rw [colDeg_weight_false G w hw b₀]
    have ha₀_mem : a₀ ∈ G.neighborFinset b₀ :=
      (SimpleGraph.mem_neighborFinset G b₀ a₀).mpr hb₀_adj.symm
    have hnotmem : s(b₀, a₀) ∉ F := fun h => hF_avoid s(b₀, a₀) h (by simp)
    rw [← Finset.add_sum_erase _ _ ha₀_mem]
    have hwa₀ : w s(b₀, a₀) = 0 := by simp [w, hnotmem]
    rw [hwa₀, zero_add]
    calc ∑ u ∈ (G.neighborFinset b₀).erase a₀, w s(b₀, u)
        ≤ ∑ _u ∈ (G.neighborFinset b₀).erase a₀, 1 := by
          refine Finset.sum_le_sum fun u _ => ?_
          dsimp only [w]
          split_ifs <;> omega
      _ = ((G.neighborFinset b₀).erase a₀).card := by simp
      _ = G.degree b₀ - 1 := by
          rw [Finset.card_erase_of_mem ha₀_mem, SimpleGraph.card_neighborFinset_eq_degree]
  have hT_b₀_ge : 3 ≤ colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) true b₀ := by
    have hadd := colDeg_weight_add G w hw b₀
    omega
  refine hasLir2_of_weight G w hw fun u v hadj => ?_
  by_cases hu : u = a₀
  · subst u
    have hv : v = b₀ := hb₀_uniq v hadj
    subst v
    have hw0 : w s(a₀, b₀) = 0 := by
      have hnm : s(a₀, b₀) ∉ F := fun h => hF_avoid s(a₀, b₀) h (by simp)
      simp [w, hnm]
    constructor
    · intro hpos
      omega
    · intro _
      omega
  · by_cases hv : v = a₀
    · subst v
      have hu' : u = b₀ := hb₀_uniq u hadj.symm
      subst u
      have hw0 : w s(b₀, a₀) = 0 := by
        have hnm : s(b₀, a₀) ∉ F := fun h => hF_avoid s(b₀, a₀) h (by simp)
        simp [w, hnm]
      constructor
      · intro hpos
        omega
      · intro _
        omega
    · have hpar := hbip u v hadj
      constructor
      · intro _ heq
        have hm := congrArg (· % 2) heq
        rw [hmod_false u hu, hmod_false v hv] at hm
        by_cases huA : u ∈ A
        · have hvA : v ∉ A := hpar.mp huA
          simp [huA, hvA] at hm
        · have hvA : v ∈ A := by
            by_contra hv'
            exact huA (hpar.mpr hv')
          simp [huA, hvA] at hm
      · intro _ heq
        have hm := congrArg (· % 2) heq
        rw [hmod_true u hu, hmod_true v hv] at hm
        by_cases huA : u ∈ A
        · have hvA : v ∉ A := hpar.mp huA
          simp [huA, hvA] at hm
        · have hvA : v ∈ A := by
            by_contra hv'
            exact huA (hpar.mpr hv')
          simp [huA, hvA] at hm

private lemma hasLir2_of_leaf {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (A : Finset (Fin n)) (hbip : IsBipartition G A)
    (hOddA : Odd A.card) (hOddAc : Odd Aᶜ.card)
    (a₀ : Fin n) (hleaf : (G.neighborSet a₀).ncard = 1) : HasLir2 G := by
  by_cases ha₀ : a₀ ∈ A
  · exact hasLir2_of_leaf_mem hn G hconn A hbip hOddA a₀ ha₀ hleaf
  · exact hasLir2_of_leaf_mem hn G hconn Aᶜ (isBipartition_compl hbip) hOddAc a₀
      (Finset.mem_compl.mpr ha₀) hleaf

/-! ### Case 2: Odd-odd 2-connected bipartite graph -/

private lemma hasLir2_of_two_connected_mem {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) (A : Finset (Fin n)) (hbip : IsBipartition G A)
    (hOddA : Odd A.card) (a₀ : Fin n) (ha₀ : a₀ ∈ A)
    (hmax : ∀ v : Fin n, G.degree v ≤ G.degree a₀)
    (h2conn : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Connected) : HasLir2 G := by
  classical
  have hdeg_ge2 : 2 ≤ G.degree a₀ := by
    have hlt1 : ({a₀} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨v₁, _, hv₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
    have hv₁_ne : v₁ ≠ a₀ := by simpa using hv₁
    obtain ⟨q₁⟩ := hconn a₀ v₁
    have hex1 : ∃ u₁ : Fin n, G.Adj a₀ u₁ := by
      cases q₁ with
      | nil => exact absurd rfl hv₁_ne.symm
      | @cons _ u₁ _ hadj _ => exact ⟨u₁, hadj⟩
    obtain ⟨u₁, hu₁_adj⟩ := hex1
    obtain ⟨z, hz_a₀, hz_u₁⟩ := exists_third_vertex hn a₀ u₁
    have ha₀_ne_u₁ : a₀ ≠ u₁ := hu₁_adj.ne
    obtain ⟨q₂⟩ := h2conn u₁ ⟨a₀, by simpa using ha₀_ne_u₁⟩ ⟨z, by simpa using hz_u₁⟩
    cases q₂ with
    | nil => exact absurd rfl hz_a₀.symm
    | @cons _ y _ hadj _ =>
      have hy_adj : G.Adj a₀ y.1 := hadj
      have hy_ne : y.1 ≠ u₁ := Set.mem_compl_singleton_iff.mp y.2
      have hsub : ({u₁, y.1} : Finset (Fin n)) ⊆ G.neighborFinset a₀ := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rw [SimpleGraph.mem_neighborFinset]
        rcases hu with rfl | rfl
        · exact hu₁_adj
        · exact hy_adj
      have hcard2 : ({u₁, y.1} : Finset (Fin n)).card = 2 := Finset.card_pair hy_ne.symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact hcard2 ▸ Finset.card_le_card hsub
  obtain ⟨F, hF_sub, hF_avoid, hF_deg⟩ := exists_tjoin_avoiding G A a₀ ha₀ hOddA (h2conn a₀)
  let w : Sym2 (Fin n) → ℕ := fun e => if a₀ ∈ e then 2 else if e ∈ F then 1 else 0
  have hw : ∀ e, w e ≤ 2 := fun e => by
    dsimp only [w]
    split_ifs <;> omega
  have hF_a₀ : colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) false a₀ =
      2 * G.degree a₀ := by
    rw [colDeg_weight_false G w hw a₀]
    have hsum : ∑ u ∈ G.neighborFinset a₀, w s(a₀, u) = ∑ _u ∈ G.neighborFinset a₀, 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [w]
    rw [hsum, Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
  have hF_ne_eq : ∀ v : Fin n, v ≠ a₀ →
      colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) false v =
        (if a₀ ∈ G.neighborFinset v then 2 else 0) + (F.filter (fun e => v ∈ e)).card := by
    intro v hv
    rw [colDeg_weight_false G w hw v, card_filter_mem_eq_sum_neighbors G hF_sub v]
    have hterm : ∀ u ∈ G.neighborFinset v,
        w s(v, u) = (if u = a₀ then 2 else 0) + (if s(v, u) ∈ F then 1 else 0) := by
      intro u _
      by_cases hua : u = a₀
      · subst u
        have hnm : s(v, a₀) ∉ F := fun h => hF_avoid s(v, a₀) h (by simp)
        simp [w, hnm]
      · have hna : a₀ ∉ s(v, u) := by
          simp only [Sym2.mem_iff, not_or]
          exact ⟨hv.symm, Ne.symm hua⟩
        simp [w, hua, hna]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    simp [Finset.sum_ite_eq']
  have hmod_false : ∀ v : Fin n, v ≠ a₀ →
      colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) false v % 2 =
        if v ∈ A then 1 else 0 := by
    intro v hv
    rw [hF_ne_eq v hv, Nat.add_mod, hF_deg v hv]
    split_ifs <;> omega
  have hmod_true : ∀ v : Fin n, v ≠ a₀ →
      colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) true v % 2 =
        if v ∈ A then 1 else 0 := by
    intro v hv
    rw [← colDeg_weight_mod_two G w hw v]
    exact hmod_false v hv
  have hF_adj_lt : ∀ b : Fin n, G.Adj a₀ b →
      colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) false b <
        colDeg G (fun e (i : Fin 2) => decide (w e ≤ i.val)) false a₀ := by
    intro b hadj
    have hb_ne : b ≠ a₀ := hadj.ne.symm
    have ha₀_mem : a₀ ∈ G.neighborFinset b :=
      (SimpleGraph.mem_neighborFinset G b a₀).mpr hadj.symm
    have hdeg_b_pos : 1 ≤ G.degree b := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨a₀, ha₀_mem⟩
    have hF_card_le : (F.filter (fun e => b ∈ e)).card ≤ G.degree b - 1 := by
      rw [card_filter_mem_eq_sum_neighbors G hF_sub b]
      have hnm : s(b, a₀) ∉ F := fun h => hF_avoid s(b, a₀) h (by simp)
      rw [← Finset.add_sum_erase _ _ ha₀_mem, if_neg hnm, zero_add]
      calc ∑ u ∈ (G.neighborFinset b).erase a₀, (if s(b, u) ∈ F then 1 else 0)
          ≤ ∑ _u ∈ (G.neighborFinset b).erase a₀, 1 := by
            refine Finset.sum_le_sum fun u _ => ?_
            split_ifs <;> omega
        _ = ((G.neighborFinset b).erase a₀).card := by simp
        _ = G.degree b - 1 := by
            rw [Finset.card_erase_of_mem ha₀_mem, SimpleGraph.card_neighborFinset_eq_degree]
    have hFb := hF_ne_eq b hb_ne
    rw [if_pos ha₀_mem] at hFb
    have hle := hmax b
    omega
  refine hasLir2_of_weight G w hw fun u v hadj => ?_
  by_cases hu : u = a₀
  · subst u
    have hw2 : w s(a₀, v) = 2 := by simp [w]
    constructor
    · intro _
      exact (hF_adj_lt v hadj).ne'
    · intro hlt
      omega
  · by_cases hv : v = a₀
    · subst v
      have hw2 : w s(u, a₀) = 2 := by simp [w]
      constructor
      · intro _
        exact (hF_adj_lt u hadj.symm).ne
      · intro hlt
        omega
    · have hpar := hbip u v hadj
      constructor
      · intro _ heq
        have hm := congrArg (· % 2) heq
        rw [hmod_false u hu, hmod_false v hv] at hm
        by_cases huA : u ∈ A
        · have hvA : v ∉ A := hpar.mp huA
          simp [huA, hvA] at hm
        · have hvA : v ∈ A := by
            by_contra hv'
            exact huA (hpar.mpr hv')
          simp [huA, hvA] at hm
      · intro _ heq
        have hm := congrArg (· % 2) heq
        rw [hmod_true u hu, hmod_true v hv] at hm
        by_cases huA : u ∈ A
        · have hvA : v ∉ A := hpar.mp huA
          simp [huA, hvA] at hm
        · have hvA : v ∈ A := by
            by_contra hv'
            exact huA (hpar.mpr hv')
          simp [huA, hvA] at hm

private lemma hasLir2_of_two_connected {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (A : Finset (Fin n)) (hbip : IsBipartition G A)
    (hOddA : Odd A.card) (hOddAc : Odd Aᶜ.card)
    (h2conn : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Connected) : HasLir2 G := by
  classical
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨a₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun v : Fin n => G.degree v) huniv
  have hmax' : ∀ v : Fin n, G.degree v ≤ G.degree a₀ := fun v => hmax v (Finset.mem_univ v)
  by_cases ha₀ : a₀ ∈ A
  · exact hasLir2_of_two_connected_mem hn G hconn A hbip hOddA a₀ ha₀ hmax' h2conn
  · exact hasLir2_of_two_connected_mem hn G hconn Aᶜ (isBipartition_compl hbip) hOddAc a₀
      (Finset.mem_compl.mpr ha₀) hmax' h2conn

/-! ### Complete proof of `H1` and bonus corollary for all finite trees `n ≥ 3` -/

theorem proof_H1 : OMA.R_arxiv_2208_08809_R1.H1 := by
  intro n G A hn hconn hbip hOddA hOddAc hcase
  rcases hcase with ⟨a₀, hleaf⟩ | h2conn
  · exact hasLir2_of_leaf hn G hconn A hbip hOddA hOddAc a₀ hleaf
  · exact hasLir2_of_two_connected hn G hconn A hbip hOddA hOddAc h2conn

/-- Bonus corollary: every finite tree `T` on `Fin n` with `3 ≤ n` admits a locally irregular
2-coloring of its doubled edges. -/
theorem hasLir2_of_isTree {n : ℕ} (hn : 3 ≤ n) (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    HasLir2 T := by
  by_cases h4 : 4 ≤ n
  · classical
    let col : T.Coloring (Fin 2) := hT.coloringTwo
    let A : Finset (Fin n) := Finset.univ.filter (fun v => col v = 0)
    have hbip : IsBipartition T A := by
      intro u v hadj
      have hne : col u ≠ col v := col.valid hadj
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      have hu : col u = 0 ∨ col u = 1 := by
        have := (col u).isLt
        omega
      have hv : col v = 0 ∨ col v = 1 := by
        have := (col v).isLt
        omega
      rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1 <;> simp_all
    by_cases hEv : Even A.card ∨ Even Aᶜ.card
    · exact hasLir2_of_bipartite_even_or_compl T hT.connected A hbip hEv
    · push Not at hEv
      have hOddA : Odd A.card := Nat.not_even_iff_odd.mp hEv.1
      have hOddAc : Odd Aᶜ.card := Nat.not_even_iff_odd.mp hEv.2
      have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
      obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
      have hv_ncard : (T.neighborSet v).ncard = 1 := by
        rw [← degree_eq_ncard_neighborSet]
        exact hv
      exact proof_H1 n T A h4 hT.connected hbip hOddA hOddAc (Or.inl ⟨v, hv_ncard⟩)
  · have hn3 : n = 3 := by omega
    subst hn3
    exact hasLir2_of_order_three T hT.connected

end OMA.Proof_arxiv_2208_08809_R1_H1

theorem OMA.solution : OMA.R_arxiv_2208_08809_R1.H1 :=
  OMA.Proof_arxiv_2208_08809_R1_H1.proof_H1
