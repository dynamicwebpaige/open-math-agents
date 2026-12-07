import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R1

-- Credit: @dynamicwebpaige

/-!
Proof of `OMA.R_wp_grunbaum_nash_williams_conjecture_R1.H1`:

Every 4-vertex-connected finite simple graph `G` is Hamiltonian whenever any of four classical
structural conditions holds:
1. Ore's condition (`∀ u ≠ v, ¬ G.Adj u v → n ≤ deg u + deg v`), proved by strong induction on
   missing edges and pigeonhole cycle-closing.
2. Independence number at most 4 (`G.IndepSetFree 5`), proved via Frank Göring's edge-deletion
   proof of vertex Menger's theorem, the resulting 4-fan lemma, and the Chvátal–Erdős longest-cycle
   argument.
3. Toroidal grids `C_a □ C_b` (`a ≥ 3, b ≥ 3`), via a unified snake-plus-column Hamiltonian cycle
   handling both even and odd `a`.
4. Balanced complete bipartite graphs `K_{m, m}` (`2 * m = n`), via an explicit alternating cycle.
-/

namespace GrunbaumNashWilliamsH1

open SimpleGraph Finset
open scoped Classical

/-! ### Section 1: Cycle-Graph Bridge and Walk/Path/Cycle Lists -/

private lemma fin_sub_val_eq_one_imp {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (h : (u - v).val = 1) : u.val = (v.val + 1) % n := by
  have hsub : (u - v).val = (n - v.val + u.val) % n := Fin.val_sub u v
  rw [hsub] at h
  by_cases hv : v.val + 1 < n
  · rw [Nat.mod_eq_of_lt hv]
    by_cases huv : v.val ≤ u.val
    · have h1 : n - v.val + u.val = n + (u.val - v.val) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · have hv' : v.val = n - 1 := by omega
    have hmod : (v.val + 1) % n = 0 := by rw [hv', show n - 1 + 1 = n by omega, Nat.mod_self]
    rw [hmod]
    rw [hv', show n - (n - 1) = 1 by omega] at h
    by_cases hu : u.val = 0
    · exact hu
    · by_cases hu2 : 1 + u.val < n
      · rw [Nat.mod_eq_of_lt hu2] at h
        omega
      · have : 1 + u.val = n := by omega
        rw [this, Nat.mod_self] at h
        omega

private lemma fin_succ_sub_val_eq_one {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) - i).val = 1 := by
  rw [Fin.val_sub]
  dsimp only
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi]
    have h1 : n - i.val + (i.val + 1) = n + 1 := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have hi' : i.val = n - 1 := by omega
    have hmod : (i.val + 1) % n = 0 := by rw [hi', show n - 1 + 1 = n by omega, Nat.mod_self]
    rw [hmod, hi', show n - (n - 1) + 0 = 1 by omega, Nat.mod_eq_of_lt (by omega)]

private lemma exists_isCycle_of_fn {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = n := by
  have hcopy : cycleGraph n ⊑ G := by
    refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
    intro u v huv
    rcases SimpleGraph.cycleGraph_adj'.mp huv with h | h
    · have hu := fin_sub_val_eq_one_imp hn h
      have h' : u = ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hu
      rw [h']
      exact (hadj v).symm
    · have hv := fin_sub_val_eq_one_imp hn h
      have h' : v = ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hv
      rw [h']
      exact hadj u
  exact (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < n)).mp hcopy

private lemma isHamiltonian_of_fn {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hn : 3 ≤ Fintype.card V)
    (f : Fin (Fintype.card V) → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin (Fintype.card V),
      G.Adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩)) :
    G.IsHamiltonian := by
  intro _
  obtain ⟨v, p, hcyc, hlen⟩ := exists_isCycle_of_fn hn f hinj hadj
  exact ⟨v, p, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcyc, hlen⟩⟩

private lemma exists_fn_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hn : 3 ≤ Fintype.card V) (hham : G.IsHamiltonian) :
    ∃ f : Fin (Fintype.card V) → V, Function.Injective f ∧
      ∀ i : Fin (Fintype.card V),
        G.Adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨v, p, hp⟩ := hham (by omega)
  obtain ⟨c⟩ := (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < Fintype.card V)).mpr
    ⟨v, p, hp.isCycle, hp.length_eq⟩
  refine ⟨c.toHom, c.injective', fun i => c.toHom.map_rel' ?_⟩
  rw [SimpleGraph.cycleGraph_adj']
  exact Or.inr (fin_succ_sub_val_eq_one hn i)

private def IsWalkList {V : Type*} (G : SimpleGraph V) (L : List V) : Prop :=
  L ≠ [] ∧ L.IsChain G.Adj

private def IsPathList {V : Type*} (G : SimpleGraph V) (L : List V) : Prop :=
  IsWalkList G L ∧ L.Nodup

private def IsCycleList {V : Type*} (G : SimpleGraph V) (C : List V) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧
    ∀ h : C ≠ [], G.Adj (C.getLast h) (C.head h)

private lemma isChain_mono {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H) {L : List V}
    (hL : L.IsChain G.Adj) : L.IsChain H.Adj :=
  hL.imp fun _ _ h => hGH h

private lemma isChain_reverse_adj {V : Type*} {G : SimpleGraph V} {L : List V}
    (hL : L.IsChain G.Adj) : L.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact hL.imp fun _ _ h => h.symm

private lemma isChain_append_of_adj {V : Type*} {G : SimpleGraph V} {L₁ L₂ : List V}
    (h₁ : L₁.IsChain G.Adj) (h₂ : L₂.IsChain G.Adj)
    (hne₁ : L₁ ≠ []) (hne₂ : L₂ ≠ [])
    (hadj : G.Adj (L₁.getLast hne₁) (L₂.head hne₂)) :
    (L₁ ++ L₂).IsChain G.Adj := by
  refine List.IsChain.append h₁ h₂ ?_
  intro x hx y hy
  rw [List.getLast?_eq_some_getLast hne₁, Option.mem_some_iff] at hx
  rw [List.head?_eq_some_head hne₂, Option.mem_some_iff] at hy
  subst hx; subst hy
  exact hadj

private lemma isWalkList_reverse {V : Type*} {G : SimpleGraph V} {L : List V}
    (hL : IsWalkList G L) : IsWalkList G L.reverse :=
  ⟨by simp [hL.1], isChain_reverse_adj hL.2⟩

private lemma isPathList_reverse {V : Type*} {G : SimpleGraph V} {L : List V}
    (hL : IsPathList G L) : IsPathList G L.reverse :=
  ⟨isWalkList_reverse hL.1, by simpa using hL.2⟩

private lemma isWalkList_append_of_adj {V : Type*} {G : SimpleGraph V} {L₁ L₂ : List V}
    (h₁ : IsWalkList G L₁) (h₂ : IsWalkList G L₂)
    (hadj : G.Adj (L₁.getLast h₁.1) (L₂.head h₂.1)) :
    IsWalkList G (L₁ ++ L₂) :=
  ⟨by simp [h₁.1], isChain_append_of_adj h₁.2 h₂.2 h₁.1 h₂.1 hadj⟩

private lemma head_dropLast_append {V : Type*} {L₁ L₂ : List V}
    (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) (heq : L₁.getLast h₁ = L₂.head h₂) :
    (L₁.dropLast ++ L₂).head (by simp [h₂]) = L₁.head h₁ := by
  cases L₁ with
  | nil => exact (h₁ rfl).elim
  | cons a t =>
    cases t with
    | nil =>
      simp only [List.dropLast_singleton, List.nil_append, List.head_cons]
      simp only [List.getLast_singleton] at heq
      exact heq.symm
    | cons b t' => simp

private lemma isWalkList_glue {V : Type*} {G : SimpleGraph V} {L₁ L₂ : List V}
    (h₁ : IsWalkList G L₁) (h₂ : IsWalkList G L₂)
    (heq : L₁.getLast h₁.1 = L₂.head h₂.1) :
    IsWalkList G (L₁.dropLast ++ L₂) := by
  have hL₁ : L₁ = L₁.dropLast ++ [L₁.getLast h₁.1] := (List.dropLast_append_getLast h₁.1).symm
  have hL₂ : L₂ = [L₂.head h₂.1] ++ L₂.tail := by
    cases L₂ with
    | nil => exact (h₂.1 rfl).elim
    | cons a t => rfl
  refine ⟨by simp [h₂.1], ?_⟩
  have h1' : (L₁.dropLast ++ [L₁.getLast h₁.1]).IsChain G.Adj := hL₁ ▸ h₁.2
  have h2' : ([L₁.getLast h₁.1] ++ L₂.tail).IsChain G.Adj := by
    rw [heq]; exact hL₂ ▸ h₂.2
  have h3 := List.IsChain.append_overlap h1' h2' (by simp)
  rw [List.append_assoc, heq, ← hL₂] at h3
  exact h3

private lemma isCycleList_rotate {V : Type*} {G : SimpleGraph V} {A B : List V} {u : V}
    (hC : IsCycleList G (A ++ u :: B)) :
    IsCycleList G (u :: B ++ A) := by
  rcases hC with ⟨hlen, hnodup, hchain, hwrap⟩
  cases A with
  | nil =>
    rw [List.append_nil]
    exact ⟨hlen, hnodup, hchain, hwrap⟩
  | cons a A' =>
    have hAne : a :: A' ≠ [] := by simp
    have hBne : u :: B ≠ [] := by simp
    have hCne : (a :: A') ++ u :: B ≠ [] := by simp
    have hlen' : 3 ≤ (u :: B ++ a :: A').length := by
      simp only [List.length_cons, List.length_append] at hlen ⊢
      omega
    have hnodup' : (u :: B ++ a :: A').Nodup := by
      have hperm : (u :: B ++ a :: A').Perm ((a :: A') ++ u :: B) := by
        simpa [List.cons_append] using List.perm_append_comm (l₁ := u :: B) (l₂ := a :: A')
      exact hperm.nodup_iff.mpr hnodup
    have hchainA : (a :: A').IsChain G.Adj := hchain.left_of_append
    have hchainB : (u :: B).IsChain G.Adj := hchain.right_of_append
    have h_lastB_headA : G.Adj ((u :: B).getLast hBne) ((a :: A').head hAne) := by
      have hlast : ((a :: A') ++ u :: B).getLast hCne = (u :: B).getLast hBne :=
        List.getLast_append_of_ne_nil hCne hBne
      have hhead : ((a :: A') ++ u :: B).head hCne = (a :: A').head hAne := by simp
      rw [← hlast, ← hhead]
      exact hwrap hCne
    have hchain' : (u :: B ++ a :: A').IsChain G.Adj := by
      simpa [List.cons_append] using isChain_append_of_adj hchainB hchainA hBne hAne h_lastB_headA
    have hwrap' : ∀ h : u :: B ++ a :: A' ≠ [],
        G.Adj ((u :: B ++ a :: A').getLast h) ((u :: B ++ a :: A').head h) := by
      intro h
      have hlast : (u :: B ++ a :: A').getLast h = (a :: A').getLast hAne := by
        exact List.getLast_append_of_ne_nil h hAne
      have hhead : (u :: B ++ a :: A').head h = u := rfl
      rw [hlast, hhead]
      exact hchain.rel_getLast_head_of_append hAne hBne
    exact ⟨hlen', hnodup', hchain', hwrap'⟩

private lemma isHamiltonian_of_isCycleList {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : List V} (hC : IsCycleList G C) (hlen : C.length = Fintype.card V) :
    G.IsHamiltonian := by
  rcases hC with ⟨h3, hnodup, hchain, hwrap⟩
  have hn : 3 ≤ Fintype.card V := by omega
  let f : Fin (Fintype.card V) → V := fun i => C[i.val]'(by omega)
  have hinj : Function.Injective f := by
    intro i j hij
    have h := (List.Nodup.getElem_inj_iff hnodup).mp hij
    exact Fin.ext h
  refine isHamiltonian_of_fn hn f hinj fun i => ?_
  by_cases hi : i.val + 1 < Fintype.card V
  · have hmod : (i.val + 1) % Fintype.card V = i.val + 1 := Nat.mod_eq_of_lt hi
    change G.Adj (C[i.val]'(by omega)) (C[(i.val + 1) % Fintype.card V]'(by omega))
    simp only [hmod]
    exact (List.isChain_iff_getElem.mp hchain) i.val (by omega)
  · have hi' : i.val = Fintype.card V - 1 := by omega
    have hmod : (i.val + 1) % Fintype.card V = 0 := by
      rw [hi', show Fintype.card V - 1 + 1 = Fintype.card V by omega, Nat.mod_self]
    have hne : C ≠ [] := by
      intro h; simp [h] at h3
    change G.Adj (C[i.val]'(by omega)) (C[(i.val + 1) % Fintype.card V]'(by omega))
    simp only [hmod]
    have hlast : C[i.val]'(by omega) = C.getLast hne := by
      rw [List.getLast_eq_getElem]
      congr 1; omega
    have hhead : C[0]'(by omega) = C.head hne := (List.head_eq_getElem_zero hne).symm
    rw [hlast, hhead]
    exact hwrap hne

/-! ### Section 2: Ore's Theorem (1960) -/

private lemma ore_pigeonhole_close {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (c : Fin (Fintype.card V) → V) (hc_inj : Function.Injective c)
    (hc_adj : ∀ j : ℕ, (hj : j + 1 < Fintype.card V) →
      G.Adj (c ⟨j, by omega⟩) (c ⟨j + 1, hj⟩))
    (hdeg : Fintype.card V ≤
      (G.neighborSet (c ⟨0, by omega⟩)).ncard +
        (G.neighborSet (c ⟨Fintype.card V - 1, by omega⟩)).ncard) :
    G.IsHamiltonian := by
  let n := Fintype.card V
  have hc_bij : Function.Bijective c := (Fintype.bijective_iff_injective_and_card c).mpr
    ⟨hc_inj, by simp⟩
  let A : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun i => G.Adj (c ⟨0, by omega⟩) (c ⟨i.val + 1, by omega⟩)
  let B : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun i => G.Adj (c ⟨i.val, by omega⟩) (c ⟨n - 1, by omega⟩)
  have hA_card : A.card = (G.neighborSet (c ⟨0, by omega⟩)).ncard := by
    rw [Set.ncard_eq_toFinset_card' (G.neighborSet (c ⟨0, by omega⟩))]
    refine Finset.card_bij (fun (i : Fin (n - 1)) _ => c ⟨i.val + 1, by omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simpa [Set.mem_toFinset] using hi
    · intro i₁ _ i₂ _ heq
      have h1 := congrArg Fin.val (hc_inj heq)
      dsimp at h1
      exact Fin.ext (by omega)
    · intro w hw
      have hadj : G.Adj (c ⟨0, by omega⟩) w := by simpa [Set.mem_toFinset] using hw
      obtain ⟨k, rfl⟩ := hc_bij.2 w
      have hk0 : k.val ≠ 0 := by
        intro h0
        have : k = ⟨0, by omega⟩ := Fin.ext h0
        rw [this] at hadj
        exact G.loopless.irrefl _ hadj
      refine ⟨⟨k.val - 1, by omega⟩, ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        have hk : (⟨k.val - 1 + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rwa [hk]
      · congr 1
        exact Fin.ext (by dsimp; omega)
  have hB_card : B.card = (G.neighborSet (c ⟨n - 1, by omega⟩)).ncard := by
    rw [Set.ncard_eq_toFinset_card' (G.neighborSet (c ⟨n - 1, by omega⟩))]
    refine Finset.card_bij (fun (i : Fin (n - 1)) _ => c ⟨i.val, by omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simpa [Set.mem_toFinset] using hi.symm
    · intro i₁ _ i₂ _ heq
      have h1 := congrArg Fin.val (hc_inj heq)
      dsimp at h1
      exact Fin.ext (by omega)
    · intro w hw
      have hadj : G.Adj (c ⟨n - 1, by omega⟩) w := by simpa [Set.mem_toFinset] using hw
      obtain ⟨k, rfl⟩ := hc_bij.2 w
      have hkn : k.val ≠ n - 1 := by
        intro hlast
        have : k = ⟨n - 1, by omega⟩ := Fin.ext hlast
        rw [this] at hadj
        exact G.loopless.irrefl _ hadj
      refine ⟨⟨k.val, by omega⟩, ?_, ?_⟩
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        have hk : (⟨k.val, by omega⟩ : Fin n) = k := Fin.ext rfl
        rw [hk]
        exact hadj.symm
      · rfl
  have hAB_nonempty : (A ∩ B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hunion : (A ∪ B).card ≤ Fintype.card (Fin (n - 1)) := Finset.card_le_univ _
    have hsum := Finset.card_union_add_card_inter A B
    rw [hempty, Finset.card_empty, add_zero, hA_card, hB_card] at hsum
    simp only [Fintype.card_fin] at hunion
    dsimp only [n] at hsum hunion
    omega
  obtain ⟨i, hi⟩ := hAB_nonempty
  have hiA : G.Adj (c ⟨0, by omega⟩) (c ⟨i.val + 1, by omega⟩) := by
    have := (Finset.mem_inter.mp hi).1
    simpa [A] using this
  have hiB : G.Adj (c ⟨i.val, by omega⟩) (c ⟨n - 1, by omega⟩) := by
    have := (Finset.mem_inter.mp hi).2
    simpa [B] using this
  let σ : Fin n → Fin n := fun j =>
    ⟨if j.val ≤ i.val then j.val else n + i.val - j.val, by
      split_ifs <;> omega⟩
  have hσ_invol : Function.Involutive σ := by
    intro j
    apply Fin.ext
    dsimp [σ]
    split_ifs <;> omega
  let c' : Fin n → V := fun j => c (σ j)
  have hc'_inj : Function.Injective c' := hc_inj.comp hσ_invol.injective
  refine isHamiltonian_of_fn hn c' hc'_inj fun j => ?_
  by_cases hj1 : j.val < i.val
  · have hmod : (j.val + 1) % n = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : σ j = ⟨j.val, by omega⟩ := Fin.ext (by simp [σ, Nat.le_of_lt hj1])
    have h2 : σ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = ⟨j.val + 1, by omega⟩ :=
      Fin.ext (by simp [σ, hmod]; omega)
    change G.Adj (c (σ j)) (c (σ ⟨(j.val + 1) % n, _⟩))
    rw [h1, h2]
    exact hc_adj j.val (by omega)
  · by_cases hj2 : j.val = i.val
    · have hmod : (j.val + 1) % n = i.val + 1 := by
        rw [hj2]; exact Nat.mod_eq_of_lt (by omega)
      have h1 : σ j = ⟨i.val, by omega⟩ := Fin.ext (by simp [σ, hj2])
      have h2 : σ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = ⟨n - 1, by omega⟩ :=
        Fin.ext (by simp [σ, hmod]; omega)
      change G.Adj (c (σ j)) (c (σ ⟨(j.val + 1) % n, _⟩))
      rw [h1, h2]
      exact hiB
    · by_cases hj3 : j.val + 1 < n
      · have hmod : (j.val + 1) % n = j.val + 1 := Nat.mod_eq_of_lt hj3
        have h1 : σ j = ⟨n + i.val - j.val, by omega⟩ :=
          Fin.ext (by simp [σ]; omega)
        have h2 : σ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ =
            ⟨n + i.val - (j.val + 1), by omega⟩ :=
          Fin.ext (by simp [σ, hmod]; omega)
        change G.Adj (c (σ j)) (c (σ ⟨(j.val + 1) % n, _⟩))
        rw [h1, h2]
        have hk := hc_adj (n + i.val - (j.val + 1)) (by omega)
        have hstep : (⟨n + i.val - (j.val + 1) + 1, by omega⟩ : Fin n) =
            ⟨n + i.val - j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hstep] at hk
        exact hk.symm
      · have hjlast : j.val = n - 1 := by omega
        have hmod : (j.val + 1) % n = 0 := by
          rw [hjlast, show n - 1 + 1 = n by omega, Nat.mod_self]
        have h1 : σ j = ⟨i.val + 1, by omega⟩ :=
          Fin.ext (by dsimp only [σ]; rw [if_neg (by omega)]; omega)
        have h2 : σ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = ⟨0, by omega⟩ :=
          Fin.ext (by simp [σ, hmod])
        change G.Adj (c (σ j)) (c (σ ⟨(j.val + 1) % n, _⟩))
        rw [h1, h2]
        exact hiA.symm

private lemma ore_isHamiltonian_aux {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) :
    ∀ m : ℕ, ∀ G : SimpleGraph V,
      ((⊤ : SimpleGraph V).edgeSet \ G.edgeSet).ncard = m →
      (∀ u v : V, u ≠ v → ¬ G.Adj u v →
        Fintype.card V ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) →
      G.IsHamiltonian := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G hm hOre
    by_cases hcomplete : ∀ u v : V, u ≠ v → G.Adj u v
    · let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
      refine isHamiltonian_of_fn hn e e.injective fun i => hcomplete _ _ ?_
      intro heq
      have hval := congrArg Fin.val (e.injective heq)
      dsimp only at hval
      by_cases hi : i.val + 1 < Fintype.card V
      · rw [Nat.mod_eq_of_lt hi] at hval; omega
      · have hi' : i.val = Fintype.card V - 1 := by omega
        rw [hi', show Fintype.card V - 1 + 1 = Fintype.card V by omega, Nat.mod_self] at hval
        omega
    · push Not at hcomplete
      obtain ⟨u, v, huv, hnadj⟩ := hcomplete
      by_contra hnotHam
      let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hle : G ≤ G' := le_sup_left
      have hdeg_mono : ∀ w : V, (G.neighborSet w).ncard ≤ (G'.neighborSet w).ncard := fun w =>
        Set.ncard_le_ncard (fun _ hz => hle hz) (Set.toFinite _)
      have hOre' : ∀ a b : V, a ≠ b → ¬ G'.Adj a b →
          Fintype.card V ≤ (G'.neighborSet a).ncard + (G'.neighborSet b).ncard := by
        intro a b hab hna
        have hnaG : ¬ G.Adj a b := fun h => hna (hle h)
        have h1 := hOre a b hab hnaG
        have h2 := hdeg_mono a
        have h3 := hdeg_mono b
        omega
      have hssub : (⊤ : SimpleGraph V).edgeSet \ G'.edgeSet ⊂
          (⊤ : SimpleGraph V).edgeSet \ G.edgeSet := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro e he
          exact ⟨he.1, fun h => he.2 (SimpleGraph.edgeSet_mono hle h)⟩
        · intro heq
          have hmem : s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet \ G.edgeSet := ⟨huv, hnadj⟩
          rw [← heq] at hmem
          exact hmem.2 (Or.inr ⟨Set.mem_singleton _, huv⟩)
      have hm' : ((⊤ : SimpleGraph V).edgeSet \ G'.edgeSet).ncard < m := by
        rw [← hm]
        exact Set.ncard_lt_ncard hssub (Set.toFinite _)
      have hham' : G'.IsHamiltonian := ih _ hm' G' rfl hOre'
      obtain ⟨f, hf_inj, hf_adj⟩ := exists_fn_of_isHamiltonian hn hham'
      have hex_missing : ∃ k : Fin (Fintype.card V),
          ¬ G.Adj (f k) (f ⟨(k.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩) := by
        by_contra hall
        push Not at hall
        exact hnotHam (isHamiltonian_of_fn hn f hf_inj hall)
      obtain ⟨k, hk⟩ := hex_missing
      let n := Fintype.card V
      have hpair_eq : s(f k, f ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) = s(u, v) := by
        have hadj' := hf_adj k
        rcases hadj' with hG | hE
        · exact (hk hG).elim
        · exact hE.1
      let c : Fin n → V := fun j => f ⟨(k.val + 1 + j.val) % n, Nat.mod_lt _ (by omega)⟩
      have hc_inj : Function.Injective c := by
        intro j₁ j₂ heq
        have hval := congrArg Fin.val (hf_inj heq)
        dsimp only at hval
        apply Fin.ext
        have hj₁ := j₁.isLt
        have hj₂ := j₂.isLt
        have hklt := k.isLt
        by_cases h1 : k.val + 1 + j₁.val < n <;> by_cases h2 : k.val + 1 + j₂.val < n
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
        · have h2' : (k.val + 1 + j₂.val) % n = k.val + 1 + j₂.val - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mod_eq_of_lt h1, h2'] at hval; omega
        · have h1' : (k.val + 1 + j₁.val) % n = k.val + 1 + j₁.val - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [h1', Nat.mod_eq_of_lt h2] at hval; omega
        · have h1' : (k.val + 1 + j₁.val) % n = k.val + 1 + j₁.val - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have h2' : (k.val + 1 + j₂.val) % n = k.val + 1 + j₂.val - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [h1', h2'] at hval; omega
      have hc0 : c ⟨0, by omega⟩ = f ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        simp [c]
      have hclast : c ⟨n - 1, by omega⟩ = f k := by
        dsimp [c]
        congr 1
        apply Fin.ext
        dsimp only
        have h1 : k.val + 1 + (n - 1) = k.val + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      have hc_adj : ∀ j : ℕ, (hj : j + 1 < n) →
          G.Adj (c ⟨j, by omega⟩) (c ⟨j + 1, hj⟩) := by
        intro j hj
        let idx : Fin n := ⟨(k.val + 1 + j) % n, Nat.mod_lt _ (by omega)⟩
        have hnext : (⟨(idx.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            ⟨(k.val + 1 + (j + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext
          dsimp [idx]
          rw [Nat.mod_add_mod, show k.val + 1 + j + 1 = k.val + 1 + (j + 1) by omega]
        have hadj' : G'.Adj (c ⟨j, by omega⟩) (c ⟨j + 1, hj⟩) := by
          have := hf_adj idx
          rwa [hnext] at this
        rcases hadj' with hG | hE
        · exact hG
        · exfalso
          have hsym : s(c ⟨j, by omega⟩, c ⟨j + 1, hj⟩) =
              s(c ⟨0, by omega⟩, c ⟨n - 1, by omega⟩) := by
            rw [hE.1, ← hpair_eq, hc0, hclast, Sym2.eq_swap]
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hj0 := congrArg Fin.val (hc_inj h1)
            have hj1 := congrArg Fin.val (hc_inj h2)
            dsimp at hj0 hj1
            omega
          · have hj0 := congrArg Fin.val (hc_inj h1)
            have hj1 := congrArg Fin.val (hc_inj h2)
            dsimp at hj0 hj1
            omega
      have hdeg_ends :
          n ≤ (G.neighborSet (c ⟨0, by omega⟩)).ncard +
            (G.neighborSet (c ⟨n - 1, by omega⟩)).ncard := by
        have hpair : s(c ⟨0, by omega⟩, c ⟨n - 1, by omega⟩) = s(u, v) := by
          rw [hc0, hclast, Sym2.eq_swap]; exact hpair_eq
        rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hOre u v huv hnadj
        · rw [h1, h2, add_comm]; exact hOre u v huv hnadj
      exact hnotHam (ore_pigeonhole_close G hn c hc_inj hc_adj hdeg_ends)

private lemma ore_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hOre : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    G.IsHamiltonian := by
  refine ore_isHamiltonian_aux hn _ G rfl fun u v huv hnadj => ?_
  have h1 : (G.neighborSet u).ncard = G.degree u := by
    rw [Set.ncard_eq_toFinset_card' (G.neighborSet u), ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
  have h2 : (G.neighborSet v).ncard = G.degree v := by
    rw [Set.ncard_eq_toFinset_card' (G.neighborSet v), ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
  rw [h1, h2]
  exact hOre u v huv hnadj

/-! ### Section 3: Toroidal Grids `C_a □ C_b` (`a ≥ 3, b ≥ 3`) -/

private lemma torus_sum_eq (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    b + (a - 1) * (b - 1) + (a - 1) = a * b := by
  zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
  ring

private def torusGridTour (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (t : Fin (a * b)) : Fin a × Fin b :=
  if h1 : t.val < b then
    (⟨0, by omega⟩, ⟨t.val, h1⟩)
  else if h2 : t.val < b + (a - 1) * (b - 1) then
    let q := (t.val - b) / (b - 1)
    let s := (t.val - b) % (b - 1)
    let r := q + 1
    have hq : q < a - 1 := by
      have : t.val - b < (a - 1) * (b - 1) := by omega
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < b - 1)).mpr this
    have hs : s < b - 1 := Nat.mod_lt _ (by omega)
    if r % 2 = 1 then
      (⟨r, by omega⟩, ⟨b - 1 - s, by omega⟩)
    else
      (⟨r, by omega⟩, ⟨1 + s, by omega⟩)
  else
    let j := t.val - (b + (a - 1) * (b - 1))
    have hsum := torus_sum_eq a b ha hb
    (⟨a - 1 - j, by omega⟩, ⟨0, by omega⟩)

private lemma torusGridTour_injective (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    Function.Injective (torusGridTour a b ha hb) := by
  have hsum := torus_sum_eq a b ha hb
  let M := b + (a - 1) * (b - 1)
  have hfst_zero : ∀ t : Fin (a * b), (torusGridTour a b ha hb t).1.val = 0 ↔ t.val < b := by
    intro t
    by_cases h1 : t.val < b
    · unfold torusGridTour; rw [dif_pos h1]; simp [h1]
    · by_cases h2 : t.val < b + (a - 1) * (b - 1)
      · unfold torusGridTour; rw [dif_neg h1, dif_pos h2]
        dsimp only
        split_ifs <;> simp [h1]
      · unfold torusGridTour; rw [dif_neg h1, dif_neg h2]
        have ht := t.isLt
        simp only [h1, iff_false]
        omega
  have hsnd_zero_of_ge : ∀ t : Fin (a * b), ¬ t.val < b →
      ((torusGridTour a b ha hb t).2.val = 0 ↔ ¬ t.val < M) := by
    intro t ht
    by_cases h2 : t.val < b + (a - 1) * (b - 1)
    · unfold torusGridTour; rw [dif_neg ht, dif_pos h2]
      dsimp only
      have hs : (t.val - b) % (b - 1) < b - 1 := Nat.mod_lt _ (by omega)
      split_ifs <;> (simp only [show t.val < M from h2, not_true_eq_false, iff_false]; omega)
    · unfold torusGridTour; rw [dif_neg ht, dif_neg h2]
      simp [M, h2]
  intro t₁ t₂ heq
  apply Fin.ext
  have hfst := congrArg (fun p => p.1.val) heq
  have hsnd := congrArg (fun p => p.2.val) heq
  by_cases h1 : t₁.val < b
  · have h2 : t₂.val < b := (hfst_zero t₂).mp (hfst.symm.trans ((hfst_zero t₁).mpr h1))
    unfold torusGridTour at heq
    rw [dif_pos h1, dif_pos h2] at heq
    exact congrArg (fun p => p.2.val) heq
  · have h2 : ¬ t₂.val < b := fun h => h1 ((hfst_zero t₁).mp (hfst.trans ((hfst_zero t₂).mpr h)))
    by_cases hM1 : t₁.val < M
    · have hM2 : t₂.val < M := by
        by_contra hnot
        have h0 : (torusGridTour a b ha hb t₂).2.val = 0 := (hsnd_zero_of_ge t₂ h2).mpr hnot
        exact ((hsnd_zero_of_ge t₁ h1).mp (hsnd.trans h0)) hM1
      unfold torusGridTour at heq
      rw [dif_neg h1, dif_pos hM1, dif_neg h2, dif_pos hM2] at heq
      dsimp only at heq
      have hq : (t₁.val - b) / (b - 1) = (t₂.val - b) / (b - 1) := by
        split_ifs at heq
        all_goals
          have := congrArg (fun p => p.1.val) heq
          dsimp at this
          omega
      have hs1 : (t₁.val - b) % (b - 1) < b - 1 := Nat.mod_lt _ (by omega)
      have hs2 : (t₂.val - b) % (b - 1) < b - 1 := Nat.mod_lt _ (by omega)
      have hs : (t₁.val - b) % (b - 1) = (t₂.val - b) % (b - 1) := by
        split_ifs at heq with hp1 hp2 hp2
        · have := congrArg (fun p => p.2.val) heq; dsimp at this; omega
        · omega
        · omega
        · have := congrArg (fun p => p.2.val) heq; dsimp at this; omega
      have hd1 := Nat.div_add_mod (t₁.val - b) (b - 1)
      have hd2 := Nat.div_add_mod (t₂.val - b) (b - 1)
      rw [hq, hs] at hd1
      omega
    · have hM2 : ¬ t₂.val < M :=
        (hsnd_zero_of_ge t₂ h2).mp (hsnd.symm.trans ((hsnd_zero_of_ge t₁ h1).mpr hM1))
      unfold torusGridTour at heq
      rw [dif_neg h1, dif_neg hM1, dif_neg h2, dif_neg hM2] at heq
      have hfst' := congrArg (fun p => p.1.val) heq
      dsimp only at hfst'
      have ht1 := t₁.isLt
      have ht2 := t₂.isLt
      omega

private def TorusGridAdj (a b : ℕ) (p q : Fin a × Fin b) : Prop :=
  (p.1 = q.1 ∧ ((p.2.val + 1) % b = q.2.val ∨ (q.2.val + 1) % b = p.2.val)) ∨
  (p.2 = q.2 ∧ ((p.1.val + 1) % a = q.1.val ∨ (q.1.val + 1) % a = p.1.val))

private lemma torusGridTour_adj (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (t : Fin (a * b)) :
    TorusGridAdj a b (torusGridTour a b ha hb t)
      (torusGridTour a b ha hb ⟨(t.val + 1) % (a * b), Nat.mod_lt _ (by nlinarith)⟩) := by
  have hab_pos : 0 < a * b := by nlinarith
  have hsum := torus_sum_eq a b ha hb
  let M := b + (a - 1) * (b - 1)
  have hM_gt_b : b < M := by
    have hmul : 1 ≤ (a - 1) * (b - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hM_lt_ab : M < a * b := by omega
  by_cases h1 : t.val + 1 < b
  · have hmod : (t.val + 1) % (a * b) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
    have ht1 : torusGridTour a b ha hb t = (⟨0, by omega⟩, ⟨t.val, by omega⟩) := by
      unfold torusGridTour; rw [dif_pos (by omega)]
    have ht2 : torusGridTour a b ha hb ⟨(t.val + 1) % (a * b), Nat.mod_lt _ hab_pos⟩ =
        (⟨0, by omega⟩, ⟨t.val + 1, by omega⟩) := by
      unfold torusGridTour; simp only [hmod, dif_pos h1]
    rw [ht1, ht2]
    left
    exact ⟨rfl, Or.inl (Nat.mod_eq_of_lt h1)⟩
  · by_cases h2 : t.val + 1 = b
    · have hmod : (t.val + 1) % (a * b) = b := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
      have ht1 : torusGridTour a b ha hb t = (⟨0, by omega⟩, ⟨b - 1, by omega⟩) := by
        unfold torusGridTour
        rw [dif_pos (by omega)]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      have ht2 : torusGridTour a b ha hb ⟨(t.val + 1) % (a * b), Nat.mod_lt _ hab_pos⟩ =
          (⟨1, by omega⟩, ⟨b - 1, by omega⟩) := by
        unfold torusGridTour
        dsimp only
        rw [dif_neg (by omega), dif_pos (by rw [hmod]; exact hM_gt_b)]
        simp only [hmod, Nat.sub_self, Nat.zero_div, Nat.zero_mod, zero_add, Nat.sub_zero,
          ↓reduceIte]
      rw [ht1, ht2]
      right
      exact ⟨rfl, Or.inl (by simp [Nat.mod_eq_of_lt (by omega : 1 < a)])⟩
    · by_cases h3 : t.val + 1 < M
      · have hmod : (t.val + 1) % (a * b) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        have htb : ¬ t.val < b := by omega
        have htM : t.val < b + (a - 1) * (b - 1) := by omega
        have ht1b : ¬ t.val + 1 < b := by omega
        have ht1M : t.val + 1 < b + (a - 1) * (b - 1) := h3
        let q := (t.val - b) / (b - 1)
        let s := (t.val - b) % (b - 1)
        have hs_lt : s < b - 1 := Nat.mod_lt _ (by omega)
        have hq_lt : q < a - 1 :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < b - 1)).mpr (by omega)
        have hdiv_eq : t.val - b = q * (b - 1) + s := by
          have := Nat.div_add_mod (t.val - b) (b - 1)
          rw [mul_comm] at this
          exact this.symm
        have hsucc_sub : t.val + 1 - b = t.val - b + 1 := by omega
        by_cases hs_end : s + 1 < b - 1
        · have hq' : (t.val + 1 - b) / (b - 1) = q := by
            rw [hsucc_sub, hdiv_eq, add_assoc]
            have := Nat.add_mul_div_right (s + 1) q (by omega : 0 < b - 1)
            rw [add_comm (q * (b - 1)), this, Nat.div_eq_of_lt hs_end, zero_add]
          have hs' : (t.val + 1 - b) % (b - 1) = s + 1 := by
            rw [hsucc_sub, hdiv_eq, add_assoc, add_comm (q * (b - 1)),
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs_end]
          unfold torusGridTour
          dsimp only
          rw [dif_neg htb, dif_pos htM, dif_neg (by rw [hmod]; exact ht1b),
            dif_pos (by rw [hmod]; exact ht1M)]
          simp only [hmod, hq', hs']
          split_ifs
          · left
            refine ⟨rfl, Or.inr ?_⟩
            dsimp only
            rw [show b - 1 - (s + 1) + 1 = b - 1 - s by omega, Nat.mod_eq_of_lt (by omega)]
          · left
            refine ⟨rfl, Or.inl ?_⟩
            dsimp only
            rw [show 1 + s + 1 = 1 + (s + 1) by omega, Nat.mod_eq_of_lt (by omega)]
        · have hs_eq : s = b - 2 := by omega
          have hmul_step : q * (b - 1) + (b - 2) + 1 = (q + 1) * (b - 1) := by
            zify [show 1 ≤ b by omega, show 2 ≤ b by omega]; ring
          have hq' : (t.val + 1 - b) / (b - 1) = q + 1 := by
            rw [hsucc_sub, hdiv_eq, hs_eq, hmul_step, Nat.mul_div_cancel _ (by omega : 0 < b - 1)]
          have hs' : (t.val + 1 - b) % (b - 1) = 0 := by
            rw [hsucc_sub, hdiv_eq, hs_eq, hmul_step, Nat.mul_mod_left]
          have hq1_lt : q + 1 + 1 < a := by
            have hlt : (q + 1) * (b - 1) < (a - 1) * (b - 1) := by omega
            have := lt_of_mul_lt_mul_right hlt (Nat.zero_le (b - 1))
            omega
          unfold torusGridTour
          dsimp only
          rw [dif_neg htb, dif_pos htM, dif_neg (by rw [hmod]; exact ht1b),
            dif_pos (by rw [hmod]; exact ht1M)]
          simp only [hmod, hq', hs']
          by_cases hpar : (q + 1) % 2 = 1
          · have hpar2 : (q + 1 + 1) % 2 ≠ 1 := by omega
            rw [if_pos hpar, if_neg hpar2]
            right
            refine ⟨Fin.ext (by dsimp only; omega), Or.inl ?_⟩
            dsimp only
            exact Nat.mod_eq_of_lt hq1_lt
          · have hpar2 : (q + 1 + 1) % 2 = 1 := by omega
            rw [if_neg hpar, if_pos hpar2]
            right
            refine ⟨Fin.ext (by dsimp only; omega), Or.inl ?_⟩
            dsimp only
            exact Nat.mod_eq_of_lt hq1_lt
      · by_cases h4 : t.val + 1 = M
        · have hmod : (t.val + 1) % (a * b) = M := by rw [h4]; exact Nat.mod_eq_of_lt hM_lt_ab
          have htb : ¬ t.val < b := by omega
          have htM : t.val < b + (a - 1) * (b - 1) := by omega
          have hval : t.val - b = (a - 2) * (b - 1) + (b - 2) := by
            have h1 : (a - 1) * (b - 1) = (a - 2) * (b - 1) + (b - 1) := by
              zify [show 1 ≤ a by omega, show 2 ≤ a by omega, show 1 ≤ b by omega]; ring
            omega
          have hq : (t.val - b) / (b - 1) = a - 2 := by
            rw [hval, add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < b - 1),
              Nat.div_eq_of_lt (by omega : b - 2 < b - 1), zero_add]
          have hs : (t.val - b) % (b - 1) = b - 2 := by
            rw [hval, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have ht2 : torusGridTour a b ha hb ⟨(t.val + 1) % (a * b), Nat.mod_lt _ hab_pos⟩ =
              (⟨a - 1, by omega⟩, ⟨0, by omega⟩) := by
            unfold torusGridTour
            dsimp only
            rw [dif_neg (by omega), dif_neg (by rw [hmod]; exact lt_irrefl M)]
            simp only [hmod, M, Nat.sub_self, Nat.sub_zero]
          rw [ht2]
          unfold torusGridTour
          rw [dif_neg htb, dif_pos htM]
          dsimp only
          simp only [hq, hs]
          split_ifs
          · left
            refine ⟨Fin.ext (by dsimp only; omega), Or.inr ?_⟩
            dsimp only
            rw [Nat.mod_eq_of_lt (by omega : 1 < b)]
            omega
          · left
            refine ⟨Fin.ext (by dsimp only; omega), Or.inl ?_⟩
            dsimp only
            rw [show 1 + (b - 2) + 1 = b by omega, Nat.mod_self]
        · by_cases h5 : t.val + 1 < a * b
          · have hmod : (t.val + 1) % (a * b) = t.val + 1 := Nat.mod_eq_of_lt h5
            have ht1 : torusGridTour a b ha hb t =
                (⟨a - 1 - (t.val - M), by omega⟩, ⟨0, by omega⟩) := by
              unfold torusGridTour
              rw [dif_neg (by omega), dif_neg (by omega)]
            have ht2 : torusGridTour a b ha hb ⟨(t.val + 1) % (a * b), Nat.mod_lt _ hab_pos⟩ =
                (⟨a - 1 - (t.val + 1 - M), by omega⟩, ⟨0, by omega⟩) := by
              unfold torusGridTour
              dsimp only
              rw [dif_neg (by omega), dif_neg (by rw [hmod]; omega)]
              simp only [hmod, M]
            rw [ht1, ht2]
            right
            refine ⟨rfl, Or.inr ?_⟩
            dsimp only
            rw [show a - 1 - (t.val + 1 - M) + 1 = a - 1 - (t.val - M) by omega,
              Nat.mod_eq_of_lt (by omega)]
          · have htlast : t.val = a * b - 1 := by omega
            have hmod : (t.val + 1) % (a * b) = 0 := by
              rw [htlast, show a * b - 1 + 1 = a * b by omega, Nat.mod_self]
            have ht1 : torusGridTour a b ha hb t = (⟨1, by omega⟩, ⟨0, by omega⟩) := by
              unfold torusGridTour
              rw [dif_neg (by omega), dif_neg (by omega)]
              exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
            have ht2 : torusGridTour a b ha hb ⟨(t.val + 1) % (a * b), Nat.mod_lt _ hab_pos⟩ =
                (⟨0, by omega⟩, ⟨0, by omega⟩) := by
              unfold torusGridTour
              simp only [hmod, dif_pos (by omega : 0 < b)]
            rw [ht1, ht2]
            right
            exact ⟨rfl, Or.inr (by simp [Nat.mod_eq_of_lt (by omega : 1 < a)])⟩

private lemma toroidal_grid_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (e : V ≃ Fin a × Fin b)
    (hadj : ∀ u v, G.Adj u v ↔
      ((e u).1 = (e v).1 ∧
        (((e u).2.val + 1) % b = (e v).2.val ∨ ((e v).2.val + 1) % b = (e u).2.val)) ∨
      ((e u).2 = (e v).2 ∧
        (((e u).1.val + 1) % a = (e v).1.val ∨ ((e v).1.val + 1) % a = (e u).1.val))) :
    G.IsHamiltonian := by
  have hcard : Fintype.card V = a * b := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hn : 3 ≤ Fintype.card V := by nlinarith
  let f : Fin (Fintype.card V) → V :=
    fun t => e.symm (torusGridTour a b ha hb ⟨t.val, by omega⟩)
  have hinj : Function.Injective f := by
    intro t₁ t₂ h
    have h1 := torusGridTour_injective a b ha hb (e.symm.injective h)
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  refine isHamiltonian_of_fn hn f hinj fun t => ?_
  rw [hadj]
  simp only [f, Equiv.apply_symm_apply]
  have hstep := torusGridTour_adj a b ha hb ⟨t.val, by omega⟩
  simpa [TorusGridAdj, hcard] using hstep

/-! ### Section 4: Balanced Complete Bipartite Graphs `K_{m, m}` -/

private lemma complete_bipartite_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 5 ≤ Fintype.card V) (A : Finset V)
    (hcard : 2 * A.card = Fintype.card V)
    (hadj : ∀ u v, G.Adj u v ↔ (u ∈ A ↔ v ∉ A)) :
    G.IsHamiltonian := by
  set m := A.card
  have hm : 3 ≤ m := by omega
  have hAc_card : Aᶜ.card = m := by
    rw [Finset.card_compl]; omega
  let eA : Fin m ≃ {x : V // x ∈ A} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let eB : Fin m ≃ {x : V // x ∈ Aᶜ} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hAc_card)).symm
  let f : Fin (Fintype.card V) → V := fun i =>
    if i.val % 2 = 0 then
      (eA ⟨i.val / 2, by omega⟩).val
    else
      (eB ⟨i.val / 2, by omega⟩).val
  have hf_memA : ∀ i : Fin (Fintype.card V), f i ∈ A ↔ i.val % 2 = 0 := by
    intro i
    dsimp [f]
    split_ifs with hpar
    · simp [(eA ⟨i.val / 2, by omega⟩).2, hpar]
    · have hnot : (eB ⟨i.val / 2, by omega⟩).val ∉ A :=
        Finset.mem_compl.mp (eB ⟨i.val / 2, by omega⟩).2
      simp [hnot, hpar]
  have hinj : Function.Injective f := by
    intro i j hij
    have hpar : i.val % 2 = 0 ↔ j.val % 2 = 0 := by
      rw [← hf_memA i, ← hf_memA j, hij]
    apply Fin.ext
    dsimp [f] at hij
    by_cases hi : i.val % 2 = 0
    · have hj : j.val % 2 = 0 := hpar.mp hi
      simp only [if_pos hi, if_pos hj] at hij
      have hsub : eA ⟨i.val / 2, by omega⟩ = eA ⟨j.val / 2, by omega⟩ := Subtype.ext hij
      have hdiv := congrArg Fin.val (eA.injective hsub)
      dsimp at hdiv
      omega
    · have hj : ¬ j.val % 2 = 0 := fun h => hi (hpar.mpr h)
      simp only [if_neg hi, if_neg hj] at hij
      have hsub : eB ⟨i.val / 2, by omega⟩ = eB ⟨j.val / 2, by omega⟩ := Subtype.ext hij
      have hdiv := congrArg Fin.val (eB.injective hsub)
      dsimp at hdiv
      omega
  refine isHamiltonian_of_fn (by omega) f hinj fun i => ?_
  rw [hadj, hf_memA, hf_memA]
  dsimp only
  by_cases hi : i.val + 1 < Fintype.card V
  · rw [Nat.mod_eq_of_lt hi]; omega
  · have hlast : i.val = Fintype.card V - 1 := by omega
    rw [hlast, show Fintype.card V - 1 + 1 = Fintype.card V by omega, Nat.mod_self]
    omega

/-! ### Section 5: Vertex Menger's Theorem (Göring's Proof) and the 4-Fan Lemma -/

private def Separates {V : Type*} (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  ∀ L : List V, (hW : IsWalkList G L) → L.head hW.1 ∈ A → L.getLast hW.1 ∈ B →
    ∃ v ∈ L, v ∈ S

private def IsABPath {V : Type*} (G : SimpleGraph V) (A B : Finset V) (L : List V) : Prop :=
  IsPathList G L ∧ ∀ h : L ≠ [], L.head h ∈ A ∧ L.getLast h ∈ B

private lemma separates_comm {V : Type*} {G : SimpleGraph V} {A B S : Finset V} :
    Separates G A B S ↔ Separates G B A S := by
  constructor
  · intro h L hW hhead hlast
    have hW' := isWalkList_reverse hW
    have hhead' : L.reverse.head hW'.1 ∈ A := by
      rw [List.head_reverse]; exact hlast
    have hlast' : L.reverse.getLast hW'.1 ∈ B := by
      rw [List.getLast_reverse]; exact hhead
    obtain ⟨v, hvL, hvS⟩ := h L.reverse hW' hhead' hlast'
    exact ⟨v, List.mem_reverse.mp hvL, hvS⟩
  · intro h L hW hhead hlast
    have hW' := isWalkList_reverse hW
    have hhead' : L.reverse.head hW'.1 ∈ B := by
      rw [List.head_reverse]; exact hlast
    have hlast' : L.reverse.getLast hW'.1 ∈ A := by
      rw [List.getLast_reverse]; exact hhead
    obtain ⟨v, hvL, hvS⟩ := h L.reverse hW' hhead' hlast'
    exact ⟨v, List.mem_reverse.mp hvL, hvS⟩

private lemma exists_first_mem_split {V : Type*} (S : Finset V) :
    ∀ {L : List V}, (∃ v ∈ L, v ∈ S) →
      ∃ L₁ z L₂, L = L₁ ++ z :: L₂ ∧ z ∈ S ∧ ∀ w ∈ L₁, w ∉ S := by
  intro L
  induction L with
  | nil => intro ⟨_, hv, _⟩; cases hv
  | cons a t ih =>
    intro h
    by_cases ha : a ∈ S
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · have ht : ∃ v ∈ t, v ∈ S := by
        obtain ⟨v, hv, hvS⟩ := h
        rcases List.mem_cons.mp hv with rfl | hvt
        · exact (ha hvS).elim
        · exact ⟨v, hvt, hvS⟩
      obtain ⟨L₁, z, L₂, rfl, hz, hL₁⟩ := ih ht
      refine ⟨a :: L₁, z, L₂, rfl, hz, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ha
      · exact hL₁ w hw'

private lemma exists_last_mem_split {V : Type*} (S : Finset V) {L : List V}
    (h : ∃ v ∈ L, v ∈ S) :
    ∃ L₁ z L₂, L = L₁ ++ z :: L₂ ∧ z ∈ S ∧ ∀ w ∈ L₂, w ∉ S := by
  have hrev : ∃ v ∈ L.reverse, v ∈ S := by
    obtain ⟨v, hv, hvS⟩ := h
    exact ⟨v, List.mem_reverse.mpr hv, hvS⟩
  obtain ⟨R₁, z, R₂, heq, hz, hR₁⟩ := exists_first_mem_split S hrev
  refine ⟨R₂.reverse, z, R₁.reverse, ?_, hz, ?_⟩
  · have := congrArg List.reverse heq
    simpa [List.reverse_append, List.append_assoc] using this
  · intro w hw
    exact hR₁ w (List.mem_reverse.mp hw)

private lemma isChain_deleteEdge_of_notMem {V : Type*} {G : SimpleGraph V} {x y : V} :
    ∀ {L : List V}, L.IsChain G.Adj → x ∉ L → L.IsChain (G.deleteEdges {s(x, y)}).Adj := by
  intro L
  induction L with
  | nil => intro _ _; exact List.IsChain.nil
  | cons a t ih =>
    intro hchain hx
    cases t with
    | nil => exact List.IsChain.singleton a
    | cons b t' =>
      rw [List.isChain_cons_cons] at hchain ⊢
      have hax : a ≠ x := fun h => hx (h ▸ List.mem_cons_self)
      have hbx : b ≠ x := fun h => hx (List.mem_cons_of_mem a (h ▸ List.mem_cons_self))
      refine ⟨?_, ih hchain.2 (fun h => hx (List.mem_cons_of_mem a h))⟩
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hchain.1, ?_⟩
      intro hmem
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hax rfl
      · exact hbx rfl

private lemma isChain_deleteEdge_snoc_of_notMem {V : Type*} {G : SimpleGraph V} {x y : V} :
    ∀ {L₁ : List V} {z : V}, (L₁ ++ [z]).IsChain G.Adj → x ∉ L₁ →
      (L₁ ++ [z]).IsChain (G.deleteEdges {s(x, y)}).Adj ∨
        (z = x ∧ ∃ h : L₁ ≠ [], L₁.getLast h = y ∧ L₁.IsChain (G.deleteEdges {s(x, y)}).Adj) := by
  intro L₁
  induction L₁ with
  | nil =>
    intro z _ _
    left
    exact List.IsChain.singleton z
  | cons a t ih =>
    intro z hchain hx
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
        List.isChain_singleton, and_true] at hchain
      have hax : a ≠ x := fun h => hx (h ▸ List.mem_cons_self)
      by_cases hedge : s(a, z) = s(x, y)
      · right
        rcases Sym2.eq_iff.mp hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hax rfl).elim
        · exact ⟨rfl, by simp, rfl, List.IsChain.singleton a⟩
      · left
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
          List.isChain_singleton, and_true, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨hchain, hedge⟩
    | cons b t' =>
      simp only [List.cons_append, List.isChain_cons_cons] at hchain
      have hax : a ≠ x := fun h => hx (h ▸ List.mem_cons_self)
      have hbx : b ≠ x := fun h => hx (List.mem_cons_of_mem a (h ▸ List.mem_cons_self))
      have hab' : (G.deleteEdges {s(x, y)}).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨hchain.1, fun h => ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hax rfl
        · exact hbx rfl
      have hxt : x ∉ b :: t' := fun h => hx (List.mem_cons_of_mem a h)
      rcases ih hchain.2 hxt with hleft | ⟨hz, hne, hlast, hch⟩
      · left
        exact List.IsChain.cons_cons hab' hleft
      · right
        refine ⟨hz, by simp, ?_, ?_⟩
        · simpa [List.getLast_cons hne] using hlast
        · exact List.IsChain.cons_cons hab' hch

private lemma isChain_deleteEdge_of_notMem_pair_snoc {V : Type*} {G : SimpleGraph V} {x y : V}
    {L₁ : List V} {z : V} (hchain : (L₁ ++ [z]).IsChain G.Adj)
    (hx : x ∉ L₁) (hy : y ∉ L₁) :
    (L₁ ++ [z]).IsChain (G.deleteEdges {s(x, y)}).Adj := by
  rcases isChain_deleteEdge_snoc_of_notMem hchain hx with h | ⟨_, hne, hlast, _⟩
  · exact h
  · exact (hy (hlast ▸ List.getLast_mem hne)).elim

private lemma separates_left_lift {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B X Y : Finset V} {x y : V}
    (hXsep : Separates (G.deleteEdges {s(x, y)}) A B X)
    (hno_Ay : ∀ W : List V, (hW : IsWalkList (G.deleteEdges {s(x, y)}) W) →
      W.head hW.1 ∈ A → W.getLast hW.1 = y → ∃ v ∈ W, v ∈ X)
    (hYsep : Separates (G.deleteEdges {s(x, y)}) A (insert x X) Y) :
    Separates G A B Y := by
  set G' := G.deleteEdges {s(x, y)}
  intro L hW hhead hlast
  have hhit : ∃ v ∈ L, v ∈ insert x X := by
    by_contra hno
    push Not at hno
    have hxL : x ∉ L := fun hx => hno x hx (Finset.mem_insert_self x X)
    have hW' : IsWalkList G' L := ⟨hW.1, isChain_deleteEdge_of_notMem hW.2 hxL⟩
    obtain ⟨v, hvL, hvX⟩ := hXsep L hW' hhead hlast
    exact hno v hvL (Finset.mem_insert_of_mem hvX)
  obtain ⟨L₁, z, L₂, rfl, hz, hL₁⟩ := exists_first_mem_split (insert x X) hhit
  have hxL₁ : x ∉ L₁ := fun hx => hL₁ x hx (Finset.mem_insert_self x X)
  have hchain_pre : (L₁ ++ [z]).IsChain G.Adj := by
    have heq : L₁ ++ z :: L₂ = (L₁ ++ [z]) ++ L₂ := by simp [List.append_assoc]
    rw [heq] at hW
    exact hW.2.left_of_append
  rcases isChain_deleteEdge_snoc_of_notMem (y := y) hchain_pre hxL₁ with hpre' | ⟨rfl, hL₁ne, hL₁last, hL₁ch⟩
  · have hWpre : IsWalkList G' (L₁ ++ [z]) := ⟨by simp, hpre'⟩
    have hpre_head : (L₁ ++ [z]).head hWpre.1 ∈ A := by
      cases L₁ with
      | nil => simpa using hhead
      | cons a t => simpa using hhead
    have hpre_last : (L₁ ++ [z]).getLast hWpre.1 ∈ insert x X := by
      simpa using hz
    obtain ⟨v, hvpre, hvY⟩ := hYsep (L₁ ++ [z]) hWpre hpre_head hpre_last
    refine ⟨v, ?_, hvY⟩
    rw [List.mem_append, List.mem_singleton] at hvpre
    rcases hvpre with h | rfl
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ List.mem_cons_self
  · exfalso
    have hL₁head : L₁.head hL₁ne ∈ A := by
      cases L₁ with
      | nil => exact (hL₁ne rfl).elim
      | cons a t => simpa using hhead
    obtain ⟨v, hvL₁, hvX⟩ := hno_Ay L₁ ⟨hL₁ne, hL₁ch⟩ hL₁head hL₁last
    exact hL₁ v hvL₁ (Finset.mem_insert_of_mem hvX)

private lemma menger_step_oriented {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B X : Finset V} {x y : V} {k : ℕ}
    (hxy : G.Adj x y)
    (hXcard : X.card + 1 = k) (hxX : x ∉ X) (hyX : y ∉ X)
    (hsep : ∀ S : Finset V, Separates G A B S → k ≤ S.card)
    (hXsep : Separates (G.deleteEdges {s(x, y)}) A B X)
    (hAx : ∃ W : List V, ∃ hW : IsWalkList (G.deleteEdges {s(x, y)}) W,
      W.head hW.1 ∈ A ∧ W.getLast hW.1 = x ∧ ∀ v ∈ W, v ∉ X)
    (hBy : ∃ W : List V, ∃ hW : IsWalkList (G.deleteEdges {s(x, y)}) W,
      W.head hW.1 = y ∧ W.getLast hW.1 ∈ B ∧ ∀ v ∈ W, v ∉ X)
    (ihG' : ∀ A' B' : Finset V,
      (∀ S : Finset V, Separates (G.deleteEdges {s(x, y)}) A' B' S → k ≤ S.card) →
      ∃ P : Fin k → List V,
        (∀ i, IsABPath (G.deleteEdges {s(x, y)}) A' B' (P i)) ∧
        (∀ i j, i ≠ j → List.Disjoint (P i) (P j))) :
    ∃ P : Fin k → List V,
      (∀ i, IsABPath G A B (P i)) ∧ (∀ i j, i ≠ j → List.Disjoint (P i) (P j)) := by
  set G' := G.deleteEdges {s(x, y)}
  have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
  have hno_Ay : ∀ W : List V, (hW : IsWalkList G' W) →
      W.head hW.1 ∈ A → W.getLast hW.1 = y → ∃ v ∈ W, v ∈ X := by
    intro W hW hhead hlast
    by_contra hno
    push Not at hno
    obtain ⟨Wy, hWy, hWy_head, hWy_last, hWyX⟩ := hBy
    have hglue := isWalkList_glue hW hWy (hlast.trans hWy_head.symm)
    have hglue_head : (W.dropLast ++ Wy).head hglue.1 ∈ A := by
      rw [head_dropLast_append hW.1 hWy.1 (hlast.trans hWy_head.symm)]
      exact hhead
    have hglue_last : (W.dropLast ++ Wy).getLast hglue.1 ∈ B := by
      rw [List.getLast_append_of_ne_nil hglue.1 hWy.1]
      exact hWy_last
    obtain ⟨v, hvmem, hvX⟩ := hXsep _ hglue hglue_head hglue_last
    rcases List.mem_append.mp hvmem with hv1 | hv2
    · exact hno v (List.dropLast_subset W hv1) hvX
    · exact hWyX v hv2 hvX
  have hno_xB : ∀ W : List V, (hW : IsWalkList G' W) →
      W.head hW.1 = x → W.getLast hW.1 ∈ B → ∃ v ∈ W, v ∈ X := by
    intro W hW hhead hlast
    by_contra hno
    push Not at hno
    obtain ⟨Wx, hWx, hWx_head, hWx_last, hWxX⟩ := hAx
    have hglue := isWalkList_glue hWx hW (hWx_last.trans hhead.symm)
    have hglue_head : (Wx.dropLast ++ W).head hglue.1 ∈ A := by
      rw [head_dropLast_append hWx.1 hW.1 (hWx_last.trans hhead.symm)]
      exact hWx_head
    have hglue_last : (Wx.dropLast ++ W).getLast hglue.1 ∈ B := by
      rw [List.getLast_append_of_ne_nil hglue.1 hW.1]
      exact hlast
    obtain ⟨v, hvmem, hvX⟩ := hXsep _ hglue hglue_head hglue_last
    rcases List.mem_append.mp hvmem with hv1 | hv2
    · exact hWxX v (List.dropLast_subset Wx hv1) hvX
    · exact hno v hv2 hvX
  set X₁ := insert x X
  set X₂ := insert y X
  have hX₁_card : X₁.card = k := by rw [Finset.card_insert_of_notMem hxX]; exact hXcard
  have hX₂_card : X₂.card = k := by rw [Finset.card_insert_of_notMem hyX]; exact hXcard
  have hsep1 : ∀ Y : Finset V, Separates G' A X₁ Y → k ≤ Y.card := fun Y hY =>
    hsep Y (separates_left_lift hXsep hno_Ay hY)
  have hsep2 : ∀ Z : Finset V, Separates G' X₂ B Z → k ≤ Z.card := by
    intro Z hZ
    have hG'eq : G.deleteEdges {s(y, x)} = G' := by simp [G', Sym2.eq_swap]
    have hXsep_rev : Separates (G.deleteEdges {s(y, x)}) B A X := by
      rw [hG'eq]; exact separates_comm.mp hXsep
    have hno_Bx : ∀ W : List V, (hW : IsWalkList (G.deleteEdges {s(y, x)}) W) →
        W.head hW.1 ∈ B → W.getLast hW.1 = x → ∃ v ∈ W, v ∈ X := by
      intro W hW hhead hlast
      rw [hG'eq] at hW
      have hW' := isWalkList_reverse hW
      obtain ⟨v, hv, hvX⟩ := hno_xB W.reverse hW' (by rw [List.head_reverse]; exact hlast)
        (by rw [List.getLast_reverse]; exact hhead)
      exact ⟨v, List.mem_reverse.mp hv, hvX⟩
    have hZ' : Separates (G.deleteEdges {s(y, x)}) B X₂ Z := by
      rw [hG'eq]; exact separates_comm.mp hZ
    exact hsep Z (separates_comm.mp (separates_left_lift hXsep_rev hno_Bx hZ'))
  obtain ⟨P, hP_ab, hP_disj⟩ := ihG' A X₁ hsep1
  obtain ⟨Q, hQ_ab, hQ_disj⟩ := ihG' X₂ B hsep2
  let pend : Fin k → {v : V // v ∈ X₁} := fun i =>
    ⟨(P i).getLast (hP_ab i).1.1.1, ((hP_ab i).2 (hP_ab i).1.1.1).2⟩
  have hpend_inj : Function.Injective pend := by
    intro i j hij
    by_contra hne
    have hmem_i : (pend i).val ∈ P i := List.getLast_mem (hP_ab i).1.1.1
    have hmem_j : (pend i).val ∈ P j := by
      rw [congrArg Subtype.val hij]
      exact List.getLast_mem (hP_ab j).1.1.1
    exact hP_disj i j hne hmem_i hmem_j
  have hpend_bij : Function.Bijective pend :=
    (Fintype.bijective_iff_injective_and_card pend).mpr (by simp [hpend_inj, hX₁_card])
  let qstart : Fin k → {v : V // v ∈ X₂} := fun j =>
    ⟨(Q j).head (hQ_ab j).1.1.1, ((hQ_ab j).2 (hQ_ab j).1.1.1).1⟩
  have hqstart_inj : Function.Injective qstart := by
    intro i j hij
    by_contra hne
    have hmem_i : (qstart i).val ∈ Q i := List.head_mem (hQ_ab i).1.1.1
    have hmem_j : (qstart i).val ∈ Q j := by
      rw [congrArg Subtype.val hij]
      exact List.head_mem (hQ_ab j).1.1.1
    exact hQ_disj i j hne hmem_i hmem_j
  have hqstart_bij : Function.Bijective qstart :=
    (Fintype.bijective_iff_injective_and_card qstart).mpr (by simp [hqstart_inj, hX₂_card])
  let eQ : {v : V // v ∈ X₂} ≃ Fin k := (Equiv.ofBijective qstart hqstart_bij).symm
  have hP_only_end : ∀ i v, v ∈ P i → v ∈ X₁ → v = (pend i).val := by
    intro i v hvP hvX₁
    obtain ⟨j, hj⟩ := hpend_bij.2 ⟨v, hvX₁⟩
    have hvj : v ∈ P j := by
      have : v = (pend j).val := (congrArg Subtype.val hj).symm
      rw [this]; exact List.getLast_mem (hP_ab j).1.1.1
    have hij : i = j := by
      by_contra hne
      exact hP_disj i j hne hvP hvj
    subst hij
    exact (congrArg Subtype.val hj).symm
  have hQ_only_start : ∀ j v, v ∈ Q j → v ∈ X₂ → v = (qstart j).val := by
    intro j v hvQ hvX₂
    obtain ⟨i, hi⟩ := hqstart_bij.2 ⟨v, hvX₂⟩
    have hvi : v ∈ Q i := by
      have : v = (qstart i).val := (congrArg Subtype.val hi).symm
      rw [this]; exact List.head_mem (hQ_ab i).1.1.1
    have hij : j = i := by
      by_contra hne
      exact hQ_disj j i hne hvQ hvi
    subst hij
    exact (congrArg Subtype.val hi).symm
  have hP_dropLast_disj : ∀ i v, v ∈ (P i).dropLast → v ∉ X₁ := by
    intro i v hvdl hvX₁
    have hveq := hP_only_end i v (List.dropLast_subset _ hvdl) hvX₁
    have hnodup := (hP_ab i).1.2
    have hsplit := (List.dropLast_append_getLast (hP_ab i).1.1.1).symm
    rw [hsplit, List.nodup_append] at hnodup
    exact hnodup.2.2 v hvdl (pend i).val (List.mem_singleton_self _) hveq
  have hQ_tail_disj : ∀ j v, v ∈ (Q j).tail → v ∉ X₂ := by
    intro j v hvtl hvX₂
    have hveq := hQ_only_start j v (List.mem_of_mem_tail hvtl) hvX₂
    have hnodup := (hQ_ab j).1.2
    cases hQj : Q j with
    | nil => exact (hQ_ab j).1.1.1 hQj
    | cons a t =>
      rw [hQj, List.nodup_cons] at hnodup
      simp only [qstart, hQj, List.head_cons] at hveq
      simp only [hQj, List.tail_cons] at hvtl
      exact hnodup.1 (hveq ▸ hvtl)
  have hy_notMem_P : ∀ i, y ∉ P i := by
    intro i hyP
    obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hyP
    have hpre_ne : L₁ ++ [y] ≠ [] := by simp
    have hpre_ch : (L₁ ++ [y]).IsChain G'.Adj := by
      have heq : P i = (L₁ ++ [y]) ++ L₂ := by simpa [List.append_assoc] using hsplit
      have hch := (hP_ab i).1.1.2
      rw [heq] at hch
      exact hch.left_of_append
    have hpre_head : (L₁ ++ [y]).head hpre_ne ∈ A := by
      have hhead := ((hP_ab i).2 (hP_ab i).1.1.1).1
      cases L₁ with
      | nil =>
        simp only [List.nil_append] at hsplit
        simpa [hsplit] using hhead
      | cons a t =>
        simp only [List.cons_append] at hsplit
        simpa [hsplit] using hhead
    have hpre_last : (L₁ ++ [y]).getLast hpre_ne = y := List.getLast_concat
    obtain ⟨v, hvpre, hvX⟩ := hno_Ay (L₁ ++ [y]) ⟨hpre_ne, hpre_ch⟩ hpre_head hpre_last
    have hvP : v ∈ P i := by
      rw [hsplit]
      rw [List.mem_append, List.mem_singleton] at hvpre
      rcases hvpre with h | rfl
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ List.mem_cons_self
    have hveq : v = (pend i).val := hP_only_end i v hvP (Finset.mem_insert_of_mem hvX)
    have hv_not_end : v ≠ (pend i).val := by
      intro hveq'
      have hL₂_ne : L₂ ≠ [] := by
        intro hnil
        rw [hnil] at hsplit
        have hlast_y : (pend i).val = y := by
          simp only [pend, hsplit, List.getLast_concat]
        have hyX₁ : y ∈ X₁ := hlast_y ▸ (pend i).2
        rcases Finset.mem_insert.mp hyX₁ with rfl | hyX'
        · exact hxy.ne rfl
        · exact hyX hyX'
      have hlast_in_L₂ : (pend i).val ∈ L₂ := by
        have hlast_eq : (P i).getLast (hP_ab i).1.1.1 = L₂.getLast hL₂_ne := by
          have heq : P i = (L₁ ++ [y]) ++ L₂ := by simpa [List.append_assoc] using hsplit
          simpa [heq] using List.getLast_append_of_ne_nil (by simp : (L₁ ++ [y]) ++ L₂ ≠ []) hL₂_ne
        rw [show (pend i).val = (P i).getLast (hP_ab i).1.1.1 from rfl, hlast_eq]
        exact List.getLast_mem hL₂_ne
      have hnodup := (hP_ab i).1.2
      have heq : P i = (L₁ ++ [y]) ++ L₂ := by simpa [List.append_assoc] using hsplit
      rw [heq, List.nodup_append] at hnodup
      exact hnodup.2.2 v hvpre (pend i).val hlast_in_L₂ hveq'
    exact hv_not_end hveq
  have hx_notMem_Q : ∀ j, x ∉ Q j := by
    intro j hxQ
    obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hxQ
    have hsuf_ne : x :: L₂ ≠ [] := by simp
    have hsuf_ch : (x :: L₂).IsChain G'.Adj := by
      have hch := (hQ_ab j).1.1.2
      rw [hsplit] at hch
      exact hch.right_of_append
    have hsuf_last : (x :: L₂).getLast hsuf_ne ∈ B := by
      have hlast := ((hQ_ab j).2 (hQ_ab j).1.1.1).2
      have hlast_eq : (Q j).getLast (hQ_ab j).1.1.1 = (x :: L₂).getLast hsuf_ne := by
        simp [hsplit]
      rwa [← hlast_eq]
    obtain ⟨v, hvsuf, hvX⟩ := hno_xB (x :: L₂) ⟨hsuf_ne, hsuf_ch⟩ rfl hsuf_last
    have hvQ : v ∈ Q j := by rw [hsplit]; exact List.mem_append_right L₁ hvsuf
    have hveq : v = (qstart j).val := hQ_only_start j v hvQ (Finset.mem_insert_of_mem hvX)
    have hL₁_ne : L₁ ≠ [] := by
      intro hnil
      rw [hnil, List.nil_append] at hsplit
      have hhead_x : (qstart j).val = x := by simp [qstart, hsplit]
      have hxX₂ : x ∈ X₂ := hhead_x ▸ (qstart j).2
      rcases Finset.mem_insert.mp hxX₂ with hxy' | hxX'
      · exact hxy.ne hxy'
      · exact hxX hxX'
    have hstart_in_L₁ : (qstart j).val ∈ L₁ := by
      cases L₁ with
      | nil => exact (hL₁_ne rfl).elim
      | cons a t =>
        have hhead_a : (qstart j).val = a := by simp [qstart, hsplit]
        rw [hhead_a]; exact List.mem_cons_self
    have hnodup := (hQ_ab j).1.2
    rw [hsplit, List.nodup_append] at hnodup
    exact hnodup.2.2 (qstart j).val hstart_in_L₁ v hvsuf hveq.symm
  have hPQ_inter_X : ∀ i j v, v ∈ P i → v ∈ Q j → v ∈ X := by
    intro i j v hvP hvQ
    by_contra hvX
    have hvx : v ≠ x := fun h => hx_notMem_Q j (h ▸ hvQ)
    have hvy : v ≠ y := fun h => hy_notMem_P i (h ▸ hvP)
    have hvX₁ : v ∉ X₁ := by simp [X₁, hvx, hvX]
    have hvX₂ : v ∉ X₂ := by simp [X₂, hvy, hvX]
    obtain ⟨L₁, L₂, hPsplit⟩ := List.append_of_mem hvP
    obtain ⟨M₁, M₂, hQsplit⟩ := List.append_of_mem hvQ
    have hpre_ne : L₁ ++ [v] ≠ [] := by simp
    have hpre_ch : (L₁ ++ [v]).IsChain G'.Adj := by
      have heq : P i = (L₁ ++ [v]) ++ L₂ := by simpa [List.append_assoc] using hPsplit
      have hch := (hP_ab i).1.1.2
      rw [heq] at hch
      exact hch.left_of_append
    have hsuf_ne : v :: M₂ ≠ [] := by simp
    have hsuf_ch : (v :: M₂).IsChain G'.Adj := by
      have hch := (hQ_ab j).1.1.2
      rw [hQsplit] at hch
      exact hch.right_of_append
    have hwalk := isWalkList_glue ⟨hpre_ne, hpre_ch⟩ ⟨hsuf_ne, hsuf_ch⟩
      (by simp)
    have hwalk_head : ((L₁ ++ [v]).dropLast ++ v :: M₂).head hwalk.1 ∈ A := by
      rw [head_dropLast_append hpre_ne hsuf_ne (by simp)]
      have hhead := ((hP_ab i).2 (hP_ab i).1.1.1).1
      cases L₁ with
      | nil =>
        simp only [List.nil_append] at hPsplit
        simpa [hPsplit] using hhead
      | cons a t =>
        simp only [List.cons_append] at hPsplit
        simpa [hPsplit] using hhead
    have hwalk_last : ((L₁ ++ [v]).dropLast ++ v :: M₂).getLast hwalk.1 ∈ B := by
      have hlast := ((hQ_ab j).2 (hQ_ab j).1.1.1).2
      have h1 : (Q j).getLast (hQ_ab j).1.1.1 = (v :: M₂).getLast hsuf_ne := by
        simp [hQsplit]
      rw [List.getLast_append_of_ne_nil hwalk.1 hsuf_ne, ← h1]
      exact hlast
    obtain ⟨w, hwmem, hwX⟩ := hXsep _ hwalk hwalk_head hwalk_last
    rcases List.mem_append.mp hwmem with hw1 | hw2
    · have hwL₁ : w ∈ L₁ := by simpa using hw1
      have hwP : w ∈ P i := by rw [hPsplit]; exact List.mem_append_left _ hwL₁
      have hweq : w = (pend i).val := hP_only_end i w hwP (Finset.mem_insert_of_mem hwX)
      have hv_ne_end : v ≠ (pend i).val := fun h => hvX₁ (h ▸ (pend i).2)
      have hL₂_ne : L₂ ≠ [] := by
        intro hnil
        rw [hnil] at hPsplit
        have : (pend i).val = v := by simp [pend, hPsplit]
        exact hv_ne_end this.symm
      have hend_in_L₂ : (pend i).val ∈ L₂ := by
        have h1 : (P i).getLast (hP_ab i).1.1.1 = L₂.getLast hL₂_ne := by
          have heq : P i = (L₁ ++ [v]) ++ L₂ := by simpa [List.append_assoc] using hPsplit
          simpa [heq] using List.getLast_append_of_ne_nil (by simp : (L₁ ++ [v]) ++ L₂ ≠ []) hL₂_ne
        rw [show (pend i).val = (P i).getLast (hP_ab i).1.1.1 from rfl, h1]
        exact List.getLast_mem hL₂_ne
      have hnodup := (hP_ab i).1.2
      have heq : P i = (L₁ ++ [v]) ++ L₂ := by simpa [List.append_assoc] using hPsplit
      rw [heq, List.nodup_append] at hnodup
      exact hnodup.2.2 w (List.mem_append_left _ hwL₁) (pend i).val hend_in_L₂ hweq
    · rcases List.mem_cons.mp hw2 with rfl | hwM₂
      · exact hvX hwX
      · have hwQ : w ∈ Q j := by
          rw [hQsplit]; exact List.mem_append_right M₁ (List.mem_cons_of_mem v hwM₂)
        have hweq : w = (qstart j).val := hQ_only_start j w hwQ (Finset.mem_insert_of_mem hwX)
        have hM₁_ne : M₁ ≠ [] := by
          intro hnil
          rw [hnil, List.nil_append] at hQsplit
          have : (qstart j).val = v := by simp [qstart, hQsplit]
          exact hvX₂ (this ▸ (qstart j).2)
        have hstart_in_M₁ : (qstart j).val ∈ M₁ := by
          cases M₁ with
          | nil => exact (hM₁_ne rfl).elim
          | cons a t =>
            have : (qstart j).val = a := by simp [qstart, hQsplit]
            rw [this]; exact List.mem_cons_self
        have hnodup := (hQ_ab j).1.2
        rw [hQsplit, List.nodup_append] at hnodup
        exact hnodup.2.2 (qstart j).val hstart_in_M₁ w (List.mem_cons_of_mem v hwM₂) hweq.symm
  let matchIdx : Fin k → Fin k := fun i =>
    if h : (pend i).val = x then
      eQ ⟨y, Finset.mem_insert_self y X⟩
    else
      eQ ⟨(pend i).val, Finset.mem_insert_of_mem ((Finset.mem_insert.mp (pend i).2).resolve_left h)⟩
  have hmatch_inj : Function.Injective matchIdx := by
    intro i₁ i₂ heq
    dsimp [matchIdx] at heq
    split_ifs at heq with h1 h2 h2
    · exact hpend_inj (Subtype.ext (h1.trans h2.symm))
    · have hval := congrArg Subtype.val (eQ.injective heq)
      dsimp at hval
      exact (hyX (hval ▸ ((Finset.mem_insert.mp (pend i₂).2).resolve_left h2))).elim
    · have hval := congrArg Subtype.val (eQ.injective heq)
      dsimp at hval
      exact (hyX (hval.symm ▸ ((Finset.mem_insert.mp (pend i₁).2).resolve_left h1))).elim
    · have hval : (pend i₁).val = (pend i₂).val :=
        congrArg (fun z : {v : V // v ∈ X₂} => z.val) (eQ.injective heq)
      exact hpend_inj (Subtype.ext hval)
  have hqstart_match : ∀ i,
      (qstart (matchIdx i)).val = if (pend i).val = x then y else (pend i).val := by
    intro i
    dsimp [matchIdx]
    split_ifs with h
    · exact congrArg Subtype.val ((Equiv.ofBijective qstart hqstart_bij).apply_symm_apply _)
    · exact congrArg Subtype.val ((Equiv.ofBijective qstart hqstart_bij).apply_symm_apply _)
  let R : Fin k → List V := fun i =>
    if (pend i).val = x then
      P i ++ Q (matchIdx i)
    else
      (P i).dropLast ++ Q (matchIdx i)
  have hR_sub : ∀ i v, v ∈ R i → v ∈ P i ∨ v ∈ Q (matchIdx i) := by
    intro i v hv
    dsimp [R] at hv
    split_ifs at hv
    · exact List.mem_append.mp hv
    · rcases List.mem_append.mp hv with h1 | h2
      · exact Or.inl (List.dropLast_subset _ h1)
      · exact Or.inr h2
  refine ⟨R, ?_, ?_⟩
  · intro i
    dsimp [R]
    split_ifs with hpx
    · have hPi_G : IsWalkList G (P i) := ⟨(hP_ab i).1.1.1, isChain_mono hle (hP_ab i).1.1.2⟩
      have hQi_G : IsWalkList G (Q (matchIdx i)) :=
        ⟨(hQ_ab (matchIdx i)).1.1.1, isChain_mono hle (hQ_ab (matchIdx i)).1.1.2⟩
      have hq_y : (Q (matchIdx i)).head hQi_G.1 = y := by
        simpa [qstart, hpx] using hqstart_match i
      have hwalk : IsWalkList G (P i ++ Q (matchIdx i)) :=
        isWalkList_append_of_adj hPi_G hQi_G (by rw [show (P i).getLast hPi_G.1 = x from hpx, hq_y]; exact hxy)
      have hnodup : (P i ++ Q (matchIdx i)).Nodup := by
        rw [List.nodup_append]
        refine ⟨(hP_ab i).1.2, (hQ_ab (matchIdx i)).1.2, fun a ha b hb hab => ?_⟩
        subst hab
        have haX : a ∈ X := hPQ_inter_X i (matchIdx i) a ha hb
        have ha_end : a = (pend i).val := hP_only_end i a ha (Finset.mem_insert_of_mem haX)
        rw [hpx] at ha_end
        exact hxX (ha_end ▸ haX)
      refine ⟨⟨hwalk, hnodup⟩, fun hne => ⟨?_, ?_⟩⟩
      · rw [List.head_append_of_ne_nil hPi_G.1]
        exact ((hP_ab i).2 hPi_G.1).1
      · rw [List.getLast_append_of_ne_nil hne hQi_G.1]
        exact ((hQ_ab (matchIdx i)).2 hQi_G.1).2
    · have hPi_G : IsWalkList G (P i) := ⟨(hP_ab i).1.1.1, isChain_mono hle (hP_ab i).1.1.2⟩
      have hQi_G : IsWalkList G (Q (matchIdx i)) :=
        ⟨(hQ_ab (matchIdx i)).1.1.1, isChain_mono hle (hQ_ab (matchIdx i)).1.1.2⟩
      have heq_end : (P i).getLast hPi_G.1 = (Q (matchIdx i)).head hQi_G.1 := by
        have := hqstart_match i
        simp only [if_neg hpx] at this
        exact this.symm
      have hwalk : IsWalkList G ((P i).dropLast ++ Q (matchIdx i)) :=
        isWalkList_glue hPi_G hQi_G heq_end
      have hnodup : ((P i).dropLast ++ Q (matchIdx i)).Nodup := by
        rw [List.nodup_append]
        refine ⟨(hP_ab i).1.2.sublist (List.dropLast_sublist _), (hQ_ab (matchIdx i)).1.2,
          fun a ha b hb hab => ?_⟩
        subst hab
        have haX : a ∈ X := hPQ_inter_X i (matchIdx i) a (List.dropLast_subset _ ha) hb
        exact hP_dropLast_disj i a ha (Finset.mem_insert_of_mem haX)
      refine ⟨⟨hwalk, hnodup⟩, fun hne => ⟨?_, ?_⟩⟩
      · rw [head_dropLast_append hPi_G.1 hQi_G.1 heq_end]
        exact ((hP_ab i).2 hPi_G.1).1
      · rw [List.getLast_append_of_ne_nil hne hQi_G.1]
        exact ((hQ_ab (matchIdx i)).2 hQi_G.1).2
  · intro i j hij v hvi hvj
    rcases hR_sub i v hvi with hvPi | hvQi <;> rcases hR_sub j v hvj with hvPj | hvQj
    · exact hP_disj i j hij hvPi hvPj
    · have hvX : v ∈ X := hPQ_inter_X i (matchIdx j) v hvPi hvQj
      have h1 : v = (pend i).val := hP_only_end i v hvPi (Finset.mem_insert_of_mem hvX)
      have h2 : v = (qstart (matchIdx j)).val := hQ_only_start (matchIdx j) v hvQj (Finset.mem_insert_of_mem hvX)
      have h3 := hqstart_match j
      rw [← h2] at h3
      split_ifs at h3 with hpj
      · exact hyX (h3 ▸ hvX)
      · exact hij (hpend_inj (Subtype.ext (h1.symm.trans h3)))
    · have hvX : v ∈ X := hPQ_inter_X j (matchIdx i) v hvPj hvQi
      have h1 : v = (pend j).val := hP_only_end j v hvPj (Finset.mem_insert_of_mem hvX)
      have h2 : v = (qstart (matchIdx i)).val := hQ_only_start (matchIdx i) v hvQi (Finset.mem_insert_of_mem hvX)
      have h3 := hqstart_match i
      rw [← h2] at h3
      split_ifs at h3 with hpi
      · exact hyX (h3 ▸ hvX)
      · exact hij (hpend_inj (Subtype.ext (h3.symm.trans h1)))
    · exact hQ_disj (matchIdx i) (matchIdx j) (fun h => hij (hmatch_inj h)) hvQi hvQj

private lemma menger_vertex {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ m : ℕ, ∀ (G : SimpleGraph V) (A B : Finset V) (k : ℕ),
      G.edgeSet.ncard = m →
      (∀ S : Finset V, Separates G A B S → k ≤ S.card) →
      ∃ P : Fin k → List V,
        (∀ i, IsABPath G A B (P i)) ∧ (∀ i j, i ≠ j → List.Disjoint (P i) (P j)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G A B k hm hsep
    by_cases hk : k = 0
    · subst hk
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    · by_cases hempty : G.edgeSet = ∅
      · have hno_edge : ∀ u v : V, ¬ G.Adj u v := by
          intro u v hadj
          have : s(u, v) ∈ G.edgeSet := hadj
          rw [hempty] at this
          exact this
        have hAB_sep : Separates G A B (A ∩ B) := by
          intro L hW hhead hlast
          cases L with
          | nil => exact (hW.1 rfl).elim
          | cons a t =>
            cases t with
            | nil =>
              simp only [List.head_cons, List.getLast_singleton] at hhead hlast
              exact ⟨a, List.mem_cons_self, Finset.mem_inter.mpr ⟨hhead, hlast⟩⟩
            | cons b t' =>
              exact (hno_edge a b (List.isChain_cons_cons.mp hW.2).1).elim
        have hcard : k ≤ (A ∩ B).card := hsep (A ∩ B) hAB_sep
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
        let e : Fin k ≃ {v : V // v ∈ S} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hScard)).symm
        refine ⟨fun i => [(e i).val], ?_, ?_⟩
        · intro i
          have hmem := hSsub (e i).2
          refine ⟨⟨⟨by simp, List.IsChain.singleton _⟩, List.nodup_singleton _⟩, fun _ => ?_⟩
          exact Finset.mem_inter.mp hmem
        · intro i j hij v hvi hvj
          simp only [List.mem_singleton] at hvi hvj
          exact hij (e.injective (Subtype.ext (hvi.symm.trans hvj)))
      · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hempty
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x y := he
          set G' := G.deleteEdges {s(x, y)}
          have hG'card : G'.edgeSet.ncard < m := by
            rw [← hm]
            have hss : G'.edgeSet ⊂ G.edgeSet := by
              refine Set.ssubset_iff_subset_ne.mpr ⟨SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _), ?_⟩
              intro heq
              have hmem : s(x, y) ∈ G'.edgeSet := heq ▸ he
              rw [SimpleGraph.edgeSet_deleteEdges] at hmem
              exact hmem.2 (Set.mem_singleton _)
            exact Set.ncard_lt_ncard hss (Set.toFinite _)
          by_cases hG'sep : ∀ S : Finset V, Separates G' A B S → k ≤ S.card
          · obtain ⟨P, hP_ab, hP_disj⟩ := ih _ hG'card G' A B k rfl hG'sep
            refine ⟨P, fun i => ?_, hP_disj⟩
            refine ⟨⟨⟨(hP_ab i).1.1.1, isChain_mono (SimpleGraph.deleteEdges_le _) (hP_ab i).1.1.2⟩,
              (hP_ab i).1.2⟩, (hP_ab i).2⟩
          · push Not at hG'sep
            obtain ⟨X, hXsep, hXlt⟩ := hG'sep
            have hXsep_x : Separates G A B (insert x X) := by
              intro L hW hhead hlast
              by_contra hno
              push Not at hno
              have hxL : x ∉ L := fun h => hno x h (Finset.mem_insert_self x X)
              obtain ⟨v, hvL, hvX⟩ := hXsep L ⟨hW.1, isChain_deleteEdge_of_notMem hW.2 hxL⟩ hhead hlast
              exact hno v hvL (Finset.mem_insert_of_mem hvX)
            have hXsep_y : Separates G A B (insert y X) := by
              intro L hW hhead hlast
              by_contra hno
              push Not at hno
              have hyL : y ∉ L := fun h => hno y h (Finset.mem_insert_self y X)
              have hch' : L.IsChain (G.deleteEdges {s(y, x)}).Adj :=
                isChain_deleteEdge_of_notMem hW.2 hyL
              have hch : L.IsChain G'.Adj := by simpa [G', Sym2.eq_swap] using hch'
              obtain ⟨v, hvL, hvX⟩ := hXsep L ⟨hW.1, hch⟩ hhead hlast
              exact hno v hvL (Finset.mem_insert_of_mem hvX)
            have hk_x : k ≤ (insert x X).card := hsep _ hXsep_x
            have hk_y : k ≤ (insert y X).card := hsep _ hXsep_y
            have hxX : x ∉ X := by
              intro hx
              rw [Finset.insert_eq_of_mem hx] at hk_x
              omega
            have hyX : y ∉ X := by
              intro hy
              rw [Finset.insert_eq_of_mem hy] at hk_y
              omega
            have hXcard : X.card + 1 = k := by
              rw [Finset.card_insert_of_notMem hxX] at hk_x
              omega
            have hnotXsep : ¬ Separates G A B X := fun h => by
              have := hsep X h; omega
            unfold Separates at hnotXsep
            push Not at hnotXsep
            obtain ⟨R, hRW, hRhead, hRlast, hRX⟩ := hnotXsep
            have hRhit : ∃ v ∈ R, v ∈ ({x, y} : Finset V) := by
              by_contra hno
              push Not at hno
              have hxR : x ∉ R := fun h => hno x h (by simp)
              obtain ⟨v, hvR, hvX⟩ := hXsep R ⟨hRW.1, isChain_deleteEdge_of_notMem hRW.2 hxR⟩
                hRhead hRlast
              exact hRX v hvR hvX
            obtain ⟨R₁, w₁, R₁', hRsplit1, hw₁, hR₁⟩ := exists_first_mem_split ({x, y} : Finset V) hRhit
            obtain ⟨R₂', w₂, R₂, hRsplit2, hw₂, hR₂⟩ := exists_last_mem_split ({x, y} : Finset V) hRhit
            have hW1_ch : (R₁ ++ [w₁]).IsChain G'.Adj := by
              have hch : (R₁ ++ [w₁]).IsChain G.Adj := by
                have heq : R = (R₁ ++ [w₁]) ++ R₁' := by simpa [List.append_assoc] using hRsplit1
                rw [heq] at hRW
                exact hRW.2.left_of_append
              exact isChain_deleteEdge_of_notMem_pair_snoc hch
                (fun h => hR₁ x h (by simp)) (fun h => hR₁ y h (by simp))
            have hW1_ne : R₁ ++ [w₁] ≠ [] := by simp
            have hW1_head : (R₁ ++ [w₁]).head hW1_ne ∈ A := by
              cases R₁ with
              | nil => simp only [List.nil_append] at hRsplit1; simpa [hRsplit1] using hRhead
              | cons a t => simp only [List.cons_append] at hRsplit1; simpa [hRsplit1] using hRhead
            have hW1_X : ∀ v ∈ R₁ ++ [w₁], v ∉ X := by
              intro v hv
              apply hRX v
              rw [hRsplit1]
              rw [List.mem_append, List.mem_singleton] at hv
              rcases hv with h | rfl
              · exact List.mem_append_left _ h
              · exact List.mem_append_right _ List.mem_cons_self
            have hW2_ch : (w₂ :: R₂).IsChain G'.Adj := by
              have hch : (w₂ :: R₂).IsChain G.Adj := by
                rw [hRsplit2] at hRW
                exact hRW.2.right_of_append
              have hrev : (R₂.reverse ++ [w₂]).IsChain G.Adj := by
                simpa [List.reverse_cons] using isChain_reverse_adj hch
              have hrev' : (R₂.reverse ++ [w₂]).IsChain G'.Adj :=
                isChain_deleteEdge_of_notMem_pair_snoc hrev
                  (fun h => hR₂ x (List.mem_reverse.mp h) (by simp))
                  (fun h => hR₂ y (List.mem_reverse.mp h) (by simp))
              simpa [List.reverse_append] using isChain_reverse_adj hrev'
            have hW2_ne : w₂ :: R₂ ≠ [] := by simp
            have hW2_last : (w₂ :: R₂).getLast hW2_ne ∈ B := by
              have h1 : R.getLast hRW.1 = (w₂ :: R₂).getLast hW2_ne := by
                simp [hRsplit2]
              rwa [← h1]
            have hW2_X : ∀ v ∈ w₂ :: R₂, v ∉ X := fun v hv =>
              hRX v (by rw [hRsplit2]; exact List.mem_append_right R₂' hv)
            have hw12 : w₁ ≠ w₂ := by
              intro heq
              subst heq
              have hgl := isWalkList_glue ⟨hW1_ne, hW1_ch⟩ ⟨hW2_ne, hW2_ch⟩ (by simp)
              have hgl_head : ((R₁ ++ [w₁]).dropLast ++ w₁ :: R₂).head hgl.1 ∈ A := by
                rw [head_dropLast_append hW1_ne hW2_ne (by simp)]
                exact hW1_head
              have hgl_last : ((R₁ ++ [w₁]).dropLast ++ w₁ :: R₂).getLast hgl.1 ∈ B := by
                rw [List.getLast_append_of_ne_nil hgl.1 hW2_ne]; exact hW2_last
              obtain ⟨v, hv, hvX⟩ := hXsep _ hgl hgl_head hgl_last
              rcases List.mem_append.mp hv with h1 | h2
              · exact hW1_X v (List.dropLast_subset _ h1) hvX
              · exact hW2_X v h2 hvX
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
            rcases hw₁ with hw₁x | hw₁y <;> rcases hw₂ with hw₂x | hw₂y
            · exact (hw12 (hw₁x.trans hw₂x.symm)).elim
            · subst w₁; subst w₂
              exact menger_step_oriented hxy hXcard hxX hyX hsep hXsep
                ⟨R₁ ++ [x], ⟨hW1_ne, hW1_ch⟩, hW1_head, List.getLast_concat, hW1_X⟩
                ⟨y :: R₂, ⟨hW2_ne, hW2_ch⟩, rfl, hW2_last, hW2_X⟩
                (fun A' B' hS => ih _ hG'card G' A' B' k rfl hS)
            · subst w₁; subst w₂
              have hG'sym : G.deleteEdges {s(y, x)} = G' := by simp [G', Sym2.eq_swap]
              exact menger_step_oriented hxy.symm hXcard hyX hxX hsep
                (by rwa [hG'sym])
                ⟨R₁ ++ [y], ⟨hW1_ne, by rwa [hG'sym]⟩, hW1_head, List.getLast_concat, hW1_X⟩
                ⟨x :: R₂, ⟨hW2_ne, by rwa [hG'sym]⟩, rfl, hW2_last, hW2_X⟩
                (fun A' B' hS => by
                  rw [hG'sym] at hS ⊢
                  exact ih _ hG'card G' A' B' k rfl hS)
            · exact (hw12 (hw₁y.trans hw₂y.symm)).elim

private structure FourFan {V : Type*} (G : SimpleGraph V) (C : Finset V) (x : V) where
  Q : Fin 4 → List V
  isPath : ∀ i, IsPathList G (Q i)
  notMem_x : ∀ i, x ∉ Q i
  adj_head : ∀ i, G.Adj x ((Q i).head (isPath i).1.1)
  last_mem : ∀ i, (Q i).getLast (isPath i).1.1 ∈ C
  dropLast_disj : ∀ i v, v ∈ (Q i).dropLast → v ∉ C
  disjoint : ∀ i j, i ≠ j → List.Disjoint (Q i) (Q j)

private lemma isChain_deleteIncidenceSet_notMem {V : Type*} {G : SimpleGraph V} {x : V} :
    ∀ {L : List V}, L.IsChain (G.deleteIncidenceSet x).Adj → 2 ≤ L.length → x ∉ L := by
  intro L
  induction L with
  | nil => intro _ h; simp at h
  | cons a t ih =>
    intro hch hlen hx
    cases t with
    | nil => simp at hlen
    | cons b t' =>
      rw [List.isChain_cons_cons, SimpleGraph.deleteIncidenceSet_adj] at hch
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hch.1.2.1 rfl
      · cases t' with
        | nil =>
          simp only [List.mem_singleton] at hxt
          exact hch.1.2.2 hxt.symm
        | cons c t'' =>
          exact ih hch.2 (by simp) hxt

private lemma exists_fourFan {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hfc : OMA.S_wp_grunbaum_nash_williams_conjecture.FourConnected G)
    (C : Finset V) (hC : 4 ≤ C.card) (x : V) (hx : x ∉ C) :
    Nonempty (FourFan G C x) := by
  set Gx := G.deleteIncidenceSet x
  set A := G.neighborFinset x
  have hsep : ∀ S : Finset V, Separates Gx A C S → 4 ≤ S.card := by
    intro S hS
    by_contra hlt
    have hS3 : S.card ≤ 3 := by omega
    set S' := S.erase x
    have hS'3 : S'.card ≤ 3 := le_trans (Finset.card_erase_le) hS3
    have hxS' : x ∉ S' := Finset.notMem_erase x S
    have hCS'_nonempty : (C \ S').Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have := Finset.card_le_card hempty
      omega
    obtain ⟨c, hc⟩ := hCS'_nonempty
    have hcC : c ∈ C := (Finset.mem_sdiff.mp hc).1
    have hcS' : c ∉ S' := (Finset.mem_sdiff.mp hc).2
    have hconn : (G.induce ((S' : Set V)ᶜ)).Connected := hfc.2 S' hS'3
    obtain ⟨w⟩ := hconn ⟨x, hxS'⟩ ⟨c, hcS'⟩
    let p := w.toPath
    let L : List V := p.1.support.map Subtype.val
    have hL_nodup : L.Nodup := p.2.support_nodup.map Subtype.val_injective
    have hL_chain : L.IsChain G.Adj := by
      have hch := p.1.isChain_adj_support
      exact List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) hch
    have hL_head : L.head? = some x := by
      rw [show L = p.1.support.map Subtype.val from rfl, List.head?_map,
        List.head?_eq_some_head p.1.support_ne_nil]
      simp [SimpleGraph.Walk.head_support]
    have hL_last : L.getLast? = some c := by
      rw [show L = p.1.support.map Subtype.val from rfl, List.getLast?_map,
        List.getLast?_eq_some_getLast p.1.support_ne_nil]
      simp [SimpleGraph.Walk.getLast_support]
    have hxc : x ≠ c := fun h => hx (h ▸ hcC)
    have hL_mem_S' : ∀ v ∈ L, v ∉ S' := by
      intro v hv
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := List.mem_map.mp hv
      exact hu
    cases hL : L with
    | nil => simp [hL] at hL_head
    | cons x₀ t =>
      simp only [hL, List.head?_cons, Option.some.injEq] at hL_head
      subst hL_head
      cases t with
      | nil =>
        simp only [hL, List.getLast?_singleton, Option.some.injEq] at hL_last
        exact hxc hL_last
      | cons a rest =>
        rw [hL, List.nodup_cons] at hL_nodup
        rw [hL, List.isChain_cons_cons] at hL_chain
        have hxa : G.Adj x₀ a := hL_chain.1
        have htail_ne : a :: rest ≠ [] := by simp
        have htail_notx : x₀ ∉ a :: rest := hL_nodup.1
        have htail_chGx : (a :: rest).IsChain Gx.Adj := by
          have hch : (a :: rest).IsChain G.Adj := hL_chain.2
          have haux : ∀ l : List V, l.IsChain G.Adj → x₀ ∉ l → l.IsChain Gx.Adj := by
            intro l
            induction l with
            | nil => intro _ _; exact List.IsChain.nil
            | cons u r ihr =>
              intro hl hxu
              cases r with
              | nil => exact List.IsChain.singleton u
              | cons v r' =>
                rw [List.isChain_cons_cons] at hl ⊢
                refine ⟨?_, ihr hl.2 (fun h => hxu (List.mem_cons_of_mem u h))⟩
                rw [SimpleGraph.deleteIncidenceSet_adj]
                exact ⟨hl.1, fun h => hxu (h ▸ List.mem_cons_self),
                  fun h => hxu (List.mem_cons_of_mem u (h ▸ List.mem_cons_self))⟩
          exact haux (a :: rest) hch htail_notx
        have htail_head : (a :: rest).head htail_ne ∈ A := by
          simpa [A, SimpleGraph.mem_neighborFinset] using hxa
        have htail_last : (a :: rest).getLast htail_ne ∈ C := by
          have h1 : (x₀ :: a :: rest).getLast? = (a :: rest).getLast? := by
            simp [List.getLast?_cons_cons]
          rw [hL, h1, List.getLast?_eq_some_getLast htail_ne, Option.some.injEq] at hL_last
          rw [hL_last]; exact hcC
        obtain ⟨v, hvmem, hvS⟩ := hS (a :: rest) ⟨htail_ne, htail_chGx⟩ htail_head htail_last
        have hv_ne_x : v ≠ x₀ := fun h => htail_notx (h ▸ hvmem)
        have hvS' : v ∈ S' := Finset.mem_erase.mpr ⟨hv_ne_x, hvS⟩
        exact hL_mem_S' v (by rw [hL]; exact List.mem_cons_of_mem x₀ hvmem) hvS'
  obtain ⟨P, hP_ab, hP_disj⟩ := menger_vertex Gx.edgeSet.ncard Gx A C 4 rfl hsep
  have hP_hit : ∀ i : Fin 4, ∃ v ∈ P i, v ∈ C := fun i =>
    ⟨(P i).getLast (hP_ab i).1.1.1, List.getLast_mem _, ((hP_ab i).2 _).2⟩
  choose L₁ z L₂ hsplit hz hL₁ using fun i => exists_first_mem_split C (hP_hit i)
  let Q : Fin 4 → List V := fun i => L₁ i ++ [z i]
  have hQ_sub_P : ∀ i v, v ∈ Q i → v ∈ P i := by
    intro i v hv
    rw [hsplit i]
    rw [show Q i = L₁ i ++ [z i] from rfl, List.mem_append, List.mem_singleton] at hv
    rcases hv with h | rfl
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ List.mem_cons_self
  have hQ_ne : ∀ i, Q i ≠ [] := fun i => by simp [Q]
  have hQ_path : ∀ i, IsPathList G (Q i) := by
    intro i
    have hPeq : P i = Q i ++ L₂ i := by simpa [Q, List.append_assoc] using hsplit i
    have hchGx : (Q i).IsChain Gx.Adj := by
      have hch := (hP_ab i).1.1.2
      rw [hPeq] at hch
      exact hch.left_of_append
    have hnodup : (Q i).Nodup := by
      have hnd := (hP_ab i).1.2
      rw [hPeq] at hnd
      exact (List.nodup_append.mp hnd).1
    exact ⟨⟨hQ_ne i, isChain_mono (SimpleGraph.deleteIncidenceSet_le G x) hchGx⟩, hnodup⟩
  have hP_notx : ∀ i, x ∉ P i := by
    intro i hxP
    by_cases hlen : 2 ≤ (P i).length
    · exact isChain_deleteIncidenceSet_notMem (hP_ab i).1.1.2 hlen hxP
    · cases hPi : P i with
      | nil => exact (hP_ab i).1.1.1 hPi
      | cons a t =>
        cases t with
        | nil =>
          have haA : a ∈ A := by
            have := ((hP_ab i).2 (hP_ab i).1.1.1).1
            simpa [hPi] using this
          rw [hPi, List.mem_singleton] at hxP
          subst hxP
          exact G.loopless.irrefl x (by simp [A, SimpleGraph.mem_neighborFinset] at haA)
        | cons b t' => simp [hPi] at hlen
  refine ⟨⟨Q, hQ_path, fun i hxQ => hP_notx i (hQ_sub_P i x hxQ), ?_, ?_, ?_, ?_⟩⟩
  · intro i
    have hhead : (Q i).head (hQ_path i).1.1 = (P i).head (hP_ab i).1.1.1 := by
      have hPeq : P i = Q i ++ L₂ i := by simpa [Q, List.append_assoc] using hsplit i
      have h1 : (Q i ++ L₂ i).head (by simp [hQ_ne i]) = (Q i).head (hQ_ne i) :=
        List.head_append_of_ne_nil (hQ_ne i)
      simpa [hPeq] using h1.symm
    rw [hhead]
    have ha := ((hP_ab i).2 (hP_ab i).1.1.1).1
    simpa [A, SimpleGraph.mem_neighborFinset] using ha
  · intro i
    simp only [Q, List.getLast_concat]
    exact hz i
  · intro i v hv
    simp only [Q, List.dropLast_concat] at hv
    exact hL₁ i v hv
  · intro i j hij v hvi hvj
    exact hP_disj i j hij (hQ_sub_P i v hvi) (hQ_sub_P j v hvj)

/-! ### Section 6: Chvátal–Erdős Theorem for 4-Connected Graphs (`α(G) ≤ 4`) -/

private lemma fourConnected_minDegree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hfc : OMA.S_wp_grunbaum_nash_williams_conjecture.FourConnected G) (v : V) :
    4 ≤ G.degree v := by
  by_contra hlt
  set S := G.neighborFinset v
  have hS3 : S.card ≤ 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  have hvS : v ∉ S := by
    simp [S, SimpleGraph.mem_neighborFinset]
  have hex_w : ∃ w : V, w ∉ insert v S := by
    by_contra hno
    push Not at hno
    have huniv : Finset.univ ⊆ insert v S := fun w _ => hno w
    have hcard := Finset.card_le_card huniv
    rw [Finset.card_univ, Finset.card_insert_of_notMem hvS] at hcard
    have := hfc.1
    omega
  obtain ⟨w, hw⟩ := hex_w
  have hvw : v ≠ w := fun h => hw (h ▸ Finset.mem_insert_self v S)
  have hwS : w ∉ S := fun h => hw (Finset.mem_insert_of_mem h)
  have hconn := hfc.2 S hS3
  obtain ⟨p⟩ := hconn ⟨v, hvS⟩ ⟨w, hwS⟩
  cases p with
  | nil => exact hvw rfl
  | @cons _ u _ hadj _ =>
    exact u.2 (by simpa [S, SimpleGraph.mem_neighborFinset] using hadj)

private lemma exists_isCycleList_length_ge_five {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hfc : OMA.S_wp_grunbaum_nash_williams_conjecture.FourConnected G) :
    ∃ C : List V, IsCycleList G C ∧ 5 ≤ C.length := by
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by have := hfc.1; omega)
  let P : ℕ → Prop := fun m => ∃ L : List V, IsPathList G L ∧ L.length = m
  have hP1 : P 1 := ⟨[Classical.arbitrary V], ⟨⟨by simp, List.IsChain.singleton _⟩, List.nodup_singleton _⟩, rfl⟩
  set m := Nat.findGreatest P (Fintype.card V)
  have hPm : P m := Nat.findGreatest_spec (m := 1) (by have := hfc.1; omega) hP1
  have hm_ge1 : 1 ≤ m := Nat.le_findGreatest (by have := hfc.1; omega) hP1
  have hmax : ∀ L : List V, IsPathList G L → L.length ≤ m := by
    intro L hL
    have hle : L.length ≤ Fintype.card V := by
      have hcard := Finset.card_le_univ L.toFinset
      rwa [List.toFinset_card_of_nodup hL.2] at hcard
    exact Nat.le_findGreatest hle ⟨L, hL, rfl⟩
  obtain ⟨L, hL, hLlen⟩ := hPm
  set v := L.getLast hL.1.1
  have hnb_in_L : ∀ w ∈ G.neighborFinset v, w ∈ L := by
    intro w hw
    by_contra hwL
    have hadj : G.Adj v w := by simpa [SimpleGraph.mem_neighborFinset] using hw
    have hL' : IsPathList G (L ++ [w]) := by
      refine ⟨isWalkList_append_of_adj hL.1 ⟨by simp, List.IsChain.singleton w⟩ hadj, ?_⟩
      rw [List.nodup_append]
      exact ⟨hL.2, List.nodup_singleton w, fun a ha b hb hab =>
        hwL (by rw [List.mem_singleton.mp hb] at hab; rwa [← hab])⟩
    have := hmax (L ++ [w]) hL'
    simp only [List.length_append, List.length_singleton, hLlen] at this
    omega
  let I : Finset (Fin m) :=
    Finset.univ.filter fun i => G.Adj (L[i.val]'(by omega)) v
  have hI_card : I.card = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (i : Fin m) _ => L[i.val]'(by omega)) ?_ ?_ ?_
    · intro i hi
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simpa [SimpleGraph.mem_neighborFinset] using hi.symm
    · intro i₁ _ i₂ _ heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hL.2).mp heq)
    · intro w hw
      have hwL := hnb_in_L w hw
      obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem hwL
      refine ⟨⟨k, by omega⟩, ?_, hLk⟩
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hLk]
      exact (by simpa [SimpleGraph.mem_neighborFinset] using hw : G.Adj v w).symm
  have hI_ge4 : 4 ≤ I.card := by
    rw [hI_card]; exact fourConnected_minDegree hfc v
  have hI_nonempty : I.Nonempty := Finset.card_pos.mp (by omega)
  set i₀ := I.min' hI_nonempty
  have hi₀_mem : i₀ ∈ I := Finset.min'_mem I hI_nonempty
  have hi₀_adj : G.Adj (L[i₀.val]'(by omega)) v := by
    have := hi₀_mem
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hI_le_range : I.card ≤ (m - 1) - i₀.val := by
    have hcard_ico : (Finset.Ico i₀.val (m - 1)).card = (m - 1) - i₀.val := Nat.card_Ico _ _
    rw [← hcard_ico]
    refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
    · intro i hi
      have hmin : i₀ ≤ i := Finset.min'_le I i hi
      have hadj_i : G.Adj (L[i.val]'(by omega)) v := by
        have hi' : i ∈ I := hi
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
        exact hi'
      have hi_ne_last : i.val ≠ m - 1 := by
        intro hlast
        have hEq : L[i.val]'(by omega) = v := by
          simp only [v, List.getLast_eq_getElem]
          congr 1; omega
        rw [hEq] at hadj_i
        exact G.loopless.irrefl v hadj_i
      exact Finset.mem_Ico.mpr ⟨hmin, by omega⟩
    · intro i₁ _ i₂ _ heq
      exact Fin.ext heq
  have hlen5 : 5 ≤ m - i₀.val := by omega
  let C : List V := L.drop i₀.val
  have hClen : C.length = m - i₀.val := by simp [C, hLlen]
  have hCne : C ≠ [] := by intro h; simp [h] at hClen; omega
  refine ⟨C, ⟨by omega, hL.2.sublist (List.drop_sublist _ _), hL.1.2.drop i₀.val, fun hne => ?_⟩, by omega⟩
  have hhead : C.head hne = L[i₀.val]'(by omega) := by
    simp [C, List.head_drop]
  have hlast : C.getLast hne = v := by
    simp [C, v, List.getLast_drop]
  rw [hhead, hlast]
  exact hi₀_adj.symm

private lemma cycle_no_adj_x_succ {V : Type*} {G : SimpleGraph V}
    {C : List V} (hC : IsCycleList G C)
    (hmax : ∀ C' : List V, IsCycleList G C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C)
    {Q : List V} (hQ : IsPathList G Q) (hxQ : x ∉ Q)
    (hadj_head : G.Adj x (Q.head hQ.1.1))
    {u w : V} {rest : List V} (hCeq : C = u :: w :: rest)
    (hQlast : Q.getLast hQ.1.1 = u)
    (hQdl : ∀ v ∈ Q.dropLast, v ∉ C)
    (hadj_xw : G.Adj x w) : False := by
  have hrest_ne : w :: rest ≠ [] := by simp
  have hQrev : IsPathList G Q.reverse := isPathList_reverse hQ
  have hCch : (u :: w :: rest).IsChain G.Adj := hCeq ▸ hC.2.2.1
  have hrest_ch : (w :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hCch).2
  have hCnd : (u :: w :: rest).Nodup := hCeq ▸ hC.2.1
  have hu_not_wr : u ∉ w :: rest := (List.nodup_cons.mp hCnd).1
  have hwr_nd : (w :: rest).Nodup := (List.nodup_cons.mp hCnd).2
  have hQrev_disj_wr : List.Disjoint Q.reverse (w :: rest) := by
    intro v hv1 hv2
    have hvQ : v ∈ Q := List.mem_reverse.mp hv1
    have hvC : v ∈ C := by rw [hCeq]; exact List.mem_cons_of_mem u hv2
    have hvu : v ≠ u := fun h => hu_not_wr (h ▸ hv2)
    have hsplit := (List.dropLast_append_getLast hQ.1.1).symm
    rw [hsplit, List.mem_append, List.mem_singleton, hQlast] at hvQ
    rcases hvQ with hvdl | rfl
    · exact hQdl v hvdl hvC
    · exact hvu rfl
  let C' : List V := Q.reverse ++ x :: w :: rest
  have hC'_ne : C' ≠ [] := by simp [C', hQrev.1.1]
  have hC'_len : C.length < C'.length := by
    have hQpos : 1 ≤ Q.length := List.length_pos_of_ne_nil hQ.1.1
    simp only [C', hCeq, List.length_append, List.length_reverse, List.length_cons]
    omega
  have hC'_nd : C'.Nodup := by
    rw [show C' = Q.reverse ++ x :: w :: rest from rfl, List.nodup_append]
    refine ⟨hQrev.2, List.nodup_cons.mpr ⟨fun hxwr => hxC (by rw [hCeq]; exact List.mem_cons_of_mem u hxwr), hwr_nd⟩, ?_⟩
    intro a ha b hb hab
    subst hab
    rcases List.mem_cons.mp hb with rfl | hwr
    · exact hxQ (List.mem_reverse.mp ha)
    · exact hQrev_disj_wr ha hwr
  have hC'_ch : C'.IsChain G.Adj := by
    have htail_ch : (x :: w :: rest).IsChain G.Adj := List.IsChain.cons_cons hadj_xw hrest_ch
    refine isChain_append_of_adj hQrev.1.2 htail_ch hQrev.1.1 (by simp) ?_
    rw [List.getLast_reverse, List.head_cons]
    exact hadj_head.symm
  have hC'_wrap : ∀ h : C' ≠ [], G.Adj (C'.getLast h) (C'.head h) := by
    intro h
    have hlast : C'.getLast h = C.getLast (by rw [hCeq]; simp) := by
      have h1 : C'.getLast h = (x :: w :: rest).getLast (by simp) :=
        List.getLast_append_of_ne_nil _ (by simp)
      have h2 : (x :: w :: rest).getLast (by simp) = (w :: rest).getLast hrest_ne :=
        List.getLast_cons hrest_ne
      have h3 : (u :: w :: rest).getLast (by simp) = (w :: rest).getLast hrest_ne :=
        List.getLast_cons hrest_ne
      rw [h1, h2, ← h3]
      simp [hCeq]
    have hhead : C'.head h = C.head (by rw [hCeq]; simp) := by
      rw [show C'.head h = Q.reverse.head hQrev.1.1 from List.head_append_of_ne_nil hQrev.1.1,
        List.head_reverse, hQlast]
      simp [hCeq]
    rw [hlast, hhead]
    exact hC.2.2.2 _
  have hC'_cyc : IsCycleList G C' := ⟨by have := hC.1; omega, hC'_nd, hC'_ch, hC'_wrap⟩
  have := hmax C' hC'_cyc
  omega

private lemma cycle_no_consec_endpoints {V : Type*} {G : SimpleGraph V}
    {C : List V} (hC : IsCycleList G C)
    (hmax : ∀ C' : List V, IsCycleList G C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C)
    {Q₁ Q₂ : List V} (hQ₁ : IsPathList G Q₁) (hQ₂ : IsPathList G Q₂)
    (hxQ₁ : x ∉ Q₁) (hxQ₂ : x ∉ Q₂) (hQ₁₂ : List.Disjoint Q₁ Q₂)
    (hadj₁ : G.Adj x (Q₁.head hQ₁.1.1)) (hadj₂ : G.Adj x (Q₂.head hQ₂.1.1))
    {u₁ u₂ : V} {rest : List V} (hCeq : C = u₁ :: u₂ :: rest)
    (hlast₁ : Q₁.getLast hQ₁.1.1 = u₁) (hlast₂ : Q₂.getLast hQ₂.1.1 = u₂)
    (hdl₁ : ∀ v ∈ Q₁.dropLast, v ∉ C) (hdl₂ : ∀ v ∈ Q₂.dropLast, v ∉ C) : False := by
  have hrest_ne : rest ≠ [] := by
    intro hnil
    have hlen := hC.1
    rw [hCeq, hnil] at hlen
    simp at hlen
  have hQ₁rev : IsPathList G Q₁.reverse := isPathList_reverse hQ₁
  have hCch : (u₁ :: u₂ :: rest).IsChain G.Adj := hCeq ▸ hC.2.2.1
  have hCnd : (u₁ :: u₂ :: rest).Nodup := hCeq ▸ hC.2.1
  have hu₁_not : u₁ ∉ u₂ :: rest := (List.nodup_cons.mp hCnd).1
  have hu₂_not : u₂ ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hCnd).2).1
  have hrest_nd : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hCnd).2).2
  have hrest_ch : rest.IsChain G.Adj := (List.isChain_cons_cons.mp hCch).2.tail
  have hadj_u₂_rest : G.Adj u₂ (rest.head hrest_ne) := by
    have h2 : (u₂ :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hCch).2
    cases rest with
    | nil => exact (hrest_ne rfl).elim
    | cons r t => exact (List.isChain_cons_cons.mp h2).1
  have hdisj_Q₁_rest : List.Disjoint Q₁.reverse rest := by
    intro v hv1 hv2
    have hvQ : v ∈ Q₁ := List.mem_reverse.mp hv1
    have hvC : v ∈ C := by rw [hCeq]; exact List.mem_cons_of_mem u₁ (List.mem_cons_of_mem u₂ hv2)
    have hvu : v ≠ u₁ := fun h => hu₁_not (List.mem_cons_of_mem u₂ (h ▸ hv2))
    have hsplit := (List.dropLast_append_getLast hQ₁.1.1).symm
    rw [hsplit, List.mem_append, List.mem_singleton, hlast₁] at hvQ
    rcases hvQ with hvdl | rfl
    · exact hdl₁ v hvdl hvC
    · exact hvu rfl
  have hdisj_Q₂_rest : List.Disjoint Q₂ rest := by
    intro v hvQ hv2
    have hvC : v ∈ C := by rw [hCeq]; exact List.mem_cons_of_mem u₁ (List.mem_cons_of_mem u₂ hv2)
    have hvu : v ≠ u₂ := fun h => hu₂_not (h ▸ hv2)
    have hsplit := (List.dropLast_append_getLast hQ₂.1.1).symm
    rw [hsplit, List.mem_append, List.mem_singleton, hlast₂] at hvQ
    rcases hvQ with hvdl | rfl
    · exact hdl₂ v hvdl hvC
    · exact hvu rfl
  let C' : List V := Q₁.reverse ++ x :: (Q₂ ++ rest)
  have hC'_len : C.length < C'.length := by
    have h1 : 1 ≤ Q₁.length := List.length_pos_of_ne_nil hQ₁.1.1
    have h2 : 1 ≤ Q₂.length := List.length_pos_of_ne_nil hQ₂.1.1
    simp only [C', hCeq, List.length_append, List.length_reverse, List.length_cons]
    omega
  have hQ₂rest_nd : (Q₂ ++ rest).Nodup :=
    List.nodup_append.mpr ⟨hQ₂.2, hrest_nd, fun a ha b hb hab => hdisj_Q₂_rest ha (hab ▸ hb)⟩
  have hx_not_Q₂rest : x ∉ Q₂ ++ rest := by
    intro hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hxQ₂ h1
    · exact hxC (by rw [hCeq]; exact List.mem_cons_of_mem u₁ (List.mem_cons_of_mem u₂ h2))
  have hC'_nd : C'.Nodup := by
    rw [show C' = Q₁.reverse ++ x :: (Q₂ ++ rest) from rfl, List.nodup_append]
    refine ⟨hQ₁rev.2, List.nodup_cons.mpr ⟨hx_not_Q₂rest, hQ₂rest_nd⟩, ?_⟩
    intro a ha b hb hab
    subst hab
    rcases List.mem_cons.mp hb with rfl | hqr
    · exact hxQ₁ (List.mem_reverse.mp ha)
    · rcases List.mem_append.mp hqr with hq2 | hr
      · exact hQ₁₂ (List.mem_reverse.mp ha) hq2
      · exact hdisj_Q₁_rest ha hr
  have hQ₂rest_ch : (Q₂ ++ rest).IsChain G.Adj :=
    isChain_append_of_adj hQ₂.1.2 hrest_ch hQ₂.1.1 hrest_ne (by rw [hlast₂]; exact hadj_u₂_rest)
  have hC'_ch : C'.IsChain G.Adj := by
    have htail_ch : (x :: (Q₂ ++ rest)).IsChain G.Adj :=
      List.IsChain.cons_of_ne_nil (by simp [hQ₂.1.1]) hQ₂rest_ch
        (by rw [List.head_append_of_ne_nil hQ₂.1.1]; exact hadj₂)
    refine isChain_append_of_adj hQ₁rev.1.2 htail_ch hQ₁rev.1.1 (by simp) ?_
    rw [List.getLast_reverse, List.head_cons]
    exact hadj₁.symm
  have hC'_wrap : ∀ h : C' ≠ [], G.Adj (C'.getLast h) (C'.head h) := by
    intro h
    have hlast : C'.getLast h = C.getLast (by rw [hCeq]; simp) := by
      have h1 : C'.getLast h = (x :: (Q₂ ++ rest)).getLast (by simp) :=
        List.getLast_append_of_ne_nil _ (by simp)
      have h2 : (x :: (Q₂ ++ rest)).getLast (by simp) = (Q₂ ++ rest).getLast (by simp [hrest_ne]) :=
        List.getLast_cons (by simp [hrest_ne])
      have h3 : (Q₂ ++ rest).getLast (by simp [hrest_ne]) = rest.getLast hrest_ne :=
        List.getLast_append_of_ne_nil _ hrest_ne
      have h4 : (u₁ :: u₂ :: rest).getLast (by simp) = rest.getLast hrest_ne := by
        rw [List.getLast_cons (by simp), List.getLast_cons hrest_ne]
      rw [h1, h2, h3, ← h4]
      simp [hCeq]
    have hhead : C'.head h = C.head (by rw [hCeq]; simp) := by
      rw [show C'.head h = Q₁.reverse.head hQ₁rev.1.1 from List.head_append_of_ne_nil hQ₁rev.1.1,
        List.head_reverse, hlast₁]
      simp [hCeq]
    rw [hlast, hhead]
    exact hC.2.2.2 _
  have hC'_cyc : IsCycleList G C' := ⟨by have := hC.1; omega, hC'_nd, hC'_ch, hC'_wrap⟩
  have := hmax C' hC'_cyc
  omega

private lemma cycle_no_adj_succs {V : Type*} {G : SimpleGraph V}
    {C : List V} (hC : IsCycleList G C)
    (hmax : ∀ C' : List V, IsCycleList G C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C)
    {Q₁ Q₂ : List V} (hQ₁ : IsPathList G Q₁) (hQ₂ : IsPathList G Q₂)
    (hxQ₁ : x ∉ Q₁) (hxQ₂ : x ∉ Q₂) (hQ₁₂ : List.Disjoint Q₁ Q₂)
    (hadj₁ : G.Adj x (Q₁.head hQ₁.1.1)) (hadj₂ : G.Adj x (Q₂.head hQ₂.1.1))
    {u₁ u₂ : V} {A B : List V} (hAne : A ≠ []) (hBne : B ≠ [])
    (hCeq : C = (u₁ :: A) ++ (u₂ :: B))
    (hlast₁ : Q₁.getLast hQ₁.1.1 = u₁) (hlast₂ : Q₂.getLast hQ₂.1.1 = u₂)
    (hdl₁ : ∀ v ∈ Q₁.dropLast, v ∉ C) (hdl₂ : ∀ v ∈ Q₂.dropLast, v ∉ C)
    (hadj_ww : G.Adj (A.head hAne) (B.head hBne)) : False := by
  have hQ₁rev : IsPathList G Q₁.reverse := isPathList_reverse hQ₁
  have hCnd : ((u₁ :: A) ++ (u₂ :: B)).Nodup := hCeq ▸ hC.2.1
  have hCch : ((u₁ :: A) ++ (u₂ :: B)).IsChain G.Adj := hCeq ▸ hC.2.2.1
  have h1nd : (u₁ :: A).Nodup := (List.nodup_append.mp hCnd).1
  have h2nd : (u₂ :: B).Nodup := (List.nodup_append.mp hCnd).2.1
  have h12disj : ∀ a ∈ u₁ :: A, ∀ b ∈ u₂ :: B, a ≠ b := (List.nodup_append.mp hCnd).2.2
  have hAnd : A.Nodup := (List.nodup_cons.mp h1nd).2
  have hBnd : B.Nodup := (List.nodup_cons.mp h2nd).2
  have hu₁_notA : u₁ ∉ A := (List.nodup_cons.mp h1nd).1
  have hu₂_notB : u₂ ∉ B := (List.nodup_cons.mp h2nd).1
  have hAch : A.IsChain G.Adj := hCch.left_of_append.tail
  have hBch : B.IsChain G.Adj := hCch.right_of_append.tail
  have hadj_Alast_u₂ : G.Adj (A.getLast hAne) u₂ := by
    have hrel := hCch.rel_getLast_head_of_append (by simp : u₁ :: A ≠ []) (by simp : u₂ :: B ≠ [])
    simpa [List.getLast_cons hAne] using hrel
  have hQ₁_disj_AB : ∀ v ∈ Q₁.reverse, v ∉ A.reverse ++ B := by
    intro v hv1 hvAB
    have hvQ : v ∈ Q₁ := List.mem_reverse.mp hv1
    have hv_not_u₁ : v ≠ u₁ := by
      intro hvu
      subst hvu
      rcases List.mem_append.mp hvAB with hA | hB
      · exact hu₁_notA (List.mem_reverse.mp hA)
      · exact h12disj v List.mem_cons_self v (List.mem_cons_of_mem u₂ hB) rfl
    have hvC : v ∈ C := by
      rw [hCeq]
      rcases List.mem_append.mp hvAB with hA | hB
      · exact List.mem_append_left _ (List.mem_cons_of_mem u₁ (List.mem_reverse.mp hA))
      · exact List.mem_append_right _ (List.mem_cons_of_mem u₂ hB)
    have hsplit := (List.dropLast_append_getLast hQ₁.1.1).symm
    rw [hsplit, List.mem_append, List.mem_singleton, hlast₁] at hvQ
    rcases hvQ with hvdl | rfl
    · exact hdl₁ v hvdl hvC
    · exact hv_not_u₁ rfl
  have hQ₂_disj_AB : ∀ v ∈ Q₂, v ∉ A.reverse ++ B := by
    intro v hvQ hvAB
    have hv_not_u₂ : v ≠ u₂ := by
      intro hvu
      subst hvu
      rcases List.mem_append.mp hvAB with hA | hB
      · exact h12disj v (List.mem_cons_of_mem u₁ (List.mem_reverse.mp hA)) v List.mem_cons_self rfl
      · exact hu₂_notB hB
    have hvC : v ∈ C := by
      rw [hCeq]
      rcases List.mem_append.mp hvAB with hA | hB
      · exact List.mem_append_left _ (List.mem_cons_of_mem u₁ (List.mem_reverse.mp hA))
      · exact List.mem_append_right _ (List.mem_cons_of_mem u₂ hB)
    have hsplit := (List.dropLast_append_getLast hQ₂.1.1).symm
    rw [hsplit, List.mem_append, List.mem_singleton, hlast₂] at hvQ
    rcases hvQ with hvdl | rfl
    · exact hdl₂ v hvdl hvC
    · exact hv_not_u₂ rfl
  have hAB_nd : (A.reverse ++ B).Nodup := by
    rw [List.nodup_append]
    refine ⟨by simpa using hAnd, hBnd, fun a ha b hb hab => ?_⟩
    exact h12disj a (List.mem_cons_of_mem u₁ (List.mem_reverse.mp ha)) b (List.mem_cons_of_mem u₂ hb) hab
  have hAB_ch : (A.reverse ++ B).IsChain G.Adj := by
    refine isChain_append_of_adj (isChain_reverse_adj hAch) hBch (by simp [hAne]) hBne ?_
    rw [List.getLast_reverse]
    exact hadj_ww
  let C' : List V := Q₁.reverse ++ x :: (Q₂ ++ (A.reverse ++ B))
  have hC'_len : C.length < C'.length := by
    have h1 : 1 ≤ Q₁.length := List.length_pos_of_ne_nil hQ₁.1.1
    have h2 : 1 ≤ Q₂.length := List.length_pos_of_ne_nil hQ₂.1.1
    simp only [C', hCeq, List.length_append, List.length_reverse, List.length_cons]
    omega
  have hQ₂AB_nd : (Q₂ ++ (A.reverse ++ B)).Nodup :=
    List.nodup_append.mpr ⟨hQ₂.2, hAB_nd, fun a ha b hb hab => hQ₂_disj_AB a ha (hab ▸ hb)⟩
  have hx_not_Q₂AB : x ∉ Q₂ ++ (A.reverse ++ B) := by
    intro hx
    rcases List.mem_append.mp hx with hq2 | hAB
    · exact hxQ₂ hq2
    · apply hxC
      rw [hCeq]
      rcases List.mem_append.mp hAB with hA | hB
      · exact List.mem_append_left _ (List.mem_cons_of_mem u₁ (List.mem_reverse.mp hA))
      · exact List.mem_append_right _ (List.mem_cons_of_mem u₂ hB)
  have hC'_nd : C'.Nodup := by
    rw [show C' = Q₁.reverse ++ x :: (Q₂ ++ (A.reverse ++ B)) from rfl, List.nodup_append]
    refine ⟨hQ₁rev.2, List.nodup_cons.mpr ⟨hx_not_Q₂AB, hQ₂AB_nd⟩, ?_⟩
    intro a ha b hb hab
    subst hab
    rcases List.mem_cons.mp hb with rfl | hrest
    · exact hxQ₁ (List.mem_reverse.mp ha)
    · rcases List.mem_append.mp hrest with hq2 | hAB
      · exact hQ₁₂ (List.mem_reverse.mp ha) hq2
      · exact hQ₁_disj_AB a ha hAB
  have hQ₂AB_ch : (Q₂ ++ (A.reverse ++ B)).IsChain G.Adj := by
    refine isChain_append_of_adj hQ₂.1.2 hAB_ch hQ₂.1.1 (by simp [hAne]) ?_
    rw [hlast₂, List.head_append_of_ne_nil (by simp [hAne]), List.head_reverse]
    exact hadj_Alast_u₂.symm
  have hC'_ch : C'.IsChain G.Adj := by
    have htail_ch : (x :: (Q₂ ++ (A.reverse ++ B))).IsChain G.Adj :=
      List.IsChain.cons_of_ne_nil (by simp [hQ₂.1.1]) hQ₂AB_ch
        (by rw [List.head_append_of_ne_nil hQ₂.1.1]; exact hadj₂)
    refine isChain_append_of_adj hQ₁rev.1.2 htail_ch hQ₁rev.1.1 (by simp) ?_
    rw [List.getLast_reverse, List.head_cons]
    exact hadj₁.symm
  have hC'_wrap : ∀ h : C' ≠ [], G.Adj (C'.getLast h) (C'.head h) := by
    intro h
    have hlast : C'.getLast h = C.getLast (by rw [hCeq]; simp) := by
      have h1 : C'.getLast h = (x :: (Q₂ ++ (A.reverse ++ B))).getLast (by simp) :=
        List.getLast_append_of_ne_nil _ (by simp)
      have h2 : (x :: (Q₂ ++ (A.reverse ++ B))).getLast (by simp) =
          (Q₂ ++ (A.reverse ++ B)).getLast (by simp [hBne]) :=
        List.getLast_cons (by simp [hBne])
      have h3 : (Q₂ ++ (A.reverse ++ B)).getLast (by simp [hBne]) =
          (A.reverse ++ B).getLast (by simp [hBne]) :=
        List.getLast_append_of_ne_nil _ (by simp [hBne])
      have h4 : (A.reverse ++ B).getLast (by simp [hBne]) = B.getLast hBne :=
        List.getLast_append_of_ne_nil _ hBne
      have h5 : ((u₁ :: A) ++ (u₂ :: B)).getLast (by simp) = B.getLast hBne := by
        rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_cons hBne]
      rw [h1, h2, h3, h4, ← h5]
      simp [hCeq]
    have hhead : C'.head h = C.head (by rw [hCeq]; simp) := by
      rw [show C'.head h = Q₁.reverse.head hQ₁rev.1.1 from List.head_append_of_ne_nil hQ₁rev.1.1,
        List.head_reverse, hlast₁]
      simp [hCeq]
    rw [hlast, hhead]
    exact hC.2.2.2 _
  have hC'_cyc : IsCycleList G C' := ⟨by have := hC.1; omega, hC'_nd, hC'_ch, hC'_wrap⟩
  have := hmax C' hC'_cyc
  omega

private lemma chvatal_erdos_fourConnected {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hfc : OMA.S_wp_grunbaum_nash_williams_conjecture.FourConnected G)
    (hind : G.IndepSetFree 5) :
    G.IsHamiltonian := by
  let P : ℕ → Prop := fun m => ∃ C : List V, IsCycleList G C ∧ C.length = m
  obtain ⟨C₀, hC₀, hC₀len⟩ := exists_isCycleList_length_ge_five hfc
  have hC₀_le : C₀.length ≤ Fintype.card V := by
    have h := Finset.card_le_univ C₀.toFinset
    rwa [List.toFinset_card_of_nodup hC₀.2.1] at h
  set M := Nat.findGreatest P (Fintype.card V)
  have hPM : P M := Nat.findGreatest_spec hC₀_le ⟨C₀, hC₀, rfl⟩
  have hM_ge5 : 5 ≤ M := le_trans hC₀len (Nat.le_findGreatest hC₀_le ⟨C₀, hC₀, rfl⟩)
  have hM_le : M ≤ Fintype.card V := Nat.findGreatest_le _
  have hmax : ∀ C' : List V, IsCycleList G C' → C'.length ≤ M := by
    intro C' hC'
    have hle : C'.length ≤ Fintype.card V := by
      have h := Finset.card_le_univ C'.toFinset
      rwa [List.toFinset_card_of_nodup hC'.2.1] at h
    exact Nat.le_findGreatest hle ⟨C', hC', rfl⟩
  obtain ⟨C, hC, hClen⟩ := hPM
  by_cases hfull : M = Fintype.card V
  · exact isHamiltonian_of_isCycleList hC (hClen.trans hfull)
  · exfalso
    have hCcard : C.toFinset.card = M := by
      rw [List.toFinset_card_of_nodup hC.2.1, hClen]
    have hex_x : ∃ x : V, x ∉ C.toFinset := by
      by_contra hno
      push Not at hno
      have h := Finset.card_le_card (show Finset.univ ⊆ C.toFinset from fun v _ => hno v)
      rw [Finset.card_univ, hCcard] at h
      omega
    obtain ⟨x, hx⟩ := hex_x
    have hxC : x ∉ C := by simpa using hx
    obtain ⟨fan⟩ := exists_fourFan hfc C.toFinset (by omega) x hx
    let u : Fin 4 → V := fun i => (fan.Q i).getLast (fan.isPath i).1.1
    have hu_mem : ∀ i, u i ∈ C := fun i => List.mem_toFinset.mp (fan.last_mem i)
    have hu_inj : Function.Injective u := by
      intro i j hij
      by_contra hne
      have h1 : u i ∈ fan.Q i := List.getLast_mem _
      have h2 : u i ∈ fan.Q j := by
        rw [hij]; exact List.getLast_mem _
      exact fan.disjoint i j hne h1 h2
    have hidx_ex : ∀ i : Fin 4, ∃ p : Fin M, C[p.val]'(by omega) = u i := by
      intro i
      obtain ⟨k, hk, hCk⟩ := List.getElem_of_mem (hu_mem i)
      exact ⟨⟨k, by omega⟩, hCk⟩
    choose p hp using hidx_ex
    have hmod_lt : ∀ n : ℕ, n % M < C.length := fun n => by
      rw [hClen]; exact Nat.mod_lt n (by omega)
    let w : Fin 4 → V := fun i => C[((p i).val + 1) % M]'(hmod_lt _)
    have hw_mem : ∀ i, w i ∈ C := fun i => List.getElem_mem _
    have hp_inj : Function.Injective p := by
      intro i j hij
      apply hu_inj
      rw [← hp i, ← hp j, hij]
    have hw_inj : Function.Injective w := by
      intro i j hij
      have hmod := (List.Nodup.getElem_inj_iff hC.2.1).mp hij
      apply hp_inj
      apply Fin.ext
      by_cases hi : (p i).val + 1 < M <;> by_cases hj : (p j).val + 1 < M
      · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod; omega
      · have hj' : (p j).val = M - 1 := by omega
        rw [Nat.mod_eq_of_lt hi, hj', show M - 1 + 1 = M by omega, Nat.mod_self] at hmod
        omega
      · have hi' : (p i).val = M - 1 := by omega
        rw [Nat.mod_eq_of_lt hj, hi', show M - 1 + 1 = M by omega, Nat.mod_self] at hmod
        omega
      · omega
    have hrot : ∀ i : Fin 4, ∃ rest : List V,
        let Cᵢ := u i :: w i :: rest
        IsCycleList G Cᵢ ∧ Cᵢ.length = M ∧ (∀ v, v ∈ Cᵢ ↔ v ∈ C) ∧
          ∀ (k : ℕ) (hk : k < Cᵢ.length), Cᵢ[k]'hk = C[((p i).val + k) % M]'(hmod_lt _) := by
      intro i
      let A := C.take (p i).val
      let B := C.drop (p i).val
      have hAB : A ++ B = C := List.take_append_drop _ _
      have hB_head : B = u i :: C.drop ((p i).val + 1) := by
        have hdrop := List.drop_eq_getElem_cons (l := C) (i := (p i).val) (by omega)
        simpa [B, hp i] using hdrop
      let Cᵢ := u i :: (C.drop ((p i).val + 1) ++ A)
      have hCᵢ_eq_BA : Cᵢ = B ++ A := by simp [Cᵢ, hB_head]
      have hCᵢ_cyc : IsCycleList G Cᵢ := by
        have h1 : IsCycleList G (A ++ u i :: C.drop ((p i).val + 1)) := by
          rwa [← hB_head, hAB]
        exact isCycleList_rotate h1
      have hCᵢ_perm : Cᵢ.Perm C := by
        have h1 : (A ++ u i :: C.drop ((p i).val + 1)) = C := by rwa [← hB_head]
        rw [← h1]
        simpa [Cᵢ, List.cons_append] using List.perm_append_comm (l₁ := u i :: C.drop ((p i).val + 1)) (l₂ := A)
      have hCᵢ_len : Cᵢ.length = M := hCᵢ_perm.length_eq.trans hClen
      have hCᵢ_get : ∀ (k : ℕ) (hk : k < Cᵢ.length),
          Cᵢ[k]'hk = C[((p i).val + k) % M]'(hmod_lt _) := by
        intro k hk
        have hBlen : B.length = M - (p i).val := by simp [B, hClen]
        have hAlen : A.length = (p i).val := by
          have : (p i).val ≤ C.length := by omega
          simp [A, this]
        by_cases hkB : k < B.length
        · have hget : (B ++ A)[k]'(by simpa [← hCᵢ_eq_BA] using hk) = B[k]'hkB :=
            List.getElem_append_left hkB
          have h1 : Cᵢ[k]'hk = B[k]'hkB := by
            simpa [hCᵢ_eq_BA] using hget
          rw [h1]
          simp only [B, List.getElem_drop]
          congr 1
          rw [Nat.mod_eq_of_lt (by omega)]
        · have hkA : k - B.length < A.length := by omega
          have hget : (B ++ A)[k]'(by simpa [← hCᵢ_eq_BA] using hk) = A[k - B.length]'hkA :=
            List.getElem_append_right (Nat.le_of_not_lt hkB)
          have h1 : Cᵢ[k]'hk = A[k - B.length]'hkA := by
            simpa [hCᵢ_eq_BA] using hget
          rw [h1]
          simp only [A, List.getElem_take]
          congr 1
          have hmod : ((p i).val + k) % M = k - (M - (p i).val) := by
            have hadd : (p i).val + k = M + (k - (M - (p i).val)) := by omega
            rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hBlen, hmod]
      have htail_ne : C.drop ((p i).val + 1) ++ A ≠ [] := by
        intro hnil
        have : Cᵢ.length = 1 := by simp [Cᵢ, hnil]
        omega
      have htail_head : (C.drop ((p i).val + 1) ++ A).head htail_ne = w i := by
        by_cases hlt : (p i).val + 1 < M
        · have hne_drop : C.drop ((p i).val + 1) ≠ [] := by
            simp [List.drop_eq_nil_iff]; omega
          rw [List.head_append_of_ne_nil hne_drop, List.head_drop]
          simp [w, Nat.mod_eq_of_lt hlt]
        · have hpi_last : (p i).val = M - 1 := by omega
          have hdrop_nil : C.drop ((p i).val + 1) = [] := by
            rw [List.drop_eq_nil_iff]; omega
          have hA_ne : A ≠ [] := by
            intro hnil; simp [hdrop_nil, hnil] at htail_ne
          have hheadA : A.head hA_ne = C[0]'(by omega) := by
            rw [List.head_eq_getElem_zero]
            simp [A]
          have hmod0 : ((p i).val + 1) % M = 0 := by
            rw [hpi_last, show M - 1 + 1 = M by omega, Nat.mod_self]
          simp only [hdrop_nil, List.nil_append, hheadA, w, hmod0]
      cases htail : C.drop ((p i).val + 1) ++ A with
      | nil => exact (htail_ne htail).elim
      | cons w₀ rest =>
        simp only [htail, List.head_cons] at htail_head
        subst htail_head
        refine ⟨rest, ?_, ?_, ?_, ?_⟩
        · simpa [Cᵢ, htail] using hCᵢ_cyc
        · simpa [Cᵢ, htail] using hCᵢ_len
        · intro v
          simpa [Cᵢ, htail] using hCᵢ_perm.mem_iff
        · intro k hk
          simpa [Cᵢ, htail] using hCᵢ_get k (by simpa [Cᵢ, htail] using hk)
    have hno_xw : ∀ i : Fin 4, ¬ G.Adj x (w i) := by
      intro i hadj
      obtain ⟨rest, hCᵢ, hCᵢ_len, hCᵢ_mem, _⟩ := hrot i
      exact cycle_no_adj_x_succ hCᵢ (fun C' hC' => hCᵢ_len.symm ▸ hmax C' hC')
        (fun h => hxC ((hCᵢ_mem x).mp h))
        (fan.isPath i) (fan.notMem_x i) (fan.adj_head i) rfl rfl
        (fun v hv hvCᵢ => fan.dropLast_disj i v hv (List.mem_toFinset.mpr ((hCᵢ_mem v).mp hvCᵢ)))
        hadj
    have hno_consec : ∀ i j : Fin 4, i ≠ j → u j ≠ w i := by
      intro i j hij heq
      obtain ⟨rest, hCᵢ, hCᵢ_len, hCᵢ_mem, _⟩ := hrot i
      have hCeq : u i :: w i :: rest = u i :: u j :: rest := by rw [heq]
      exact cycle_no_consec_endpoints hCᵢ (fun C' hC' => hCᵢ_len.symm ▸ hmax C' hC')
        (fun h => hxC ((hCᵢ_mem x).mp h))
        (fan.isPath i) (fan.isPath j) (fan.notMem_x i) (fan.notMem_x j) (fan.disjoint i j hij)
        (fan.adj_head i) (fan.adj_head j) hCeq rfl rfl
        (fun v hv hvCᵢ => fan.dropLast_disj i v hv (List.mem_toFinset.mpr ((hCᵢ_mem v).mp hvCᵢ)))
        (fun v hv hvCᵢ => fan.dropLast_disj j v hv (List.mem_toFinset.mpr ((hCᵢ_mem v).mp hvCᵢ)))
    have hno_ww : ∀ i j : Fin 4, i ≠ j → ¬ G.Adj (w i) (w j) := by
      intro i j hij hadj
      obtain ⟨rest, hCᵢ, hCᵢ_len, hCᵢ_mem, hCᵢ_get⟩ := hrot i
      have huj_in : u j ∈ u i :: w i :: rest := (hCᵢ_mem (u j)).mpr (hu_mem j)
      have huj_ne_ui : u j ≠ u i := fun h => hij (hu_inj h.symm)
      have huj_ne_wi : u j ≠ w i := hno_consec i j hij
      have huj_rest : u j ∈ rest := by
        rcases List.mem_cons.mp huj_in with h1 | h2
        · exact (huj_ne_ui h1).elim
        · rcases List.mem_cons.mp h2 with h3 | h4
          · exact (huj_ne_wi h3).elim
          · exact h4
      obtain ⟨M₁, B, hrest_eq⟩ := List.append_of_mem huj_rest
      have hCeq : u i :: w i :: rest = (u i :: w i :: M₁) ++ (u j :: B) := by
        simp [hrest_eq]
      have hBne : B ≠ [] := by
        intro hBnil
        have hrot_j : IsCycleList G (u j :: u i :: w i :: M₁) := by
          have h1 : IsCycleList G ((u i :: w i :: M₁) ++ u j :: []) := by
            rwa [← hBnil, ← hCeq]
          simpa [List.cons_append] using isCycleList_rotate h1
        have hrot_j_len : (u j :: u i :: w i :: M₁).length = M := by
          have h1 : ((u i :: w i :: M₁) ++ [u j]).length = M := by
            rw [← hBnil, ← hCeq]; exact hCᵢ_len
          simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
          omega
        have hrot_j_mem : ∀ v, v ∈ u j :: u i :: w i :: M₁ ↔ v ∈ C := by
          intro v
          rw [← hCᵢ_mem v, hCeq, hBnil]
          simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
          tauto
        exact cycle_no_consec_endpoints hrot_j (fun C' hC' => hrot_j_len.symm ▸ hmax C' hC')
          (fun h => hxC ((hrot_j_mem x).mp h))
          (fan.isPath j) (fan.isPath i) (fan.notMem_x j) (fan.notMem_x i) (fan.disjoint j i hij.symm)
          (fan.adj_head j) (fan.adj_head i) rfl rfl rfl
          (fun v hv hvR => fan.dropLast_disj j v hv (List.mem_toFinset.mpr ((hrot_j_mem v).mp hvR)))
          (fun v hv hvR => fan.dropLast_disj i v hv (List.mem_toFinset.mpr ((hrot_j_mem v).mp hvR)))
      have hBhead_eq_wj : B.head hBne = w j := by
        let k := (u i :: w i :: M₁).length
        have hlen_split : k + 1 + B.length = (u i :: w i :: rest).length := by
          have := congrArg List.length hCeq
          simp only [k, List.length_append, List.length_cons] at this ⊢
          omega
        have hBpos : 1 ≤ B.length := List.length_pos_of_ne_nil hBne
        have hk_lt : k < (u i :: w i :: rest).length := by omega
        have hk1_lt : k + 1 < (u i :: w i :: rest).length := by omega
        have hget_k : (u i :: w i :: rest)[k]'hk_lt = u j := by
          have h1 : ((u i :: w i :: M₁) ++ (u j :: B))[k]'(by rwa [← hCeq]) = u j := by
            rw [List.getElem_append_right (le_refl k)]
            simp [k]
          simpa [hCeq] using h1
        have hget_k1 : (u i :: w i :: rest)[k + 1]'hk1_lt = B.head hBne := by
          have h1 : ((u i :: w i :: M₁) ++ (u j :: B))[k + 1]'(by rwa [← hCeq]) = B.head hBne := by
            rw [List.getElem_append_right (by omega)]
            have hsub : k + 1 - (u i :: w i :: M₁).length = 1 := by omega
            simp only [hsub, List.getElem_cons_succ]
            exact (List.head_eq_getElem_zero hBne).symm
          simpa [hCeq] using h1
        have hmod_eq : ((p i).val + k) % M = (p j).val := by
          have h1 : C[((p i).val + k) % M]'(hmod_lt _) = C[(p j).val]'(by omega) := by
            rw [← hCᵢ_get k hk_lt, hget_k, hp j]
          exact (List.Nodup.getElem_inj_iff hC.2.1).mp h1
        rw [← hget_k1, hCᵢ_get (k + 1) hk1_lt]
        simp only [w]
        congr 1
        rw [← Nat.add_assoc, Nat.add_mod, hmod_eq, Nat.mod_eq_of_lt (by omega : 1 < M)]
      exact cycle_no_adj_succs hCᵢ (fun C' hC' => hCᵢ_len.symm ▸ hmax C' hC')
        (fun h => hxC ((hCᵢ_mem x).mp h))
        (fan.isPath i) (fan.isPath j) (fan.notMem_x i) (fan.notMem_x j) (fan.disjoint i j hij)
        (fan.adj_head i) (fan.adj_head j) (by simp) hBne hCeq rfl rfl
        (fun v hv hvCᵢ => fan.dropLast_disj i v hv (List.mem_toFinset.mpr ((hCᵢ_mem v).mp hvCᵢ)))
        (fun v hv hvCᵢ => fan.dropLast_disj j v hv (List.mem_toFinset.mpr ((hCᵢ_mem v).mp hvCᵢ)))
        (by simpa [hBhead_eq_wj] using hadj)
    let S : Finset V := insert x (Finset.univ.image w)
    have hx_not_img : x ∉ Finset.univ.image w := by
      intro hximg
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hximg
      exact hxC (hi ▸ hw_mem i)
    have hS_card : S.card = 5 := by
      rw [Finset.card_insert_of_notMem hx_not_img, Finset.card_image_of_injective _ hw_inj,
        Finset.card_univ, Fintype.card_fin]
    have hS_indep : G.IsIndepSet (S : Set V) := by
      intro a ha b hb hab hadj
      simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range] at ha hb
      rcases ha with rfl | ⟨i, rfl⟩ <;> rcases hb with rfl | ⟨j, rfl⟩
      · exact hab rfl
      · exact hno_xw j hadj
      · exact hno_xw i hadj.symm
      · exact hno_ww i j (fun h => hab (h ▸ rfl)) hadj
    exact hind S ⟨hS_indep, hS_card⟩

end GrunbaumNashWilliamsH1

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R1.H1 := by
  intro V G _ _ _ hfc hcase
  rcases hcase with hOre | hIndep | hGrid | hBip
  · exact GrunbaumNashWilliamsH1.ore_isHamiltonian G (by have := hfc.1; omega) hOre
  · exact GrunbaumNashWilliamsH1.chvatal_erdos_fourConnected hfc hIndep
  · obtain ⟨a, b, ha, hb, e, hadj⟩ := hGrid
    exact GrunbaumNashWilliamsH1.toroidal_grid_isHamiltonian G a b ha hb e hadj
  · obtain ⟨A, hcard, hadj⟩ := hBip
    exact GrunbaumNashWilliamsH1.complete_bipartite_isHamiltonian G hfc.1 A hcard hadj

