import OMAStatements.S_arxiv_2412_03863
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for Nagel's conjecture on frequent elements in union-closed families

We build reusable union-closed family infrastructure (grand union membership,
empty-set insertion, disjoint restriction, quotient/projection by set difference,
the singleton rule, and the small-family bound `|F| ≤ 2^(k-1) + 1`) and reduce
Nagel's conjecture (`OMA.S_arxiv_2412_03863.main`) to families containing `∅`
with `|F| > 2^(k-1) + 1`, split into two hypotheses:

* `H1`: all `k ≥ 3` (resolved by Das and Wu via Knill's hitting-set bound and
  the entropic method).
* `H2`: the remaining low-rank cases `k = 1` (Frankl's Union-Closed Sets
  Conjecture) and `k = 2`.
-/

namespace OMA.R_arxiv_2412_03863_R1

/-- Any nonempty finite union of members of a union-closed family belongs to the family. -/
lemma biUnion_mem_of_unionClosed {α : Type*} [DecidableEq α]
    {F : Finset (Finset ℕ)} (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    {s : Finset α} (hs : s.Nonempty) {f : α → Finset ℕ} (hf : ∀ i ∈ s, f i ∈ F) :
    s.biUnion f ∈ F := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rw [Finset.biUnion_insert]
    by_cases ht : t.Nonempty
    · exact huc _ (hf a (Finset.mem_insert_self a t)) _
        (ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.biUnion_empty, Finset.union_empty]
      exact hf a (Finset.mem_insert_self a t)

/-- The grand union of a nonempty union-closed family belongs to the family. -/
lemma grand_union_mem {F : Finset (Finset ℕ)}
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hne : F.Nonempty) :
    F.biUnion id ∈ F :=
  biUnion_mem_of_unionClosed huc hne (fun _ hA => hA)

/-- An element lies in the ground set iff its frequency in `F` is positive. -/
lemma mem_biUnion_iff_freq_pos (F : Finset (Finset ℕ)) (x : ℕ) :
    x ∈ F.biUnion id ↔ 0 < (F.filter (fun A => x ∈ A)).card := by
  rw [Finset.card_pos]
  simp [Finset.Nonempty]

/-- The frequency of any element is at most the cardinality of the family. -/
lemma freq_le_card (F : Finset (Finset ℕ)) (x : ℕ) :
    (F.filter (fun A => x ∈ A)).card ≤ F.card :=
  Finset.card_filter_le F (fun A => x ∈ A)

/-- Inserting `∅` preserves union-closure. -/
lemma insert_empty_unionClosed {F : Finset (Finset ℕ)}
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∀ A ∈ insert ∅ F, ∀ B ∈ insert ∅ F, A ∪ B ∈ insert ∅ F := by
  intro A hA B hB
  rcases Finset.mem_insert.mp hA with rfl | hA'
  · simpa using hB
  · rcases Finset.mem_insert.mp hB with rfl | hB'
    · simpa using Finset.mem_insert_of_mem hA'
    · exact Finset.mem_insert_of_mem (huc A hA' B hB')

/-- Inserting `∅` does not change the ground set. -/
lemma insert_empty_biUnion (F : Finset (Finset ℕ)) :
    (insert ∅ F).biUnion id = F.biUnion id := by
  ext x
  simp

/-- Inserting `∅` does not change the frequency of any element. -/
lemma insert_empty_filter_mem (F : Finset (Finset ℕ)) (x : ℕ) :
    (insert ∅ F).filter (fun A => x ∈ A) = F.filter (fun A => x ∈ A) := by
  ext A
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hA, hx⟩
    · exact absurd hx (Finset.notMem_empty x)
    · exact ⟨hA, hx⟩
  · rintro ⟨hA, hx⟩
    exact ⟨Or.inr hA, hx⟩

/-- Restricting a union-closed family to sets disjoint from `S` preserves union-closure. -/
lemma filter_disjoint_unionClosed {F : Finset (Finset ℕ)}
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (S : Finset ℕ) :
    ∀ A ∈ F.filter (fun A => Disjoint A S),
      ∀ B ∈ F.filter (fun A => Disjoint A S),
        A ∪ B ∈ F.filter (fun A => Disjoint A S) := by
  intro A hA B hB
  rw [Finset.mem_filter] at hA hB ⊢
  exact ⟨huc A hA.1 B hB.1, Finset.disjoint_union_left.mpr ⟨hA.2, hB.2⟩⟩

/-- Projecting a union-closed family by removing `B` preserves union-closure. -/
lemma image_sdiff_unionClosed {F : Finset (Finset ℕ)}
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (B : Finset ℕ) :
    ∀ X ∈ F.image (fun A => A \ B), ∀ Y ∈ F.image (fun A => A \ B),
      X ∪ Y ∈ F.image (fun A => A \ B) := by
  intro X hX Y hY
  rcases Finset.mem_image.mp hX with ⟨A₁, hA₁, rfl⟩
  rcases Finset.mem_image.mp hY with ⟨A₂, hA₂, rfl⟩
  refine Finset.mem_image.mpr ⟨A₁ ∪ A₂, huc A₁ hA₁ A₂ hA₂, ?_⟩
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- The ground set of the projection `A ↦ A \ B` is `U(F) \ B`. -/
lemma image_sdiff_biUnion (F : Finset (Finset ℕ)) (B : Finset ℕ) :
    (F.image (fun A => A \ B)).biUnion id = F.biUnion id \ B := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_sdiff]
  constructor
  · rintro ⟨S, ⟨A, hA, rfl⟩, hx⟩
    rw [Finset.mem_sdiff] at hx
    exact ⟨⟨A, hA, hx.1⟩, hx.2⟩
  · rintro ⟨⟨A, hA, hxA⟩, hxB⟩
    exact ⟨A \ B, ⟨A, hA, rfl⟩, Finset.mem_sdiff.mpr ⟨hxA, hxB⟩⟩

/-- Singleton rule: if `{x} ∈ F`, then `x` belongs to at least half the sets of `F`. -/
lemma singleton_freq {F : Finset (Finset ℕ)}
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) {x : ℕ} (hx : ({x} : Finset ℕ) ∈ F) :
    F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
  have hinj : (F.filter (fun A => x ∉ A)).card ≤ (F.filter (fun A => x ∈ A)).card := by
    refine Finset.card_le_card_of_injOn (fun A => A ∪ {x}) ?_ ?_
    · intro A hA
      rw [Finset.mem_coe, Finset.mem_filter] at hA ⊢
      exact ⟨huc A hA.1 {x} hx, Finset.mem_union_right A (Finset.mem_singleton_self x)⟩
    · intro A hA B hB hAB
      rw [Finset.mem_coe, Finset.mem_filter] at hA hB
      have h1 : (A ∪ {x}).erase x = A := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hyx, hyA | rfl⟩
          · exact hyA
          · exact absurd rfl hyx
        · intro hyA
          exact ⟨fun h => hA.2 (h ▸ hyA), Or.inl hyA⟩
      have h2 : (B ∪ {x}).erase x = B := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hyx, hyB | rfl⟩
          · exact hyB
          · exact absurd rfl hyx
        · intro hyB
          exact ⟨fun h => hB.2 (h ▸ hyB), Or.inl hyB⟩
      have h := congrArg (fun S => S.erase x) hAB
      rwa [h1, h2] at h
  omega

/-- Immediate small-family case: when `|F| ≤ 2^(k-1) + 1`, every element of the ground set
satisfies Nagel's frequency bound, so any `k`-subset of the ground set witnesses the conclusion. -/
lemma exists_frequent_of_card_le {k : ℕ} {F : Finset (Finset ℕ)}
    (hcard : F.card ≤ 2 ^ (k - 1) + 1) (hU : k ≤ (F.biUnion id).card) :
    ∃ S : Finset ℕ, S ⊆ F.biUnion id ∧ S.card = k ∧
      ∀ x ∈ S, F.card ≤ (2 ^ (k - 1) + 1) * (F.filter (fun A => x ∈ A)).card := by
  obtain ⟨S, hSU, hSk⟩ := Finset.exists_subset_card_eq hU
  refine ⟨S, hSU, hSk, fun x hxS => ?_⟩
  have hpos : 0 < (F.filter (fun A => x ∈ A)).card :=
    (mem_biUnion_iff_freq_pos F x).mp (hSU hxS)
  calc
    F.card ≤ 2 ^ (k - 1) + 1 := hcard
    _ = (2 ^ (k - 1) + 1) * 1 := (Nat.mul_one _).symm
    _ ≤ (2 ^ (k - 1) + 1) * (F.filter (fun A => x ∈ A)).card :=
      Nat.mul_le_mul_left _ hpos

/-- Hypothesis H1: Nagel's conjecture for all `k ≥ 3` on union-closed families containing `∅`
with strictly more than `2^(k-1) + 1` members (Das and Wu). -/
def H1 : Prop :=
  ∀ (k : ℕ) (F : Finset (Finset ℕ)), 3 ≤ k →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∅ ∈ F →
    2 ^ (k - 1) + 1 < F.card →
    k ≤ (F.biUnion id).card →
    ∃ S : Finset ℕ, S ⊆ F.biUnion id ∧ S.card = k ∧
      ∀ x ∈ S, F.card ≤ (2 ^ (k - 1) + 1) * (F.filter (fun A => x ∈ A)).card

/-- Hypothesis H2: Nagel's conjecture for `k = 1` (Frankl's Union-Closed Sets Conjecture) and
`k = 2` on union-closed families containing `∅` with strictly more than `2^(k-1) + 1` members. -/
def H2 : Prop :=
  ∀ (k : ℕ) (F : Finset (Finset ℕ)), (k = 1 ∨ k = 2) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∅ ∈ F →
    2 ^ (k - 1) + 1 < F.card →
    k ≤ (F.biUnion id).card →
    ∃ S : Finset ℕ, S ⊆ F.biUnion id ∧ S.card = k ∧
      ∀ x ∈ S, F.card ≤ (2 ^ (k - 1) + 1) * (F.filter (fun A => x ∈ A)).card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2412_03863.main := by
  intro h1 h2 k F hk huc hU
  let F₀ : Finset (Finset ℕ) := insert ∅ F
  have huc₀ : ∀ A ∈ F₀, ∀ B ∈ F₀, A ∪ B ∈ F₀ := insert_empty_unionClosed huc
  have hempty₀ : (∅ : Finset ℕ) ∈ F₀ := Finset.mem_insert_self ∅ F
  have hU₀ : k ≤ (F₀.biUnion id).card := by
    rwa [insert_empty_biUnion]
  suffices h : ∃ S : Finset ℕ, S ⊆ F₀.biUnion id ∧ S.card = k ∧
      ∀ x ∈ S, F₀.card ≤ (2 ^ (k - 1) + 1) * (F₀.filter (fun A => x ∈ A)).card by
    obtain ⟨S, hSU, hSk, hfreq⟩ := h
    refine ⟨S, ?_, hSk, fun x hxS => ?_⟩
    · rwa [insert_empty_biUnion] at hSU
    · have hle : F.card ≤ F₀.card := Finset.card_le_card (Finset.subset_insert ∅ F)
      have hfx := hfreq x hxS
      rw [insert_empty_filter_mem] at hfx
      exact le_trans hle hfx
  by_cases hcard : F₀.card ≤ 2 ^ (k - 1) + 1
  · exact exists_frequent_of_card_le hcard hU₀
  · have hcard' : 2 ^ (k - 1) + 1 < F₀.card := Nat.lt_of_not_ge hcard
    by_cases hk3 : 3 ≤ k
    · exact h1 k F₀ hk3 huc₀ hempty₀ hcard' hU₀
    · have hk12 : k = 1 ∨ k = 2 := by omega
      exact h2 k F₀ hk12 huc₀ hempty₀ hcard' hU₀

end OMA.R_arxiv_2412_03863_R1
