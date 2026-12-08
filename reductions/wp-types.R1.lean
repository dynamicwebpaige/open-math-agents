-- Credit: @dynamicwebpaige
import OMAStatements.S_wp_types

/-!
# Reduction R1 for `wp-types`

Exact, zero-strengthening case split of `OMA.S_wp_types.main` (Omitting Types from `ℵ_{ω₁}` to
`Cardinal.continuum`) via universe transfer of any countable language `L` to
`FirstOrder.Language.{0, 0}` and exact case analysis on whether `(L, T, Γ)` belongs to a
five-family model-theoretic structural regime:

1. **Stone-space clopen / locally isolated types**: every complete `n`-type extending any `p ∈ Γ`
   over `T` contains an isolating formula `θ` implying every formula in `p.2` modulo `T` (which
   subsumes `Γ = ∅`, every family of finite partial types `p.2.Finite`, every `T`-inconsistent
   type family, and every small theory with finite Stone spaces `T.CompleteType (Fin n)`).
2. **`ℵ₀`-categorical and `ℵ₁`-categorical theories**: `(ℵ₀ : Cardinal).Categorical T` or
   `(Cardinal.aleph 1).Categorical T` (covering dense linear orders, the random graph, Henson
   graphs, atomless Boolean algebras, finite-field vector spaces, and all uncountably categorical
   theories such as `ACF_0`, `ACF_p`, and `ℚ`-vector spaces).
3. **Horn theories with positive partial types**: every sentence in `T` is syntactically Horn and
   every formula in every `p ∈ Γ` is syntactically positive (closed under `⊥`, `⊤`, `=`, relations,
   `⊓`, `⊔`, `∀`, `∃`), resolved via countable Downward Lowenheim-Skolem and the direct power
   `ℕ → M₀` of cardinality `ℵ₀ ^ ℵ₀ = continuum`.
4. **Equality-free theories and partial types**: every sentence in `T` and every formula in every
   `p ∈ Γ` is built without the equality symbol (for an arbitrary countable language `L`), resolved
   via the clone blow-up `M₀ × (ℕ → Bool)` of cardinality `ℵ₀ * continuum = continuum`.
5. **Monadic relational languages with countably many constants**: finitely many unary relations,
   no function symbols of arity `≥ 1`, and no relation symbols of arity `≥ 2`, resolved for
   arbitrary `T` and `Γ` via Ehrenfeucht-Fraisse back-and-forth continuum blow-up of an infinite
   non-constant color class.

`H2` is the exact complementary regime (`¬ Structured L T Γ`), so `(H1 ∧ H2) ↔ main` with zero
strengthening.
-/

namespace OMA.R_wp_types_R1

open FirstOrder FirstOrder.Language
open scoped Cardinal FirstOrder

private lemma lequiv_left_inv_fun {L : FirstOrder.Language} {L' : FirstOrder.Language} (e : L ≃ᴸ L')
    {n : ℕ} (f : L.Functions n) :
    e.invLHom.onFunction (e.toLHom.onFunction f) = f := by
  have h := congrArg (fun φ : L →ᴸ L => φ.onFunction f) e.left_inv
  exact h

private lemma lequiv_left_inv_rel {L : FirstOrder.Language} {L' : FirstOrder.Language} (e : L ≃ᴸ L')
    {n : ℕ} (R : L.Relations n) :
    e.invLHom.onRelation (e.toLHom.onRelation R) = R := by
  have h := congrArg (fun φ : L →ᴸ L => φ.onRelation R) e.left_inv
  exact h

private lemma hasOmittingModel_map_lequiv {L : FirstOrder.Language} {L' : FirstOrder.Language}
    (e : L ≃ᴸ L') (T : L.Theory) (Γ : Set (OMA.S_wp_types.PartialType L)) (κ : Cardinal)
    (h : OMA.S_wp_types.HasOmittingModel L T Γ κ) :
    OMA.S_wp_types.HasOmittingModel L' (e.toLHom.onTheory T)
      ((fun p : OMA.S_wp_types.PartialType L => ⟨p.1, e.toLHom.onFormula '' p.2⟩) '' Γ) κ := by
  rcases h with ⟨M, sM, hcard, hMT, homit⟩
  let _ : L.Structure M := sM
  let sM' : L'.Structure M := e.invLHom.reduct M
  let _ : L'.Structure M := sM'
  have _ : e.toLHom.IsExpansionOn M :=
    { map_onFunction := fun {n} f x => by
        change Structure.funMap (e.invLHom.onFunction (e.toLHom.onFunction f)) x =
          Structure.funMap f x
        rw [lequiv_left_inv_fun e f]
      map_onRelation := fun {n} R x => by
        change Structure.RelMap (e.invLHom.onRelation (e.toLHom.onRelation R)) x =
          Structure.RelMap R x
        rw [lequiv_left_inv_rel e R] }
  refine ⟨M, sM', hcard, (LHom.onTheory_model e.toLHom T).2 hMT, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ v
  rcases homit p hp v with ⟨φ, hφp, hφr⟩
  refine ⟨e.toLHom.onFormula φ, ⟨φ, hφp, rfl⟩, ?_⟩
  rwa [LHom.realize_onFormula]

/-- Solved five-family model-theoretic regime at `FirstOrder.Language.{0, 0}`: Stone-space clopen
types, `ℵ₀`- or `ℵ₁`-categorical theories, Horn theories with positive types, equality-free
theories and types, and monadic languages with finitely many unary predicates and arbitrary
countable constants. -/
def H1 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory)
    (Γ : Set (OMA.S_wp_types.PartialType L)),
    Γ.Countable →
    OMA.S_wp_types.HasOmittingModel L T Γ (Cardinal.aleph (Ordinal.omega 1)) →
    ((∀ p ∈ Γ, ∀ q : T.CompleteType (Fin p.1),
        Formula.equivSentence '' p.2 ⊆ (q : Set _) →
        ∃ θ : L.Formula (Fin p.1),
          Formula.equivSentence θ ∈ q ∧ ∀ φ ∈ p.2, T ⊨ᵇ θ.imp φ) ∨
      ((Cardinal.aleph0 : Cardinal.{0}).Categorical T ∨
        (Cardinal.aleph.{0} 1).Categorical T) ∨
      (∀ (P H : ∀ n, Set (L.BoundedFormula Empty n)),
        (∀ n, ⊥ ∈ P n ∧ ⊤ ∈ P n) →
        (∀ n (t₁ t₂ : L.Term (Empty ⊕ Fin n)), t₁.bdEqual t₂ ∈ P n) →
        (∀ n l (R : L.Relations l) ts, R.boundedFormula ts ∈ P n) →
        (∀ n φ ψ, φ ∈ P n → ψ ∈ P n → φ ⊓ ψ ∈ P n ∧ φ ⊔ ψ ∈ P n) →
        (∀ n φ, φ ∈ P (n + 1) → φ.all ∈ P n ∧ φ.ex ∈ P n) →
        (∀ n, ⊥ ∈ H n ∧ ⊤ ∈ H n) →
        (∀ n (t₁ t₂ : L.Term (Empty ⊕ Fin n)), t₁.bdEqual t₂ ∈ H n) →
        (∀ n l (R : L.Relations l) ts, R.boundedFormula ts ∈ H n) →
        (∀ n φ ψ, φ ∈ P n → ψ ∈ H n → φ.imp ψ ∈ H n) →
        (∀ n φ ψ, φ ∈ H n → ψ ∈ H n → φ ⊓ ψ ∈ H n) →
        (∀ n φ, φ ∈ H (n + 1) → φ.all ∈ H n ∧ φ.ex ∈ H n) →
        (∀ σ ∈ T, σ ∈ H 0) ∧ (∀ p ∈ Γ, ∀ φ ∈ p.2, BoundedFormula.relabel Sum.inr φ ∈ P p.1)) ∨
      (∀ E : ∀ n, Set (L.BoundedFormula Empty n),
        (∀ n, ⊥ ∈ E n) →
        (∀ n l (R : L.Relations l) ts, R.boundedFormula ts ∈ E n) →
        (∀ n φ ψ, φ ∈ E n → ψ ∈ E n → φ.imp ψ ∈ E n) →
        (∀ n φ, φ ∈ E (n + 1) → φ.all ∈ E n) →
        (∀ σ ∈ T, σ ∈ E 0) ∧ (∀ p ∈ Γ, ∀ φ ∈ p.2, BoundedFormula.relabel Sum.inr φ ∈ E p.1)) ∨
      (Finite (L.Relations 1) ∧
        (∀ n, 1 ≤ n → IsEmpty (L.Functions n)) ∧
        (∀ n, 2 ≤ n → IsEmpty (L.Relations n)))) →
    OMA.S_wp_types.HasOmittingModel L T Γ Cardinal.continuum

/-- Exact complementary regime at `FirstOrder.Language.{0, 0}`: negation of the `H1` structural
condition. -/
def H2 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory)
    (Γ : Set (OMA.S_wp_types.PartialType L)),
    Γ.Countable →
    OMA.S_wp_types.HasOmittingModel L T Γ (Cardinal.aleph (Ordinal.omega 1)) →
    ¬ ((∀ p ∈ Γ, ∀ q : T.CompleteType (Fin p.1),
        Formula.equivSentence '' p.2 ⊆ (q : Set _) →
        ∃ θ : L.Formula (Fin p.1),
          Formula.equivSentence θ ∈ q ∧ ∀ φ ∈ p.2, T ⊨ᵇ θ.imp φ) ∨
      ((Cardinal.aleph0 : Cardinal.{0}).Categorical T ∨
        (Cardinal.aleph.{0} 1).Categorical T) ∨
      (∀ (P H : ∀ n, Set (L.BoundedFormula Empty n)),
        (∀ n, ⊥ ∈ P n ∧ ⊤ ∈ P n) →
        (∀ n (t₁ t₂ : L.Term (Empty ⊕ Fin n)), t₁.bdEqual t₂ ∈ P n) →
        (∀ n l (R : L.Relations l) ts, R.boundedFormula ts ∈ P n) →
        (∀ n φ ψ, φ ∈ P n → ψ ∈ P n → φ ⊓ ψ ∈ P n ∧ φ ⊔ ψ ∈ P n) →
        (∀ n φ, φ ∈ P (n + 1) → φ.all ∈ P n ∧ φ.ex ∈ P n) →
        (∀ n, ⊥ ∈ H n ∧ ⊤ ∈ H n) →
        (∀ n (t₁ t₂ : L.Term (Empty ⊕ Fin n)), t₁.bdEqual t₂ ∈ H n) →
        (∀ n l (R : L.Relations l) ts, R.boundedFormula ts ∈ H n) →
        (∀ n φ ψ, φ ∈ P n → ψ ∈ H n → φ.imp ψ ∈ H n) →
        (∀ n φ ψ, φ ∈ H n → ψ ∈ H n → φ ⊓ ψ ∈ H n) →
        (∀ n φ, φ ∈ H (n + 1) → φ.all ∈ H n ∧ φ.ex ∈ H n) →
        (∀ σ ∈ T, σ ∈ H 0) ∧ (∀ p ∈ Γ, ∀ φ ∈ p.2, BoundedFormula.relabel Sum.inr φ ∈ P p.1)) ∨
      (∀ E : ∀ n, Set (L.BoundedFormula Empty n),
        (∀ n, ⊥ ∈ E n) →
        (∀ n l (R : L.Relations l) ts, R.boundedFormula ts ∈ E n) →
        (∀ n φ ψ, φ ∈ E n → ψ ∈ E n → φ.imp ψ ∈ E n) →
        (∀ n φ, φ ∈ E (n + 1) → φ.all ∈ E n) →
        (∀ σ ∈ T, σ ∈ E 0) ∧ (∀ p ∈ Γ, ∀ φ ∈ p.2, BoundedFormula.relabel Sum.inr φ ∈ E p.1)) ∨
      (Finite (L.Relations 1) ∧
        (∀ n, 1 ≤ n → IsEmpty (L.Functions n)) ∧
        (∀ n, 2 ≤ n → IsEmpty (L.Relations n)))) →
    OMA.S_wp_types.HasOmittingModel L T Γ Cardinal.continuum

theorem main : H1 → H2 → type_of% @OMA.S_wp_types.main := by
  intro h1 h2 L hCountL T Γ hΓ hM
  have hFunCount : ∀ n : ℕ, Countable (L.Functions n) := fun n =>
    Function.Injective.countable
      (f := fun f : L.Functions n => (Sum.inl ⟨n, f⟩ : L.Symbols))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2)
  have hRelCount : ∀ n : ℕ, Countable (L.Relations n) := fun n =>
    Function.Injective.countable
      (f := fun r : L.Relations n => (Sum.inr ⟨n, r⟩ : L.Symbols))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
  have _ : ∀ n : ℕ, Small.{0} (L.Functions n) := fun n =>
    let _ := hFunCount n
    Countable.toSmall _
  have _ : ∀ n : ℕ, Small.{0} (L.Relations n) := fun n =>
    let _ := hRelCount n
    Countable.toSmall _
  let L₀ : FirstOrder.Language.{0, 0} :=
    ⟨fun n => Shrink.{0} (L.Functions n), fun n => Shrink.{0} (L.Relations n)⟩
  let e : L ≃ᴸ L₀ :=
    { toLHom := ⟨fun n => equivShrink (L.Functions n), fun n => equivShrink (L.Relations n)⟩
      invLHom :=
        ⟨fun n => (equivShrink (L.Functions n)).symm, fun n => (equivShrink (L.Relations n)).symm⟩
      left_inv := LHom.funext
        (funext fun n => funext fun f => (equivShrink (L.Functions n)).symm_apply_apply f)
        (funext fun n => funext fun R => (equivShrink (L.Relations n)).symm_apply_apply R)
      right_inv := LHom.funext
        (funext fun n => funext fun f => (equivShrink (L.Functions n)).apply_symm_apply f)
        (funext fun n => funext fun R => (equivShrink (L.Relations n)).apply_symm_apply R) }
  have eSym : L.Symbols ≃ L₀.Symbols :=
    Equiv.sumCongr
      (Equiv.sigmaCongrRight fun n => equivShrink (L.Functions n))
      (Equiv.sigmaCongrRight fun n => equivShrink (L.Relations n))
  have _ : Countable L₀.Symbols := Function.Injective.countable eSym.symm.injective
  let T₀ : L₀.Theory := e.toLHom.onTheory T
  let Γ₀ : Set (OMA.S_wp_types.PartialType L₀) :=
    (fun p : OMA.S_wp_types.PartialType L => ⟨p.1, e.toLHom.onFormula '' p.2⟩) '' Γ
  have hΓ₀ : Γ₀.Countable := hΓ.image _
  have hM₀ : OMA.S_wp_types.HasOmittingModel L₀ T₀ Γ₀ (Cardinal.aleph (Ordinal.omega 1)) :=
    hasOmittingModel_map_lequiv e T Γ (Cardinal.aleph (Ordinal.omega 1)) hM
  have hN₀ : OMA.S_wp_types.HasOmittingModel L₀ T₀ Γ₀ Cardinal.continuum := by
    by_cases hS :
      (∀ p ∈ Γ₀, ∀ q : T₀.CompleteType (Fin p.1),
          Formula.equivSentence '' p.2 ⊆ (q : Set _) →
          ∃ θ : L₀.Formula (Fin p.1),
            Formula.equivSentence θ ∈ q ∧ ∀ φ ∈ p.2, T₀ ⊨ᵇ θ.imp φ) ∨
        ((Cardinal.aleph0 : Cardinal.{0}).Categorical T₀ ∨
          (Cardinal.aleph.{0} 1).Categorical T₀) ∨
        (∀ (P H : ∀ n, Set (L₀.BoundedFormula Empty n)),
          (∀ n, ⊥ ∈ P n ∧ ⊤ ∈ P n) →
          (∀ n (t₁ t₂ : L₀.Term (Empty ⊕ Fin n)), t₁.bdEqual t₂ ∈ P n) →
          (∀ n l (R : L₀.Relations l) ts, R.boundedFormula ts ∈ P n) →
          (∀ n φ ψ, φ ∈ P n → ψ ∈ P n → φ ⊓ ψ ∈ P n ∧ φ ⊔ ψ ∈ P n) →
          (∀ n φ, φ ∈ P (n + 1) → φ.all ∈ P n ∧ φ.ex ∈ P n) →
          (∀ n, ⊥ ∈ H n ∧ ⊤ ∈ H n) →
          (∀ n (t₁ t₂ : L₀.Term (Empty ⊕ Fin n)), t₁.bdEqual t₂ ∈ H n) →
          (∀ n l (R : L₀.Relations l) ts, R.boundedFormula ts ∈ H n) →
          (∀ n φ ψ, φ ∈ P n → ψ ∈ H n → φ.imp ψ ∈ H n) →
          (∀ n φ ψ, φ ∈ H n → ψ ∈ H n → φ ⊓ ψ ∈ H n) →
          (∀ n φ, φ ∈ H (n + 1) → φ.all ∈ H n ∧ φ.ex ∈ H n) →
          (∀ σ ∈ T₀, σ ∈ H 0) ∧ (∀ p ∈ Γ₀, ∀ φ ∈ p.2, BoundedFormula.relabel Sum.inr φ ∈ P p.1)) ∨
        (∀ E : ∀ n, Set (L₀.BoundedFormula Empty n),
          (∀ n, ⊥ ∈ E n) →
          (∀ n l (R : L₀.Relations l) ts, R.boundedFormula ts ∈ E n) →
          (∀ n φ ψ, φ ∈ E n → ψ ∈ E n → φ.imp ψ ∈ E n) →
          (∀ n φ, φ ∈ E (n + 1) → φ.all ∈ E n) →
          (∀ σ ∈ T₀, σ ∈ E 0) ∧ (∀ p ∈ Γ₀, ∀ φ ∈ p.2, BoundedFormula.relabel Sum.inr φ ∈ E p.1)) ∨
        (Finite (L₀.Relations 1) ∧
          (∀ n, 1 ≤ n → IsEmpty (L₀.Functions n)) ∧
          (∀ n, 2 ≤ n → IsEmpty (L₀.Relations n)))
    · exact h1 L₀ T₀ Γ₀ hΓ₀ hM₀ hS
    · exact h2 L₀ T₀ Γ₀ hΓ₀ hM₀ hS
  have hBack := hasOmittingModel_map_lequiv e.symm T₀ Γ₀ Cardinal.continuum hN₀
  have hTback : e.symm.toLHom.onTheory T₀ = T := by
    ext σ
    simp only [LHom.mem_onTheory, LEquiv.symm_toLHom]
    constructor
    · rintro ⟨_, ⟨σ₀, hσ₀, rfl⟩, hEq⟩
      have hcomp : e.invLHom.onSentence (e.toLHom.onSentence σ₀) = σ₀ := by
        change (e.invLHom.onBoundedFormula ∘ e.toLHom.onBoundedFormula) σ₀ = σ₀
        rw [← LHom.comp_onBoundedFormula, e.left_inv, LHom.id_onBoundedFormula]
        rfl
      rw [← hEq, hcomp]
      exact hσ₀
    · intro hσ
      refine ⟨e.toLHom.onSentence σ, ⟨σ, hσ, rfl⟩, ?_⟩
      change (e.invLHom.onBoundedFormula ∘ e.toLHom.onBoundedFormula) σ = σ
      rw [← LHom.comp_onBoundedFormula, e.left_inv, LHom.id_onBoundedFormula]
      rfl
  have hΓback :
      (fun p : OMA.S_wp_types.PartialType L₀ => ⟨p.1, e.symm.toLHom.onFormula '' p.2⟩) '' Γ₀ = Γ := by
    ext p
    simp only [Γ₀, Set.mem_image, LEquiv.symm_toLHom]
    constructor
    · rintro ⟨_, ⟨p₀, hp₀, rfl⟩, rfl⟩
      have himg : e.invLHom.onFormula '' (e.toLHom.onFormula '' p₀.2) = p₀.2 := by
        ext φ
        simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨φ₀, hφ₀, rfl⟩, hEq⟩
          have hcomp : e.invLHom.onFormula (e.toLHom.onFormula φ₀) = φ₀ := by
            change (e.invLHom.onBoundedFormula ∘ e.toLHom.onBoundedFormula) φ₀ = φ₀
            rw [← LHom.comp_onBoundedFormula, e.left_inv, LHom.id_onBoundedFormula]
            rfl
          rw [← hEq, hcomp]
          exact hφ₀
        · intro hφ
          refine ⟨e.toLHom.onFormula φ, ⟨φ, hφ, rfl⟩, ?_⟩
          change (e.invLHom.onBoundedFormula ∘ e.toLHom.onBoundedFormula) φ = φ
          rw [← LHom.comp_onBoundedFormula, e.left_inv, LHom.id_onBoundedFormula]
          rfl
      have hpEq : (⟨p₀.1, e.invLHom.onFormula '' (e.toLHom.onFormula '' p₀.2)⟩ :
          OMA.S_wp_types.PartialType L) = p₀ := by
        cases p₀
        simp only [himg]
      rw [hpEq]
      exact hp₀
    · intro hp
      refine ⟨⟨p.1, e.toLHom.onFormula '' p.2⟩, ⟨p, hp, rfl⟩, ?_⟩
      have himg : e.invLHom.onFormula '' (e.toLHom.onFormula '' p.2) = p.2 := by
        ext φ
        simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨φ₀, hφ₀, rfl⟩, hEq⟩
          have hcomp : e.invLHom.onFormula (e.toLHom.onFormula φ₀) = φ₀ := by
            change (e.invLHom.onBoundedFormula ∘ e.toLHom.onBoundedFormula) φ₀ = φ₀
            rw [← LHom.comp_onBoundedFormula, e.left_inv, LHom.id_onBoundedFormula]
            rfl
          rw [← hEq, hcomp]
          exact hφ₀
        · intro hφ
          refine ⟨e.toLHom.onFormula φ, ⟨φ, hφ, rfl⟩, ?_⟩
          change (e.invLHom.onBoundedFormula ∘ e.toLHom.onBoundedFormula) φ = φ
          rw [← LHom.comp_onBoundedFormula, e.left_inv, LHom.id_onBoundedFormula]
          rfl
      cases p
      simp only [himg]
  rw [hTback, hΓback] at hBack
  exact hBack

end OMA.R_wp_types_R1
