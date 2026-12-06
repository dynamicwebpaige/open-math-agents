-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2609_07551

namespace OMA.R_arxiv_2609_07551_R1

open scoped ContDiff

private lemma dim_zero_const
    (Ω : Set (OMA.S_arxiv_2609_07551.Space 0))
    (K : OMA.S_arxiv_2609_07551.Space 0 → OMA.S_arxiv_2609_07551.ConnectionTensor 0) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, K x = K y := by
  intro x _ y _
  ext u v i
  exact Fin.elim0 i

private lemma dim_one_orthogonally_decoupled
    (Ω : Set (OMA.S_arxiv_2609_07551.Space 1))
    (K : OMA.S_arxiv_2609_07551.Space 1 → OMA.S_arxiv_2609_07551.ConnectionTensor 1) :
    ∃ (B : OMA.S_arxiv_2609_07551.Space 1 ≃ₗᵢ[ℝ] OMA.S_arxiv_2609_07551.Space 1)
      (f : Fin 1 → ℝ → ℝ),
      ∀ x ∈ Ω, ∀ u v : OMA.S_arxiv_2609_07551.Space 1, ∀ i : Fin 1,
        (B (K x u v)) i = f i ((B x) i) * (B u) i * (B v) i := by
  refine ⟨LinearIsometryEquiv.refl ℝ (OMA.S_arxiv_2609_07551.Space 1),
    fun _ t => (K (EuclideanSpace.single (0 : Fin 1) t)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0, ?_⟩
  intro x _ u v i
  fin_cases i
  have hx : x = EuclideanSpace.single (0 : Fin 1) (x 0) := by
    ext j
    fin_cases j
    simp
  have hu : u = (u 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext j
    fin_cases j
    simp
  have hv : v = (v 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext j
    fin_cases j
    simp
  change (K x u v) 0 =
    (K (EuclideanSpace.single (0 : Fin 1) (x 0))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0 * u 0 * v 0
  conv_lhs => rw [hx, hu, hv]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

def H1 : Prop :=
  ∀ (d : ℕ) (Ω : Set (OMA.S_arxiv_2609_07551.Space d))
    (K : OMA.S_arxiv_2609_07551.Space d → OMA.S_arxiv_2609_07551.ConnectionTensor d),
    1 ≤ d → IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ K Ω →
    (∀ x ∈ Ω, OMA.S_arxiv_2609_07551.CubicSymmetric (K x)) →
    OMA.S_arxiv_2609_07551.MidpointInvariant Ω K →
    (∃ (B : OMA.S_arxiv_2609_07551.Space d ≃ₗᵢ[ℝ] OMA.S_arxiv_2609_07551.Space d)
       (f : Fin d → ℝ → ℝ),
      ∀ x ∈ Ω, ∀ u v : OMA.S_arxiv_2609_07551.Space d, ∀ i : Fin d,
        (B (K x u v)) i = f i ((B x) i) * (B u) i * (B v) i) →
    ∀ x ∈ Ω, ∀ y ∈ Ω, K x = K y

def H2 : Prop :=
  ∀ (d : ℕ) (Ω : Set (OMA.S_arxiv_2609_07551.Space d))
    (K : OMA.S_arxiv_2609_07551.Space d → OMA.S_arxiv_2609_07551.ConnectionTensor d),
    2 ≤ d → IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ K Ω →
    (∀ x ∈ Ω, OMA.S_arxiv_2609_07551.CubicSymmetric (K x)) →
    OMA.S_arxiv_2609_07551.MidpointInvariant Ω K →
    (¬ ∃ (B : OMA.S_arxiv_2609_07551.Space d ≃ₗᵢ[ℝ] OMA.S_arxiv_2609_07551.Space d)
         (f : Fin d → ℝ → ℝ),
      ∀ x ∈ Ω, ∀ u v : OMA.S_arxiv_2609_07551.Space d, ∀ i : Fin d,
        (B (K x u v)) i = f i ((B x) i) * (B u) i * (B v) i) →
    ∀ x ∈ Ω, ∀ y ∈ Ω, K x = K y

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_07551.main := by
  intro h1 h2 d Ω K hopen hconn hsmooth hsym hmid
  match d with
  | 0 => exact dim_zero_const Ω K
  | 1 =>
    exact h1 1 Ω K (Nat.le_refl 1) hopen hconn hsmooth hsym hmid
      (dim_one_orthogonally_decoupled Ω K)
  | n + 2 =>
    by_cases hdec :
        ∃ (B : OMA.S_arxiv_2609_07551.Space (n + 2) ≃ₗᵢ[ℝ] OMA.S_arxiv_2609_07551.Space (n + 2))
          (f : Fin (n + 2) → ℝ → ℝ),
          ∀ x ∈ Ω, ∀ u v : OMA.S_arxiv_2609_07551.Space (n + 2), ∀ i : Fin (n + 2),
            (B (K x u v)) i = f i ((B x) i) * (B u) i * (B v) i
    · exact h1 (n + 2) Ω K (by omega) hopen hconn hsmooth hsym hmid hdec
    · exact h2 (n + 2) Ω K (by omega) hopen hconn hsmooth hsym hmid hdec

end OMA.R_arxiv_2609_07551_R1
