import Mathlib
import Submission.Obl.iharm_barycentric_subsolution.Variance

/-!
# Shared definitions for `o018` (`iharm_barycentric_subsolution`)

`SumRule` is the first hypothesis of the frozen statement, word for word.
`commonDir` is the common-time direction of Lemma 5.2 (with `spatialInclusion` of `Variance`).
-/

namespace Submission.Obl.iharm_barycentric_subsolution

/-- The sum rule hypothesis of the frozen statement (the child SR). -/
def SumRule : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (N : ℕ)
    (U : Fin N → Set V) (g : Fin N → V → ℝ) (ξ : Fin N → (V →L[ℝ] ℝ) → V)
    (Ψ : (Fin N → V) → ℝ) (zh : Fin N → V) (c : Fin N → ℝ), (∀ j, IsOpen (U j)) →
    (∀ j, ContinuousOn (g j) (U j)) → (∀ j, Continuous (ξ j)) →
    (∀ j, ∀ z ∈ U j, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g j z →
      (∀ᶠ y in nhds z, g j y ≤ φ y) →
        0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ j (fderiv ℝ φ z)) (ξ j (fderiv ℝ φ z))) →
    (∀ j, zh j ∈ U j) → ContDiffAt ℝ 2 Ψ zh →
    (∀ᶠ z in nhds zh, Finset.univ.sum (fun j => g j (z j)) - Ψ z ≤
      Finset.univ.sum (fun j => g j (zh j)) - Ψ zh) →
    0 ≤ fderiv ℝ (fderiv ℝ Ψ) zh
      (fun j => c j • ξ j (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j)))
      (fun j => c j • ξ j (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The common-time direction `((θᵢ⁻¹ ∇_{yᵢ}Φ)ᵢ, 1)` of Lemma 5.2, from `L = DΦ`. -/
noncomputable def commonDir [CompleteSpace E] {n : ℕ} (θ : Fin n → ℝ)
    (L : ((Fin n → E) × ℝ) →L[ℝ] ℝ) : (Fin n → E) × ℝ :=
  (fun i => (θ i)⁻¹ • (InnerProductSpace.toDual ℝ E).symm (L.comp (spatialInclusion i)), 1)

end Submission.Obl.iharm_barycentric_subsolution
