import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.CoordinateRegularity
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PoissonSurface.local_regularity`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PoissonSurface__local_regularity/`
belong to this obligation.
-/

theorem Submission.SphereFlow.PoissonSurface.local_regularity : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], Module.finrank ℝ E = 2 → (fun (ν : MeasureTheory.Measure E) => ∀ (U : Set E), IsOpen U → ∀ (A : E → (E →L[ℝ] ℝ) →L[ℝ] E) (F : E → ℝ) (G : E → E →L[ℝ] ℝ) (u : E → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) A U → (∀ y ∈ U, ∀ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 → 0 < ℓ (A y ℓ)) → ContDiffOn ℝ (⊤ : ℕ∞) F U → (∀ K : Set E, IsCompact K → K ⊆ U → MeasureTheory.MemLp u 2 (ν.restrict K)) → (∀ K : Set E, IsCompact K → K ⊆ U → MeasureTheory.MemLp G 2 (ν.restrict K)) → (∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U → (∀ v : E, ∫ y, u y * fderiv ℝ ψ y v ∂ν = -∫ y, G y v * ψ y ∂ν) ∧ ∫ y, fderiv ℝ ψ y (A y (G y)) ∂ν = -∫ y, F y * ψ y ∂ν) → ∃ w : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) w U ∧ ∀ᵐ y ∂ν.restrict U, u y = w y) MeasureTheory.Measure.addHaar := by
  intro E _ _ _ _ _ hdim U hU A F G u hA hpos hF hu hG hweak
  obtain ⟨e⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simpa using hdim)
  exact Submission.Obl.SphereFlow__PoissonSurface__local_regularity.local_regularity_in_coordinates
    e MeasureTheory.Measure.addHaar hU hA hpos hF hu hG
    (fun ψ hψ hψc hψU => (hweak ψ hψ hψc hψU).1)
    (fun ψ hψ hψc hψU => (hweak ψ hψ hψc hψU).2)
