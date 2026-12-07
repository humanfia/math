import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MetricTensorOperations
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TracefreeBianchiGlobal

/-! The Ricci gradient is a parallel linear image of the tracefree Ricci gradient. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]

noncomputable def ricciDerivativeOperation
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (g P : Fin 3 → Fin 3 → R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop)
    (hg0 : ∀ φ, good φ → ∀ i j, |φ (g i j)| ≤ 1)
    (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1) :
    BoundedParallelLinear d (prolongedConnection (covTwoConnection Γ) Γ)
      (prolongedConnection (covTwoConnection Γ) Γ) good :=
  let D := prolongedConnection (covTwoConnection Γ) Γ
  let K := cotangentConnection Γ
  let insert := metricInsertOperation d K Γ g hmet good hg0
  let rotate := (swapTwoOperation d K Γ good).comp ((transposeTwoOperation d Γ good).lift Γ)
  let trace := traceTwoOperation d K Γ P hP good hP0
  (scalarIdentityOperation d D good 1).add
    ((scalarIdentityOperation d D good 2).comp (rotate.comp (insert.comp trace)))

theorem ricciDerivativeOperation_apply
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (g P : Fin 3 → Fin 3 → R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop)
    (hg0 : ∀ φ, good φ → ∀ i j, |φ (g i j)| ≤ 1)
    (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1)
    (U : (Fin 3 × (Fin 3 × Fin 3)) → R) (m i j : Fin 3) :
    arrayLinear (ricciDerivativeOperation d Γ g P hmet hP good hg0 hP0).coeff U (m,(i,j)) =
      U (m,(i,j)) + (2:ℝ) • (g i j * ∑ a, ∑ b, P a b * U (a,(b,m))) := by
  dsimp only [ricciDerivativeOperation, BoundedParallelLinear.add, BoundedParallelLinear.comp,
    BoundedParallelLinear.lift, scalarIdentityOperation, swapTwoOperation, transposeTwoOperation,
    metricInsertOperation, traceTwoOperation]
  simp only [arrayLinear_coeff_add, arrayLinear_comp, Pi.add_apply, scalarIdentityCoeff_apply,
    Pi.smul_apply, one_smul, swapTwoCoeff_apply, linearLift_apply, transposeTwoCoeff_apply,
    metricInsertCoeff_apply, traceTwoCoeff_apply]

theorem ricci_derivative_operation_eq
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (g P Rc : Fin 3 → Fin 3 → R) (S : R)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hB : ∀ k, (2:ℝ) • (∑ i, ∑ l, P i l * covDerivativeTwo d Γ Rc i l k) = d k S)
    (good : (R →ₐ[ℝ] ℝ) → Prop)
    (hg0 : ∀ φ, good φ → ∀ i j, |φ (g i j)| ≤ 1)
    (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1) :
    (fun p : Fin 3 × (Fin 3 × Fin 3) => bundleD d (covTwoConnection Γ) p.1
      (Function.uncurry Rc) p.2) =
      arrayLinear (ricciDerivativeOperation d Γ g P hmet hP good hg0 hP0).coeff
        (fun p => bundleD d (covTwoConnection Γ) p.1
          (Function.uncurry (tracefreeTensor g Rc S)) p.2) := by
  funext ⟨m,i,j⟩
  rw [ricciDerivativeOperation_apply]
  simp only [← covDerivativeTwo_eq]
  exact ricci_derivative_of_tracefree d Γ g P Rc S hPg hmet hB m i j

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
