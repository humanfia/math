import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ConnectionTensors
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MetricTensorOperations
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ParallelBilinearAlgebra

/-! Parallel bilinear contractions in the differentiated heat equation. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type u} [Fintype ι] [Fintype κ]

noncomputable def variationActionOperation
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (good : (R →ₐ[ℝ] ℝ) → Prop) :=
  (endomorphismApplyOperation d A good).liftLeft Γ

theorem variationActionOperation_apply
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (good : (R →ₐ[ℝ] ℝ) → Prop)
    (V : (ι × (κ × κ)) → R) (u : κ → R) (m : ι) (a : κ) :
    arrayBilinear (variationActionOperation d A Γ good).coeff V u (m,a) =
      ∑ b, V (m,(a,b)) * u b := by
  dsimp only [variationActionOperation, BoundedParallelBilinear.liftLeft, endomorphismApplyOperation]
  rw [bilinearLiftLeft_apply, endomorphismApplyCoeff_apply]

noncomputable def curvatureGradientOperation
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop) (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1) :=
  ((((endomorphismApplyOperation d A good).liftLeft Γ).liftLeft Γ).liftRight Γ).postcomp
    (traceTwoOperation d (prolongedConnection A Γ) Γ P hP good hP0)

theorem curvatureGradientOperation_apply
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R) (hPs : ∀ i j, P i j = P j i)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop) (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1)
    (F : (ι × (ι × (κ × κ))) → R) (U : (ι × κ) → R) (m : ι) (a : κ) :
    arrayBilinear (curvatureGradientOperation d A Γ P hP good hP0).coeff F U (m,a) =
      ∑ i, ∑ j, P i j * ∑ b, F (i,(m,(a,b))) * U (j,b) := by
  dsimp only [curvatureGradientOperation, BoundedParallelBilinear.postcomp,
    BoundedParallelBilinear.liftLeft, BoundedParallelBilinear.liftRight,
    endomorphismApplyOperation, traceTwoOperation]
  rw [arrayBilinear_postcomp, traceTwoCoeff_apply]
  simp only [BoundedParallelBilinear.flip, arrayBilinear_flip, bilinearLiftRight_apply, bilinearLiftLeft_apply, endomorphismApplyCoeff_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hPs j i]

noncomputable def curvatureDerivativeOperation
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop) (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1) :=
  ((((endomorphismApplyOperation d A good).liftLeft Γ).liftLeft Γ).liftLeft Γ).postcomp
    (traceTwoOperation d (prolongedConnection A Γ) Γ P hP good hP0)

theorem curvatureDerivativeOperation_apply
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop) (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1)
    (F : (ι × (ι × (ι × (κ × κ)))) → R) (u : κ → R) (m : ι) (a : κ) :
    arrayBilinear (curvatureDerivativeOperation d A Γ P hP good hP0).coeff F u (m,a) =
      ∑ i, ∑ j, P i j * ∑ b, F (i,(j,(m,(a,b)))) * u b := by
  dsimp only [curvatureDerivativeOperation, BoundedParallelBilinear.postcomp,
    BoundedParallelBilinear.liftLeft, endomorphismApplyOperation, traceTwoOperation]
  rw [arrayBilinear_postcomp, traceTwoCoeff_apply]
  simp only [bilinearLiftLeft_apply, endomorphismApplyCoeff_apply]

noncomputable def prolongedCurvatureOperation
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop) (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1) :=
  (((endomorphismApplyOperation d (prolongedConnection A Γ) good).liftLeft Γ).liftLeft Γ).postcomp
    ((traceTwoOperation d (prolongedConnection A Γ) Γ P hP good hP0).comp
      ((swapTwoOperation d A Γ good).lift Γ))

theorem prolongedCurvatureOperation_apply
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop) (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1)
    (F : (ι × (ι × ((ι × κ) × (ι × κ)))) → R) (U : (ι × κ) → R) (m : ι) (a : κ) :
    arrayBilinear (prolongedCurvatureOperation d A Γ P hP good hP0).coeff F U (m,a) =
      ∑ i, ∑ j, P i j * ∑ q, F (i,(m,((j,a),q))) * U q := by
  dsimp only [prolongedCurvatureOperation, BoundedParallelBilinear.postcomp,
    BoundedParallelBilinear.liftLeft, endomorphismApplyOperation, BoundedParallelLinear.comp,
    BoundedParallelLinear.lift, traceTwoOperation, swapTwoOperation]
  rw [arrayBilinear_postcomp, arrayLinear_comp, traceTwoCoeff_apply]
  simp only [linearLift_apply, swapTwoCoeff_apply, bilinearLiftLeft_apply, endomorphismApplyCoeff_apply]

theorem prolonged_curvature_action
    (d : ι → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (U : (ι × κ) → R) (i m j : ι) (a : κ) :
    (∑ q, bundleCurvature d (prolongedConnection A Γ) i m (j,a) q * U q) =
      (∑ b, bundleCurvature d A i m a b * U (j,b)) -
        ∑ l, baseCurvature d Γ l i m j * U (l,a) := by
  classical
  simp only [bundleCurvature_prolonged d hd, Fintype.sum_prod_type, sub_mul, ite_mul,
    zero_mul, sum_sub_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
