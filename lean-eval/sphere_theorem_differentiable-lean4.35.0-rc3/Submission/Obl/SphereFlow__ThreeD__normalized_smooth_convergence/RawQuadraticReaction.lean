import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.PairTensorOperations
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CommutatorOperations
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CurvatureTensorOperations
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RawTracefreeFlow

/-! The tracefree Ricci reaction is a sum of parallel quadratic contractions. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι : Type u} [Fintype ι]

noncomputable def curvatureTraceOperation
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop) (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1) :
    BoundedParallelLinear d (covFourConnection Γ) (covTwoConnection Γ) good where
  coeff := curvatureTraceCoeff P
  parallel := curvatureTraceCoeff_parallel d Γ P hP
  bound := 1
  bound_nonneg := by norm_num
  coeff_bound φ hφ a p := by
    classical
    simp only [curvatureTraceCoeff]
    split_ifs
    · exact hP0 φ hφ p.1 p.2.2.2
    · simp

noncomputable def ricciReactionOperation
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop) (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1) :=
  let C := (((endomorphismApplyOperation d (covTwoConnection Γ) good).liftLeft Γ).liftLeft Γ).postcomp
    (curvatureTraceOperation d Γ P hP good hP0)
  (C.add (C.postcomp (transposeTwoOperation d Γ good))).scale (-1)

theorem ricciReactionOperation_apply
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop) (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1)
    (Rc : ι → ι → R) :
    arrayBilinear (ricciReactionOperation d Γ P hP good hP0).coeff
      (curvatureSection d (covTwoConnection Γ)) (Function.uncurry Rc) =
      Function.uncurry (ricciReaction d Γ P Rc) := by
  dsimp only [ricciReactionOperation, BoundedParallelBilinear.scale, BoundedParallelBilinear.add,
    BoundedParallelBilinear.postcomp, BoundedParallelBilinear.liftLeft,
    endomorphismApplyOperation, curvatureTraceOperation, transposeTwoOperation]
  rw [arrayBilinear_coeff_real_smul, arrayBilinear_coeff_add]
  simp only [arrayBilinear_postcomp]
  funext ⟨j,k⟩
  simp only [Pi.smul_apply, neg_one_smul, Pi.add_apply, transposeTwoCoeff_apply,
    curvatureTraceCoeff_apply, bilinearLiftLeft_apply, endomorphismApplyCoeff_apply,
    curvatureSection, Function.uncurry, ricciReaction, curvatureAction, mul_add, sum_add_distrib]

noncomputable def ricciNormMetricOperation
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) (g P : ι → ι → R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop)
    (hg0 : ∀ φ, good φ → ∀ i j, |φ (g i j)| ≤ 1)
    (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1) :=
  pairTimesOperation d (covTwoConnection Γ) (covTwoConnection Γ) (prolongedMetric P P)
    (covTwoMetric_compatible d Γ P hP) (Function.uncurry g)
    (fun m => funext fun ⟨i,j⟩ => (covDerivativeTwo_eq d Γ g m i j).symm.trans
      (covDerivativeTwo_metric d Γ g hmet m i j)) good
    (fun φ hφ a b => by
      simp only [prolongedMetric, map_mul, abs_mul]
      exact (mul_le_mul (hP0 φ hφ a.1 b.1) (hP0 φ hφ a.2 b.2)
        (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1))
    (fun φ hφ p => hg0 φ hφ p.1 p.2)

theorem ricciNormMetricOperation_apply
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) (g P : ι → ι → R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop)
    (hg0 : ∀ φ, good φ → ∀ i j, |φ (g i j)| ≤ 1)
    (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1) (Rc : ι → ι → R) :
    arrayBilinear (ricciNormMetricOperation d Γ g P hmet hP good hg0 hP0).coeff
      (Function.uncurry Rc) (Function.uncurry Rc) =
      (fun p => tensorSquareNorm P Rc * g p.1 p.2) := by
  change arrayBilinear (pairTimesCoeff (prolongedMetric P P) (Function.uncurry g)) _ _ = _
  rw [pairTimesCoeff_apply]
  rfl

theorem tracefreeRawReaction_quadratic
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (g P Rc : Fin 3 → Fin 3 → R) (S : R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hS : S = ∑ i, ∑ j, P i j * Rc i j)
    (good : (R →ₐ[ℝ] ℝ) → Prop)
    (hg0 : ∀ φ, good φ → ∀ i j, |φ (g i j)| ≤ 1)
    (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1) :
    Function.uncurry (tracefreeRawReaction d Γ g P Rc S) =
      arrayBilinear (ricciReactionOperation d Γ P hP good hP0).coeff
        (curvatureSection d (covTwoConnection Γ)) (Function.uncurry Rc) +
      arrayBilinear ((ricciNormMetricOperation d Γ g P hmet hP good hg0 hP0).scale (-2/3)).coeff
        (Function.uncurry Rc) (Function.uncurry Rc) +
      arrayBilinear ((traceTimesOperation d (covTwoConnection Γ) Γ P hP good hP0).scale (2/3)).coeff
        (Function.uncurry Rc) (Function.uncurry Rc) := by
  dsimp only [BoundedParallelBilinear.scale, traceTimesOperation]
  rw [arrayBilinear_coeff_real_smul, arrayBilinear_coeff_real_smul,
    ricciReactionOperation_apply, ricciNormMetricOperation_apply, traceTimesCoeff_apply]
  funext ⟨i,j⟩
  simp only [tracefreeRawReaction, Function.uncurry, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    hS, smul_eq_mul, neg_div, neg_smul, Pi.neg_apply]
  module

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
