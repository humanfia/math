import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Submission.Obl.Clifford__immersionDensityDeriv.Determinant

/-!
# The differential of the area density

The normal equations imply that the Gram operator has the same differential in
directions `K` and `A ∘L (R ∘L K)`. In the latter direction, multiplicativity
under changes of coordinates in the source reduces the calculation to the
derivative of the ordinary determinant at the identity.
-/

open Filter ContinuousLinearMap
open scoped Topology ContDiff

noncomputable section
namespace Submission.Obl.Clifford__immersionDensityDeriv

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Change of coordinates in the source. Near the identity the determinant is positive. -/
theorem fderiv_normDet_comp_one [FiniteDimensional ℝ U] (A : U →L[ℝ] V) (K : U →L[ℝ] U) :
    fderiv ℝ (fun X : U →L[ℝ] U => (A ∘L X).toLinearMap.normDet) 1 K =
      A.toLinearMap.normDet * LinearMap.trace ℝ U K.toLinearMap := by
  obtain ⟨hdet, htr⟩ := det_contDiff_fderiv_one (E := U)
  have hp : ∀ᶠ X : U →L[ℝ] U in 𝓝 1, 0 < X.det :=
    continuousAt_const.eventually_lt hdet.continuous.continuousAt
      (by simp [ContinuousLinearMap.det])
  have heq : (fun X : U →L[ℝ] U => (A ∘L X).toLinearMap.normDet) =ᶠ[𝓝 1]
      (fun X => A.toLinearMap.normDet * X.det) := by
    filter_upwards [hp] with X hX
    rw [toLinearMap_comp, LinearMap.normDet_comp_of_finrank_eq _ _ rfl,
      LinearMap.normDet_eq_norm_det, Real.norm_eq_abs, abs_of_pos hX]
  have hd := (hdet.differentiable (by simp) 1).hasFDerivAt.const_mul A.toLinearMap.normDet
  rw [(hd.congr_of_eventuallyEq heq).fderiv, smul_apply, smul_eq_mul, htr]

variable [CompleteSpace U] [CompleteSpace V]

/-- Orthogonal components of a variation do not affect the first-order change of the Gram
operator. -/
theorem fderiv_gram_eq {A K J : U →L[ℝ] V} (h : A.adjoint ∘L K = A.adjoint ∘L J) :
    fderiv ℝ (fun B : U →L[ℝ] V => B.adjoint ∘L B) A K =
      fderiv ℝ (fun B : U →L[ℝ] V => B.adjoint ∘L B) A J := by
  let T : (U →L[ℝ] V) →L[ℝ] (V →L[ℝ] U) :=
    adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hg := (T.hasFDerivAt.clm_comp (hasFDerivAt_id A)).fderiv
  have h' : K.adjoint ∘L A = J.adjoint ∘L A := by
    simpa only [adjoint_comp, adjoint_adjoint] using congrArg adjoint h
  change fderiv ℝ (fun B => T B ∘L id B) A K = fderiv ℝ (fun B => T B ∘L id B) A J
  rw [hg]
  exact congrArg₂ (· + ·) h h'

variable [FiniteDimensional ℝ U]

/-- The area density is smooth at an injective linear map. The normal equations
determine its first derivative for every rectangular variation. -/
theorem normDet_deriv {A : U →L[ℝ] V} (hi : Function.Injective A) {R : V →L[ℝ] U}
    (hr : (A.adjoint ∘L A) ∘L R = A.adjoint) :
    ContDiffAt ℝ ∞ (fun B : U →L[ℝ] V => B.toLinearMap.normDet) A ∧
    ∀ K : U →L[ℝ] V, fderiv ℝ (fun B : U →L[ℝ] V => B.toLinearMap.normDet) A K =
      A.toLinearMap.normDet * LinearMap.trace ℝ U (R ∘L K).toLinearMap := by
  let D := fun B : U →L[ℝ] V => B.toLinearMap.normDet
  let G := fun B : U →L[ℝ] V => B.adjoint ∘L B
  let S := fun X : U →L[ℝ] U => Real.sqrt X.det
  have hsq (B : U →L[ℝ] V) : D B ^ 2 = (G B).det := B.normDet_sq
  have hD : D = S ∘ G := by
    funext B
    change D B = Real.sqrt (G B).det
    rw [← hsq, Real.sqrt_sq B.toLinearMap.normDet_nonneg]
  have hzero : D A ≠ 0 := fun h =>
    LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h (LinearMap.ker_eq_bot.mpr hi)
  have hs : ContDiffAt ℝ ∞ S (G A) := by
    apply (det_contDiff_fderiv_one (E := U)).1.contDiffAt.sqrt
    rw [← hsq]
    exact pow_ne_zero _ hzero
  have hg : ContDiff ℝ ∞ G := by
    let T : (U →L[ℝ] V) →L[ℝ] (V →L[ℝ] U) :=
      adjoint.toContinuousLinearEquiv.toContinuousLinearMap
    exact T.contDiff.clm_comp contDiff_id
  have hd : ContDiffAt ℝ ∞ D A := hD.symm ▸ hs.comp A hg.contDiffAt
  refine ⟨hd, fun K => ?_⟩
  -- Replace K by the variation A ∘ (R ∘ K) using the normal equations.
  let L := compL ℝ U U V A
  have he : A.adjoint ∘L K = A.adjoint ∘L L (R ∘L K) := by
    calc
      _ = ((A.adjoint ∘L A) ∘L R) ∘L K := by rw [hr]
      _ = _ := rfl
  have he' : fderiv ℝ D A K = fderiv ℝ D A (L (R ∘L K)) := by
    rw [hD, fderiv_comp A (hs.differentiableAt (by simp)) (hg.differentiable (by simp) A),
      comp_apply, comp_apply]
    exact congrArg _ (fderiv_gram_eq he)
  -- Compute that variation by differentiating X ↦ D (A ∘ X) at the identity.
  have ht := fderiv_normDet_comp_one A (R ∘L K)
  change fderiv ℝ (D ∘ L) 1 (R ∘L K) = _ at ht
  have hd1 : DifferentiableAt ℝ D (L 1) := hd.differentiableAt (by simp)
  rw [fderiv_comp 1 hd1 L.differentiableAt, L.fderiv, comp_apply] at ht
  exact he'.trans ht

end Submission.Obl.Clifford__immersionDensityDeriv

open Submission.Obl.Clifford__immersionDensityDeriv

theorem Submission.Clifford.immersionDensityDeriv :
    ∀ (k : ℕ) (F : EuclideanSpace ℝ (Fin (k + 4)) → EuclideanSpace ℝ (Fin 5 ⊕ Fin k))
      (u : EuclideanSpace ℝ (Fin (k + 4)))
      (R : EuclideanSpace ℝ (Fin 5 ⊕ Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 4))),
    ContDiffAt ℝ 2 F u → Function.Injective (fderiv ℝ F u) →
    ((fderiv ℝ F u).adjoint.comp (fderiv ℝ F u)).comp R = (fderiv ℝ F u).adjoint →
    ContDiffAt ℝ 1 (fun v : EuclideanSpace ℝ (Fin (k + 4)) =>
      (fderiv ℝ F v).toLinearMap.normDet) u ∧
    (∀ w : EuclideanSpace ℝ (Fin (k + 4)),
      fderiv ℝ (fun v : EuclideanSpace ℝ (Fin (k + 4)) =>
        (fderiv ℝ F v).toLinearMap.normDet) u w =
      (fderiv ℝ F u).toLinearMap.normDet * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (k + 4)))
        (R.comp (fderiv ℝ (fderiv ℝ F) u w)).toLinearMap) := by
  intro k F u R hF hi hR
  have hA : ContDiffAt ℝ 1 (fderiv ℝ F) u := hF.fderiv_right (by norm_num)
  obtain ⟨hD, hder⟩ := normDet_deriv (A := fderiv ℝ F u) hi hR
  refine ⟨(hD.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp u hA, fun w => ?_⟩
  rw [fderiv_fun_comp u (hD.differentiableAt (by simp)) (hA.differentiableAt (by simp)),
    comp_apply]
  exact hder _
