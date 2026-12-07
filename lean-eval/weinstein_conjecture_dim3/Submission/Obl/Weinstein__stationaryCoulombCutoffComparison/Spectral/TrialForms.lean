-- Adapted from this LOT tree, o060 at f6e9829, TrialForms.lean.
import Submission.Lib.CoulombTrialData
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.WeakGauge

/-! # Shifted physical quadratic forms in the smooth variation metric -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialForms

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.CoulombTrialData Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleActionHalfArcs (physical_inner_pair)
open VariationHilbert SpectralBands MeasureTheory Module
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)

def shiftedOperator (r t σ : ℝ) : End ℝ (Domain g) := operator g hu r t + σ • LinearMap.id

omit [T2Space M] in
/-- The scalar shift uses exactly the L² metric in the frozen quadratic integral. -/
theorem shifted_field (r t σ : ℝ) (v : Domain g) :
    shiftedForm g r u t σ (field g v) = ⟪shiftedOperator g hu r t σ v,v⟫ := by
  rw [inner_eq]
  apply integral_congr_ae (.of_forall fun x => ?_)
  let a := field g v x
  let b := hessian g r u t (field g v) x
  change ⟪fiberEquiv b,fiberEquiv a⟫ + σ * ‖fiberEquiv a‖^2 = fiberPair (b + σ • a) a
  rw [map_add,map_smul,add_apply,smul_apply]
  simp only [fiberPair_apply,← physical_inner_pair,real_inner_self_eq_norm_sq,smul_eq_mul]

theorem shifted_symmetric (r t σ : ℝ) : (shiftedOperator g hu r t σ).IsSymmetric := by
  intro v w
  change ⟪operator g hu r t v + σ • v,w⟫ = ⟪v,operator g hu r t w + σ • w⟫
  rw [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,operator_symmetric g hu r t v w]

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialForms
