-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, CoulombRows.lean.
-- Adapted from this LOT tree, o060/x0156 at c1e4f6c, CoulombRows.lean.
-- Adapted from this LOT tree, o060/x0157 at ba890a6, CoulombRows.lean.
-- Adapted from this LOT tree, o058/x0147 at fa0fbc4, CoulombRows.lean and
-- WindowCriticalValues.lean (the latter from o028/x0139 at 28a70e1).
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.GraphValues

/-! The reference scalar row and its orthogonal projection. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombAction

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (referenceConfig reference_solves onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleActionArcs Submission.Lib.SpinorFrame Submission.Lib.FramedWeitzenbock
open MeasureTheory HessianGradient SpectralBands
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1

local notation "S" => onSmooth g scalarBlock

theorem scalar_symm : (S).IsSymmetric := by
  intro v w
  rw [inner_eq,inner_eq]
  apply integral_congr_ae (.of_forall fun p => ?_)
  change fiberPair (0,0,(field g v p).2.2) (field g w p) = fiberPair (field g v p) (0,0,(field g w p).2.2)
  simp [fiberPair_apply,variationPair,realPair]

theorem scalar_idem (v : Domain g) : S (S v) = S v := field_injective g rfl

omit [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
theorem reference_rows (d : Domain g) (p : M) :
    field g (A d) p =
      (fun j => g.frame.curl (fun y => (field g d y).1) p j - g.frame.deriv j (fun y => (field g d y).2.2) p,
       g.frame.dirac (g.frame.components h) (fun y => (field g d y).2.1) p,
       g.frame.divergence (fun y => (field g d y).1) p) := by
  rw [operator_field]
  simp only [hessian,referenceConfig,one_mul,← cliffL_apply,map_zero,
    ← spinPair_value,zero_apply,add_zero,smul_zero,Finset.sum_const_zero]

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombAction
