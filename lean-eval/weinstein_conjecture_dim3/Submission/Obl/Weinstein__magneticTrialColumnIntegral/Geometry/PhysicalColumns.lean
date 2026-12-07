-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/PhysicalColumns.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/PhysicalColumns.lean.
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry.NormalizedCharts
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry.CliffordTrace
import Submission.Lib.RadialGauge

/-! # The frozen Gaussian column and its source potential -/

namespace Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorFrame
open Submission.Lib.MonopoleVortices Submission.Lib.RadialGauge
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open NavierStokesR3.Comparison
open scoped Manifold ContDiff

noncomputable section

-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/MagneticJet.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/MagneticJet.lean.
/-- Real-linear dependence of the Dirac potential on its three components. -/
def cliffPotentialMap : (Fin 3 → ℝ) →L[ℝ] SpinEnd :=
  ∑ j, (ContinuousLinearMap.proj j).smulRight (Complex.I • cliffL j)

theorem cliffPotentialMap_apply (a : Fin 3 → ℝ) : cliffPotentialMap a = spinCliffImag a := by
  simp only [cliffPotentialMap, spinCliffImag, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, ← smul_assoc, Complex.real_smul, imagCoeff_apply,
    mul_comm Complex.I]

-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/ChartGauge.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/ChartGauge.lean.
def inverseRadialPhase {V : Type*} (χ : V → ℝ) (x : V) : ℂ := Complex.exp ((-χ x : ℝ)*Complex.I)

theorem inverseRadialPhase_norm {V : Type*} (χ : V → ℝ) (x : V) : ‖inverseRadialPhase χ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/TrialColumn.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/TrialColumn.lean.
def trialColumn (b : Fin 3 → ℝ) (v : Spinor) (t : ℝ) (x : HeatSpace) : Spinor :=
  heatKernel t x • magneticAmplitude t b v

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M]

-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/PulledCurvature.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/PulledCurvature.lean.
theorem frame_magnetic_smooth (f : Frame I M) (F : TwoForm I (M := M)) (j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ f.magnetic F x j) := by
  intro x
  have h := (F.contMDiff x).clm_bundle_apply
    (E₂ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ((f.vec (j+1)).contMDiff x)
  exact (Bundle.contMDiffAt_totalSpace_iff.mp
    (h.clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) ((f.vec (j+2)).contMDiff x))).2

-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/NormalizedCurvature.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/NormalizedCurvature.lean.
def normalizedPotential (f : Frame I M) (e : BoxSpace → M) (P : OneForm I (M := M)) (p : BoxSpace)
    (z : HeatSpace) : HeatSpace →L[ℝ] ℝ :=
  (pullOne I e P (chartPlace f e p z)).comp (centerFrameMap f e p)

/-- A column in the original unitary frame, written in the affine chart
centered at p. Its first correction uses the physical curvature at e(p). -/
def physicalColumn (f : Frame I M) (e : BoxSpace → M) (P : OneForm I (M := M))
    (F : TwoForm I (M := M)) (p : BoxSpace) (v : Spinor) (t : ℝ) (z : HeatSpace) : Spinor :=
  inverseRadialPhase (lineIntegral (normalizedPotential f e P p) 0) z •
    trialColumn (f.magnetic F (e p)) v t z

end
end Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry
