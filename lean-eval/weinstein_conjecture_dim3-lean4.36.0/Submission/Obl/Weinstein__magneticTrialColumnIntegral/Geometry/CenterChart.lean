-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/CenterChart.lean.
-- Adapted from this LOT tree, o022/x0084 at 5350604, Submission/Obl/Weinstein__abelianDiracGradingAsymptotic/HeatColumns/CenterChart.lean.
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry.PhysicalColumns
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace.NormalIntegrals
import Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection

/-! # Centered chart coordinates for the global spin Dirac operator -/

noncomputable section
namespace Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry

open Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedWeitzenbock Submission.Lib.RadialGauge
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open Set Metric Filter
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The forward chart coordinate used by the column is the one with the
Lebesgue-to-frame volume formula. -/
theorem chartPlace_eq_normalPoint (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (p : BoxSpace) :
    chartPlace f (c.chart i) p = normalPoint c f i p := rfl

/-- Normalized displacement between two raw chart coordinates. -/
def displacement (f : Frame I M) (e : BoxSpace → M) (p q : BoxSpace) : HeatSpace :=
  centerCoframeMap f e p (q-p)

variable (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M} (he : SmoothChart I e)

include he in
theorem displacement_place {p : BoxSpace} (hp : p ∈ box) (z : HeatSpace) :
    displacement f e p (chartPlace f e p z) = z := by
  simp only [displacement,chartPlace,add_sub_cancel_left]
  exact (centerFrameEquiv f he hp).symm_apply_apply z

include he in
theorem place_displacement {p : BoxSpace} (hp : p ∈ box) (q : BoxSpace) :
    chartPlace f e p (displacement f e p q) = q := by
  have h := (centerFrameEquiv f he hp).apply_symm_apply (q-p)
  change centerFrameMap f e p (displacement f e p q) = q-p at h
  simp only [chartPlace,h,add_sub_cancel]

omit [FiniteDimensional ℝ E] in
/-- Integration of the original potential along a straight segment is
invariant under the centered affine change of coordinates. -/
theorem centered_lineIntegral (e : BoxSpace → M) (P : OneForm I (M := M)) (p : BoxSpace)
    (z : HeatSpace) : lineIntegral (normalizedPotential f e P p) 0 z =
      lineIntegral (pullOne I e P) p (chartPlace f e p z) := by
  unfold lineIntegral
  congr 1
  funext t
  simp [normalizedPotential,chartPlace,chord,add_comm]

include he in
theorem displacement_smoothAt {p q : BoxSpace} (hp : p ∈ box) :
    ContDiffAt ℝ ∞ (fun v : BoxSpace × BoxSpace ↦ displacement f e v.1 v.2) (p,q) :=
  ((centerCoframeMap_smoothAt f he (box_in_double hp)).comp (p,q) contDiffAt_fst).clm_apply
    (contDiffAt_snd.sub contDiffAt_fst)

include he in
theorem centered_phase_smoothAt (P : OneForm I (M := M)) {p q : BoxSpace}
    (hp : p ∈ box) (hq : q ∈ box) :
    ContDiffAt ℝ ∞ (fun x : BoxSpace × BoxSpace ↦ inverseRadialPhase
      (lineIntegral (pullOne I e P) x.1) x.2) (p,q) := by
  have hA : ContDiffOn ℝ ∞ (pullOne I e P) box := fun x hx ↦
    (pullOne_smoothAt P (he x (box_in_double hx)).2.1).contDiffWithinAt
  have hs := (lineIntegral_smooth box_open (box_ball ▸ convex_ball 0 1) hA).contDiffAt
    ((box_open.prod box_open).mem_nhds (show (p,q) ∈ box ×ˢ box from ⟨hp,hq⟩))
  exact Complex.contDiff_exp.comp_contDiffAt (p,q)
    (((Complex.ofRealCLM.contDiff.comp_contDiffAt (p,q) hs.neg).mul contDiffAt_const))

end Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry
