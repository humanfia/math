-- Adapted from this LOT tree, o060/x0158 at 8979324e, KineticField.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.GainLimit
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SymmetricRamp

/-! # The covariant temporal velocity as a physical L² path -/

noncomputable section
namespace Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticTests

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open VariationHilbert ReferenceFlow HessianGradient SpectralBands MeasureTheory Set Filter UniformSpace
open scoped Manifold ContDiff Interval Topology NNReal RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

def phase (F : ℝ × M → Variation) (p : ℝ × M) : Variation :=
  (0,(Complex.I*((F p).2.2:ℂ)) • (F p).2.1,0)

def velocity (F : ℝ × M → Variation) (p : ℝ × M) : Variation :=
  (Extended.electric g.frame F p,TimePath.dt (fun z => (F z).2.1) p + (phase F p).2.1,0)

theorem smooth_phase {F : ℝ × M → Variation} (hF : TimePath.Smooth I F) : TimePath.Smooth I (phase F) := by
  have z := gaugePart.contDiff.contMDiff.comp hF
  have s := spinPart.contDiff.contMDiff.comp hF
  have hϕ : TimePath.Smooth I (fun p : ℝ × M => Complex.I*((F p).2.2:ℂ)) :=
    ((ContinuousLinearMap.lsmul ℝ ℂ (E := ℂ)) Complex.I).contDiff.contMDiff.comp (Complex.ofRealCLM.contDiff.contMDiff.comp z)
  exact contMDiff_const.prodMk_space ((((ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).contDiff.contMDiff.comp
    hϕ).clm_apply s).prodMk_space contMDiff_const)

theorem smooth_velocity {F : ℝ × M → Variation} (hF : TimePath.Smooth I F) : TimePath.Smooth I (velocity g F) :=
  (Extended.smooth_electric g.frame hF).prodMk_space (((TimePath.smooth_dt
    (spinPart.contDiff.contMDiff.comp hF)).add (spinPart.contDiff.contMDiff.comp (smooth_phase hF))).prodMk_space contMDiff_const)

/-- The physical section of a joint smooth field as a measured continuous path. -/
def path {F : ℝ × M → Variation} (hF : TimePath.Smooth I F) : C(ℝ,SectionL2 g) :=
  CylinderCore.measured g hF.continuous

theorem at_slice {F : ℝ × M → Variation} (hF : TimePath.Smooth I F) (t : ℝ) :
    path g hF t = smoothAsLp g (TimePath.sectionAt g hF t) := by
  apply Lp.ext
  exact (CylinderCore.measured_ae g hF.continuous t).trans (smoothAsLp_ae g (TimePath.sectionAt g hF t)).symm

theorem inner_measured (d e : Domain g) : ⟪smoothAsLp g d,smoothAsLp g e⟫ = ⟪d,e⟫ := by
  rw [← physicalEquiv_coe,← physicalEquiv_coe,(physicalEquiv g).inner_map_map,Completion.inner_coe]

theorem hasDerivAt_path {F : ℝ × M → Variation} (hF : TimePath.Smooth I F) (t : ℝ) :
    HasDerivAt (path g hF) (path g (TimePath.smooth_dt hF) t) t := by
  have H := CylinderCore.deriv_physical g hF t
  simp only [CylinderCore.physical] at H
  exact H

end Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticTests
