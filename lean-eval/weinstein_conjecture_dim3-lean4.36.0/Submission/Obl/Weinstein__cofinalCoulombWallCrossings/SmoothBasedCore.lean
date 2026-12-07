-- Adapted from this LOT tree, o070/x0183 at fb27250, SmoothBasedCore.lean.
-- Adapted from this LOT tree, o060/a4dfda0 at a4dfda0, SmoothBasedCore.lean.
-- Adapted from this LOT tree, o060/x0156 at 0a17c84, SmoothBasedCore.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.MeasuredReconstruction

/-! # Joint smoothness of the globally based scalar representative -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (referenceConfig reference_solves onSmooth onMeasured onMeasured_smooth scalarBlock)
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleActionArcs Submission.Lib.SpinorFrame
open Submission.Lib.ReebFlow (contMDiff_oneForm_apply)
open Set MeasureTheory MorseIndex SpectralBands HessianGradient Module
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "h₀" => And.left (reference_solves g h)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)


local notation "X" => exactSpace D S

open Filter
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.ShiftedHessian (kernelTest kernelTest_measured kernelTest_norm_le kernelTest_action)
open scoped Topology
local notation "Q₀" => onMeasured g scalarBlock

local notation "g₀" => And.left (reference_solves g 0)
local notation "A₀" => operator g g₀ 0 1
local notation "K₀" => kernelTest g g₀ 0 1

private def zeroCoordinate : SectionL2 g →L[ℝ] space D 0 := by
  let L : SectionL2 g →ₗ[ℝ] space D 0 :=
    { toFun := fun y => ⟨K₀ y,Submodule.subset_span ⟨(0:ℝ),by simp,by
        change A₀ (K₀ y) = (0:ℝ) • K₀ y
        simpa only [zero_smul] using kernelTest_action g g₀ 0 1 y⟩⟩
      map_add' := fun x y => Subtype.ext (by
        apply (AddMonoidHomClass.isometry_of_norm (smoothAsLp g) (norm_smoothAsLp g)).injective
        simp only [Submodule.coe_add,map_add,kernelTest_measured])
      map_smul' := fun t x => Subtype.ext (by
        apply (AddMonoidHomClass.isometry_of_norm (smoothAsLp g) (norm_smoothAsLp g)).injective
        simp only [SetLike.val_smul,map_smul,kernelTest_measured]
        rfl) }
  exact L.mkContinuous 1 fun y => (kernelTest_norm_le g g₀ 0 1 y).trans_eq (one_mul ‖y‖).symm

omit [I.Boundaryless] in
private theorem smooth_measured_core (v : ℝ → Domain g)
    (sv : TimePath.Smooth I (fun p : ℝ × M => field g (v p.1) p.2)) :
    ContDiff ℝ ∞ (fun t => smoothAsLp g (v t)) := by
  have eqn (t : ℝ) : TimePath.sectionAt g sv t = v t := field_injective g rfl
  have c := (physicalEquiv g).toContinuousLinearEquiv.contDiff.comp (TimePath.smooth_L2 g sv)
  change ContDiff ℝ ∞ (fun t => physicalEquiv g (TimePath.sectionAt g sv t : L2 g)) at c
  simpa only [eqn,physicalEquiv_coe] using c

/-- Basing a smooth path subtracts a smooth path in the fixed finite-dimensional
zero eigenspace. Its spatial and time derivatives therefore exist jointly. -/
theorem smooth_based_core (v : ℝ → Domain g)
    (sv : TimePath.Smooth I (fun p : ℝ × M => field g (v p.1) p.2)) :
    TimePath.Smooth I (fun p : ℝ × M => field g (GaugePrimitive.basedPart g g₀ 0 1 (v p.1)) p.2) := by
  let L := (field g).comp (space D 0).subtype
  have ck := (zeroCoordinate g).contDiff.comp (smooth_measured_core g v sv)
  have sk := FiniteFields.smooth (I := I) L (fun w => field_smooth g w.val) ck
  change TimePath.Smooth I (fun p : ℝ × M => field g (K₀ (smoothAsLp g (v p.1))) p.2) at sk
  exact sv.sub sk

def basedField (u v : ℝ → Domain g) (p : ℝ × M) : Variation :=
  (g.frame.components h p.2 + (field g (u p.1) p.2).1,(field g (u p.1) p.2).2.1,
    (field g (GaugePrimitive.basedPart g g₀ 0 1 (v p.1)) p.2).2.2)

theorem smooth_basedField (u v : ℝ → Domain g)
    (su : TimePath.Smooth I (fun p : ℝ × M => field g (u p.1) p.2))
    (sv : TimePath.Smooth I (fun p : ℝ × M => field g (v p.1) p.2)) :
    TimePath.Smooth I (basedField g h u v) := by
  have b : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ (g.frame.components h) :=
    contMDiff_pi_module_iff.mpr fun j => contMDiff_oneForm_apply h (g.frame.vec j)
  exact ((b.comp contMDiff_snd).add (formPart.contDiff.contMDiff.comp su)).prodMk_space
    ((spinPart.contDiff.contMDiff.comp su).prodMk_space (gaugePart.contDiff.contMDiff.comp (smooth_based_core g v sv)))

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
