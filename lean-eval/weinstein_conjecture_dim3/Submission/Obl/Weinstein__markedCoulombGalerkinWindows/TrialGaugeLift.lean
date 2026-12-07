-- Adapted from this LOT tree, o070/x0171 at deb4397, TrialGaugeLift.lean.
-- Adapted from this LOT tree, o060/b5c2657, TrialGaugeLift.lean.
-- Adapted from this LOT tree, o060/x0156 at b69b38a, TrialGaugeLift.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PhysicalTrialColumns

/-! # A linear based gauge potential for the finite exact connection modes -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (referenceConfig reference_solves onSmooth scalarBlock formTest connectionForm connection_components)
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleActionArcs Submission.Lib.SpinorFrame
open Set MeasureTheory MorseIndex SpectralBands HessianGradient Module
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S

local notation "X" => exactSpace D S
local notation "B" => scalarSpace D S
local notation "g₀" => And.left (reference_solves g 0)
local notation "A" => operator g g₀ 0 1

private def scalarMap (n : ℕ) : B n →ₗ[ℝ] X n where
  toFun v := ⟨(D).op v.val,v.val,v.property,rfl⟩
  map_add' v w := Subtype.ext ((D).op.map_add v.val w.val)
  map_smul' t v := Subtype.ext ((D).op.map_smul t v.val)

private theorem scalar_onto (n : ℕ) : Function.Surjective (scalarMap g n) := by
  intro z
  obtain ⟨v,hv,eqn⟩ := z.property
  exact ⟨⟨v,hv⟩,Subtype.ext eqn⟩

private def rawLift (n : ℕ) : X n →ₗ[ℝ] B n :=
  ((scalarMap g n).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (scalar_onto g n))).choose

private theorem rawLift_image (n : ℕ) (z : X n) : (D).op ((rawLift g n z).val) = z.val := by
  have eqn := ((scalarMap g n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (scalar_onto g n))).choose_spec
  exact congrArg (fun F : X n →ₗ[ℝ] X n => (F z).val) eqn

omit [T2Space M] [I.Boundaryless] in
private theorem measured_inj : Function.Injective (smoothAsLp g) :=
  (AddMonoidHomClass.isometry_of_norm (smoothAsLp g) (norm_smoothAsLp g)).injective

private def basedLinear : Domain g →ₗ[ℝ] Domain g where
  toFun := GaugePrimitive.basedPart g g₀ 0 1
  map_add' v w := by
    apply measured_inj g
    simp only [GaugePrimitive.basedPart,map_add,map_sub,ShiftedHessian.kernelTest_measured]
    abel
  map_smul' t v := by
    apply measured_inj g
    simp only [GaugePrimitive.basedPart,map_smul,map_sub,ShiftedHessian.kernelTest_measured,smul_sub]
    rfl

/-- A single linear choice of smooth based representative, independent of the trajectory. -/
def potentialLift (n : ℕ) : X n →ₗ[ℝ] Domain g :=
  (basedLinear g).comp ((B n).subtype.comp (rawLift g n))

theorem potentialLift_preimage (n : ℕ) (z : X n) :
    ∃ v ∈ scalarSpace (D) (S) n, (D).op v = z.val ∧
      potentialLift g n z = GaugePrimitive.basedPart g g₀ 0 1 v :=
  ⟨(rawLift g n z).val,(rawLift g n z).property,rawLift_image g n z,rfl⟩

/-- The fixed physical inverse recovering the based time component from an
exact magnetic coordinate on every trial window. -/
def measuredPrimitive : SectionL2 g →L[ℝ] SectionL2 g :=
  (graphValue g g₀ 0 1).comp (ShiftedHessian.inverse g g₀ 0 1).toContinuousLinearMap

theorem measuredPrimitive_action (v : Domain g) :
    measuredPrimitive g (smoothAsLp g (A v)) =
      smoothAsLp g (GaugePrimitive.basedPart g g₀ 0 1 v) := by
  let u := GaugePrimitive.basedPart g g₀ 0 1 v
  let x := GraphHilbert.testGraph A u
  have inc : graphValue g g₀ 0 1 x = smoothAsLp g u :=
    (graphValue_test g g₀ 0 1 u).trans (physicalEquiv_coe g u)
  have act : graphAction g g₀ 0 1 x = smoothAsLp g (A v) := by
    rw [← GaugePrimitive.basedPart_action g g₀ 0 1 v]
    exact (graphAction_test g g₀ 0 1 u).trans (physicalEquiv_coe g _)
  have eqn := ShiftedHessian.inverse_shift g g₀ 0 1 x
  rw [inc,act,GaugePrimitive.basedPart_projection g g₀ 0 1 v,add_zero] at eqn
  exact (congrArg (graphValue g g₀ 0 1) eqn).trans inc

theorem potentialLift_measured (n : ℕ) (z : X n) :
    smoothAsLp g (potentialLift g n z) = measuredPrimitive g (smoothAsLp g z.val) := by
  change smoothAsLp g (GaugePrimitive.basedPart g g₀ 0 1 (rawLift g n z).val) = _
  rw [← measuredPrimitive_action,← rawLift_image g n z]
  rfl

theorem potentialLift_action (n : ℕ) (z : X n) : (D).op (S (potentialLift g n z)) = z.val := by
  let v := (rawLift g n z).val
  have fixed : S v = v := ((mem_scalarSpace D S n v).mp (rawLift g n z).property).2
  change A (S (GaugePrimitive.basedPart g g₀ 0 1 v)) = z.val
  rw [GaugePrimitive.scalar_based_action g g₀ 0 1 S
    (GaugeModes.square_commutes (CoulombAction.scalar_symm g) (D).symmetric
      (GaugeModes.scalar_square g (reference_solves g 0))),fixed]
  exact rawLift_image g n z

/-- Every exact finite connection row is minus the spatial derivative of the
same scalar used in its unprojected spinor phase column. -/
theorem potentialLift_field (n : ℕ) (z : X n) (x : M) :
    field g z.val x =
      (fun j => -g.frame.deriv j (fun y => (field g (potentialLift g n z) y).2.2) x,0,0) := by
  have rows := congrFun (GaugeModes.scalar_image g (reference_solves g 0) (potentialLift g n z)) x
  rw [← potentialLift_action g n z]
  apply rows.trans
  change (_, (field g (potentialLift g n z) x).2.2 • (Complex.I • (Real.sqrt (2*0) • (0 : Spinor))), (0:ℝ)) = _
  rw [smul_zero,smul_zero,smul_zero]

theorem potentialLift_phase (n : ℕ) (z : X n) (v : Domain g) :
    trialPhase g n v z = smoothAsLp g (CoulombAction.phaseTest g (potentialLift g n z) v) :=
  phase_primitive_test g n v (rawLift g n z).val z (rawLift_image g n z)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
