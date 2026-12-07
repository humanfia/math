-- Adapted from this LOT tree, o070/x0183 at fb27250, CoulombScalarPrimitive.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, CoulombScalarPrimitive.lean.
-- Adapted from this LOT tree, o060/x0157 at 3917143, CoulombScalarPrimitive.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SpatialFiberMaps
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.BasedSpinorBound

/-! # A scalar graph primitive for the closed exact-connection projection -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves onSmooth onMeasured scalarBlock)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.ShiftedHessian (inverse inverse_shift)
open Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SpatialFiberMaps
open Set Function MeasureTheory SpectralBands HessianGradient
open scoped Manifold ContDiff GraphHilbert VariationHilbert Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "X" => GraphHilbert.Space A
local notation "K" => GraphHilbert.testGraph A
local notation "J" => graphValue g h₀ 0 1
local notation "T" => graphAction g h₀ 0 1
local notation "U" => inverse g h₀ 0 1
local notation "S" => onSmooth g scalarBlock
local notation "Z" => powerMap g h₀ 0 1 0 scalarBlock

/-- Retain the connection and spinor rows of a physical field. -/
def spatialRows : Variation →L[ℝ] Variation := ContinuousLinearMap.id ℝ Variation - scalarBlock

local notation "P" => powerMap g h₀ 0 1 0 spatialRows

theorem spatial_graph_split (x : X) : P x = x-Z x := by
  refine (GraphHilbert.dense_testGraph A).induction_on x
    (isClosed_eq (P).continuous (continuous_id.sub (Z).continuous)) ?_
  intro v
  simp only [powerMap_test,pow_zero,one_apply_eq_self,← map_sub]
  apply congrArg K
  exact field_injective g rfl

theorem scalar_graph_idem (x : X) : Z (Z x) = Z x := by
  refine (GraphHilbert.dense_testGraph A).induction_on x
    (isClosed_eq ((Z).continuous.comp (Z).continuous) (Z).continuous) ?_
  intro v
  simp only [powerMap_test,pow_zero,one_apply_eq_self]
  exact congrArg K (field_injective g rfl)

/-- Recover the scalar component of the shifted inverse. -/
def scalarPotential : SectionL2 g →L[ℝ] X := (Z).comp (U).toContinuousLinearMap

theorem spatial_potential_zero (y : SectionL2 g) : P (scalarPotential g h y) = 0 := by
  rw [spatial_graph_split]
  exact sub_eq_zero.mpr (scalar_graph_idem g h (U y)).symm

/-- On a smooth exact column the recovered scalar is precisely the scalar
row of its based representative. -/
theorem scalarPotential_test (w : Domain g) :
    scalarPotential g h (smoothAsLp g (A (S w))) =
      K (S (GaugePrimitive.basedPart g h₀ 0 1 (S w))) := by
  let d := GaugePrimitive.basedPart g h₀ 0 1 (S w)
  have hj : J (K d) = smoothAsLp g d := (graphValue_test g h₀ 0 1 d).trans (physicalEquiv_coe g d)
  have ht : T (K d) = smoothAsLp g (A (S w)) :=
    ((graphAction_test g h₀ 0 1 d).trans (physicalEquiv_coe g _)).trans
      (congrArg (smoothAsLp g) (GaugePrimitive.basedPart_action g h₀ 0 1 _))
  have inv := inverse_shift g h₀ 0 1 (K d)
  rw [ht,hj,GaugePrimitive.basedPart_projection,add_zero] at inv
  change Z (U (smoothAsLp g (A (S w)))) = _
  rw [inv,powerMap_test]
  rfl

private theorem scalar_action_rows (w : Domain g) (p : M) :
    field g (A (S w)) p = (fun j => -g.frame.deriv j (fun y => (field g w y).2.2) p,0,0) := by
  rw [reference_scalar_column]
  exact Submission.Obl.Weinstein__irreducibleActionHalfArcs.scalar_hessian g
    (u := referenceConfig a) (fun y => (field g w y).2.2) p

variable [ConnectedSpace M]

/-- The actual Hessian action of the scalar primitive recovers every element
of the closed exact source space, including nonsmooth sources. -/
theorem scalarPotential_action (y : SectionL2 g) :
    T (scalarPotential g h (exactProjection g y)) = exactProjection g y := by
  let : (exactConnections g).HasOrthogonalProjection := by
    let : CompleteSpace (exactConnections g) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    infer_instance
  have mem := (exactConnections g).starProjection_apply_mem y
  change exactProjection g y ∈ closure (range (fun w : Domain g => smoothAsLp g (referenceHessian g (S w)))) at mem
  refine closure_minimal (t := {z | T (scalarPotential g h z) = z}) ?_
    (isClosed_eq ((T).continuous.comp (scalarPotential g h).continuous) continuous_id) mem
  rintro _ ⟨w,rfl⟩
  change T (scalarPotential g h (smoothAsLp g (referenceHessian g (S w)))) = _
  rw [← reference_scalar_column g h,scalarPotential_test,graphAction_test,physicalEquiv_coe]
  apply congrArg (smoothAsLp g)
  apply field_injective g
  funext p
  rw [← reference_scalar_column g h,scalar_action_rows,scalar_action_rows]
  simp_rw [based_scalar_gradient g h]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior
