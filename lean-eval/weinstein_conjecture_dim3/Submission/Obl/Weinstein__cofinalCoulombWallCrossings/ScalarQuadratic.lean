-- Adapted from this LOT tree, o070/x0183 at fb27250, ScalarQuadratic.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, ScalarQuadratic.lean.
-- Adapted from this LOT tree, o060/x0157 at 0465cd0, ScalarQuadratic.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombScalarPrimitive

/-! # The based scalar inside the physical quadratic Hessian equation -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.SpinorFrame
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves onSmooth scalarBlock)
open Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SpatialFiberMaps
open Set Filter Function MeasureTheory HessianGradient
open scoped Manifold ContDiff GraphHilbert VariationHilbert Topology

private theorem scalar_quadratic_left (v w : Variation) : quadraticFiber (scalarBlock v) w = 0 := by
  rw [quadraticFiber_apply,←fiberEquiv.map_zero]
  apply congrArg fiberEquiv
  change ((fun j => (1/2:ℝ)*realPair (Complex.I • cliff j 0) w.2.1),
    (∑ j, w.1 j • (Complex.I • cliff j 0))+(Complex.I*(w.2.2:ℂ)) • (0:Spinor),0) = (0,0,0)
  simp [←cliffL_apply,realPair]
  rfl

private theorem scalar_quadratic_right (v w : Variation) : quadraticFiber v (scalarBlock w) =
    GaugePrimitive.phaseFiber w v := by
  rw [quadraticFiber_apply,GaugePrimitive.phaseFiber_apply]
  apply congrArg fiberEquiv
  change ((fun j => (1/2:ℝ)*realPair (Complex.I • cliff j v.2.1) 0),
    (∑ j : Fin 3, (0:ℝ) • (Complex.I • cliff j v.2.1))+(Complex.I*(w.2.2:ℂ)) • v.2.1,0) =
      (0,w.2.2 • (Complex.I • v.2.1),0)
  simp only [realPair,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero,Complex.zero_re,zero_smul,
    Finset.sum_const_zero,zero_add,Pi.zero_def]
  rw [mul_comm Complex.I, mul_smul,Complex.coe_smul]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "X" => GraphHilbert.Space A
local notation "K" => GraphHilbert.testGraph A
local notation "L" => graphL4 g h₀ 0 1
local notation "U" => Submission.Obl.Weinstein__stationaryWindowActionConcentration.ShiftedHessian.inverse g h₀ 0 1
local notation "S" => onSmooth g scalarBlock
local notation "Z" => powerMap g h₀ 0 1 0 scalarBlock
local notation "Q" => graphBilinear g h₀ 0 1 quadraticFiber
local notation "D" => graphBilinear g h₀ 0 1 GaugePrimitive.phaseFiber

theorem graph_scalar_left (v w : X) : Q (Z v) w = 0 := by
  apply isClosed_property2 (p := fun v w : X => Q (Z v) w = 0) (GraphHilbert.dense_testGraph A) _ _ v w
  · exact isClosed_eq (((Q).continuous.comp ((Z).continuous.comp continuous_fst)).clm_apply continuous_snd)
      continuous_const
  · intro u z
    rw [powerMap_test]
    change Q (K (S u)) (K z) = 0
    apply Lp.ext
    filter_upwards [graphBilinear_test g h₀ 0 1 quadraticFiber (S u) z, Lp.coeFn_zero (E := Fiber) (p := 2) (μ := g.vol)] with y hy hz
    rw [hy,hz]
    exact scalar_quadratic_left _ _

theorem graph_scalar_right (v w : X) : Q v (Z w) = D w v := by
  apply isClosed_property2 (p := fun v w : X => Q v (Z w) = D w v) (GraphHilbert.dense_testGraph A) _ _ v w
  · exact isClosed_eq (((Q).continuous.comp continuous_fst).clm_apply ((Z).continuous.comp continuous_snd))
      (((D).continuous.comp continuous_snd).clm_apply continuous_fst)
  · intro u z
    rw [powerMap_test]
    change Q (K u) (K (S z)) = D (K z) (K u)
    apply Lp.ext
    filter_upwards [graphBilinear_test g h₀ 0 1 quadraticFiber u (S z),
      graphBilinear_test g h₀ 0 1 GaugePrimitive.phaseFiber z u] with y hy hz
    rw [hy,hz]
    exact scalar_quadratic_right _ _

open scoped ENNReal NNReal
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Subtracting the recovered scalar from a spatial graph vector incorporates
the full nonlocal spinor phase into its ordinary local quadratic term. -/
theorem quadratic_scalar_potential (v : X) (y : SectionL2 g) :
    Q (v-scalarPotential g h y) (v-scalarPotential g h y) =
      Q v v-GaugePrimitive.phaseMap g h₀ 0 1 (L v) y := by
  change Q (v-Z (U y)) (v-Z (U y)) = Q v v-D (U y) v
  simp only [map_sub,sub_apply,graph_scalar_left,sub_zero,graph_scalar_right]
  rw [← graph_scalar_right g h (Z (U y)) (U y),graph_scalar_left,sub_zero]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior
