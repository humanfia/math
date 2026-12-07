-- Adapted from this LOT tree, o070/x0171 at deb4397, GaugePrimitive.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, GaugePrimitive.lean.
-- Adapted from this LOT tree, o060/x0156 at a685781, GaugePrimitive.lean.
-- Adapted from this LOT tree, o060/x0157 at 4cedf9a, GaugePrimitive.lean.
-- Adapted from this LOT tree, o058/x0146 at 0c7f537, GaugePrimitive.lean.
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.ShiftedHessian
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.GraphRellich

/-! # The infinitesimal spinor phase from a based scalar gauge primitive -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GaugePrimitive

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open Set MeasureTheory UniformSpace SpectralBands HessianGradient
open scoped Manifold ContDiff Topology ENNReal NNReal GraphHilbert VariationHilbert

/-- Multiplication of the spinor by the infinitesimal unitary phase of the scalar. -/
def phaseFiber : Variation →L[ℝ] Variation →L[ℝ] Fiber :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := Fiber)).bilinearComp gaugePart
    (fiberEquiv.toContinuousLinearMap.comp HessianGradient.phase)

theorem phaseFiber_apply (v w : Variation) : phaseFiber v w =
    fiberEquiv (0,v.2.2 • (Complex.I • w.2.1),0) := by
  change v.2.2 • fiberEquiv (HessianGradient.phase w) = _
  rw [← map_smul,phase_apply]
  apply congrArg fiberEquiv
  exact Prod.ext (smul_zero _) (Prod.ext rfl (smul_zero _))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {base : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ base.spinor) (r τ : ℝ)

local notation "A" => operator g hu r τ
local notation "J" => graphValue g hu r τ
local notation "T" => graphAction g hu r τ
local notation "L" => graphL4 g hu r τ
local notation "P" => ShiftedHessian.kernelProjection g hu r τ
local notation "U" => ShiftedHessian.inverse g hu r τ

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have e : (4:ℝ≥0)⁻¹+4⁻¹=2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num),ENNReal.coe_ofNat] using congrArg (fun k : ℝ≥0 => (k:ℝ≥0∞)) e

/-- The shifted inverse puts an arbitrary measured source in the spatial L⁴ space.
On the action of a scalar orthogonal to the reference kernel it returns that scalar. -/
def primitive : SectionL2 g →L[ℝ] Lp Variation 4 g.vol := (L).comp (U).toContinuousLinearMap

theorem primitive_compact : IsCompactOperator (primitive g hu r τ) :=
  (Submission.Obl.Weinstein__stationaryWindowActionConcentration.VariationHilbert.graphL4_compact g hu r τ).comp_clm
    (U).toContinuousLinearMap

theorem primitive_action (v : GraphHilbert.Space A) (based : P (J v) = 0) :
    primitive g hu r τ (T v) = L v := by
  have e := ShiftedHessian.inverse_shift g hu r τ v
  rw [based,add_zero] at e
  exact congrArg L e

/-- With the spinor coefficient fixed, map an exact-connection source to its
spinor gauge velocity. The definition extends continuously to every measured source. -/
def phaseMap : Lp Variation 4 g.vol →L[ℝ] SectionL2 g →L[ℝ] SectionL2 g :=
  ((phaseFiber.holderL g.vol 4 4 2).bilinearComp (primitive g hu r τ)
    (ContinuousLinearMap.id ℝ (Lp Variation 4 g.vol))).flip

theorem phaseMap_compact (w : Lp Variation 4 g.vol) : IsCompactOperator (phaseMap g hu r τ w) :=
  (primitive_compact g hu r τ).clm_comp ((phaseFiber.holderL g.vol 4 4 2).flip w)

theorem phaseMap_action (v w : GraphHilbert.Space A) (based : P (J v) = 0) :
    phaseMap g hu r τ (L w) (T v) = graphBilinear g hu r τ phaseFiber v w := by
  change (phaseFiber.holderL g.vol 4 4 2) (primitive g hu r τ (T v)) (L w) = _
  rw [primitive_action g hu r τ v based]
  rfl

/-- Exact identification of the smooth Coulomb phase row, with no cutoff error. -/
theorem phaseMap_test (v w : Domain g) (based : P (smoothAsLp g v) = 0) :
    (fun y => phaseMap g hu r τ (smoothAsL4 g w) (smoothAsLp g (A v)) y) =ᵐ[g.vol]
      (fun y => fiberEquiv (0,(field g v y).2.2 • (Complex.I • (field g w y).2.1),0)) := by
  let G := GraphHilbert.testGraph A
  have bv : P (J (G v)) = 0 := by
    rw [show J (G v) = smoothAsLp g v from (graphValue_test g hu r τ v).trans (physicalEquiv_coe g v)]
    exact based
  have e := phaseMap_action g hu r τ (G v) (G w) bv
  rw [show L (G w) = smoothAsL4 g w from graphL4_test g hu r τ w,
    show T (G v) = smoothAsLp g (A v) from (graphAction_test g hu r τ v).trans (physicalEquiv_coe g _)] at e
  rw [e]
  exact (graphBilinear_test g hu r τ phaseFiber v w).mono fun y hy => hy.trans (phaseFiber_apply _ _)

/-- Subtract the smooth nullvector from a smooth primitive. This leaves its
Hessian image fixed and makes the inverse recover the primitive exactly. -/
def basedPart (v : Domain g) : Domain g :=
  v - ShiftedHessian.kernelTest g hu r τ (smoothAsLp g v)

theorem basedPart_action (v : Domain g) : A (basedPart g hu r τ v) = A v := by
  rw [basedPart,map_sub,ShiftedHessian.kernelTest_action,sub_zero]

theorem basedPart_projection (v : Domain g) : P (smoothAsLp g (basedPart g hu r τ v)) = 0 := by
  let : CompleteSpace (graphAction g hu r τ).range := (hessian_closed_range g hu r τ).2.completeSpace_coe
  rw [basedPart,map_sub,ShiftedHessian.kernelTest_measured,map_sub,sub_eq_zero]
  exact ((T).rangeᗮ.starProjection_eq_self_iff.mpr ((T).rangeᗮ.starProjection_apply_mem _)).symm

/-- On an arbitrary smooth action column the phase uses its based potential. -/
theorem phaseMap_test_action (v w : Domain g) :
    (fun y => phaseMap g hu r τ (smoothAsL4 g w) (smoothAsLp g (A v)) y) =ᵐ[g.vol]
      (fun y => fiberEquiv (0,(field g (basedPart g hu r τ v) y).2.2 •
        (Complex.I • (field g w y).2.1),0)) := by
  simpa only [basedPart_action] using
    phaseMap_test g hu r τ (basedPart g hu r τ v) w (basedPart_projection g hu r τ v)

/-- Simultaneous uniform compactness of the phase velocities on a bounded
graph set of spinors and an arbitrary bounded set of measured sources. -/
theorem compact_range (R S : ℝ) :
    ∃ K : Set (SectionL2 g), IsCompact K ∧
      ∀ (w : GraphHilbert.Space A) (y : SectionL2 g), ‖w‖ ≤ R → ‖y‖ ≤ S →
        phaseMap g hu r τ (L w) y ∈ K := by
  obtain ⟨B,hB,incB⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := (L).toLinearMap)
    (Submission.Obl.Weinstein__stationaryWindowActionConcentration.VariationHilbert.graphL4_compact g hu r τ) R
  obtain ⟨C,hC,incC⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := (primitive g hu r τ).toLinearMap) (primitive_compact g hu r τ) S
  let f (v : Lp Variation 4 g.vol × Lp Variation 4 g.vol) := (phaseFiber.holderL g.vol 4 4 2) v.1 v.2
  refine ⟨f '' (C ×ˢ B),(hC.prod hB).image
    (((phaseFiber.holderL g.vol 4 4 2).continuous.comp continuous_fst).clm_apply continuous_snd),?_⟩
  intro w y hw hy
  exact ⟨(primitive g hu r τ y,L w),⟨incC ⟨y,mem_closedBall_zero_iff.mpr hy,rfl⟩,
    incB ⟨w,mem_closedBall_zero_iff.mpr hw,rfl⟩⟩,rfl⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GaugePrimitive
