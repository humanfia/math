-- Adapted from this LOT tree, o070/x0183 at fb27250, SpatialFiberMaps.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, SpatialFiberMaps.lean.
-- Adapted from this LOT tree, o060/x0157 at 9f97645, SpatialFiberMaps.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ShiftPowers
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.GraphValues

/-! # Fiber endomorphisms on every shifted spatial graph domain

The extension from a bounded graph core uses the estimates of this LOT tree,
o062, ReferenceFlow/GraphPowerProduct.lean and ReferenceFlow/WordEvaluation.lean.
-/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SpatialFiberMaps

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth onMeasured onMeasured_smooth)
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ShiftedHessian
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set Filter Function MeasureTheory UniformSpace
open scoped Topology ContDiff Manifold
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

local notation "A" => operator g hu r t
local notation "J" => graphValue g hu r t
local notation "G" => graphInverse g hu r t
local notation "V" => inverseCoreLinear g hu r t
local notation "U" => forwardCore g hu r t
local notation "X" => GraphHilbert.Space A

/-- Apply the same fiber endomorphism on every section, conjugated to the
base graph space by the kth power of the shifted inverse. -/
def powerMap (k : ℕ) (F : Variation →L[ℝ] Variation) : X →L[ℝ] X :=
  let down := (V^k).comp (GraphHilbert.value A).toLinearMap
  let row := (onSmooth g F).comp down
  let q := (GraphHilbert.testGraph A).comp ((U^k).comp row)
  let L := SobolevExtension.linear q (by
    let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
    intro y hy
    have h₁ := (uniformOrder_one_iff g hu r t (fun n => GraphHilbert.value A (y n))).mpr
      ⟨1,fun n => by
        change ‖(y n : X)‖^2 ≤ 1
        rw [Completion.norm_coe]
        exact pow_le_one₀ (norm_nonneg _) (hy n)⟩
    have high := inverse_pow_order g hu r t k 1 _ h₁
    have projected : UniformOrder g.frame g.vol (1+k) (fun n => field g (row (y n))) :=
      uniformOrder_coefficient g.frame g.vol (1+k) («A» := fun _ => F) contMDiff_const
        (fun n => field_smooth g (down (y n))) high
    have bounded := forward_pow_order g hu r t k 1 _ projected
    obtain ⟨b,hb⟩ := (uniformOrder_one_iff g hu r t _).mp bounded
    exact ⟨Real.sqrt b,fun n => Real.le_sqrt_of_sq_le (hb n)⟩)
  L.extend Completion.toComplL

theorem powerMap_test (k : ℕ) (F : Variation →L[ℝ] Variation) (v : Domain g) :
    powerMap g hu r t k F (GraphHilbert.testGraph A v) =
      GraphHilbert.testGraph A ((U^k) (onSmooth g F ((V^k) v))) := by
  unfold powerMap
  exact ContinuousLinearMap.extend_eq _ Completion.denseRange_coe (Completion.isUniformInducing_coe _)
    ((GraphHilbert.value A).symm v)

/-- The conjugated endomorphism still acts on the actual measured field. -/
theorem powerMap_value (k : ℕ) (F : Variation →L[ℝ] Variation) (x : X) :
    J ((G^k) (powerMap g hu r t k F x)) = onMeasured g F (J ((G^k) x)) := by
  let P := powerMap g hu r t k F
  refine (GraphHilbert.dense_testGraph A).induction_on (p := fun v => J ((G^k) (P v)) = onMeasured g F (J ((G^k) v))) x
    (isClosed_eq ((J).continuous.comp ((G^k).continuous.comp P.continuous))
      ((onMeasured g F).continuous.comp ((J).continuous.comp (G^k).continuous))) ?_
  intro w
  simp only [P,powerMap_test,graphInverse_pow_test,inverse_forward_pow,graphValue_test,physicalEquiv_coe,onMeasured_smooth]

/-- Commutation on the completed graph powers, without a smoothness
assumption on the input section. -/
theorem powerMap_commute (k : ℕ) (F : Variation →L[ℝ] Variation) (x : X) :
    (G^k) (powerMap g hu r t k F x) = powerMap g hu r t 0 F ((G^k) x) := by
  apply ((physicalEquiv g).injective.comp (GraphHilbert.inclusion_injective A (operator_symmetric g hu r t)))
  exact (powerMap_value g hu r t k F x).trans (powerMap_value g hu r t 0 F ((G^k) x)).symm

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SpatialFiberMaps
