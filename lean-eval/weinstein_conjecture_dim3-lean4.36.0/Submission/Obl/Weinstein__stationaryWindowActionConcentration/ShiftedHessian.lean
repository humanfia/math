-- Adapted from this LOT tree, o058/x0147 at 7a7615f, ShiftedHessian.lean.
-- Adapted from this LOT tree, o028/x0139 at 28a70e1, ShiftedHessian.lean.
-- The projected inverse is adapted from this LOT tree, o008/x0017, PerturbedGraph.lean.
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.HigherGraph
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # Inverse of the physical Hessian after projection onto its smooth kernel -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration.ShiftedHessian

open Set Filter Function
open scoped Topology RealInnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Projecting the value coordinate onto the cokernel completes the graph
  operator to an isomorphism. The kernel lifts all its weak zero modes. -/
theorem projected_invertible (J T : X →L[ℝ] Y) (hj : Injective J) (hc : IsClosed (T.range : Set Y))
    (green : ∀ x y, ⟪T x,J y⟫ = ⟪J x,T y⟫)
    (lift : ∀ w ∈ T.rangeᗮ, ∃ k, J k = w ∧ T k = 0) :
    (T + T.rangeᗮ.starProjection.comp J).IsInvertible := by
  let : CompleteSpace T.range := hc.completeSpace_coe
  let Z := T.rangeᗮ
  let P := Z.starProjection
  let S := T + P.comp J
  have proj_mem {w : Y} (hw : w ∈ Z) : P w = w := Submodule.starProjection_eq_self_iff.mpr hw
  have proj_T (x : X) : P (T x) = 0 :=
    Z.starProjection_apply_eq_zero_iff.mpr (T.range.le_orthogonal_orthogonal ⟨x,rfl⟩)
  have ker : S.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change T x + P (J x) = 0 at hx
    have px := congrArg P hx
    rw [map_add,proj_T,zero_add,proj_mem (Z.starProjection_apply_mem _),map_zero] at px
    change P (J x) = 0 at px
    have tx : T x = 0 := by simpa only [px,add_zero] using hx
    have jz : J x ∈ Z := by
      apply (Submodule.mem_orthogonal _ _).mpr
      rintro _ ⟨y,rfl⟩
      change ⟪T y,J x⟫ = 0
      rw [green,tx,inner_zero_right]
    exact hj ((proj_mem jz).symm.trans (px.trans J.map_zero.symm))
  have onto : Surjective S := by
    intro y
    have hy : y-P y ∈ T.range := by
      have hh := Z.sub_starProjection_mem_orthogonal y
      simpa only [Z,Submodule.orthogonal_orthogonal] using hh
    obtain ⟨x,hx⟩ := hy
    change T x = y-P y at hx
    have hz : P y - P (J x) ∈ Z := Z.sub_mem (Z.starProjection_apply_mem _) (Z.starProjection_apply_mem _)
    obtain ⟨k,hk,hk₀⟩ := lift _ hz
    refine ⟨x+k,?_⟩
    change T (x+k) + P (J (x+k)) = y
    rw [map_add,map_add,map_add,hx,hk₀,hk,proj_mem hz]
    abel
  exact ⟨ContinuousLinearEquiv.ofBijective S ker (LinearMap.range_eq_top.mpr onto),rfl⟩

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open MeasureTheory UniformSpace
open scoped Manifold ContDiff
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

local notation "A" => operator g hu r t
local notation "J" => graphValue g hu r t
local notation "T" => graphAction g hu r t
local instance rangeComplete : CompleteSpace (graphAction g hu r t).range :=
  (hessian_closed_range g hu r t).2.completeSpace_coe

/-- Orthogonal projection onto the physical nullspace. -/
def kernelProjection : SectionL2 g →L[ℝ] SectionL2 g :=
  (graphAction g hu r t).rangeᗮ.starProjection

local notation "P" => kernelProjection g hu r t

private theorem shifted_invertible : (T + (P).comp J).IsInvertible := by
  apply projected_invertible J T
    ((physicalEquiv g).injective.comp (GraphHilbert.inclusion_injective _ (operator_symmetric g hu r t)))
    (hessian_closed_range g hu r t).2 (physical_graph_green g hu r t)
  intro w hw
  obtain ⟨d,hd,hzero⟩ := smooth_cokernel g hu r t hw
  refine ⟨GraphHilbert.testGraph A d,(graphValue_test g hu r t d).trans hd,?_⟩
  rw [graphAction_test,hzero]
  simp

/-- The inverse of the Hessian plus the orthogonal projection onto its nullspace. -/
def inverse : SectionL2 g ≃L[ℝ] GraphHilbert.Space A :=
  (shifted_invertible g hu r t).choose.symm

theorem shift_inverse (y : SectionL2 g) :
    T (inverse g hu r t y) + P (J (inverse g hu r t y)) = y := by
  change (T + (P).comp J) _ = _
  rw [← (shifted_invertible g hu r t).choose_spec]
  exact (shifted_invertible g hu r t).choose.apply_symm_apply _

theorem inverse_shift (x : GraphHilbert.Space A) :
    inverse g hu r t (T x + P (J x)) = x := by
  change inverse g hu r t ((T + (P).comp J) x) = _
  rw [← (shifted_invertible g hu r t).choose_spec]
  exact (shifted_invertible g hu r t).choose.symm_apply_apply _

/-- Every projected source is represented by a smooth nullvector. -/
def kernelTest (w : SectionL2 g) : Domain g :=
  (smooth_cokernel g hu r t ((T).rangeᗮ.starProjection_apply_mem w)).choose

theorem kernelTest_measured (w : SectionL2 g) :
    smoothAsLp g (kernelTest g hu r t w) = P w := by
  rw [← physicalEquiv_coe]
  exact (smooth_cokernel g hu r t ((T).rangeᗮ.starProjection_apply_mem w)).choose_spec.1

theorem kernelTest_action (w : SectionL2 g) : A (kernelTest g hu r t w) = 0 :=
  (smooth_cokernel g hu r t ((T).rangeᗮ.starProjection_apply_mem w)).choose_spec.2

theorem kernelTest_norm_le (w : SectionL2 g) : ‖kernelTest g hu r t w‖ ≤ ‖w‖ := by
  rw [← norm_smoothAsLp, kernelTest_measured]
  exact (graphAction g hu r t).rangeᗮ.norm_starProjection_apply_le w

private theorem inverse_core_exists (y : Domain g) :
    ∃ d : Domain g, GraphHilbert.testGraph A d = inverse g hu r t (smoothAsLp g y) ∧
      A d = y - kernelTest g hu r t (J (inverse g hu r t (smoothAsLp g y))) := by
  let x := inverse g hu r t (smoothAsLp g y)
  apply Weinstein__boundedCoulombGauge.SmoothFredholm.smooth_solution_of_graph g hu r t
  apply (physicalEquiv g).injective
  change T x = physicalEquiv g _
  rw [Completion.coe_sub,map_sub,physicalEquiv_coe,physicalEquiv_coe,kernelTest_measured]
  exact eq_sub_of_add_eq (shift_inverse g hu r t _)

/-- The smooth representative of the shifted inverse on a smooth source. -/
def inverseCore (y : Domain g) : Domain g := (inverse_core_exists g hu r t y).choose

theorem inverseCore_test (y : Domain g) :
    GraphHilbert.testGraph A (inverseCore g hu r t y) = inverse g hu r t (smoothAsLp g y) :=
  (inverse_core_exists g hu r t y).choose_spec.1

theorem inverseCore_action (y : Domain g) :
    A (inverseCore g hu r t y) = y - kernelTest g hu r t (J (inverse g hu r t (smoothAsLp g y))) :=
  (inverse_core_exists g hu r t y).choose_spec.2

end Submission.Obl.Weinstein__stationaryWindowActionConcentration.ShiftedHessian
