-- Adapted from this LOT tree, o058/x0145 at 1273089, TimeCore.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.PowerRegularity

/-! # Smooth spatial representatives of all time derivatives -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set Filter Function MeasureTheory UniformSpace ShiftedHessian
open scoped Topology ContDiff Manifold
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem SmoothLift.smooth {G : X →L[ℝ] X} {k : ℕ} {x : ℝ → X} (h : SmoothLift G k x) : ContDiff ℝ ∞ x := by
  obtain ⟨w,cw,hw⟩ := h
  exact (funext hw : (G^k) ∘ w = x) ▸ ((G^k).contDiff.comp cw)

theorem SmoothLift.derivative {G : X →L[ℝ] X} {k : ℕ} {x : ℝ → X} (h : SmoothLift G k x) :
    SmoothLift G k (deriv x) := by
  obtain ⟨w,cw,hw⟩ := h
  refine ⟨deriv w,(contDiff_infty_iff_deriv.mp cw).2,fun t => ?_⟩
  have h := (G^k).hasFDerivAt.comp_hasDerivAt t ((contDiff_infty_iff_deriv.mp cw).1 t).hasDerivAt
  have eq : (G^k) ∘ w = x := funext hw
  rw [eq] at h
  exact h.deriv.symm

theorem SmoothLift.iterated {G : X →L[ℝ] X} {k : ℕ} {x : ℝ → X} (h : SmoothLift G k x) (m : ℕ) :
    SmoothLift G k (iteratedDeriv m x) := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ m ih => simpa only [iteratedDeriv_succ] using ih.derivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

local notation "A" => operator g hu r t
local notation "G" => graphInverse g hu r t
local notation "V" => inverseCoreLinear g hu r t

theorem smooth_core_of_powers {x : GraphHilbert.Space A} (hx : ∀ k : ℕ, ∃ z, (G^k) z = x) :
    ∃ w : Domain g, GraphHilbert.testGraph A w = x := by
  obtain ⟨res⟩ := hessian_resolution_of_weak_eigen g hu 0 0 (fun e W h => weakEigen_smooth_rep g 0 u 0 e hu h)
  obtain ⟨d,hd⟩ := smooth_rep_of_all_powers g hu res (x := GraphHilbert.inclusion A x) (by
    intro m
    obtain ⟨z,eq⟩ := hx m
    obtain ⟨s,hs,cv⟩ := mem_closure_iff_seq_limit.mp (GraphHilbert.dense_testGraph A z)
    choose y hy using hs
    have lim : Tendsto (fun n => GraphHilbert.testGraph A (y n)) atTop (𝓝 z) := by simpa only [hy] using cv
    obtain ⟨C,hC⟩ := lim.cauchySeq.isBounded_range.exists_norm_le
    have h1 := (uniformOrder_one_iff g hu r t y).mpr
      ⟨(C:ℝ)^2,fun n => pow_le_pow_left₀ (norm_nonneg _) (hC _ (mem_range_self n)) 2⟩
    have hm := inverse_pow_order g hu r t m 0 y h1.1
    rw [Nat.zero_add] at hm
    let v n := (V^m) (y n)
    obtain ⟨D,hD⟩ := bounded_power_of_order g hu m v hm
    apply SpectralApproximation.of_approx res (v := v) _ (operator_symmetric g hu 0 0) hD
    have conv := ((GraphHilbert.inclusion A).continuous.tendsto x).comp (eq ▸ ((G^m).continuous.tendsto z).comp lim)
    simpa only [comp_def,graphInverse_pow_test,GraphHilbert.inclusion_testGraph,v] using conv)
  exact ⟨d,GraphHilbert.inclusion_injective A (operator_symmetric g hu r t)
    ((GraphHilbert.inclusion_testGraph A d).trans hd)⟩

theorem time_core {x : ℝ → GraphHilbert.Space A} (hx : ∀ k, SmoothLift G k x) :
    ∃ v : ℕ → ℝ → Domain g, ∀ j s, GraphHilbert.testGraph A (v j s) = iteratedDeriv j x s := by
  choose v hv using fun j s => smooth_core_of_powers g hu r t (x := iteratedDeriv j x s) (fun k => by
    obtain ⟨w,_,hw⟩ := (hx k).iterated j
    exact ⟨w s,hw s⟩)
  exact ⟨v,hv⟩

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers
