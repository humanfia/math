-- Adapted from this LOT tree, o060/x0158 at 8979324e, SlabExtension.lean.
import Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabRows
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Extending a bounded spinor off an interior measurement slab -/

noncomputable section
namespace Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Interval Topology

private theorem smooth_clock {S T : ℝ} (hs : 0 ≤ S) (hst : S+2 ≤ T) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, θ t ∈ Icc (-T) T) ∧
      ∀ t ∈ Icc (-S) S, θ =ᶠ[𝓝 t] id := by
  let f : ContDiffBump (0:ℝ) := ⟨S+1,S+2,by linarith,by linarith⟩
  refine ⟨fun t => f t * t,f.contDiff.mul contDiff_id,fun t => ?_,fun t ht => ?_⟩
  · apply abs_le.mp
    change |f t*t| ≤ T
    by_cases ht : |t| ≤ T
    · rw [abs_mul,abs_of_nonneg f.nonneg]
      exact (mul_le_mul_of_nonneg_right f.le_one (abs_nonneg t)).trans (by simpa only [one_mul] using ht)
    · have out : f.rOut ≤ dist t 0 := by rw [Real.dist_eq,sub_zero]; exact hst.trans (le_of_not_ge ht)
      rw [f.zero_of_le_dist out,zero_mul,abs_zero]
      linarith
  · have mem : t ∈ ball (0:ℝ) f.rIn := by
      rw [mem_ball,Real.dist_eq,sub_zero]
      exact (abs_le.mpr ht).trans_lt (by dsimp [f]; linarith)
    filter_upwards [isOpen_ball.mem_nhds mem] with s hs
    rw [f.one_of_mem_closedBall (ball_subset_closedBall hs),one_mul,id_eq]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Freeze the time argument of the spinor smoothly outside a slightly smaller
interval. On its interior the spinor and its velocity agree exactly. -/
theorem extend {h : OneForm I (M := M)} {ρ : ℝ → ℝ} (cρ : Continuous ρ)
    {u : Cylinder I M} {K ε T S : ℝ} (obs : Observed g h ρ u K ε T) (hS : 0 ≤ S) (hT : S+2 ≤ T) :
    ∃ v : Cylinder I M, (∀ z, realPair (v.Φ z) (v.Φ z) ≤ K) ∧ Observed g h ρ v K ε S ∧
      v.gain g ρ = u.gain g ρ := by
  obtain ⟨θ,hθ,range,eqn⟩ := smooth_clock hS hT
  let v : Cylinder I M := ⟨u.B,fun q => u.Φ (θ q.1,q.2),u.smoothB,
    u.smoothΦ.comp ((hθ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)⟩
  have cap (z : ℝ × M) : realPair (v.Φ z) (v.Φ z) ≤ K := obs.spin _ (range _) _
  have small := obs.restrict g cρ hS (by linarith : S ≤ T)
  have rate (t : ℝ) (ht : t ∈ Icc (-S) S) (x : M) : v.spinVelocity (t,x) = u.spinVelocity (t,x) := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [eqn t ht] with s hs
    change u.Φ (θ s,x) = u.Φ (s,x)
    rw [hs,id_eq]
  have phi (t : ℝ) (ht : t ∈ Icc (-S) S) : (fun y => v.Φ (t,y)) = fun y => u.Φ (t,y) :=
    funext fun y => congrArg (fun s => u.Φ (s,y)) (eqn t ht).eq_of_nhds
  refine ⟨v,cap,⟨fun t _ y => cap _,?_,?_⟩,rfl⟩
  · refine le_trans (le_of_eq (intervalIntegral.integral_congr fun t ht => ?_)) small.kinetic
    have ht' := uIcc_of_le (neg_le_self hS) ▸ ht
    apply integral_congr_ae
    filter_upwards with y
    change (∑ j, (u.velocity (t,y) j)^2) + realPair (v.spinVelocity (t,y)) (v.spinVelocity (t,y)) = _
    rw [rate t ht' y]
    rfl
  · refine le_trans (le_of_eq (intervalIntegral.integral_congr fun t ht => ?_)) small.errors
    have ht' := uIcc_of_le (neg_le_self hS) ▸ ht
    apply integral_congr_ae
    filter_upwards with y
    have eq := congrFun (phi t ht') y
    simp only [defect,magnetic,spinError,rate t ht',eq,phi t ht']
    rfl

end Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation
