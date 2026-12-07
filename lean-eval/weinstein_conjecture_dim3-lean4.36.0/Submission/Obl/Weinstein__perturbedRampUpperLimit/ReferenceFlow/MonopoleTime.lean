-- Adapted from this LOT tree, o058/x0145 at 8f70f9e, MonopoleTime.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SmoothTime
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.MonopoleFlowLimit
import Submission.Lib.FloerContinuationData

/-! # Smooth graph-valued time trajectories for the physical monopole flow -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Set Filter Real
open scoped Topology ContDiff

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Constant ends of a smooth ramp bound all of its derivatives on the whole line. -/
theorem sourceJets_of_constant_ends {p : ℝ → Y} (hp : ContDiff ℝ ∞ p) {a b : Y}
    (ha : ∀ t < 0, p t = a) (hb : ∀ t > 1, p t = b) : SourceJets (fun n => iteratedDeriv n p) := by
  have tail {U : Set ℝ} (hU : IsOpen U) {c : Y} (hc : ∀ t ∈ U, p t = c) (n : ℕ) :
      ∃ d : Y, ∀ t ∈ U, iteratedDeriv n p t = d := by
    induction n with
    | zero => exact ⟨c,by simpa only [iteratedDeriv_zero] using hc⟩
    | succ n ih =>
      obtain ⟨d,hd⟩ := ih
      refine ⟨0,fun t ht => ?_⟩
      have he : iteratedDeriv n p =ᶠ[𝓝 t] (fun _ => d) := Filter.eventually_of_mem (hU.mem_nhds ht) hd
      rw [iteratedDeriv_succ,he.deriv_eq,deriv_const]
  refine ⟨fun n => ?_,fun n t => ?_⟩
  · obtain ⟨l,hl⟩ := tail (U := Iio (0:ℝ)) isOpen_Iio ha n
    obtain ⟨r,hr⟩ := tail (U := Ioi (1:ℝ)) isOpen_Ioi hb n
    obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hp.continuous_iteratedDeriv n (by simp)).continuousOn
    refine ⟨max ‖l‖ (max ‖r‖ B),fun t => ?_⟩
    by_cases h : t < 0
    · rw [hl t h]; exact le_max_left ..
    by_cases h' : 1 < t
    · rw [hr t h']; exact le_max_of_le_right (le_max_left ..)
    exact le_max_of_le_right (le_max_of_le_right (hB t ⟨le_of_not_gt h,le_of_not_gt h'⟩))
  · rw [iteratedDeriv_succ]
    exact (hp.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) t).hasDerivAt

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.MonopoleFlowLimit

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set Metric MeasureTheory Filter UniformSpace CylinderEstimate
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r : ℝ)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h : (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat]
    using congrArg (fun n : ℝ≥0 => (n : ℝ≥0∞)) h

/-- Every bounded strong continuation trajectory for a unit ramp is smooth
in the spatial graph norm. All its time derivatives are bounded there. -/
theorem graph_time_smooth (b : DiscreteSpectral.Resolution (operator g hu r 1))
    (p : SectionL2 g) {ρ : ℝ → ℝ} {a₀ a₁ : ℝ} (hρ : Submission.Lib.FloerContinuationData.UnitRamp a₀ a₁ ρ)
    (x : ℝ → GraphHilbert.Space (operator g hu r 1)) {R : ℝ} (cx : Continuous x) (xr : ∀ t, ‖x t‖ ≤ R)
    (flow : ∀ t, HasDerivAt (fun s => graphValue g hu r 1 (x s)) (-(monopoleResidual g hu r (x t,ρ t)-p)) t) :
    ContDiff ℝ ∞ x ∧ ∀ n : ℕ, ∃ S : ℝ, ∀ t, ‖iteratedDeriv n x t‖ ≤ S := by
  let f (t : ℝ) := couplingColumn g (ρ t)-p
  have src : SourceJets (fun n => iteratedDeriv n f) := sourceJets_of_constant_ends
    (((couplingColumn g).contDiff.comp hρ.1).sub contDiff_const)
    (fun t ht => by change couplingColumn g (ρ t)-p = couplingColumn g a₀-p; rw [hρ.2.1 t ht.le])
    (fun t ht => by change couplingColumn g (ρ t)-p = couplingColumn g a₁-p; rw [hρ.2.2.1 t ht.le])
  obtain ⟨C,hC,est⟩ := MonopoleCompact.graph_interpolation g hu r 1
  apply (spectral_operator b (physicalEquiv g) (operator_symmetric g hu r 1)).smooth_time
    (graphL4 g hu r 1) (quadraticFiber.holderL g.vol 4 4 2) hC est cx xr src
  intro t
  have eq : monopoleResidual g hu r (x t,ρ t)-p =
      graphAction g hu r 1 (x t)+((quadraticFiber.holderL g.vol 4 4 2)
        (graphL4 g hu r 1 (x t)) (graphL4 g hu r 1 (x t)) + iteratedDeriv 0 f t) := by
    rw [iteratedDeriv_zero]
    let T := graphAction g hu r 1
    let Q := (quadraticFiber.holderL g.vol 4 4 2) (graphL4 g hu r 1 (x t)) (graphL4 g hu r 1 (x t))
    change (T (x t) + couplingColumn g (ρ t))+Q-p = T (x t)+(Q+(couplingColumn g (ρ t)-p))
    abel
  exact eq ▸ flow t

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.MonopoleFlowLimit
