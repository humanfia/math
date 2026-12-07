-- Adapted from this LOT tree, o058/x0145 at a1a6253, MonopoleFlowLimit.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, MonopoleFlowLimit.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.MonopoleCompact
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowWeakLimit
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralApproximation
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.StrongProjected

/-! # Entire trajectories of the spectral monopole approximations -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.MonopoleFlowLimit

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set Metric MeasureTheory Filter UniformSpace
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

/-- Bounded entire trajectories of the physical spectral cutoffs converge
subsequentially, uniformly on compact time intervals in L² and L⁴. Their
graph-valued limit satisfies the actual centered gauge-fixed monopole flow,
tested against every physical L² section. The coupling may vary with time. -/
theorem monopole_flow_subsequence
    (b : DiscreteSpectral.Resolution (operator g hu r 1))
    (p : SectionL2 g) (ρ : ℝ → ℝ) {S : ℝ} (hρ : ∀ t, |ρ t| ≤ S)
    (x : ℕ → ℝ → GraphHilbert.Space (operator g hu r 1)) {R : ℝ} (hR : 0 ≤ R)
    (bound : ∀ n t, ‖x n t‖ ≤ R)
    (flow : ∀ n t, HasDerivAt (fun s => graphValue g hu r 1 (x n s))
      (-(Galerkin.projection b (physicalEquiv g) n (monopoleResidual g hu r (x n t,ρ t) - p))) t) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → GraphHilbert.Space (operator g hu r 1)), StrictMono φ ∧
      (∀ t, ‖v t‖ ≤ R) ∧ Continuous (fun t => (graphValue g hu r 1 (v t),graphL4 g hu r 1 (v t))) ∧
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn
        (fun n t => (graphValue g hu r 1 (x (φ n) t),graphL4 g hu r 1 (x (φ n) t)))
        (fun t => (graphValue g hu r 1 (v t),graphL4 g hu r 1 (v t))) atTop K) ∧
      ∀ (y : SectionL2 g) t, HasDerivAt (fun s => inner ℝ y (graphValue g hu r 1 (v s)))
        (-inner ℝ y (monopoleResidual g hu r (v t,ρ t) - p)) t := by
  let J := graphValue g hu r 1
  let A := graphAction g hu r 1
  let L := graphL4 g hu r 1
  let B := quadraticFiber.holderL g.vol 4 4 2
  let P := Galerkin.projection b (physicalEquiv g)
  let f t := couplingColumn g (ρ t)-p
  have hinj : Function.Injective J := (physicalEquiv g).injective.comp
    (GraphHilbert.inclusion_injective _ (operator_symmetric g hu r 1))
  have hf (t : ℝ) : ‖f t‖ ≤ ‖couplingColumn g‖*S+‖p‖ := by
    apply (norm_sub_le _ _).trans
    apply add_le_add_left
    exact ((couplingColumn g).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hρ t) (norm_nonneg _))
  have residual (t : ℝ) (w : GraphHilbert.Space (operator g hu r 1)) :
      monopoleResidual g hu r (w,ρ t) - p = A w + B (L w) (L w) + f t := by
    change (A w + couplingColumn g (ρ t)) + B (L w) (L w) - p = A w + B (L w) (L w) + (couplingColumn g (ρ t)-p)
    abel
  obtain ⟨C,hC,est⟩ := MonopoleCompact.graph_interpolation g hu r 1
  have vel (n : ℕ) (t : ℝ) : HasDerivAt (fun s => J (x n s)) (-(P n (A (x n t)+B (L (x n t)) (L (x n t))+f t))) t := by
    rw [← residual]
    exact flow n t
  obtain ⟨φ,v,hφ,hv,hc,hlim,weak⟩ := FlowEquation.projected_gradient_compact J A L hinj
    (physical_graph_compact g hu r 1) (MonopoleCompact.graphL4_compact g hu r 1) hC est B P
    (Galerkin.projection_bound b _) (fun n => (Galerkin.target b (physicalEquiv g) n).starProjection_isSymmetric)
    (Galerkin.projection_tendsto b _) f hf x hR bound vel
  refine ⟨φ,v,hφ,hv,hc,hlim,fun y t => ?_⟩
  rw [residual]
  exact weak y t

/-- For true finite-mode trajectories and a bounded Lipschitz coupling, the
limit is continuous in the full Hessian graph norm, and its physical
derivative satisfies the unprojected equation in strong L². -/
theorem strong_monopole_flow
    (b : DiscreteSpectral.Resolution (operator g hu r 1))
    (p : SectionL2 g) (ρ : ℝ → ℝ) {S : ℝ} (hρ : ∀ t, |ρ t| ≤ S) {D : ℝ≥0} (lip : LipschitzWith D ρ)
    (x : ℕ → ℝ → GraphHilbert.Space (operator g hu r 1)) {R : ℝ} (hR : 0 ≤ R)
    (bound : ∀ n t, ‖x n t‖ ≤ R) (modes : ∀ n t, x n t ∈ Galerkin.modes b n)
    (flow : ∀ n t, HasDerivAt (fun s => graphValue g hu r 1 (x n s))
      (-(Galerkin.projection b (physicalEquiv g) n (monopoleResidual g hu r (x n t,ρ t) - p))) t) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → GraphHilbert.Space (operator g hu r 1)), StrictMono φ ∧
      (∀ t, ‖v t‖ ≤ R) ∧ Continuous v ∧
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (x ∘ φ) v atTop K) ∧
      ∀ t, HasDerivAt (fun s => graphValue g hu r 1 (v s)) (-(monopoleResidual g hu r (v t,ρ t) - p)) t := by
  let L := graphL4 g hu r 1
  let B := quadraticFiber.holderL g.vol 4 4 2
  let F := physicalEquiv g
  let A := operator g hu r 1
  let f (s : ℝ) := couplingColumn g s - p
  have hc : Continuous f := (couplingColumn g).continuous.sub continuous_const
  have hcomp : IsCompact (f '' Icc (-S) S) := isCompact_Icc.image hc
  have inS (t : ℝ) : f (ρ t) ∈ f '' Icc (-S) S := ⟨ρ t,abs_le.mp (hρ t),rfl⟩
  have hlip : LipschitzWith (‖couplingColumn g‖₊ * D) (f ∘ ρ) := by
    apply LipschitzWith.comp _ lip
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro s t
    change dist (couplingColumn g s-p) (couplingColumn g t-p) ≤ _
    rw [dist_sub_right]
    exact (couplingColumn g).lipschitzWith.dist_le_mul s t
  have residual (t : ℝ) (w : GraphHilbert.Space A) : monopoleResidual g hu r (w,ρ t)-p =
      F (GraphHilbert.action A w) + B (L w) (L w) + f (ρ t) := by
    change (F (GraphHilbert.action A w)+couplingColumn g (ρ t)) + B (L w) (L w) - p =
      F (GraphHilbert.action A w)+B (L w) (L w)+(couplingColumn g (ρ t)-p)
    abel
  obtain ⟨C,hC,est⟩ := MonopoleCompact.graph_interpolation g hu r 1
  obtain ⟨φ,v,hφ,hv,cv,hlim,de⟩ := StrongProjected.entire_limit b F (operator_symmetric g hu r 1)
    (hessian_graph_inclusion_compact g hu r 1) L (MonopoleCompact.graphL4_compact g hu r 1)
    hC est B (f ∘ ρ) hcomp inS hlip x hR bound modes
    (fun n t => by rw [Function.comp_apply,← residual]; exact flow n t)
  refine ⟨φ,v,hφ,hv,cv,hlim,fun t => ?_⟩
  rw [residual]
  exact de t

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.MonopoleFlowLimit
