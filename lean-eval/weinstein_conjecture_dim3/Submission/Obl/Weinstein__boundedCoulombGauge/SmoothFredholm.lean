-- Adapted from this LOT tree, o008/x0023 at 6af30d4, SmoothFredholm.lean.
import Submission.Obl.Weinstein__boundedCoulombGauge.InhomogeneousHessian
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.PhysicalFredholm

/-! # Smooth Fredholm alternative for the framed Hessian -/

noncomputable section

namespace Submission.Obl.Weinstein__boundedCoulombGauge.SmoothFredholm

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
  (graphAction smooth_cokernel hessian_closed_range)
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert (Domain operator operator_symmetric
  field field_smooth ofSmooth L2 physicalEquiv physicalEquiv_coe smoothAsLp_ae inner_test_section)
open Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert (Space inclusion action testGraph
  inclusion_testGraph action_testGraph green inclusion_injective)
open Set Filter Function MeasureTheory UniformSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

local notation "A" => operator g hu r t

private theorem identify (x : L2 g) (v : Domain g)
    (eq : (fun p => physicalEquiv g x p) =ᵐ[g.vol] fun p => fiberEquiv (field g v p)) : (v : L2 g) = x := by
  apply (physicalEquiv g).injective
  rw [physicalEquiv_coe]
  exact Lp.ext ((smoothAsLp_ae g v).trans eq.symm)

/-- A graph-domain solution with smooth source is itself represented by a smooth
section, and the differential Hessian takes that section to the given source. -/
theorem smooth_solution_of_graph (x : Space A) (y : Domain g) (hx : action A x = (y : L2 g)) :
    ∃ v : Domain g, testGraph A v = x ∧ A v = y := by
  let W := physicalEquiv g (inclusion A x)
  let f (p : M) := fiberEquiv (field g y p)
  have hf : ContMDiff I 𝓘(ℝ,Fiber) ∞ f := fiberEquiv.contDiff.contMDiff.comp (field_smooth g y)
  have eqn : WeakChart.WeakEquation g r u t W f := by
    intro v hv
    let d := ofSmooth g hv
    have h := (green A (operator_symmetric g hu r t) x (testGraph A d)).symm
    rw [inclusion_testGraph,action_testGraph,hx,inner_test_section,inner_test_section,physicalEquiv_coe] at h
    apply h.trans (integral_congr_ae ?_)
    filter_upwards [smoothAsLp_ae g y] with p hp
    rw [hp]
    rfl
  obtain ⟨v,hv,he⟩ := WeakChart.smooth_of_weak_equation g r t W hu hf eqn
  let d := ofSmooth g (fiberEquiv.symm.contDiff.contMDiff.comp hv)
  have hd : (d : L2 g) = inclusion A x := identify g _ d (by
    change (fun p => W p) =ᵐ[g.vol] fun p => fiberEquiv (fiberEquiv.symm (v p))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using he)
  have xeq : testGraph A d = x := (inclusion_injective A (operator_symmetric g hu r t))
    ((inclusion_testGraph A d).trans hd)
  refine ⟨d,xeq,Completion.coe_injective _ ?_⟩
  simpa only [← xeq,action_testGraph] using hx

/-- Split a smooth source by orthogonal projection onto the cokernel. The
complement is in the closed range, and regularity lifts its graph preimage
to a smooth one. -/
theorem preimage_mod_kernel [I.Boundaryless] (y : Domain g) :
    ∃ x z : Domain g, A z = 0 ∧ A x + z = y := by
  let K := (graphAction g hu r t).range
  let W := physicalEquiv g (y : L2 g)
  have closed : IsClosed (K : Set (SectionL2 g)) := (hessian_closed_range g hu r t).2
  let _ : CompleteSpace K := closed.completeSpace_coe
  obtain ⟨z,hz,hker⟩ := smooth_cokernel g hu r t (K.sub_starProjection_mem_orthogonal W)
  obtain ⟨v,hv⟩ := K.starProjection_apply_mem W
  have heq : action A v = ((y-z : Domain g) : L2 g) := by
    apply (physicalEquiv g).injective
    rw [Completion.coe_sub, map_sub, hz]
    change graphAction g hu r t v = W - (W - K.starProjection W)
    rw [sub_sub_cancel]
    exact hv
  obtain ⟨x,_,hx⟩ := smooth_solution_of_graph g hu r t v (y-z) heq
  exact ⟨x,z,hker,by rw [hx,sub_add_cancel]⟩

end Submission.Obl.Weinstein__boundedCoulombGauge.SmoothFredholm
