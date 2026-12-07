-- Adapted from this LOT tree, o058/x0146 at fb4a70a, WindowEquation.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralSeries

/-! # Linear graph windows of a physical weak evolution -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.WindowEquation

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin
open SpectralShell SpectralSeries FlowCoordinates UniformSpace Filter Set
open scoped Topology RealInnerProductSpace

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

def path (u : C(ℝ,Y)) (n : ℕ) : C(ℝ,GraphHilbert.Space A) :=
  ⟨fun t => sectionOn b F (Galerkin.indices b n) (u t),
    ((lift b _).continuous.comp (coordinates b F _).continuous).comp u.continuous⟩

/-- The physical row of a reconstructed graph window is the orthogonal projection. -/
theorem projection (y : Y) (n : ℕ) :
    F (GraphHilbert.inclusion A (sectionOn b F (Galerkin.indices b n) y)) = Galerkin.projection b F n y := by
  classical
  let S := Galerkin.indices b n
  let v := F (GraphHilbert.inclusion A (sectionOn b F S y))
  have he : v = ∑ i ∈ S, inner ℝ (F (b.basis i)) y • F (b.basis i) := by
    simp only [v,sectionOn,included_lift,coordinates_apply,map_sum,map_smul,← S.sum_coe_sort]
  have mem : v ∈ Galerkin.target b F n := by
    rw [he]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
  have ortho : Orthonormal ℝ (fun i => F (b.basis i)) := b.basis.orthonormal.comp_linearIsometryEquiv F
  let ℓ := innerSL ℝ (y-v)
  have sub : Galerkin.target b F n ≤ ℓ.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change inner ℝ (y-v) (F (b.basis i)) = 0
    rw [real_inner_comm,inner_sub_right,he,ortho.inner_right_sum (fun j => inner ℝ (F (b.basis j)) y) hi,
      sub_self]
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero mem (fun w hw => sub hw)).symm

theorem ode (u f : C(ℝ,Y)) (eqn : Equation b F u f) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => F (GraphHilbert.inclusion A (path b F u n s)))
      (-(F (GraphHilbert.action A (path b F u n t)) + Galerkin.projection b F n (f t))) t := by
  let S := Galerkin.indices b n
  let R := F.toContinuousLinearEquiv.toContinuousLinearMap.comp ((GraphHilbert.inclusion A).comp (lift b S))
  have d := R.hasFDerivAt.comp_hasDerivAt t (derivative b F u f eqn S t)
  apply d.congr_deriv
  rw [map_sub,map_neg]
  change -F (GraphHilbert.inclusion A (lift b S (FlowPropagation.diagonal _ _))) -
    F (GraphHilbert.inclusion A (sectionOn b F S (f t))) = _
  rw [← action_lift,projection]
  change -F (GraphHilbert.action A (path b F u n t))- _ = -(_+_)
  abel

theorem projected_uniform (z : C(ℝ,Y)) (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n t => Galerkin.projection b F n (z t)) z atTop K := by
  have h := compact_tail b F (hK.image z.continuous)
  exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    (Metric.tendstoUniformlyOn_iff.mp h ε hε).mono fun n hn t ht => hn _ (mem_image_of_mem _ ht)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.WindowEquation
