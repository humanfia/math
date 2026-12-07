import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.CurvatureCoordinates
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.CoordinateSlices

open Set Filter
open scoped Topology ContDiff Manifold
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__PIC__adapted_frame_model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M] {n : ℕ}

/-- The concrete coordinate diffusion term is nonpositive at a supporting maximum
on the full intrinsic orthonormal frame bundle. -/
theorem geometric_diffusion_maximum
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S) (hD : ConnectionTests g D S)
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hR : RepresentsCurvature D S R)
    (e : Module.Basis (Fin n) ℝ E) (x₀ : M) {t : ℝ} (ht : t ∈ S)
    {y : E} (hy : y ∈ (extChartAt I x₀).target)
    (horth : ∀ i j, gco e g x₀ i j (t, y) = if i = j then 1 else 0)
    (L : (Fin n → Fin n → Fin n → Fin n → ℝ) →L[ℝ] ℝ)
    (hmax : ∀ q : M, ∀ V : Fin n → E,
      (∀ i j, (g t).inner q (V i) (V j) = if i = j then 1 else 0) →
      L (intrinsicArray (metricAt (g t) q) (R t q) V) ≤
        L (fun i j k l => coordinateCurvature g S e x₀ i j k l (t, y))) :
    L (roughLaplacian (fun a c i j k l =>
      curvatureHessian (fun a => pd (S ×ˢ (extChartAt I x₀).target) (0, e a))
        (gco e g x₀) (invMat (gco e g x₀)) a c i j k l (t, y))) ≤ 0 := by
  let U := (extChartAt I x₀).target
  let G := fun i j z => gco e g x₀ i j (t, z)
  let C := fun i j k l z => coordinateCurvature g S e x₀ i j k l (t, z)
  have hG (i j : Fin n) : ContDiffOn ℝ ∞ (G i j) U :=
    (coordinateMetric_smooth g S hg e x₀ i j).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨ht, hz⟩)
  have hC (i j k l : Fin n) : ContDiffOn ℝ ∞ (C i j k l) U :=
    (coordinateCurvature_smooth g S hS hg e x₀ i j k l).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨ht, hz⟩)
  have hdet : ∀ z ∈ U, (Matrix.of fun i j => G i j z).det ≠ 0 :=
    fun z hz => det_ne_zero_of_mem e g x₀ hz
  have hsymm : ∀ i j, G i j = G j i := by
    intro i j
    funext z
    exact gco_symm e g x₀ i j (t, z)
  have hsupport (z : E) (hz : z ∈ U) (F : Fin n → Fin n → ℝ)
      (hF : ∀ i j, matrixForm (fun a c => G a c z) (F i) (F j) = if i = j then 1 else 0) :
      L (pull (fun i j k l => C i j k l z) F) ≤ L (fun i j k l => C i j k l y) := by
    let q := (extChartAt I x₀).symm z
    have hq : q ∈ (chartAt H x₀).source := by
      simpa [q] using (extChartAt I x₀).map_target hz
    have hqz : extChartAt I x₀ q = z := (extChartAt I x₀).right_inv hz
    let W := fun i => frameMap I x₀ q (e i)
    let V := fun i => ∑ a, F i a • W a
    have hV (i j : Fin n) : (g t).inner q (V i) (V j) = if i = j then 1 else 0 := by
      change metricAt (g t) q (∑ a, F i a • W a) (∑ a, F j a • W a) = _
      rw [metric_combination]
      have hmat : (fun a c => metricAt (g t) q (W a) (W c)) = fun a c => G a c z := by
        funext a c
        convert (gco_eq_frame e g x₀ t hq a c).symm.trans (by rw [hqz]) using 1 <;>
          simp only [metricAt, frameBasis_apply, W, G] <;> rfl
      rw [hmat]
      exact hF i j
    have hW : intrinsicArray (metricAt (g t) q) (R t q) W = fun i j k l => C i j k l z := by
      funext i j k l
      exact (coordinateCurvature_eq g D S hS hg hD R hR e x₀ q hq ht i j k l).trans
        (by rw [hqz])
    have hv := hmax q V hV
    rw [intrinsicArray_combination, hW] at hv
    exact hv
  have hm := coordinate_hessian_maximum (isOpen_extChartAt_target x₀) hy
    (fun a => e a) G hG hsymm hdet C hC horth L hsupport
  convert hm using 1
  congr 1
  ext i j k l
  simp only [roughLaplacian]
  apply Finset.sum_congr rfl
  intro a _
  exact (christ_hessian_slice_on hS (isOpen_extChartAt_target x₀) (fun a => e a)
    (coordinateMetric_smooth g S hg e x₀) (fun p hp => det_ne_zero_of_mem e g x₀ hp.2)
    (coordinateCurvature_smooth g S hS hg e x₀) ht hy a a i j k l).symm

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
