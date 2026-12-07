import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CollisionPullback
import Mathlib.MeasureTheory.Function.Jacobian
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.ChartIntegral

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, ChartIntegral.lean. -/

/-!
# Integrability from an extension on a compact coordinate chart

For the tetrahedron density, multiplying by the determinant of the chart
derivative gives the ordinary evaluation of the pulled-back exterior form.
A continuous extension up to a compact chart boundary therefore gives an
absolute integral on its injective image.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.DiskGraphForms Submission.Lib.DiskGraphCalculus
open MeasureTheory Set Function
open scoped ContDiff

noncomputable section

private def edgeBasis (i : Fin 6 × Fin 3) : Total :=
  EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i)

private theorem density_edgeBasis (η : ThreeForm PolarChart) (x : Total) :
    edgeWedge (fun e ↦ pull (edgeProjection e) (interior η) x) edgeBasis = density η x := by
  unfold density
  apply congrArg (edgeWedge (fun e : Fin 6 ↦ pull (edgeProjection e) (interior η) x))
  funext i
  rfl

private theorem contDiff_edgeProjection (e : Fin 6) : ContDiff ℝ ∞ (edgeProjection e) := by
  delta edgeProjection parameter vertex
  fun_prop

private theorem chart_density_det (η : ThreeForm PolarChart) {φ : Total → Total} {x : Total}
    (hφ : DifferentiableAt ℝ φ x) :
    edgeWedge (fun e ↦ pull (edgeProjection e ∘ φ) (interior η) x) edgeBasis =
      (fderiv ℝ φ x).det * density η (φ x) := by
  refine Eq.trans ?_ (Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.density_comp_det η hφ)
  exact congrArg (fun b : Fin 6 × Fin 3 → Total ↦
    edgeWedge (fun e ↦ pull (edgeProjection e ∘ φ) (interior η) x) b) (by rfl)

private theorem density_of_edges (A : ThreeForm PolarChart) (F : Fin 6 → ThreeForm Total)
    (h : ∀ e, pull (edgeProjection e) (interior A) = F e) :
    density A = fun y ↦ edgeWedge (fun e ↦ F e y) edgeBasis := by
  funext y
  calc
    density A y = edgeWedge (fun e ↦ pull (edgeProjection e) (interior A) y) edgeBasis :=
      (density_edgeBasis A y).symm
    _ = edgeWedge (fun e ↦ F e y) edgeBasis :=
      congrArg (fun U : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ ↦ edgeWedge U edgeBasis)
        (funext (fun e ↦ congrFun (h e) y))

private theorem continuousAt_edge_evaluation {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (F : Fin k → ThreeForm P) (v : Fin k × Fin 3 → P) {z : P} (hF : ∀ e, ContDiffAt ℝ ∞ (F e) z) :
    ContinuousAt (fun y ↦ edgeWedge (fun e ↦ F e y) v) z :=
  (ContinuousAlternatingMap.apply ℝ P ℝ v).continuous.continuousAt.comp (smoothAt_edge_product F hF).continuousAt

theorem SquarePairForm.continuousAt_density (w : SquarePairForm) {z : Total} (hz : z ∈ configurations) :
    ContinuousAt (density w.form) z := by
  let F (e : Fin 6) := pull (edgeProjection e) (interior w.form)
  have hf (e : Fin 6) : ContDiffAt ℝ ∞ (F e) z := by
    let q := edgeProjection e z
    have hd : q.2.2 - q.2.1 ≠ 0 := sub_ne_zero.mpr (hz.2.ne (show
      (![1,2,3,2,3,3] e : Fin 4) ≠ ![0,0,0,1,1,2] e by fin_cases e <;> decide))
    exact smoothAt_pull (contDiff_edgeProjection e).contDiffAt (smoothAt_pull (smooth_pairToPolar hd)
      (w.smooth (pairToPolar q) hz.1 (norm_nonneg _) (NormedSpace.norm_normalize_eq_one_iff.mpr hd)))
  rw [density_of_edges w.form F (fun _ ↦ rfl)]
  exact continuousAt_edge_evaluation F edgeBasis hf

/-- A compact chart with a smooth extension of all six edge factors gives
absolute integrability on the image of its measurable positive locus. -/
theorem integrableOn_chart_image (w : SquarePairForm)
    {φ : Total → Total} {K s : Set Total} (hφ : ∀ x ∈ s, ContDiffAt ℝ ∞ φ x) (hK : IsCompact K)
    (hs : MeasurableSet s) (hsK : s ⊆ K) (hinj : InjOn φ s) (hc : MapsTo φ s configurations)
    {F : Total → Total [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ} (hF : ContinuousOn F K)
    (he : ∀ x ∈ s, F x = edgeWedge (fun e ↦ pull (edgeProjection e ∘ φ) (interior w.form) x)) :
    IntegrableOn (density w.form) (φ '' s) := by
  let L := fderiv ℝ φ
  have hL (x : Total) (hx : x ∈ s) : HasFDerivAt φ (L x) x := ((hφ x hx).differentiableAt (by simp)).hasFDerivAt
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (fun x hx ↦ (hL x hx).hasFDerivWithinAt) hinj]
  let G (x : Total) := F x edgeBasis
  have hG : ContinuousOn G K :=
    (ContinuousAlternatingMap.apply ℝ Total ℝ edgeBasis).continuous.comp_continuousOn hF
  have hint := (ContinuousOn.integrableOn_compact (μ := volume) hK hG).mono_set hsK
  have hdet : ContinuousOn (fun x ↦ (L x).det) s := fun x hx ↦
    (ContinuousLinearMap.continuous_det.continuousAt.comp ((hφ x hx).fderiv_right (m := ∞) (by simp)).continuousAt).continuousWithinAt
  have hd : ContinuousOn (fun x ↦ density w.form (φ x)) s :=
    fun x hx ↦ ((w.continuousAt_density (hc hx)).comp
      (hφ x hx).continuousAt).continuousWithinAt
  apply Integrable.mono hint ((hdet.abs.smul hd).aestronglyMeasurable hs)
  filter_upwards [ae_restrict_mem (μ := volume) hs] with x hx
  have h := (congrArg (fun f : Total [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ ↦ f edgeBasis) (he x hx)).trans
    (chart_density_det w.form (hL x hx).differentiableAt)
  change ‖|(L x).det| • density w.form (φ x)‖ ≤ ‖F x edgeBasis‖
  rw [h]
  simp [L, Real.norm_eq_abs, smul_eq_mul]

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
