-- Adapted from o003/x0008, 72758f7, Submission/Obl/Disk__nontrivialFundamentalGroup/ChartIntegral.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CollisionPullback
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Integrability from an extension on a compact coordinate chart

For the tetrahedron density, multiplying by the determinant of the chart
derivative gives the ordinary evaluation of the pulled-back exterior form.
A continuous extension up to a compact chart boundary therefore gives an
absolute integral on its injective image.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib.TetrahedronIntegral Submission.Lib.DiskGraphForms Submission.Lib.DiskGraphCalculus
open MeasureTheory Set Function
open scoped ContDiff

noncomputable section

private def edgeBasis (i : Fin 6 × Fin 3) : Total :=
  EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i)

private theorem edgeBasis_comp_det (η : Total [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ)
    (L : Total →L[ℝ] Total) :
    (η.compContinuousLinearMap L) edgeBasis = L.det * η edgeBasis := by
  let e := (EuclideanSpace.basisFun (Fin 18) ℝ).toBasis
  let A := (reindexSlots (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18) η).toAlternatingMap
  change A (L.toLinearMap ∘ e) = LinearMap.det L.toLinearMap * A e
  rw [A.eq_smul_basis_det e]
  change A e * e.det (L.toLinearMap ∘ e) = LinearMap.det L.toLinearMap * (A e * e.det e)
  rw [e.det_comp, e.det_self, mul_one, mul_one, mul_comm]

private theorem density_edgeBasis (η : ThreeForm PolarChart) (x : Total) :
    edgeWedge (fun e ↦ pull (edgeProjection e) (interior η) x) edgeBasis = density η x := by
  unfold density
  apply congrArg (edgeWedge (fun e : Fin 6 ↦ pull (edgeProjection e) (interior η) x))
  funext i
  rfl

private theorem wedge_coefficients {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : P →L[ℝ] P) (v : Fin 6 × Fin 3 → P) (c : ℝ)
    (hc : ∀ A : P [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ, (A.compContinuousLinearMap L) v = c * A v)
    (f g : Fin 6 → P [⋀^Fin 3]→L[ℝ] ℝ) (h : ∀ e, f e = (g e).compContinuousLinearMap L) :
    edgeWedge f v = c * edgeWedge g v := by
  rw [funext h, edgeWedge_pullback]
  exact hc (edgeWedge g)

private theorem contDiff_edgeProjection (e : Fin 6) : ContDiff ℝ ∞ (edgeProjection e) := by
  delta edgeProjection parameter vertex
  fun_prop

/-- Exact signed change of density in an arbitrary differentiable chart. -/
theorem density_comp_det (η : ThreeForm PolarChart) {φ : Total → Total} {x : Total}
    (hφ : DifferentiableAt ℝ φ x) :
    edgeWedge (fun e ↦ pull (edgeProjection e ∘ φ) (interior η) x) edgeBasis =
      (fderiv ℝ φ x).det * density η (φ x) := by
  refine (wedge_coefficients (fderiv ℝ φ x) edgeBasis _ (fun A ↦ edgeBasis_comp_det A _) _ (fun e ↦ pull (edgeProjection e) (interior η) (φ x)) ?_).trans
    (congrArg (fun c ↦ (fderiv ℝ φ x).det * c) (density_edgeBasis η (φ x)))
  intro e
  exact (pull_comp_at (interior η) hφ ((contDiff_edgeProjection e).differentiable (by simp) _)).symm

private def chartCoefficient (η : ThreeForm PolarChart) (Φ : Total → Total) (x : Total) : ℝ :=
  edgeWedge (fun e ↦ pull (edgeProjection e ∘ Φ) (interior η) x) edgeBasis

private theorem density_eq_edge_value (θ : ThreeForm PolarChart) {x : Total}
    (g : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ)
    (he : (fun i ↦ pull (edgeProjection i) (interior θ) x) = g) :
    density θ x = edgeWedge g edgeBasis := by
  apply (density_edgeBasis θ x).symm.trans
  exact congrArg (fun f : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ ↦ edgeWedge f edgeBasis) he

private theorem density_eq_chartCoefficient (θ η : ThreeForm PolarChart) (Φ : Total → Total)
    (x : Total) (he : (fun i ↦ pull (edgeProjection i) (interior θ) x) =
      fun i ↦ pull (edgeProjection i ∘ Φ) (interior η) x) :
    density θ x = chartCoefficient η Φ x := density_eq_edge_value θ _ he

private theorem chartCoefficient_eq_det (η : ThreeForm PolarChart) {Φ : Total → Total} {x : Total}
    (hΦ : DifferentiableAt ℝ Φ x) :
    chartCoefficient η Φ x = (fderiv ℝ Φ x).det * density η (Φ x) :=
  density_comp_det η hΦ

/-- If all six edge forms agree with those in a coordinate chart, their
density acquires the signed Jacobian. The named intermediate coefficient
keeps the top-degree permutation sum out of definitional comparisons. -/
theorem density_eq_jacobian_mul (θ η : ThreeForm PolarChart) {Φ : Total → Total}
    {x : Total} (hΦ : DifferentiableAt ℝ Φ x)
    (he : (fun i ↦ pull (edgeProjection i) (interior θ) x) =
      fun i ↦ pull (edgeProjection i ∘ Φ) (interior η) x) :
    density θ x = (fderiv ℝ Φ x).det * density η (Φ x) :=
  (density_eq_chartCoefficient θ η Φ x he).trans (chartCoefficient_eq_det η hΦ)

/-- A compact chart with a smooth extension of all six edge factors gives
absolute integrability on the image of its measurable positive locus. -/
theorem integrableOn_chart_image {p : SmoothLoop} (w : Propagator p)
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
    fun x hx ↦ ((differentiableAt_density w (hc hx)).continuousAt.comp
      (hφ x hx).continuousAt).continuousWithinAt
  apply Integrable.mono hint ((hdet.abs.smul hd).aestronglyMeasurable hs)
  filter_upwards [ae_restrict_mem (μ := volume) hs] with x hx
  have h := (congrArg (fun f : Total [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ ↦ f edgeBasis) (he x hx)).trans
    (density_comp_det w.form (hL x hx).differentiableAt)
  change ‖|(L x).det| • density w.form (φ x)‖ ≤ ‖F x edgeBasis‖
  rw [h]
  simp [L, Real.norm_eq_abs, smul_eq_mul]

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
