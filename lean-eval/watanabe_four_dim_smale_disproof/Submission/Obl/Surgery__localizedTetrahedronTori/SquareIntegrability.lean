import Mathlib
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.Integrability
import Submission.Obl.Surgery__localizedTetrahedronTori.DensityTransport

/-! Integrability of a square pair form via its scalar coefficient on each chart.
The smooth edge estimates and the covers at finite collisions and infinity are
adapted from this LOT tree, o051, Panels/ChartIntegral.lean,
Panels/BoundedIntegral.lean and Panels/Integrability.lean at 9d0fbaf.
Those files credit o003/x0008 at d9c9e16. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.SquareIntegrability

open Submission.Lib.TetrahedronIntegral Submission.Lib.DiskGraphForms
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open MeasureTheory Set Function
open scoped ContDiff

noncomputable section

open private edgeBasis chart_density_det contDiff_edgeProjection from Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.ChartIntegral

open private rows evaluate density_rows from Submission.Obl.Surgery__localizedTetrahedronTori.DensityTransport
open private coeff from Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CapCancellation

private theorem eval_cont (U : Total → Total [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ)
    (v : Fin 6 × Fin 3 → Total) {z : Total} (h : ContinuousAt U z) :
    ContinuousAt (fun y ↦ U y v) z :=
  (ContinuousAlternatingMap.apply ℝ Total ℝ v).continuous.continuousAt.comp h

private theorem coefficient_cont (F : Fin 6 → ThreeForm Total) {z : Total}
    (hF : ∀ e, ContDiffAt ℝ ∞ (F e) z) :
    ContinuousAt (fun y ↦ evaluate (fun e ↦ F e y)) z := by
  unfold evaluate coeff
  exact eval_cont _ _ (smoothAt_edge_product F hF).continuousAt

private theorem density_cont (w : SquarePairForm) {z : Total} (hz : z ∈ configurations) :
    ContinuousAt (density w.form) z := by
  let F (e : Fin 6) := pull (edgeProjection e) (interior w.form)
  have hf (e : Fin 6) : ContDiffAt ℝ ∞ (F e) z := by
    let q := edgeProjection e z
    have hd : q.2.2 - q.2.1 ≠ 0 := sub_ne_zero.mpr (hz.2.ne (show
      (![1,2,3,2,3,3] e : Fin 4) ≠ ![0,0,0,1,1,2] e by fin_cases e <;> decide))
    exact smoothAt_pull (contDiff_edgeProjection e).contDiffAt (smoothAt_pull (smooth_pairToPolar hd)
      (w.smooth (pairToPolar q) hz.1 (norm_nonneg _) (NormedSpace.norm_normalize_eq_one_iff.mpr hd)))
  rw [show density w.form = fun y ↦ evaluate (rows w.form y) from funext (density_rows w.form)]
  exact coefficient_cont F hf

private theorem integral_on_image (d f : Total → ℝ) {φ : Total → Total} {K s : Set Total}
    (hφ : ∀ x ∈ s, ContDiffAt ℝ ∞ φ x) (hK : IsCompact K) (hs : MeasurableSet s)
    (hsK : s ⊆ K) (hinj : InjOn φ s) (hf : ContinuousOn f K)
    (hd : ContinuousOn (fun x ↦ d (φ x)) s)
    (he : ∀ x ∈ s, f x = (fderiv ℝ φ x).det * d (φ x)) : IntegrableOn d (φ '' s) := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (fun x hx ↦ ((hφ x hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) hinj]
  have hL : ContinuousOn (fun x ↦ (fderiv ℝ φ x).det) s := fun x hx ↦
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hφ x hx).fderiv_right (m := ∞) (by simp)).continuousAt).continuousWithinAt
  apply Integrable.mono ((hf.integrableOn_compact hK).mono_set hsK) ((hL.abs.smul hd).aestronglyMeasurable hs)
  filter_upwards [ae_restrict_mem (μ := volume) hs] with x hx
  rw [he x hx]
  simp [Real.norm_eq_abs, smul_eq_mul]

theorem integrable_chart (w : SquarePairForm)
    {φ : Total → Total} {K s : Set Total} (hφ : ∀ x ∈ s, ContDiffAt ℝ ∞ φ x) (hK : IsCompact K)
    (hs : MeasurableSet s) (hsK : s ⊆ K) (hinj : InjOn φ s) (hc : MapsTo φ s configurations)
    {F : Total → Total [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ} (hF : ContinuousOn F K)
    (he : ∀ x ∈ s, F x = edgeWedge (fun e ↦ pull (edgeProjection e ∘ φ) (interior w.form) x)) :
    IntegrableOn (density w.form) (φ '' s) :=
  integral_on_image (density w.form) (fun x ↦ F x edgeBasis) hφ hK hs hsK hinj
    ((ContinuousAlternatingMap.apply ℝ Total ℝ edgeBasis).continuous.comp_continuousOn hF)
    (fun x hx ↦ ((density_cont w (hc hx)).comp (hφ x hx).continuousAt).continuousWithinAt)
    (fun x hx ↦ (congrArg (fun u : Total [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ ↦ u edgeBasis) (he x hx)).trans
      (chart_density_det w.form ((hφ x hx).differentiableAt (by simp))))

private theorem chart_image_integrable (w : SquarePairForm) (s : ℝ × ℝ) (B : ℝ)
    (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) :
    IntegrableOn (density w.form) (configurationChart s.1 π ρ '' chartDomain s B) := by
  let i (e : Fin 6) := π.symm (![0,0,0,1,1,2] e)
  let j (e : Fin 6) := π.symm (![1,2,3,2,3,3] e)
  have hne (e) : i e ≠ j e := by
    apply π.symm.injective.ne
    fin_cases e <;> decide
  obtain ⟨F,hF,he⟩ := exists_collision_form w s.1 ρ contDiff_parameter
    (contDiff_vertex 0) contDiff_chartRatios contDiff_chartCoordinates i j hne
  refine integrable_chart w (fun _ _ ↦ (contDiff_configurationChart s.1 π ρ).contDiffAt)
    (chartBox_isCompact s B)
    (chartDomain_measurableSet s B) (fun _ hx ↦ hx.1) ?_ ?_ (F := F) ?_ ?_
  · exact fun _ hx _ hy ↦ configurationChart_inj _ _ _ hx.2 hy.2
  · exact fun _ hx ↦ configurationChart_mem _ _ _ (chartBox_base hx.1) hx.2
  · exact fun x hx ↦ (hF x (chartBox_base hx) (chartBox_ratios hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [he x hx.2]
    have he' (e : Fin 6) : edgeProjection e ∘ configurationChart s.1 π ρ =
        fun y ↦ (parameter y,sectorPosition s.1 ρ (vertex y 0) (chartRatios y) (chartCoordinates y) (i e),
          sectorPosition s.1 ρ (vertex y 0) (chartRatios y) (chartCoordinates y) (j e)) := by
      funext y
      simp only [Function.comp_apply, edgeProjection,configurationChart,parameter_packConfiguration,vertex_packConfiguration,i,j]
    simp_rw [he']

/-- The actual propagator density is absolutely integrable on every bounded
configuration region, with the integration extending arbitrarily close to
all pair, triple, nested, and total collisions. -/
private theorem bounded (w : SquarePairForm) (B : ℝ) :
    IntegrableOn (density w.form) (boundedConfigurations B) := by
  obtain ⟨charts,hcover⟩ := finite_chart_image_cover
  apply IntegrableOn.mono_set _ (hcover B)
  exact integrableOn_finset_iUnion.mpr fun s _ ↦ integrableOn_finite_iUnion.mpr fun π ↦
    integrableOn_finite_iUnion.mpr fun ρ ↦ chart_image_integrable w s B π ρ

private theorem far_image (c : FarSector) (w : SquarePairForm)
    {R M : ℝ} (hR : 1 < R) (hRM : R < M) (hfar : FarSector.exteriorBeyond w R)
    (hbound : ∀ q ∈ square, ∀ y : E, ‖y‖ ≤ R → ‖w.coordinates.point q y‖ < M) :
    IntegrableOn (density w.form) (c.toConfiguration '' c.domain R M) := by
  obtain ⟨F,hF,he⟩ := FarSector.smooth_form c w hR hRM hfar hbound
  exact integrable_chart w (fun _ hx ↦ c.smoothAt_toConfiguration hx) (c.compact_box R M)
    (c.measurable_domain R M) (fun _ hx ↦ hx.1) (c.injOn_toConfiguration R M)
    (fun _ hx ↦ c.configuration_mem (zero_lt_one.trans (hR.trans hRM)) hRM hx)
    (fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt) he

/-- Absolute integrability of the six-edge density over the full domain
used to define Propagator.integral, including collisions and infinity. -/
theorem integrable (w : SquarePairForm) :
    IntegrableOn (density w.form) configurations := by
  obtain ⟨R₀,hR₀,he⟩ := w.exterior
  obtain ⟨R₁,_,hz⟩ := density_zero_two_outside w
  let R := max R₀ R₁
  have hR : 1 < R := hR₀.trans_le (le_max_left _ _)
  have hfar : FarSector.exteriorBeyond w R :=
    fun z hb hn hl ↦ he z hb hn ((le_max_left _ _).trans_lt hl)
  obtain ⟨M,hM,hRM,hbound⟩ := w.coordinates.exists_endpoint_bound R
  obtain ⟨charts,hcharts⟩ := finite_far_cover
  let part (s : ℝ × ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (i : Fin 4)
      (a : {a : Fin 4 // a ≠ i}) : Set Total :=
    let c : FarSector := ⟨s,π,ρ,i,a.val,a.prop⟩
    c.toConfiguration '' c.domain R M
  let U := ⋃ s ∈ charts, ⋃ π, ⋃ ρ, ⋃ i, ⋃ a, part s π ρ i a
  have hInt : IntegrableOn (density w.form) U :=
    integrableOn_finset_iUnion.mpr fun s _ ↦ integrableOn_finite_iUnion.mpr fun π ↦
      integrableOn_finite_iUnion.mpr fun ρ ↦ integrableOn_finite_iUnion.mpr fun i ↦
        integrableOn_finite_iUnion.mpr fun a ↦
          far_image ⟨s,π,ρ,i,a.val,a.prop⟩ w hR hRM hfar hbound
  apply IntegrableOn.of_inter_support Submission.Lib.TetrahedronLocalization.measurableSet_configurations
  apply ((bounded w M).union hInt).mono_set
  intro z hz'
  obtain ⟨hconf,hnz⟩ := hz'
  by_cases h : ∀ k, ‖vertex z k‖ ≤ M
  · exact Or.inl ⟨hconf,h⟩
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hnear (k : Fin 4) (hk : k ≠ i) : ‖vertex z k‖ ≤ R := by
      by_contra! hc
      exact hnz (hz z hconf k i hk ((le_max_right _ _).trans_lt hc)
        ((le_max_right _ _).trans_lt (hRM.trans hi)))
    obtain ⟨s,hs,π,ρ,a,ha⟩ := hcharts R M z i hM.le hconf hi.le hnear
    exact Or.inr (mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hs,mem_iUnion.mpr ⟨π,
      mem_iUnion.mpr ⟨ρ,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨a,ha⟩⟩⟩⟩⟩⟩)

theorem of_form (w : SquarePairForm) (form : ThreeForm PolarChart) (he : w.form = form) :
    IntegrableOn (density form) configurations := he ▸ integrable w

end

end Submission.Obl.Surgery__localizedTetrahedronTori.SquareIntegrability
