import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.BoundedIntegral
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.Exterior
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.FarForm
import Submission.Lib.TetrahedronLocalization.Chambers

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, Integrability.lean. -/

/-!
# Absolute convergence of every clutched tetrahedron integral

The compact sector charts cover finite and nested collisions. For an
unbounded configuration with nonzero density, only one vertex can escape.
In an end chart the inverse radius extends to zero, and all six edge forms
remain smooth on a compact parameter box. Applying change of variables to
the finitely many bounded and unbounded charts proves integrability.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral MeasureTheory Set Function

noncomputable section

private theorem FarSector.integrable_image (c : FarSector) (w : SquarePairForm)
    {R M : ℝ} (hR : 1 < R) (hRM : R < M) (hfar : FarSector.exteriorBeyond w R)
    (hbound : ∀ q ∈ square, ∀ y : E, ‖y‖ ≤ R → ‖w.coordinates.point q y‖ < M) :
    IntegrableOn (density w.form) (c.toConfiguration '' c.domain R M) := by
  obtain ⟨F,hF,he⟩ := FarSector.smooth_form c w hR hRM hfar hbound
  exact integrableOn_chart_image w (fun _ hx ↦ c.smoothAt_toConfiguration hx) (c.compact_box R M)
    (c.measurable_domain R M) (fun _ hx ↦ hx.1) (c.injOn_toConfiguration R M)
    (fun _ hx ↦ c.configuration_mem (zero_lt_one.trans (hR.trans hRM)) hRM hx)
    (fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt) he

/-- Absolute integrability of the six-edge density over the full domain
used to define Propagator.integral, including collisions and infinity. -/
theorem SquarePairForm.integrableOn_configurations (w : SquarePairForm) :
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
          FarSector.integrable_image ⟨s,π,ρ,i,a.val,a.prop⟩ w hR hRM hfar hbound
  apply IntegrableOn.of_inter_support Submission.Lib.TetrahedronLocalization.measurableSet_configurations
  apply ((integrableOn_boundedConfigurations w M).union hInt).mono_set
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

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
