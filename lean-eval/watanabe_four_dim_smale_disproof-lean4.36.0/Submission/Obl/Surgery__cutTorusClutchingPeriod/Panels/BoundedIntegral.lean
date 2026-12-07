import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.ChartIntegral
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.BoundedChart

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, BoundedIntegral.lean. -/

/-!
# Absolute convergence of the tetrahedron integral at all finite collisions
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.DiskGraphForms
open MeasureTheory Set Function

noncomputable section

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
  refine integrableOn_chart_image w (fun _ _ ↦ (contDiff_configurationChart s.1 π ρ).contDiffAt)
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
theorem integrableOn_boundedConfigurations (w : SquarePairForm) (B : ℝ) :
    IntegrableOn (density w.form) (boundedConfigurations B) := by
  obtain ⟨charts,hcover⟩ := finite_chart_image_cover
  apply IntegrableOn.mono_set _ (hcover B)
  exact integrableOn_finset_iUnion.mpr fun s _ ↦ integrableOn_finite_iUnion.mpr fun π ↦
    integrableOn_finite_iUnion.mpr fun ρ ↦ chart_image_integrable w s B π ρ

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
