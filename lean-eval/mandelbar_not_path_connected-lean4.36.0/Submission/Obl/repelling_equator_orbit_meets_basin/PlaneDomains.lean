import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.CurvePrimitives
import Submission.Seed.TauCeti.Analysis.Contour.HomologyCauchy
import Submission.Seed.TauCeti.Analysis.Contour.Winding.LocallyConstant
import Submission.Seed.TauCeti.Analysis.Contour.Winding.Vanishing
import Submission.Obl.characteristic_basin_antiquadratic_cover.Fourth
import Submission.LeanPool.RiemannMappingTheorem.Main

open Complex Set Filter Topology Function Metric MeasureTheory

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open Submission.Seed.TauCeti.Contour

/-- A closed contour in a bounded domain with connected complement is null homologous. -/
lemma nullHomologous_of_preconnected_complement {D : Set ℂ}
    (hDb : Bornology.IsBounded D) (hco : IsPreconnected Dᶜ)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (hclosed : γ a = γ b) (hmaps : ∀ t ∈ uIcc a b, γ t ∈ D) :
    IsNullHomologous γ a b D := by
  obtain ⟨P, hP, hdiff⟩ := hγ.exists_countable_differentiableAt
  have hfar := windingNumber_eventually_zero_cocompact hclosed hP hγ.continuousOn
    hdiff hγ.intervalIntegrable_deriv
  obtain ⟨K, hK, hfar⟩ := mem_cocompact.mp hfar
  have hne : D ∪ K ≠ univ := fun heq =>
    NormedSpace.unbounded_univ ℂ ℂ (heq ▸ hDb.union hK.isBounded)
  obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr hne
  have hvD : v ∈ Dᶜ := fun h => hv (Or.inl h)
  have hvK : v ∉ K := fun h => hv (Or.inr h)
  have hsub : Dᶜ ⊆ (γ '' uIcc a b)ᶜ := by
    rintro w hw ⟨t, ht, rfl⟩
    exact hw (hmaps t ht)
  rw [isNullHomologous_iff]
  intro w hw
  exact (hγ.windingNumber_eq_of_mem_connectedComponentIn hclosed
    (hco.subset_connectedComponentIn hvD hsub hw)).trans (hfar hvK).2

/-- Connected complement supplies primitives by the homology form of Cauchy's theorem. -/
lemma hasPrimitives_of_preconnected_complement {D : Set ℂ}
    (hD : IsOpen D) (hc : IsConnected D) (hDb : Bornology.IsBounded D)
    (hco : IsPreconnected Dᶜ) : hasPrimitives D := by
  apply hasPrimitives_of_flatCurve_integrals_zero hD hc
  intro f hf a p
  have hp : IsPiecewiseC1On p.path 0 p.length := .of_contDiffOn p.smooth.contDiffOn
  have hclosed : p.path 0 = p.path p.length :=
    (p.source 0 le_rfl).trans (p.target p.length le_rfl).symm
  have hn := nullHomologous_of_preconnected_complement hDb hco hp hclosed
    (fun t _ => p.maps t)
  simpa only [FlatCurve.integral, smul_eq_mul] using
    homologyCauchyTheorem hD p.path 0 p.length hp (fun t _ => p.maps t) hclosed hf hn

/-- The planar complement criterion, derived using Cauchy and Riemann mapping. -/
lemma simplyConnected_of_preconnected_complement {D : Set ℂ}
    (hD : IsOpen D) (hc : IsConnected D) (hDb : Bornology.IsBounded D)
    (hco : IsPreconnected Dᶜ) : IsSimplyConnected D := by
  have hne : D ≠ univ := fun heq => NormedSpace.unbounded_univ ℂ ℂ (heq ▸ hDb)
  obtain ⟨f, hf, hi, himage⟩ := RMT hD hc hne
    (hasPrimitives_of_preconnected_complement hD hc hDb hco)
  obtain ⟨e, hes, het, _, _, _⟩ :=
    characteristic_basin_antiquadratic_cover.analytic_chart_of_injOn hD hf hi
  rw [← hes]
  exact characteristic_basin_antiquadratic_cover.simplyConnected_of_disc_chart e
    (het.trans himage)

end Submission.Obl.repelling_equator_orbit_meets_basin
