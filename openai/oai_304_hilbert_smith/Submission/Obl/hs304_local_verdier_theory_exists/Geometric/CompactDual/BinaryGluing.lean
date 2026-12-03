-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/BinaryGluing.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Presheaf
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.BinaryPartition
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Intersection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X]

/-- Compatible dual functionals glue uniquely over a binary open cover. -/
theorem compactDual_binary_gluing (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (T U V : Opens X) (hUT : U ≤ T) (hVT : V ≤ T)
    (hcover : T ≤ U ⊔ V)
    (φU : Module.Dual K (compactSections F U)) (φV : Module.Dual K (compactSections F V))
    (hφ : φU.comp (compactCorestrict F (show U ⊓ V ≤ U from inf_le_left)) =
      φV.comp (compactCorestrict F (show U ⊓ V ≤ V from inf_le_right))) :
    ∃! φ : Module.Dual K (compactSections F T),
      φ.comp (compactCorestrict F hUT) = φU ∧ φ.comp (compactCorestrict F hVT) = φV := by
  let e : compactSections F U × compactSections F V →ₗ[K] compactSections F T :=
    (compactCorestrict F hUT).coprod (compactCorestrict F hVT)
  have he : Function.Surjective e := by
    intro s
    obtain ⟨u, v, huv⟩ := compactSection_binary_partition F T U V hUT hVT hcover s
    exact ⟨(u, v), huv⟩
  let a : compactSections F U × compactSections F V →ₗ[K] K := φU.coprod φV
  have ha : LinearMap.ker e ≤ LinearMap.ker a := by
    intro z hz
    change compactCorestrict F hUT z.1 + compactCorestrict F hVT z.2 = 0 at hz
    have heq : compactCorestrict F hUT z.1 = compactCorestrict F hVT (-z.2) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left hz
    obtain ⟨w, hwu, hwv⟩ := compactCorestrict_intersection F T U V hUT hVT z.1 (-z.2) heq
    have hwφ := LinearMap.congr_fun hφ w
    change φU (compactCorestrict F inf_le_left w) =
      φV (compactCorestrict F inf_le_right w) at hwφ
    rw [hwu, hwv, map_neg] at hwφ
    change φU z.1 + φV z.2 = 0
    rw [hwφ, neg_add_cancel]
  let φ : Module.Dual K (compactSections F T) :=
    ((LinearMap.ker e).liftQ a ha).comp (e.quotKerEquivOfSurjective he).symm.toLinearMap
  have hφe (z : compactSections F U × compactSections F V) : φ (e z) = a z := by
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  have hφU : φ.comp (compactCorestrict F hUT) = φU := by
    apply LinearMap.ext
    intro u
    simpa [e, a] using hφe (u, 0)
  have hφV : φ.comp (compactCorestrict F hVT) = φV := by
    apply LinearMap.ext
    intro v
    simpa [e, a] using hφe (0, v)
  refine ⟨φ, ⟨hφU, hφV⟩, ?_⟩
  intro ψ hψ
  apply LinearMap.ext
  intro s
  obtain ⟨z, rfl⟩ := he s
  change ψ (compactCorestrict F hUT z.1 + compactCorestrict F hVT z.2) = φ (e z)
  rw [map_add, hφe]
  change (ψ.comp (compactCorestrict F hUT)) z.1 +
      (ψ.comp (compactCorestrict F hVT)) z.2 = a z
  rw [hψ.1, hψ.2]
  rfl

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
