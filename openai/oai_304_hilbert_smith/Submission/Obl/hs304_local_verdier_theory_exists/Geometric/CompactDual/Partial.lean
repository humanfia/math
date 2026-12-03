-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/Partial.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.LocalGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X]

/-- Regard a dual functional on an open as a partial functional on ambient compact sections. -/
def compactDualPartial (F : X.Sheaf (ModuleCat.{0} K)) {T W : Opens X} (hWT : W ≤ T)
    (φ : Module.Dual K (compactSections F W)) : compactSections F T →ₗ.[K] K where
  domain := (compactCorestrict F hWT).range
  toFun := φ.comp (LinearEquiv.ofInjective (compactCorestrict F hWT)
    (compactCorestrict_injective F hWT)).symm.toLinearMap

theorem compactDualPartial_apply (F : X.Sheaf (ModuleCat.{0} K)) {T W : Opens X}
    (hWT : W ≤ T) (φ : Module.Dual K (compactSections F W)) (s : compactSections F W)
    (h : compactCorestrict F hWT s ∈ (compactDualPartial F hWT φ).domain) :
    compactDualPartial F hWT φ ⟨compactCorestrict F hWT s, h⟩ = φ s := by
  let e := LinearEquiv.ofInjective (compactCorestrict F hWT) (compactCorestrict_injective F hWT)
  change φ (e.symm (e s)) = φ s
  rw [e.symm_apply_apply]

theorem compactDualPartial_le (F : X.Sheaf (ModuleCat.{0} K)) {T W Z : Opens X}
    (hWT : W ≤ T) (hZT : Z ≤ T) (hWZ : W ≤ Z)
    (φ : Module.Dual K (compactSections F W)) (ψ : Module.Dual K (compactSections F Z))
    (hφψ : ψ.comp (compactCorestrict F hWZ) = φ) :
    compactDualPartial F hWT φ ≤ compactDualPartial F hZT ψ := by
  constructor
  · rintro s ⟨t, rfl⟩
    refine ⟨compactCorestrict F hWZ t, ?_⟩
    exact LinearMap.congr_fun (compactCorestrict_comp F hWZ hZT) t
  · intro x y hxy
    obtain ⟨s, hs⟩ := x.property
    obtain ⟨t, ht⟩ := y.property
    have hst : compactCorestrict F hWZ s = t := by
      apply compactCorestrict_injective F hZT
      calc
        _ = compactCorestrict F hWT s :=
          LinearMap.congr_fun (compactCorestrict_comp F hWZ hZT) s
        _ = x.val := hs
        _ = y.val := hxy
        _ = _ := ht.symm
    have hx : compactDualPartial F hWT φ x = φ s := by
      have hx' : x = ⟨compactCorestrict F hWT s, by rw [hs]; exact x.property⟩ :=
        Subtype.ext hs.symm
      rw [hx']
      exact compactDualPartial_apply F hWT φ s _
    have hy : compactDualPartial F hZT ψ y = ψ t := by
      have hy' : y = ⟨compactCorestrict F hZT t, by rw [ht]; exact y.property⟩ :=
        Subtype.ext ht.symm
      rw [hy']
      exact compactDualPartial_apply F hZT ψ t _
    rw [hx, hy, ← hst]
    exact (LinearMap.congr_fun hφψ s).symm

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
