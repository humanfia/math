-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/PunctureCompactification.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.PeriodicSurfaceLocalRotation.Rays
section

open Set

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_periodic_surface_local_rotation.Rays.punctureCompactification, obligation o049, Submission/Obl/hs_periodic_surface_local_rotation/Rays/PunctureExtension.lean:9-15, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copied from o029 branch x0145 (session x0145), file `Submission/Obl/hs_periodic_oriented_quotient/PunctureExtension.lean`,
--     namespace moved to `Submission.Obl.hs_periodic_surface_local_rotation.Rays` and Schoenflies imports moved to the namespaced port.
--   where it stands there: namespace Submission.Obl.hs_periodic_surface_local_rotation.Rays | open Set
/-- A compact Hausdorff space is the one-point compactification of any of
its punctures. -/
noncomputable def punctureCompactification {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (a : X) :
    OnePoint ({a}ᶜ : Set X) ≃ₜ X :=
  OnePoint.equivOfIsEmbeddingOfRangeEq a Subtype.val
    .subtypeVal (by ext x; simp)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_periodic_surface_local_rotation.Rays.extendPunctureHomeomorph, obligation o049, Submission/Obl/hs_periodic_surface_local_rotation/Rays/PunctureExtension.lean:25-32, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copied from o029 branch x0145 (session x0145), file `Submission/Obl/hs_periodic_oriented_quotient/PunctureExtension.lean`,
--     namespace moved to `Submission.Obl.hs_periodic_surface_local_rotation.Rays` and Schoenflies imports moved to the namespaced port.
--   where it stands there: namespace Submission.Obl.hs_periodic_surface_local_rotation.Rays | open Set
/-- A homeomorphism of punctured compact Hausdorff spaces extends over
the two missing points. -/
noncomputable def extendPunctureHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (a : X) (b : Y) (e : ({a}ᶜ : Set X) ≃ₜ ({b}ᶜ : Set Y)) : X ≃ₜ Y :=
  (punctureCompactification a).symm.trans
    (e.onePointCongr.trans (punctureCompactification b))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_periodic_surface_local_rotation.Rays.extendPunctureHomeomorph_apply, obligation o049, Submission/Obl/hs_periodic_surface_local_rotation/Rays/PunctureExtension.lean:44-53, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copied from o029 branch x0145 (session x0145), file `Submission/Obl/hs_periodic_oriented_quotient/PunctureExtension.lean`,
--     namespace moved to `Submission.Obl.hs_periodic_surface_local_rotation.Rays` and Schoenflies imports moved to the namespaced port.
--   where it stands there: namespace Submission.Obl.hs_periodic_surface_local_rotation.Rays | open Set
theorem extendPunctureHomeomorph_apply {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (a : X) (b : Y) (e : ({a}ᶜ : Set X) ≃ₜ ({b}ᶜ : Set Y))
    (z : ({a}ᶜ : Set X)) : extendPunctureHomeomorph a b e z.val = (e z).val := by
  change (punctureCompactification b) (e.onePointCongr
    ((punctureCompactification a).symm ((punctureCompactification a)
      (z : OnePoint ({a}ᶜ : Set X))))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

attribute [local simp] extendPunctureHomeomorph_apply

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.PeriodicSurfaceLocalRotation.Rays
