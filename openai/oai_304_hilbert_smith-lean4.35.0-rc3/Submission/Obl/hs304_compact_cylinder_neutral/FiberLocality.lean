import Submission.Obl.hs304_compact_cylinder_neutral.FiberStalk
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PointStalks

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafCharacters

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {W Y : TopCat.{0}}

/-- Inverse image only uses the stalks along the image of the map. -/
theorem pullback_map_isIso_of_image_stalks (i : W ⟶ Y)
    {M N : TopCat.Sheaf (ModuleCat.{0} K) Y} (a : M ⟶ N)
    (ha : ∀ w : W, IsIso ((sheafStalk (K := K) (i w)).map a)) :
    IsIso ((TopCat.Sheaf.pullback (ModuleCat.{0} K) i).map a) := by
  rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
  intro w
  exact (NatIso.isIso_map_iff
    (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.sheafPullbackStalkNatIso
      (K := K) i w) a).mp (ha w)

variable [T2Space W]

/-- The ordinary direct-image stalk of a proper map only depends on the
source sheaf along the single compact fibre. -/
theorem properPushforward_stalk_map_isIso_of_fiber_stalks
    (f : W ⟶ Y) (hf : IsClosedMap f)
    (hK : ∀ y : Y, IsCompact (f ⁻¹' {y})) (y : Y)
    {M N : TopCat.Sheaf (ModuleCat.{0} K) W} (a : M ⟶ N)
    (ha : ∀ w ∈ f ⁻¹' {y}, IsIso ((sheafStalk (K := K) w).map a)) :
    IsIso ((sheafStalk (K := K) y).map
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).map a)) := by
  have : IsIso ((TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)).map a) :=
    pullback_map_isIso_of_image_stalks (fiberInclusion f y) a (fun w => ha w.1 w.2)
  exact (NatIso.isIso_map_iff (properStalkIso f hf hK y) a).mpr (by
    change IsIso ((moduleSheafGlobalSections (K := K) (fiberSpace f y)).map
      ((TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)).map a))
    infer_instance)

end
end Submission.Obl.hs304_compact_cylinder_neutral
