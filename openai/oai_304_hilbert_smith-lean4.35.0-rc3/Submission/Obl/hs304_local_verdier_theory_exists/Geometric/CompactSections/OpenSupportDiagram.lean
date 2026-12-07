-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/OpenSupportDiagram.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenSupport
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

variable {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    (i : X ⟶ Y) (hi : IsOpenEmbedding i)
    (F : RealSheaf Y)
    (hzero : ∀ x : Y, x ∉ Set.range i → IsZero (sheafStalk Y F x))

/-- The actual open-image counit induces an equivalence on compact sections
for sheaves that vanish off the image. -/
def compactSectionOpenTraceIso :
    ((Opens.map i) ⋙ hi.functor) ⋙ compactSectionDiagram F ≅ compactSectionDiagram F := by
  let c := Functor.whiskerRight hi.isOpenMap.adjunction.counit (compactSectionDiagram F)
  have hz (V : Opens Y) (x : Y) (hx : x ∈ V)
      (hx' : x ∉ hi.functor.obj ((Opens.map i).obj V)) : IsZero (sheafStalk Y F x) := by
    apply hzero x
    rintro ⟨u, rfl⟩
    exact hx' ⟨u, hx, rfl⟩
  letI (V : Opens Y) : IsIso (c.app V) := by
    change IsIso (ModuleCat.ofHom (compactCorestrict F
      (hi.isOpenMap.adjunction.counit.app V).le))
    change IsIso (compactCorestrictEquiv_of_zero_stalks F
      (hi.isOpenMap.adjunction.counit.app V).le (hz V)).toModuleIso.hom
    infer_instance
  letI : IsIso c := NatIso.isIso_of_isIso_app c
  exact asIso c

/-- Compact sections of a sheaf supported in an open can be computed after
actual restriction to that open. The maps are the original extensions by zero. -/
def compactSectionSupportedOpenDiagramIso :
    (Opens.map i) ⋙ compactSectionDiagram ((hi.sheafPullback (ModuleCat.{0} ℝ)).obj F) ≅
      compactSectionDiagram F :=
  Functor.isoWhiskerLeft (Opens.map i) (openRestrictionCompactSectionDiagramIso i hi F) ≪≫
    compactSectionOpenTraceIso i hi F hzero

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
