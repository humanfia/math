-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/ProperCoherence.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Proper

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory TopologicalSpace

noncomputable section

variable {R : Type} [Ring R] {X Y Z : TopCat.{0}} [T2Space X] [T2Space Y] [T2Space Z]

theorem properCompactSectionsEquiv_comp (F : X.Sheaf (ModuleCat.{0} R))
    (q : X ⟶ Y) (r : Y ⟶ Z) (hq : IsProperMap q) (hr : IsProperMap r)
    (hqr : IsProperMap (q ≫ r)) (U : Opens Z)
    (s : compactSections ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) (q ≫ r)).obj F) U) :
    properCompactSectionsEquiv F (q ≫ r) hqr U s =
      properCompactSectionsEquiv F q hq ((Opens.map r).obj U)
        (properCompactSectionsEquiv ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).obj F)
          r hr U s) := by
  apply Subtype.ext
  rfl

theorem properCompactSectionsEquiv_id (F : X.Sheaf (ModuleCat.{0} R))
    (h : IsProperMap (𝟙 X)) (U : Opens X)
    (s : compactSections ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) (𝟙 X)).obj F) U) :
    properCompactSectionsEquiv F (𝟙 X) h U s = s := by
  apply Subtype.ext
  rfl

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
