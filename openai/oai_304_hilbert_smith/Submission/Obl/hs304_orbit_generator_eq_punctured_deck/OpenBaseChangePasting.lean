-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x0976, commit 1f1eee9c (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/OpenBaseChangePasting.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory Opposite Topology
open Submission.Lib.HS304TestTopology

noncomputable section

variable (R : Type) [Ring R]
    {X Y Z X' Y' Z' : TopCat.{0}}
    (f : X ⟶ Y) (h : Y ⟶ Z) (f' : X' ⟶ Y') (h' : Y' ⟶ Z')
    (i : X' ⟶ X) (k : Y' ⟶ Y) (l : Z' ⟶ Z)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hl : IsOpenEmbedding l)
    (s₁ : IsPullback i f' f k) (s₂ : IsPullback k h' h l)
    (s₃ : IsPullback i (f' ≫ h') (f ≫ h) l)

/-- Sectionwise open base change respects horizontal pasting. The equality
is for the fixed comparison defined by equality of the actual source opens. -/
theorem pushforwardOpenSquareIso_pasting :
    pushforwardOpenSquareIso R (f ≫ h) (f' ≫ h') i l hi hl s₃ =
      Functor.isoWhiskerLeft (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
          (pushforwardOpenSquareIso R h h' k l hk hl s₂) ≪≫
        Functor.isoWhiskerRight (pushforwardOpenSquareIso R f f' i k hi hk s₁)
          (TopCat.Sheaf.pushforward (ModuleCat.{0} R) h') := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext O
  change A.obj.map _ = A.obj.map _ ≫ A.obj.map _
  rw [← A.obj.map_comp]
  congr 1

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
