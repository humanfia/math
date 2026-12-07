import Submission.Obl.hs304_concrete_character_measures.DeckSimilitudeBridge
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeDeckMetricFactor

/-!
The o254-shaped premise of the o166 bridge holds: the ported final o254
team theorem `ChartDeck.nativeEnd_pairing_homology_factor_pos` (x1314, o254
branch x1314 at 07ee7882, built on the work of x1317, x1318, x1316 and
earlier sessions) gives a strictly positive full cohomological similitude
factor of the actual native deck action, using only the proper projection
and the cartesian translation square.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304PuncturedDeck

noncomputable section

local instance descentHoldsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance descentHoldsLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance descentHoldsSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance descentHoldsPlane {j : ℕ} (T : Geometry j) : IsIso (planeCoefficientMap T) :=
  GeometricIsomorphisms.planeCoefficientMap_isIso T

theorem descentMetricFactor_holds {j : ℕ} (T : Geometry j) : DescentMetricFactor T := by
  intro D _ _ hprojection hsquare _ _ _ _ _ q
  obtain ⟨c, hc, h⟩ :=
    Submission.hs304_concrete_character_measures.Descent.ChartDeck.nativeEnd_pairing_homology_factor_pos
      D T hprojection hsquare q
  exact ⟨c, hc.le, h⟩

end
end Submission.Obl.hs304_concrete_character_measures
