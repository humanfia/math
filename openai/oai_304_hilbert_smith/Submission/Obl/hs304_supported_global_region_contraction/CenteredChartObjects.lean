-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/CenteredChartObjects.lean. Existing attributions below are retained.
import Submission.Obl.hs304_supported_global_region_contraction.CenteredModels

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction

open CategoryTheory
open scoped ZeroObject
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance centerChartObjectsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

/-- Polynomial-graph compact-source generators on the actual centered chart. -/
def centerChartGenerators (n : ℕ) (c : (TestSpace.sphere n).top) :
    ObjectProperty (Ambient (TopCat.of (centerChart n c))) :=
  fun A => A = 0 ∨ ∃ (m : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ))
    (hK : K.faces.Finite) (g : C(↥K.space, centerChart n c)),
    PolynomialSet (Fin m ⊕ Fin (n + 1))
      (coordinateGraph K.space (fun x i => (g x).val.val i)) ∧
    Nonempty (A ≅ (derivedPush (TopCat.ofHom g)).obj (realConstantComplex (TopCat.of ↥K.space)))

def centerChartObjects (n : ℕ) (c : (TestSpace.sphere n).top) :
    ObjectProperty (Ambient (TopCat.of (centerChart n c))) :=
  (centerChartGenerators n c).triangEnvelope

end
end Submission.Obl.hs304_supported_global_region_contraction
