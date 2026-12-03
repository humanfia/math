-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/RegionChartObjects.lean. Existing attributions below are retained.
-- Adapted from this LOT tree, o242/x1196, Submission/Obl/hs304_translated_pole_localization_data/RegionChartObjects.lean.
-- Existing attribution follows; source-model APIs are imported from accepted o241.
-- Generalized from this LOT tree, o242/x1074 PoleChartObjects.lean (3834baac),
-- itself adapted from o194/x0978 337be569. The open region is now arbitrary.
import Submission.Obl.hs304_supported_global_region_contraction.CenteredModels

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction.Region

open TopologicalSpace
open Submission.Obl.hs304_native_cover_cofinality
open CategoryTheory Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open scoped ZeroObject

noncomputable section

variable {n : ℕ} (W : Opens (TestSpace.sphere n).top)

local instance regionChartObjectsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

/-- The graph-defined compact-source generators of the actual pole chart. -/
def regionGenerators  : ObjectProperty (Ambient (TopCat.of (W))) :=
  fun A => A = 0 ∨ ∃ (m : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ))
    (hK : K.faces.Finite) (g : C(↥K.space, W)),
    PolynomialSet (Fin m ⊕ Fin (n + 1))
      (coordinateGraph K.space (fun x i => (g x).val.val i)) ∧
    Nonempty (A ≅ (derivedPush (TopCat.ofHom g)).obj (realConstantComplex (TopCat.of ↥K.space)))

/-- Its actual thick closure, before any duality or Witt quotient is chosen. -/
def regionObjects  : ObjectProperty (Ambient (TopCat.of (W))) :=
  (regionGenerators W).triangEnvelope

end

end Submission.Obl.hs304_supported_global_region_contraction.Region
