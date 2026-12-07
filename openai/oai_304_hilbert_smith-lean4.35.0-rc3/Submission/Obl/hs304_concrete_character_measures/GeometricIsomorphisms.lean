import Submission.Lib.HS304CharacterGeometry.Model
import Submission.Obl.hs304_concrete_character_measures.PlaneCoefficient
import Submission.Obl.hs304_concrete_character_measures.OrbitUnit
import Submission.Obl.hs304_concrete_character_measures.CollapsePushIso
import Submission.Obl.hs304_concrete_character_measures.RestrictionComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304DerivedSheaves

namespace GeometricIsomorphisms

open Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance geometricIsoDerivedChoice (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z

/-- The prescribed sphere-plane coefficient comparison is invertible. -/
theorem planeCoefficientMap_isIso {j : ℕ} (T : Geometry j) :
    IsIso (planeCoefficientMap T) := spherePlaneCoefficientMap_isIso T

/-- The prescribed orbit unit is invertible, without any extra geometry. -/
theorem orbitUnit_isIso {j p : ℕ} [Fact p.Prime] (C : Chart j p) :
    IsIso C.orbitUnit := by
  letI := C.compactAction
  letI := C.continuousCompactAction
  letI := C.metrizable
  exact compactOrbit_degreeZeroPushUnit_isIso ℝ (PadicInt p) (OnePoint C.W) _

/-- The exact punctured collapse comparison in the frozen geometric model
is invertible by the collapse equations themselves. -/
theorem kappa_isIso {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) : IsIso (C.kappa T X t) := by
  let V := puncturedOpen X (t C.infinity)
  let i := punctureInclusion X (t C.infinity)
  let hi := punctureInclusion_open X (t C.infinity)
  let R := T.localTheory.ambientRestriction X (puncture X (t C.infinity)) i hi
  have h := collapse_puncturedCoefficientMap_isIso
    (Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2))
    (C.W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))) C.collapse
    C.collapse_some C.collapse_outside C.collapse_infinity
    (TopCat.ofHom (t.comp C.orbitMap)) V (by
      change ¬ t (C.orbitMap OnePoint.infty) ≠ t C.infinity
      exact not_not.mpr rfl)
  change IsIso ((Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ)
    (TopCat.ofHom i)).map (C.collapseComparison X t)) at h
  exact (NatIso.isIso_map_iff (ambientRestrictionPullbackIso i hi R)
    (C.collapseComparison X t)).mpr h

/-- Every fixed comparison used to carry the actual orbit model into the
native coefficient form is now invertible. -/
theorem modelComparison_isIso {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) : IsIso (C.modelComparison T X t) := by
  letI := orbitUnit_isIso C
  letI := kappa_isIso T C X t
  exact Submission.Lib.HS304CharacterGeometry.modelComparison_isIso T C X t

end
end GeometricIsomorphisms
end Submission.Obl.hs304_concrete_character_measures
