import Submission.Obl.hs304_concrete_character_measures.Assembly

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance totalClassDerived (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) :=
  derivedChoice Z

local instance totalClassTest (Z : TopCat.{0}) : (testObjects Z).IsTriangulated :=
  testObjects_triangulated Z

/-- The total native coefficient plane has twice the pushed orientation class. -/
theorem totalForm_class {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) :
    wittClass (T.duality X) (totalForm T C X t) =
      2 • T.wittPush (TestSpace.sphere (2 * j + 3)) X (C.testMap X t) (sphereUnit T) := by
  let f := C.testMap X t
  calc
    _ = T.wittPush (TestSpace.sphere (2 * j + 3)) X f
        (wittClass (T.duality (TestSpace.sphere (2 * j + 3))) (spherePlane T)) :=
      (T.wittPush_class (TestSpace.sphere (2 * j + 3)) X f (spherePlane T)).symm
    _ = T.wittPush (TestSpace.sphere (2 * j + 3)) X f (2 • sphereUnit T) :=
      congrArg (T.wittPush (TestSpace.sphere (2 * j + 3)) X f) (canonical_spherePlane_class T)
    _ = _ := (T.wittPush (TestSpace.sphere (2 * j + 3)) X f).map_nsmul 2 (sphereUnit T)


/-- Every normalized sphere coefficient evaluates the total plane with factor two. -/
theorem totalForm_sphereCoefficient {j p : ℕ} [Fact p.Prime] (T : Geometry j)
    (C : Chart j p) (t : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
    (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ) :
    ρ (wittClass (T.duality (TestSpace.sphere (2 * j + 3)))
      (totalForm T C (TestSpace.sphere (2 * j + 3)) t)) =
      2 * (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2)
        (C.testMap (TestSpace.sphere (2 * j + 3)) t) : ℚ) := by
  let f := C.testMap (TestSpace.sphere (2 * j + 3)) t
  calc
    _ = 2 • ρ (spherePush T f (sphereUnit T)) :=
      (congrArg ρ (totalForm_class T C (TestSpace.sphere (2 * j + 3)) t)).trans
        (ρ.map_nsmul 2 _)
    _ = 2 • ((Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f : ℚ) *
        ρ (sphereUnit T)) := congrArg (fun z : ℚ => 2 • z) (hρ.2.2 f (sphereUnit T))
    _ = _ := by rw [hρ.1]; simp only [mul_one, nsmul_eq_mul, Nat.cast_ofNat]; rfl

end
end Submission.Obl.hs304_concrete_character_measures
