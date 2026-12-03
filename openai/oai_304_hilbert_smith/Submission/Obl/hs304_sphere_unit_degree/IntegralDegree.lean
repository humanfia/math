import Submission.Obl.hs304_sphere_unit_degree.ClopenGeometry
import Submission.Obl.hs304_sphere_unit_degree.PunctureDetection

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304LocalInterfaces
open Submission.Lib.HS304CharacterGeometry

noncomputable section

/-- The actual local-theory clopen theorem supplies the exact relation used
by the support assembly, including its specified proper comparisons. -/
theorem localTheory_clopenOrthogonalSplitting {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L) :
    ClopenOrthogonalSplitting M := by
  intro W P Q a k ha hk _haP _hkP hd hc E
  let hP : OpenPartition a k := ⟨ha, hk, hd, hc⟩
  exact local_isOrthogonalSum_comp M hP E

/-- With the frozen integral Witt localization predicate, the actual sphere
orientation satisfies the integral degree law, for every integer degree. -/
theorem sphere_unit_degree_of_openWittLocalization {j : ℕ} (T : Geometry j)
    (hW : OpenWittLocalization T)
    (f : C(Sphere (2 * j + 3), Sphere (2 * j + 3))) :
    spherePush T f (sphereUnit T) =
      Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f • sphereUnit T :=
  sphere_unit_degree_of_splitting_and_detection T
    (localTheory_clopenOrthogonalSplitting T.localTheory)
    (sphere_punctureFormDetection_of_openWittLocalization T hW) f

/-- The exact positive-multiple conclusion of the frozen ancestor, with
the stronger integral calculation supplying the multiplier one. -/
theorem unit_degree_torsion_of_openWittLocalization {j : ℕ} (T : Geometry j)
    (hW : OpenWittLocalization T)
    (f : C(Sphere (2 * j + 3), Sphere (2 * j + 3))) :
    ∃ n : ℕ, 0 < n ∧ n • spherePush T f (sphereUnit T) =
      n • (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f • sphereUnit T) :=
  ⟨1, zero_lt_one, by simpa only [one_nsmul] using
    sphere_unit_degree_of_openWittLocalization T hW f⟩

/-- The integral degree formula consumes only the injectivity of the native
quotient map at each punctured sphere, together with the accepted germ calculus. -/
theorem sphere_unit_degree_of_nativeWittMap_injective {j : ℕ} (T : Geometry j)
    (hinj : ∀ p : (TestSpace.sphere (2 * j + 3)).top,
      Function.Injective (nativeWittMap T (TestSpace.sphere (2 * j + 3))
        (puncturedOpen (TestSpace.sphere (2 * j + 3)) p)))
    (f : C(Sphere (2 * j + 3), Sphere (2 * j + 3))) :
    spherePush T f (sphereUnit T) =
      Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f • sphereUnit T :=
  sphere_unit_degree_of_splitting_and_detection T
    (localTheory_clopenOrthogonalSplitting T.localTheory)
    (sphere_punctureFormDetection_of_nativeWittMap_injective T hinj) f

end

end Submission.Obl.hs304_sphere_unit_degree
