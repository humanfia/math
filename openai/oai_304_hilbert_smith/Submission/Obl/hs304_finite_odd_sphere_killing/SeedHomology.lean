import Mathlib
import Submission.Lib.HS304LocalInterfaces
import Submission.Seed.HSPort.hs_newman.Degree

/-!
# The seed degree in Mathlib integral homology

The seed's integral singular complex and induced maps are definitionally
the same as the ones used by Mathlib's singular homology functor.
-/

namespace Submission.Obl.hs304_finite_odd_sphere_killing

open Submission.Lib.HS304LocalInterfaces
open Submission.Seed.HSPort.hs_newman

/-- The seed's sphere coordinate also coordinates Mathlib integral homology. -/
noncomputable def sphereIntegralHomologyCoordinate (d : ℕ) :
    (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
      (ModuleCat.{0} ℤ) (d + 1)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Sphere (d + 1)))) ≃ₗ[ℤ] ℤ :=
  sphereHomologyCoordinate d

/-- A sphere self-map acts in this coordinate by its exact seed degree. -/
theorem sphereIntegralHomologyCoordinate_map (d : ℕ)
    (D : C(Sphere (d + 1), Sphere (d + 1)))
    (z : (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
      (ModuleCat.{0} ℤ) (d + 1)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Sphere (d + 1))))) :
    sphereIntegralHomologyCoordinate d
      ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
        (ModuleCat.{0} ℤ) (d + 1)).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom D)) z) =
      sphereDegree d D * sphereIntegralHomologyCoordinate d z :=
  coordinate_homologyMap (sphereHomologyCoordinate d) (sphereHomologyCoordinate d) D z

end Submission.Obl.hs304_finite_odd_sphere_killing
