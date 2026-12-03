import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_odd_sphere_telescope_groups.SphereHopf

set_option autoImplicit false

namespace Submission.Obl.hs304_sphere_unit_degree

open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304LocalInterfaces
open Submission.Seed.HSPort.hs_newman

variable {j : ℕ} (T : Geometry j)

/-- The specified integral pushforward depends only on the seed degree. -/
theorem spherePush_eq_of_degree_eq
    (f g : C(Sphere (2 * j + 3), Sphere (2 * j + 3)))
    (hfg : sphereDegree (2 * j + 2) f = sphereDegree (2 * j + 2) g) :
    spherePush T f = spherePush T g := by
  apply T.pushHomotopy
  exact hs304_odd_sphere_telescope_groups.sphere_maps_homotopic_of_degree_eq
    (l := 2 * j + 1) (sphereHomologyCoordinate (2 * j + 2)) f g hfg

/-- A degree-one self-map acts as the identity on the actual integral group. -/
theorem spherePush_eq_id_of_degree_one
    (f : C(Sphere (2 * j + 3), Sphere (2 * j + 3)))
    (hf : sphereDegree (2 * j + 2) f = 1) :
    spherePush T f = AddMonoidHom.id _ := by
  have hdeg : sphereDegree (2 * j + 2) f =
      sphereDegree (2 * j + 2) (ContinuousMap.id (Sphere (2 * j + 3))) := by
    simpa only [sphereDegree, homologicalDegree_id] using hf
  exact (spherePush_eq_of_degree_eq T f _ hdeg).trans
    (T.pushIdentity (TestSpace.sphere (2 * j + 3)))

/-- The frozen torsion equality holds integrally for degree-one maps. -/
theorem unit_degree_of_degree_one
    (f : C(Sphere (2 * j + 3), Sphere (2 * j + 3)))
    (hf : sphereDegree (2 * j + 2) f = 1) :
    ∃ n : ℕ, 0 < n ∧ n • spherePush T f (sphereUnit T) =
      n • (sphereDegree (2 * j + 2) f • sphereUnit T) := by
  refine ⟨1, by decide, ?_⟩
  simp only [spherePush_eq_id_of_degree_one T f hf, hf,
    AddMonoidHom.id_apply, one_nsmul, one_zsmul]

/-- The desired equality transfers between representatives of one degree. -/
theorem unit_degree_of_degree_eq
    (f g : C(Sphere (2 * j + 3), Sphere (2 * j + 3)))
    (hfg : sphereDegree (2 * j + 2) f = sphereDegree (2 * j + 2) g)
    (hg : ∃ n : ℕ, 0 < n ∧ n • spherePush T g (sphereUnit T) =
      n • (sphereDegree (2 * j + 2) g • sphereUnit T)) :
    ∃ n : ℕ, 0 < n ∧ n • spherePush T f (sphereUnit T) =
      n • (sphereDegree (2 * j + 2) f • sphereUnit T) := by
  simpa only [spherePush_eq_of_degree_eq T f g hfg, hfg] using hg

end Submission.Obl.hs304_sphere_unit_degree
