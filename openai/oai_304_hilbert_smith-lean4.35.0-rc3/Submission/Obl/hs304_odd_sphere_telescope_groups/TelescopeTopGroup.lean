import Submission.Obl.hs304_factorial_telescope_homology
import Submission.Obl.hs304_first_nonzero_hurewicz
import Submission.Obl.hs304_sphere_telescope_lower_connectivity

/-!
# The first nonzero homotopy group of the factorial sphere telescope

The accepted lower connectivity theorem supplies the Hurewicz hypotheses.
The accepted integral homology computation then identifies this group with
the additive group of rational numbers, at every base point.
-/

namespace Submission.Obl.hs304_odd_sphere_telescope_groups

open Submission.Lib.HS304LocalInterfaces
open Submission.Obl.hs304_sphere_telescope_lower_connectivity

theorem telescope_top_pi_equiv_rat (d : ℕ) (f : ℕ → C(Sphere (d + 2), Sphere (d + 2)))
    (e : (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (d + 2)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Sphere (d + 2)))) ≃ₗ[ℤ] ℤ)
    (hf : ∀ k z, e ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
      (ModuleCat.{0} ℤ) (d + 2)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (f k))) z) =
        ((k + 2 : ℕ) : ℤ) * e z)
    (t : Telescope f) :
    Nonempty (HomotopyGroup.Pi (d + 2) (Telescope f) t ≃* Multiplicative ℚ) := by
  let : PathConnectedSpace (Sphere (d + 2)) := spherePathConnectedSpace (d + 2) (by omega)
  let : PathConnectedSpace (Telescope f) := telescopePathConnectedSpace f
  obtain ⟨E⟩ := Submission.hs304_first_nonzero_hurewicz d (Telescope f) inferInstance
    (Submission.hs304_sphere_telescope_lower_connectivity d f) t
  obtain ⟨⟨Q⟩, _, _⟩ := Submission.hs304_factorial_telescope_homology d f e hf
  exact ⟨E.trans Q.toAddEquiv.toMultiplicative⟩

end Submission.Obl.hs304_odd_sphere_telescope_groups
