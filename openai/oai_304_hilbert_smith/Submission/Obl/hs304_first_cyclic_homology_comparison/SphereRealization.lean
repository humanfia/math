import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_sphere_telescope_lower_connectivity.SphereGroups

/-!
# Realizing a homotopy class by a sphere map

The boundary-collapse quotient and its continuous factorization are supplied by
accepted obligation o043. We retain the equality of continuous maps so that the
realization can be used directly with singular chains.
-/

noncomputable section

namespace Submission.Obl.hs304_first_cyclic_homology_comparison

open Submission.Lib.HS304LocalInterfaces
open Submission.Obl.hs304_sphere_telescope_lower_connectivity
open scoped Topology

/-- The boundary-collapse generalized loop on the literal Euclidean sphere. -/
def sphereLoop (n : ℕ) : GenLoop (Fin n) (Sphere n) (cubeSpherePoint n) :=
  ⟨cubeSphereQuotient n, fun u hu => cubeSphereQuotient_boundary n u hu⟩

/-- Every positive homotopy class is realized by a continuous map from the
Euclidean sphere, with an equality on representatives. -/
theorem exists_sphereMap_realizing {Y : Type} [TopologicalSpace Y] {y : Y}
    (n : ℕ) (hn : 0 < n) (γ : HomotopyGroup.Pi n Y y) :
    ∃ (f : C(Sphere n, Y)) (p : GenLoop (Fin n) Y y),
      (⟦p⟧ : HomotopyGroup.Pi n Y y) = γ ∧
      f.comp (sphereLoop n).val = p.val := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep γ
  exact ⟨genLoopSphereMap hn p, p, hp, genLoopSphereMap_comp hn p⟩

end Submission.Obl.hs304_first_cyclic_homology_comparison
