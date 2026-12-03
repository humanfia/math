import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_semialgebraic_unit_push.CrossPolytope
import Submission.Obl.hs304_semialgebraic_unit_push.Category
import Submission.Obl.hs304_semialgebraic_unit_push.Graph
set_option linter.unusedVariables false

/-!
# `Submission.hs304_semialgebraic_unit_push`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_semialgebraic_unit_push`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_semialgebraic_unit_push/`
belong to this obligation.

The boundary of the cross-polytope is a finite simplicial complex whose space
is the `ℓ¹`-sphere, a polynomial set, and radial projection is a homeomorphism
onto the sphere (`CrossPolytope`). Pulling the polynomial graph of `g` back
along radial projection gives a polynomial graph of the composite (`Graph`),
so the direct image of the constant complex along the composite is a
semialgebraic generator; the given orientation and push comparisons identify
it with the pushed orientation form (`Category`).
-/

namespace Submission.Obl.hs304_semialgebraic_unit_push

open Submission.Lib.HS304SphereWittInputs

theorem polynomialSet_crossPolytope_space (n : ℕ) :
    PolynomialSet (Fin n) (crossPolytope n).space := by
  convert polynomialSet_l1Sphere (ι := Fin n) n id using 1
  ext x
  exact mem_crossPolytope_space x

end Submission.Obl.hs304_semialgebraic_unit_push

theorem Submission.hs304_semialgebraic_unit_push : ∀ (j : ℕ) [hS : (Submission.Lib.HS304SheafWitt.testObjects (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)).top).IsTriangulated] (T : Submission.Lib.HS304SheafWitt.Geometry j) (g : C(Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3), Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3))), Submission.Lib.HS304SphereWittInputs.PolynomialSet (Fin ((2 * j + 3) + 1) ⊕ Fin ((2 * j + 3) + 1)) {x | ∃ y : Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3), (∀ i, x (Sum.inl i) = y.val i) ∧ ∀ i, x (Sum.inr i) = (g y).val i} → Submission.Lib.HS304SphereWittInputs.IsSemialgebraicObject T ((T.push (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)) (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)) g).mapForm T.orientation).obj := by
  intro j hS T g hg
  open Submission.Obl.hs304_semialgebraic_unit_push in
  exact unit_push_of_polyhedral_model T (crossPolytope _) (crossPolytope_faces_finite _)
    (radialHomeomorph _) g
    (polynomialSet_sphereGraph_radial_model (crossPolytope _)
      (polynomialSet_crossPolytope_space _) (fun _ hx => sq_sum_pos_of_mem hx)
      (radialHomeomorph _) (radialHomeomorph_apply _) g hg)
