import Mathlib.Geometry.Manifold.Instances.Sphere
import Submission.Lib.HS304CharacterGeometry.Basic

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_continuous_local_evaluation

open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open scoped InnerProductSpace

/-- Stereographic projection identifies the actual punctured sphere with
the orthogonal hyperplane to its missing point. -/
noncomputable def spherePunctureHomeomorph (d : ℕ) (p : (TestSpace.sphere d).top) :
    (puncture (TestSpace.sphere d) p).top ≃ₜ
      (ℝ ∙ (p.val : EuclideanSpace ℝ (Fin (d + 1))))ᗮ := by
  let hp : ‖(p.val : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
    norm_eq_of_mem_sphere p
  exact (Homeomorph.setCongr (stereographic_source hp).symm) |>.trans
    ((stereographic hp).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic_target hp)).trans (Homeomorph.Set.univ _)))

theorem sphere_puncture_contractible (d : ℕ) (p : (TestSpace.sphere d).top) :
    ContractibleSpace (puncture (TestSpace.sphere d) p).top :=
  (spherePunctureHomeomorph d p).contractibleSpace

theorem sphere_puncture_nonempty (d : ℕ) (p : (TestSpace.sphere d).top) :
    Nonempty (puncture (TestSpace.sphere d) p).top :=
  ⟨(spherePunctureHomeomorph d p).symm 0⟩

theorem range_punctureInclusion (X : TestSpace) (p : X.top) :
    Set.range (punctureInclusion X p) = {p}ᶜ :=
  Subtype.range_coe_subtype

end Submission.Obl.hs304_semialgebraic_continuous_local_evaluation
