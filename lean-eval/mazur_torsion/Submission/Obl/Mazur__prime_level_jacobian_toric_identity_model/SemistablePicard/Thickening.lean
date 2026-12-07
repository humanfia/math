import Submission.Lib.CurvePicard.PicardClasses
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.RegularFamilies
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open Submission.Lib.CurvePicard Picard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.RegularFamilies
noncomputable section
universe u
variable {X Y : Scheme.{u}}
structure Thickening (f : Y ⟶ X) (p : ℕ) : Prop where
  homeomorphism : IsHomeomorph f
  onto : ∀ y, Function.Surjective (f.stalkMap y).hom
  square_zero : ∀ y (t : X.presheaf.stalk (f y)), f.stalkMap y t = 0 → t^2 = 0
  annihilated : ∀ y (t : X.presheaf.stalk (f y)), f.stalkMap y t = 0 → (p : X.presheaf.stalk (f y))*t = 0
namespace Thickening
variable {f : Y ⟶ X} {p : ℕ} (H : Thickening f p)
include H
end Thickening
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
