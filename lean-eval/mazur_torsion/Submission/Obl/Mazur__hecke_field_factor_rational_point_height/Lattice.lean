import Mathlib
open Finset
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height
def HasHeight (G : Type*) [Group G] : Prop :=
  ∃ H : G → ℝ, Northcott H ∧ (∀ x, 0 ≤ H x) ∧
    ∃ C : ℝ, ∀ x y, |H (x*y) + H (x/y) - 2 * (H x + H y)| ≤ C
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height
