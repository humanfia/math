import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartSections
import Submission.Lib.TwoChartSections
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.FramePowers
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {X : Scheme.{u}} {e : Frames X} {n : ℕ}
/-- A trivialization of a tensor power of a system of local frames. -/
structure Trivialization (e : Frames X) (n : ℕ) where
  frame : Picard.Families X
  regular : ∀ x : X, (e.val x)^n / frame ∈ Picard.regularAt X x
theorem exists_trivialization (h : (QuotientGroup.mk e : Picard.Group X)^n = 1) :
    Nonempty (Trivialization e n) := by
  obtain ⟨c,hc⟩ := (QuotientGroup.eq_one_iff _).mp
    (show (QuotientGroup.mk (e^n) : Picard.Group X) = 1 from h)
  exact ⟨⟨c,hc⟩⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.FramePowers
