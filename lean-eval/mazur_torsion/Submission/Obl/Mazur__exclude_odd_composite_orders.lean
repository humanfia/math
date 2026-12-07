import Submission.Obl.Mazur__exclude_odd_composite_orders.TwentyOne
import Submission.Obl.Mazur__exclude_odd_composite_orders.TwentyFive
import Submission.Obl.Mazur__exclude_odd_composite_orders.TwentySeven
open Submission.Obl.Mazur__exclude_odd_composite_orders
theorem Submission.Mazur.exclude_odd_composite_orders : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : WeierstrassCurve.Affine.Point E), addOrderOf P ∉ ({21, 25, 27} : Finset ℕ) := by
  intro E _ P h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h
  · exact order_ne_twentyOne E P h
  · exact order_ne_twentyFive E P h
  · exact order_ne_twentySeven E P h
