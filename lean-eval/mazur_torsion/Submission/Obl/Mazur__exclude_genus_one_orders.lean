import Submission.Obl.Mazur__exclude_genus_one_orders.Models
import Submission.Obl.Mazur__x1_eleven_rational_ordinates
import Submission.Obl.Mazur__x1_fourteen_rational_abscissas
import Submission.Obl.Mazur__x1_fifteen_rational_abscissas
open Submission.Obl.Mazur__exclude_genus_one_orders in
theorem Submission.Mazur.exclude_genus_one_orders : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : WeierstrassCurve.Affine.Point E), addOrderOf P ∉ ({11, 14, 15} : Finset ℕ) := by
  intro E _ P hord
  simp only [Finset.mem_insert, Finset.mem_singleton] at hord
  rcases hord with h11 | h14 | h15
  · obtain ⟨x, y, he, h0, hneg⟩ := model_of_order_eleven E P h11
    exact (Submission.Mazur.x1_eleven_rational_ordinates x y he).elim h0 hneg
  · obtain ⟨x, y, he, h0, h4, h8⟩ := model_of_order_fourteen E P h14
    exact (Submission.Mazur.x1_fourteen_rational_abscissas x y he).elim h0 (fun h => h.elim h4 h8)
  · obtain ⟨x, y, he, h0, h4⟩ := model_of_order_fifteen E P h15
    exact (Submission.Mazur.x1_fifteen_rational_abscissas x y he).elim h0 h4
