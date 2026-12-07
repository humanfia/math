import Submission.P2M.Sol_2a27ca584f4546b3b8e02101ac8a5b4e
import Mathlib.Analysis.Complex.Polynomial.Basic

open Polynomial
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.polynomial_pell_monomial_degree (p q : ℂ[X]) (c : ℂ) (n : ℕ)
    (hc : c ≠ 0) (hn : 0 < n) (hp : p.eval 0 ≠ 0)
    (heq : q ^ 2 = p ^ 2 + C c * X ^ n) : p.natDegree = n := by
  first
    | (revert p q c n hc hn hp heq; exact @_root_.P2M_Sol_2a27ca584f4546b3b8e02101ac8a5b4e.solution)
    | (revert p q c n hc hn hp heq; exact no_implicit_lambda% _root_.P2M_Sol_2a27ca584f4546b3b8e02101ac8a5b4e.solution)
    | (revert p q c n hc hn hp heq; exact _root_.P2M_Sol_2a27ca584f4546b3b8e02101ac8a5b4e.solution)
    | (apply _root_.P2M_Sol_2a27ca584f4546b3b8e02101ac8a5b4e.solution <;> assumption)
    | exact _root_.P2M_Sol_2a27ca584f4546b3b8e02101ac8a5b4e.solution
    | (intros; apply _root_.P2M_Sol_2a27ca584f4546b3b8e02101ac8a5b4e.solution <;> assumption)
