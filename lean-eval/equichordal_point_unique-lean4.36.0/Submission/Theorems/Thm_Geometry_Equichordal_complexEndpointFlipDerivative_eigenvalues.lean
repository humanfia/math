import Submission.P2M.Sol_17c76a2284c741c38bd67fa425550b92
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlipDerivative

open LeanEval.Geometry.Equichordal Geometry.Equichordal


set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexEndpointFlipDerivative_eigenvalues {O : Plane} {z : AffinePoint}
    (hq : complexSquaredRadius O z ≠ 0) :
    complexEndpointFlipDerivative O z (z - complexifyPoint O) = z - complexifyPoint O ∧
      ∀ w : AffinePoint, complexRadialLinearForm O z w = 0 →
        complexEndpointFlipDerivative O z w =
          (-(1 - Complex.sqrt (complexSquaredRadius O z)) /
            Complex.sqrt (complexSquaredRadius O z)) • w := by
  first
    | (revert O z hq; exact @_root_.P2M_Sol_17c76a2284c741c38bd67fa425550b92.solution)
    | (revert O z hq; exact no_implicit_lambda% _root_.P2M_Sol_17c76a2284c741c38bd67fa425550b92.solution)
    | (revert O z hq; exact _root_.P2M_Sol_17c76a2284c741c38bd67fa425550b92.solution)
    | (apply _root_.P2M_Sol_17c76a2284c741c38bd67fa425550b92.solution <;> assumption)
    | exact _root_.P2M_Sol_17c76a2284c741c38bd67fa425550b92.solution
    | (intros; apply _root_.P2M_Sol_17c76a2284c741c38bd67fa425550b92.solution <;> assumption)
