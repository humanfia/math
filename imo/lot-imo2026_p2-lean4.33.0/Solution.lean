import ChallengeDeps
import Submission

open EuclideanGeometry

namespace IMO2026P2

theorem result
    (A B C K L O : Plane)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (M N : Plane) (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C)
    (hK : InsideTriangle B M C K)
    (hL : InsideTriangle B N C L)
    (hKangle : InsideAngle L B A K)
    (hLangle : InsideAngle A C K L)
    (h1 : ∠ K B A = ∠ A C L)
    (h2 : ∠ L B K = ∠ L N C)
    (h3 : ∠ L C K = ∠ B M K)
    (hO : IsCircumcentre A K L O) :
    dist O M = dist O N := by
  exact Submission.IMO2026P2.result A B C K L O hABC M N hM hN hK hL hKangle hLangle h1 h2 h3 hO

end IMO2026P2
