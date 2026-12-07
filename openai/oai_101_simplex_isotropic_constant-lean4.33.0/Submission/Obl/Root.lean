import Submission.Obl.Root.WeakRootReduction
import Submission.Obl.Root.WeakEntropyRemainder

open SimplexIsotropic

namespace Submission

open Obl.Root

theorem theorem_1_1_ineq (n : ℕ) (hn : 1 ≤ n) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsConvexBody K) :
    isotropicConstant K ≤ simplexBound n := by
  exact simplex_inequality_of_weak_remainder all_weak_normalized_remainders n hn K hK

theorem theorem_1_1_eq (n : ℕ) (hn : 1 ≤ n) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsConvexBody K) :
    isotropicConstant K = simplexBound n ↔ IsSimplex K := by
  exact simplex_equality_of_weak_remainder all_weak_normalized_remainders n hn K hK

end Submission
