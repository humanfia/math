import Mathlib
import Submission.Helpers
import Submission.ProductionFinalBenchmark

/-! `Challenge` imports too little of Mathlib for `ZMod 2` to be a field, so its statement
reaches `CommSemiring (ZMod 2)` through `CommRing`.  Prefer that path here as well, so the
statement elaborated by `Solution` (which imports this module) coincides with `Challenge`. -/
attribute [instance 1100] CommRing.toCommSemiring

namespace Submission

theorem pi_succ_sphere_n_mulEquiv_zmod_two (n : ℕ) (hn : 3 ≤ n)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Nonempty
      (HomotopyGroup.Pi (n + 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) := by
  exact pi_succ_sphere_n_mulEquiv_zmod_two_final n hn x

end Submission
