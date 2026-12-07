import Submission.P2M.Context_7560aca5995b4cb19505864971aaaab2
import Submission.Definitions.Def_Geometry_Equichordal_FanHistoryCharts
import Mathlib.Tactic
                                                            
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_b7a709183fb14adc87c5f7cedc3ed066.solution (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ)
    (n : ℕ) (w : Fin n → Bool) (z : ℂ) :
    List.ofFn (fanHistory b μ φ w z) = fanWordTrajectory b μ φ (List.ofFn w) z ∧
    ∀ j : Fin (n + 1),
      fanHistory b μ φ w z j =
        semiProjectivePoint b
          (fanWordCurve b μ φ ((List.ofFn w).drop j.val) ((μ : ℂ) ^ j.val * z)).1
          (fanWordCurve b μ φ ((List.ofFn w).drop j.val) ((μ : ℂ) ^ j.val * z)).2 := by
  induction n generalizing z with
  | zero =>
    constructor
    · simp [fanHistory, fanWordTrajectory]
    · intro j
      have hj : j = 0 := by omega
      subst j
      simp [fanHistory, fanWordCurve]
  | succ n ih =>
    constructor
    · simpa only [fanHistory, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        fanWordTrajectory, fanWordCurve, Fin.tail_def] using
        congrArg
          (List.cons (semiProjectivePoint b
            (fanWordCurve b μ φ (List.ofFn w) z).1
            (fanWordCurve b μ φ (List.ofFn w) z).2))
          (ih (Fin.tail w) ((μ : ℂ) * z)).1
    · intro j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp [fanHistory]
      · simpa only [fanHistory, Fin.cons_succ, List.ofFn_succ, Fin.val_succ,
          List.drop_succ_cons, pow_succ, mul_assoc, Fin.tail_def] using
          (ih (Fin.tail w) ((μ : ℂ) * z)).2 k

