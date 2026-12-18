import Submission.Lib.CliffordGauge
import Submission.Lib.CliffordGraph
import Submission.Lib.CliffordPrescribedPath
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordReturn
import Submission.Lib.CliffordRound
import Submission.Obl.Clifford__prescribedRoundOperator.RoundPath

open Filter

theorem Submission.Clifford.prescribedRoundOperator :
    ∀ (f : Submission.Lib.CliffordGraph.Scalar) (t : ℝ) (H : Submission.Lib.CliffordProfile.Profile) (δ : ℝ) (J : Submission.Lib.CliffordProfile.Y → CliffordGaussianReturn.X), Submission.Lib.CliffordGraph.SmoothOdd f → Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordPrescribedPath.Forced f t H → Submission.Lib.CliffordRound.TubeChart H δ J → ∀ᶠ N in Filter.atTop, ∀ (k : ℕ) (e : ℝ), Submission.Lib.CliffordPrescribedPath.Allowed N k e → ∀ s ∈ Set.Icc (0 : ℝ) e, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ V : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ V → Submission.Lib.CliffordPrescribedPath.OnPath f t H (Submission.Lib.CliffordProfile.scale k) (θ*s) (1-θ) (H + e • V) → ∃ Q : Submission.Lib.CliffordRound.Operator k, Submission.Lib.CliffordRound.Regular Q ∧ (∀ v : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.Edge v → (∀ p ∈ Submission.Lib.CliffordRound.shell k, Submission.Lib.CliffordRound.linear Q 0 0 v p = 0) → ∀ (W : Submission.Lib.CliffordProfile.Profile) (d : ℝ), 0 < d → Submission.Lib.CliffordGauge.InBall H δ W → (∀ p ∈ Submission.Lib.CliffordRound.shell k, W (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) = d * v p) → ¬ Submission.Lib.CliffordPrescribedPath.Detected f t H (Submission.Lib.CliffordProfile.scale k) (θ*s) (1-θ) (H + e • V) W) ∧ (∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ b : ℝ, |b| ≤ a → ∀ u : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.UnitBall u → (∀ p ∈ Submission.Lib.CliffordRound.shell k, Submission.Lib.CliffordRound.applyOp Q (a*b) (a • u) p = 0) → ∀ V' : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ V' → (∀ p ∈ Submission.Lib.CliffordRound.shell k, V' (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) = V (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) + a * u p) → Submission.Lib.CliffordPrescribedPath.OnPath f t H (Submission.Lib.CliffordProfile.scale k) ((θ+a*b)*s) (1-(θ+a*b)) (H + e • V')) :=
  Submission.Obl.Clifford__prescribedRoundOperator.Round.prescribedRoundOperator
