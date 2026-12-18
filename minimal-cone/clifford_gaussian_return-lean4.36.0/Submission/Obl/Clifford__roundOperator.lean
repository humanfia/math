import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordGauge
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordReturn
import Submission.Lib.CliffordRound
import Submission.Obl.Clifford__roundOperator.Kernel
set_option linter.unusedVariables false

/-!
# `Submission.Clifford.roundOperator`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Clifford__roundOperator`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Clifford__roundOperator/`
belong to this obligation.
-/

open Submission.Obl.Clifford__roundOperator
open Filter
open scoped Topology

theorem Submission.Clifford.roundOperator : ∀ (H : Submission.Lib.CliffordProfile.Profile) (δ : ℝ) (J : Submission.Lib.CliffordProfile.Y → CliffordGaussianReturn.X), Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordRound.TubeChart H δ J → ∀ᶠ k in Filter.atTop, ∀ e : ℝ, e = Real.sqrt (Submission.Lib.CliffordProfile.scale k) → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ V : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ V → Submission.Lib.CliffordGauge.OnPath H (e^2) t (H + e • V) → ∃ Q : Submission.Lib.CliffordRound.Operator k, Submission.Lib.CliffordRound.Regular Q ∧ (∀ v : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.Edge v → (∀ p ∈ Submission.Lib.CliffordRound.shell k, Submission.Lib.CliffordRound.linear Q 0 0 v p = 0) → ∀ (W : Submission.Lib.CliffordProfile.Profile) (d : ℝ), 0 < d → Submission.Lib.CliffordGauge.InBall H δ W → (∀ p ∈ Submission.Lib.CliffordRound.shell k, W (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) = d * v p) → ¬ Submission.Lib.CliffordGauge.Detected H (e^2) t (H + e • V) W) ∧ (∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ b : ℝ, |b| ≤ a → ∀ u : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.UnitBall u → (∀ p ∈ Submission.Lib.CliffordRound.shell k, Submission.Lib.CliffordRound.applyOp Q (a*b) (a • u) p = 0) → ∀ V' : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ V' → (∀ p ∈ Submission.Lib.CliffordRound.shell k, V' (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) = V (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) + a * u p) → Submission.Lib.CliffordGauge.OnPath H (e^2) (t+a*b) (H + e • V')) := by
  intro H δ J hh ht hc
  filter_upwards [geo_exists hh ht hc] with k hk
  intro e he t _ V hv ho
  subst e
  obtain ⟨C⟩ := hk
  refine ⟨(C.model V t).op, C.regular hv ho, ?_, ?_⟩
  · intro v hEdge hlin B d hd hw htr
    exact C.kernel hv ho hEdge.1.1 hlin hd hw htr
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (continuousAt_id.abs.eventually
      (gt_mem_nhds (show |(0:ℝ)| < 1 by simp)))] with a ha
    intro b _ u hu hup V' hv' htr
    exact C.path hv hv' hu ha hup htr
