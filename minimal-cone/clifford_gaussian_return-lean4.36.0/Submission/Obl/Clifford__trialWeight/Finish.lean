-- Adapted from o074 x0200 f902264, Finish.lean
import Submission.Obl.Clifford__trialWeight.Outer
import Submission.Obl.Clifford__trialWeight.Polar
import Submission.Lib.CliffordJetTable

/-! # An area criterion for the small prescription -/
open Filter Metric
open scoped ContDiff
open Submission.Lib.CliffordEllipse.Ellipse (Space emb tube)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordJetTable (Fits)
open Submission.Lib.CliffordTrialChart (pull)
open Submission.Lib.CliffordAngular.Angular (dr dt)
open Submission.Lib.CliffordFixed (U F G)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialWeight.Root

/-- The area can be estimated independently of the physical chart and
of the holomorphic extension used to calculate it. -/
def AreaTest : Prop :=
  Fits (pull U) → ∀ Q : Space → ℂ, Differentiable ℂ Q →
    (∀ p ∈ tube (17/50), ‖Q p‖ ≤ 10^22) →
    (∀ s z : ℝ, 0 ≤ s → s ≤ 1 → |z| ≤ 1 →
      Q (s,↑(s*z)) = ↑(polar s (z^2) (F (s,z^2)) (dr F (s,z^2)) (dt F (s,z^2)))) →
    ∀ p ∈ interior band, ∀ z ∈ closedBall (emb p) (3/10000), 3/10 ≤ (Q z).re

theorem weight_of_area (h : AreaTest) :
    (Fits (pull U) ∧ (∃ P : Space → ℂ, ContDiff ℂ ∞ P ∧
      (∀ s y : ℝ, P (s,y) = ↑(G (s,y))) ∧ ∀ p ∈ tube (7/20), ‖P p‖ ≤ 10)) → WeightTest := by
  rintro ⟨hf,P,hd,he,hb⟩
  have hp : Extension P := ⟨hd,he,hb⟩
  exact hp.weight (h hf _ (hp.area_smooth.differentiable (by simp))
    (fun _ hz => hp.area_cap hz) (fun s t _ _ _ => hp.polar_real s t))

end Submission.Obl.Clifford__trialWeight.Root
