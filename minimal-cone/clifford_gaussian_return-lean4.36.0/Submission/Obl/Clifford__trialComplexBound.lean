import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordEllipse
import Submission.Lib.CliffordFixed
import Submission.Lib.CliffordJetTransport
import Submission.Lib.CliffordLaurent
import Submission.Lib.CliffordTrialChart
import Submission.Obl.Clifford__trialComplexBound.Band
import Submission.Obl.Clifford__trialGrowth.Repair.Properties

/-! # Complex bound for the cleared trial numerator

The continuation is entire. On the inner tube we can remove the
radial factor using the maximum principle. On the real band we
continue the physical identity analytically across the tip.
-/
open Submission.Lib.CliffordFixed (U)
open Submission.Lib.CliffordEllipse.Ellipse
open Submission.Obl.Clifford__trialComplexBound
open Submission.Obl.Clifford__trialComplexBound.ExtensionBound

-- Adapted from o046, x0120 c95f367, Clifford__stripDescent/Complex/Result.lean.
theorem Submission.Clifford.trialComplexBound :
    (∃ G : ℂ × ℂ → ℂ, ContDiff ℂ ((⊤ : ENat) : WithTop ENat) G ∧
      (∀ s y : ℝ, G ((s:ℂ),(y:ℂ)) = ((Submission.Lib.CliffordFixed.G (s,y) : ℝ) : ℂ)) ∧
      ∀ p ∈ Submission.Lib.CliffordEllipse.Ellipse.tube (7/20), ‖G p‖ ≤ 10) →
    ∃ L : ℝ, 3/100 ≤ L ∧ ∃ P : ℂ × ℂ → ℂ,
      (∀ p ∈ Submission.Lib.CliffordEllipse.Ellipse.tube L,
        ContDiffAt ℂ ((⊤ : ENat) : WithTop ENat) P p) ∧
      (∀ p ∈ Submission.Lib.CliffordEllipse.Ellipse.tube L,
        ‖P p‖ ≤ 2/10^46 * Real.exp ((1700/3)*L)) ∧
      (∀ s z : ℝ, 0 ≤ s → s ≤ 1 → |z| ≤ 1 →
        ‖P ((s:ℂ),((s*z:ℝ):ℂ))‖ =
          |z * Submission.Lib.CliffordLaurent.Candidate.polynomial s (z^2)
            (Submission.Lib.CliffordAngular.Angular.jet Submission.Lib.CliffordFixed.F (s,z^2))|) ∧
      (∀ a : ℝ × ℝ → ℝ, Submission.Lib.CliffordTrialChart.Model Submission.Lib.CliffordFixed.U a →
        ∀ p ∈ interior Submission.Lib.CliffordJetTransport.band,
          Submission.Lib.CliffordEllipse.Ellipse.restrict P p =
            Submission.Lib.CliffordTrialChart.numerator a p) := by
  rintro ⟨H,hH,eH,hb⟩
  have hu := Submission.Obl.Clifford__trialGrowth.Repair.fixed_degree
  have he : Agrees H (triangle U) := fun p => eH p.1 p.2
  have hb' : ∀ p ∈ tube (7/20), ‖H p‖ ≤ 32 := fun p h => (hb p h).trans (by norm_num)
  obtain ⟨P,hP⟩ := continuation hu hH he hb'
  refine ⟨17/50,by norm_num,P,fun _ _ => hP.smooth.contDiffAt,hP.bound,?_,?_⟩
  · intro s z _ _ _
    rw [hP.square,Complex.norm_real,Real.norm_eq_abs,neg_mul,abs_neg]
    rfl
  · exact fun _ ha _ hp => RadialChart.band_eq hu ha he hb' hP hp
