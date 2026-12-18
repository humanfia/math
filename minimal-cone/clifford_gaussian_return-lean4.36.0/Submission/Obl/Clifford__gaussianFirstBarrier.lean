import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordAngular
import Submission.Lib.CliffordFixed
import Submission.Lib.CliffordStripDrive
import Submission.Lib.CliffordStripSeed
import Submission.Lib.CliffordStripTrials
import Submission.Lib.CliffordThinTrial
import Submission.Lib.CliffordTrialChart
import Submission.Lib.CliffordTriangle
import Submission.Obl.Clifford__gaussianFirstBarrier.Conclude

/-!
# `Submission.Clifford.gaussianFirstBarrier`

The region has constant radial and angular derivative caps. The signed
diagonal maximum principle gives the central estimate. The two strip
comparisons propagate it across the outer collar, including its faces.
-/

open Submission.Obl.Clifford__gaussianFirstBarrier.Drive in
theorem Submission.Clifford.gaussianFirstBarrier : ∀ a f : ℝ × ℝ → ℝ, Submission.Lib.CliffordTrialChart.Model Submission.Lib.CliffordFixed.U a → Submission.Lib.CliffordThinTrial.Sharp a → Submission.Lib.CliffordStripSeed.Seed a f → (∀ p, |f p| ≤ 1/10^37) → (∀ p, |f p| ≤ 2/10^30 * |p.2|) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |f (Submission.Lib.CliffordTriangle.Triangle.chart a p)| ≤ 4/10^45) → ∃ S : Set ((ℝ × ℝ) × ℝ × ℝ × ℝ), IsClosed S ∧ (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, (p,(0:ℝ),(0:ℝ),(0:ℝ)) ∈ interior S) ∧ (∀ V, Submission.Lib.CliffordStripDrive.Amplitude V → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, (p,V p,Submission.Lib.CliffordAngular.Angular.dr V p,Submission.Lib.CliffordAngular.Angular.dt V p) ∈ S) → ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |Submission.Lib.CliffordAngular.Angular.dr V p| ≤ 1/10^5 ∧ |p.1-1| * |Submission.Lib.CliffordAngular.Angular.dr V p| ≤ 1/10^6 ∧ |Submission.Lib.CliffordAngular.Angular.dt V p| ≤ 1/10^6) ∧ (∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ A, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Solves 1 f t A → Submission.Lib.CliffordStripDrive.mass (A-a) ≤ (44/10^43*(1-t))^2 → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, (p,(A-a) p,Submission.Lib.CliffordAngular.Angular.dr (A-a) p,Submission.Lib.CliffordAngular.Angular.dt (A-a) p) ∈ S) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |(A-a) p| ≤ 6/10^17 ∧ (p.1 ≤ 0.98 → |(A-a) p| ≤ 9/10^18) ∧ (p.1 ∈ Set.Icc 0.001 0.97 → |(A-a) p| ≤ 31/10^21) ∧ (p.1 ∈ Set.Icc 0.9 0.98 → |(A-a) p| ≤ 22/10^20)) → ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, (p,(A-a) p,Submission.Lib.CliffordAngular.Angular.dr (A-a) p,Submission.Lib.CliffordAngular.Angular.dt (A-a) p) ∈ interior S) := by
  intro a f hm h ha hζ hh hf
  refine ⟨region,closed,fun _ _ => enters (by norm_num),fun _ _ hv => cap hv,?_⟩
  intro t ht A hA hs hM hc _
  refine strict hm h ha hζ hh hf ⟨ht.1,ht.2.le⟩ hA hs ?_ hc
  have h₀ : (1-t)^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  rw [mul_pow] at hM
  linarith only [h₀,hM]
