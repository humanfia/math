import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_constant_slope_comparison
import Submission.Obl.iharm_quadratic_envelopes_limit
import Submission.Obl.iharm_propagation_envelope_tests.Basic

/-!
# Monotone envelope slopes

Forward slopes are monotone by the accepted o014 lemma `admissible_forward_monotone`.
Backward slopes follow from it for the time reflection `w(x, t) = -v(x, -t)`, which
exchanges the two envelopes. Their average, the mean slope, is then monotone, and it
dominates the mixed slope test built from a lower function `W ≤ v`.
-/

set_option linter.unusedSectionVars false

open Filter
open scoped Topology

namespace Submission.Obl.iharm_propagation_envelope_tests

open Submission.Obl.iharm_constant_slope_comparison

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The time reflection `w(x, t) = -v(x, -t)`. -/
def reflect (v : E × ℝ → ℝ) : E × ℝ → ℝ := fun z => -v (z.1, -z.2)

lemma reflect_apply (v : E × ℝ → ℝ) (x : E) (t : ℝ) : reflect v (x, t) = -v (x, -t) := rfl

lemma Penv_eq_forwardEnvelope (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) :
    Penv r f z = forwardEnvelope f z.1 z.2 r := rfl

lemma Menv_eq_backwardEnvelope (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) :
    Menv r f z = backwardEnvelope f z.1 z.2 r := rfl

lemma forwardEnvelope_reflect (v : E × ℝ → ℝ) (x : E) (t r : ℝ) :
    forwardEnvelope (reflect v) x t r = -backwardEnvelope v x (-t) r := by
  rw [backwardEnvelope, Submission.Obl.iharm_quadratic_envelopes_limit.sInf_range_eq_neg_sSup_neg,
    neg_neg, forwardEnvelope]
  congr 2
  funext y
  simp only [reflect]
  ring_nf

lemma backwardEnvelope_reflect (v : E × ℝ → ℝ) (x : E) (t r : ℝ) :
    backwardEnvelope (reflect v) x t r = -forwardEnvelope v x (-t) r := by
  rw [backwardEnvelope, Submission.Obl.iharm_quadratic_envelopes_limit.sInf_range_eq_neg_sSup_neg,
    forwardEnvelope]
  congr 3
  funext y
  simp only [reflect]
  ring_nf

lemma admissible_reflect {C0 : ℝ} {v : E × ℝ → ℝ} (hv : Admissible C0 v) :
    Admissible C0 (reflect v) :=
  admissible_time_reverse_neg hv

lemma hasLogGrowth_reflect {v : E × ℝ → ℝ} (hg : HasLogGrowth v) :
    HasLogGrowth (reflect v) :=
  hg.time_reverse_neg

/-- Forward slopes are nondecreasing in the length (Lemma 4.4). -/
theorem forward_slope_mono {C0 : ℝ} {v : E × ℝ → ℝ} (hv : Admissible C0 v)
    (hg : HasLogGrowth v) (x : E) (t r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
    (forwardEnvelope v x t r - v (x, t)) / r ≤ (forwardEnvelope v x t R - v (x, t)) / R :=
  admissible_forward_monotone hv hg x t r R hr hrR

/-- Backward slopes are nondecreasing in the length (Lemma 4.4, by time reflection). -/
theorem backward_slope_mono {C0 : ℝ} {v : E × ℝ → ℝ} (hv : Admissible C0 v)
    (hg : HasLogGrowth v) (x : E) (t r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
    (v (x, t) - backwardEnvelope v x t r) / r ≤ (v (x, t) - backwardEnvelope v x t R) / R := by
  have h := admissible_forward_monotone (admissible_reflect hv) (hasLogGrowth_reflect hg)
    x (-t) r R hr hrR
  rw [forwardEnvelope_reflect, forwardEnvelope_reflect, reflect_apply, neg_neg] at h
  have e (s : ℝ) : -backwardEnvelope v x t s - -v (x, t) = v (x, t) - backwardEnvelope v x t s := by
    ring
  rwa [e, e] at h

/-- The mean slope `(P_ℓ v - M_ℓ v) / (2ℓ)` is the average of the two slopes. -/
lemma mean_slope_eq (v : E × ℝ → ℝ) (x : E) (t ℓ : ℝ) (hℓ : 0 < ℓ) :
    (forwardEnvelope v x t ℓ - backwardEnvelope v x t ℓ) / (2 * ℓ) =
      ((forwardEnvelope v x t ℓ - v (x, t)) / ℓ +
        (v (x, t) - backwardEnvelope v x t ℓ) / ℓ) / 2 := by
  field_simp
  ring

/-- The mean slope is nondecreasing in the length. -/
theorem mean_slope_mono {C0 : ℝ} {v : E × ℝ → ℝ} (hv : Admissible C0 v)
    (hg : HasLogGrowth v) (x : E) (t r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
    (forwardEnvelope v x t r - backwardEnvelope v x t r) / (2 * r) ≤
      (forwardEnvelope v x t R - backwardEnvelope v x t R) / (2 * R) := by
  rw [mean_slope_eq v x t r hr, mean_slope_eq v x t R (hr.trans_le hrR)]
  have h₁ := forward_slope_mono hv hg x t r R hr hrR
  have h₂ := backward_slope_mono hv hg x t r R hr hrR
  linarith only [h₁, h₂]

/-- The forward envelope is monotone in the function, at positive length, once the larger
function has a bounded quadratic envelope. -/
lemma forwardEnvelope_le_of_le {v W : E × ℝ → ℝ} (hq : HasQuarticGrowth v)
    (hc : Continuous v) (x : E) (t r : ℝ) (hr : 0 < r)
    (hWv : ∀ y : E, W (y, t + r) ≤ v (y, t + r)) :
    forwardEnvelope W x t r ≤ forwardEnvelope v x t r := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨y, rfl⟩
  have h := le_forwardEnvelope hq hc x y t r hr
  have hy := hWv y
  linarith only [h, hy]

/-- Conclusion (5): the mixed test `J_ε` is dominated by the mean slope `Φ_ℓ` for `ε ≤ ℓ`. -/
theorem mixed_le_mean_slope {C0 : ℝ} {v W : E × ℝ → ℝ} (hv : Admissible C0 v)
    (hg : HasLogGrowth v) (hWv : ∀ z : E × ℝ, 0 < z.2 → W z ≤ v z)
    (ε ℓ : ℝ) (hε : 0 < ε) (hεℓ : ε ≤ ℓ) (z : E × ℝ) (hz : 0 < z.2) :
    (forwardEnvelope W z.1 z.2 ε - backwardEnvelope v z.1 z.2 ε) / (2 * ε) ≤
      (forwardEnvelope v z.1 z.2 ℓ - backwardEnvelope v z.1 z.2 ℓ) / (2 * ℓ) := by
  have hPW : forwardEnvelope W z.1 z.2 ε ≤ forwardEnvelope v z.1 z.2 ε :=
    forwardEnvelope_le_of_le hg.quartic hv.1 z.1 z.2 ε hε
      (fun y => hWv (y, z.2 + ε) (by simp only; linarith only [hz, hε]))
  have hstep : (forwardEnvelope W z.1 z.2 ε - backwardEnvelope v z.1 z.2 ε) / (2 * ε) ≤
      (forwardEnvelope v z.1 z.2 ε - backwardEnvelope v z.1 z.2 ε) / (2 * ε) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hPW]
  exact hstep.trans (mean_slope_mono hv hg z.1 z.2 ε ℓ hε hεℓ)

end Submission.Obl.iharm_propagation_envelope_tests
