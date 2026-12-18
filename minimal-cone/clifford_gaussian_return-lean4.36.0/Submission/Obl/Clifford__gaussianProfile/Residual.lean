import Submission.Obl.Clifford__trialGrowth
import Submission.Obl.Clifford__trialComplexBound
import Submission.Obl.Clifford__trialWeight
import Submission.Lib.CliffordStripSeed

/-! # The real residual on the initial triangle

On the initial chart the trial polynomial is evaluated in its real
rectangle, so no complex growth factor enters the value estimate. -/
open Set
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2 jet)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripSeed (Seed)
open Submission.Lib.CliffordThinTrial (inside)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordTrialChart (Model X K numerator weight K_pos cover raw_eq)
open Submission.Lib.CliffordFixed (U F)
open Submission.Lib.CliffordLaurent.Candidate (polynomial)
open Submission.Lib.CliffordTriangle.Triangle (chart)
open Submission.Clifford (trialComplexBound trialGrowth trialWeight)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Drive

variable {a f : Function2} {x : ℝ × ℝ}

theorem angular_parameter {s y : ℝ} (hq : |y| ≤ s) :
    ∃ z : ℝ, |z| ≤ 1 ∧ s*z = y := by
  have hs := (abs_nonneg _).trans hq
  rcases hs.eq_or_lt with h|h
  · have hy := abs_nonpos_iff.mp (hq.trans h.ge)
    exact ⟨0,by norm_num,by rw [hy,mul_zero]⟩
  · exact ⟨y/s,by rw [abs_div,abs_of_pos h]; exact (div_le_one h).mpr hq,
      mul_div_cancel₀ _ h.ne'⟩

/-- Above any physical point of the triangle, the numerator can be evaluated
on the original real rectangle. This includes the collapsed edge at s = 0. -/
theorem trial_square (hx : x ∈ domain) :
    ∃ s ∈ Icc (0:ℝ) 1, ∃ z : ℝ, |z| ≤ 1 ∧
      (s,s*z) ∈ interior band ∧ X (s,s*z) = x := by
  obtain ⟨⟨s,y⟩,hp,rfl⟩ := cover (inside hx)
  have hk : 0 < K s := K_pos (p := (s,y)) (interior_subset hp)
  have hq : |y / K s| ≤ s / K s := hx.1
  rw [abs_div,abs_of_pos hk,div_le_div_iff_of_pos_right hk] at hq
  have hs := (abs_nonneg _).trans hq
  have hl : s ≤ K s := (div_le_one hk).mp (show s / K s ≤ 1 from hx.2)
  have hr : s ≤ 1 := by
    by_contra! h
    have ht : 0 < 1 + 3*s/2 := by linarith
    have hh : 32*(1-s)/(5*(1+3*s/2)^2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    unfold K at hl
    linarith
  obtain ⟨z,hz,he⟩ := angular_parameter hq
  exact ⟨s,⟨hs,hr⟩,z,hz,by rw [he]; exact hp,by rw [he]⟩

theorem trial_accuracy (h : ∀ s z : ℝ, 0 ≤ s → s ≤ 1 → |z| ≤ 1 →
    |z * polynomial s (z^2) (jet F (s,z^2))| ≤ 2/10^46)
    (ha : Model U a) (hr : Seed a f) (x) (hx : x ∈ domain) :
    |f (chart a x)| ≤ 4/10^45 := by
  obtain ⟨s,hs,z,hz,hp,rfl⟩ := trial_square hx
  obtain ⟨_,_,P,_,_,he,hn⟩ := trialComplexBound trialGrowth.2
  have hh : |numerator a (s,s*z)| ≤ 2/10^46 := by
    rw [← hn a ha _ hp]
    have hb := Complex.abs_re_le_norm (P ((s:ℂ),((s*z:ℝ):ℂ)))
    exact hb.trans ((he s z hs.1 hs.2 hz).trans_le (h s z hs.1 hs.2 hz))
  obtain ⟨hpos,_,hw⟩ := (trialWeight trialGrowth a ha).2 _ hp
  have hu : |weight a (s,s*z)| ≤ 20 := by
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one] using
      hw 0 (by decide)
  rw [← hr.start _ hx,raw_eq (a := a) (p := (s,s*z)) (interior_subset hp) hpos,abs_mul]
  exact (mul_le_mul hh hu (abs_nonneg _) (by positivity)).trans (by norm_num)

end Submission.Obl.Clifford__gaussianProfile.Drive
