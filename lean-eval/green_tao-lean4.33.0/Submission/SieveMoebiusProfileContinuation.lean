import Submission.SieveMoebiusTimeProfile

namespace Submission.SieveMoebiusProfileContinuation

open Complex Set
open Submission.SieveMoebiusAnalyticDomain
open Submission.SieveMoebiusNewman
open Submission.SieveMoebiusTimeProfile

noncomputable def timeProfileLaplaceDomain
    (modulus : ℕ) [NeZero modulus] : Set ℂ :=
  newmanAnalyticDomain modulus \ {-1}

noncomputable def timeProfileLaplaceContinuation
    (modulus : ℕ) [NeZero modulus] (z : ℂ) : ℂ :=
  (z / (1 + z)) * newmanCoprimeMoebius modulus z

theorem isOpen_timeProfileLaplaceDomain
    (modulus : ℕ) [NeZero modulus] :
    IsOpen (timeProfileLaplaceDomain modulus) :=
  (isOpen_newmanAnalyticDomain modulus).sdiff isClosed_singleton

theorem closedRightHalfPlane_subset_timeProfileLaplaceDomain
    (modulus : ℕ) [NeZero modulus] :
    {z : ℂ | 0 ≤ z.re} ⊆ timeProfileLaplaceDomain modulus := by
  intro z hz
  refine ⟨closedRightHalfPlane_subset_newmanAnalyticDomain modulus hz, ?_⟩
  simp only [mem_singleton_iff]
  intro hzNegOne
  subst z
  norm_num at hz

theorem differentiableOn_timeProfileLaplaceContinuation
    (modulus : ℕ) [NeZero modulus] :
    DifferentiableOn ℂ (timeProfileLaplaceContinuation modulus)
      (timeProfileLaplaceDomain modulus) := by
  intro z hz
  unfold timeProfileLaplaceContinuation
  apply DifferentiableWithinAt.mul
  · apply DifferentiableWithinAt.div differentiableWithinAt_id
      (differentiableWithinAt_const (c := (1 : ℂ)) |>.add differentiableWithinAt_id)
    intro hDenominator
    change 1 + z = 0 at hDenominator
    have hzEq : z = -1 := by
      linear_combination hDenominator
    exact hz.2 (by simp [hzEq])
  · exact (differentiableOn_newmanAnalyticDomain modulus z hz.1).mono
      (by intro w hw; exact hw.1)

theorem timeProfileLaplaceContinuation_eq_integral
    (modulus : ℕ) [NeZero modulus] {z : ℂ} (hz : 0 < z.re) :
    timeProfileLaplaceContinuation modulus z =
      ∫ u in Ioi (0 : ℝ),
        coprimeMoebiusTimeProfile modulus u * exp (-z * u) := by
  rw [timeProfileLaplaceContinuation,
    newmanCoprimeMoebius_eq_laplaceTimeProfile modulus hz]
  have hzZero : z ≠ 0 := by
    intro h
    subst z
    norm_num at hz
  have hzNegOne : 1 + z ≠ 0 := by
    intro h
    have : z = -1 := by linear_combination h
    subst z
    norm_num at hz
  field_simp

lemma timeProfileLaplaceContinuation_zero
    (modulus : ℕ) [NeZero modulus] :
    timeProfileLaplaceContinuation modulus 0 = 0 := by
  simp [timeProfileLaplaceContinuation]

theorem hasDerivAt_timeProfileLaplaceContinuation_zero
    (modulus : ℕ) [NeZero modulus] :
    HasDerivAt (timeProfileLaplaceContinuation modulus)
      ((modulus : ℂ) / Nat.totient modulus) 0 := by
  have hId : HasDerivAt (fun z : ℂ => z) 1 0 := hasDerivAt_id' 0
  have hDenominator : HasDerivAt (fun z : ℂ => 1 + z) 1 0 :=
    (hasDerivAt_id' (0 : ℂ)).const_add 1
  have hQuotient : HasDerivAt (fun z : ℂ => z / (1 + z)) 1 0 := by
    simpa using hId.fun_div hDenominator (by norm_num)
  have hNewman : DifferentiableAt ℂ (newmanCoprimeMoebius modulus) 0 :=
    differentiableAt_newmanCoprimeMoebius_of_nonnegative_re modulus (by simp)
  have hProduct := hQuotient.fun_mul hNewman.hasDerivAt
  convert! hProduct using 1
  all_goals simp [newmanCoprimeMoebius_zero]

theorem deriv_timeProfileLaplaceContinuation_zero
    (modulus : ℕ) [NeZero modulus] :
    deriv (timeProfileLaplaceContinuation modulus) 0 =
      (modulus : ℂ) / Nat.totient modulus :=
  (hasDerivAt_timeProfileLaplaceContinuation_zero modulus).deriv

end Submission.SieveMoebiusProfileContinuation
