/-
Adapted from: here:o088

Same-obligation x0509, commit09af234, EventInformation.lean: the two generic
original-event mass lemmas, shared with attribution for other obligations.
-/
import Submission.Lib.BR3PacketFinite.RelativeEntropy

set_option autoImplicit false

namespace Submission.Lib.BR3ABCTools

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

/-- Binary log-sum: a retained event's original reference mass costs its
joint probability times its negative logarithm, up to `log 2`. The reference
is allowed to be a subprobability law. -/
theorem event_neg_log_mass_le_relative_entropy {Ω : Type*} [Fintype Ω]
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpsum : ∑ ω, p ω ≤ 1) (hqsum : ∑ ω, q ω = 1)
    (hsupport : ∀ ω, 0 < q ω → 0 < p ω) (E : Finset Ω) :
    (∑ ω ∈ E, q ω) * -Real.log (∑ ω ∈ E, p ω) ≤
      relativeEntropy p q + Real.log 2 := by
  let F := Finset.univ \ E
  have hpartq : (∑ ω ∈ F, q ω) + (∑ ω ∈ E, q ω) = 1 := by
    simpa only [F, hqsum] using Finset.sum_sdiff (Finset.subset_univ E) (f := q)
  have hpartD :
      (∑ ω ∈ F, q ω * (Real.log (q ω) - Real.log (p ω))) +
        (∑ ω ∈ E, q ω * (Real.log (q ω) - Real.log (p ω))) =
      relativeEntropy p q :=
    Finset.sum_sdiff (Finset.subset_univ E)
  have hpF : 0 ≤ ∑ ω ∈ F, p ω := Finset.sum_nonneg (fun ω _ => hp ω)
  have hpF1 : (∑ ω ∈ F, p ω) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
      (fun ω _ _ => hp ω)).trans hpsum
  have hqF : 0 ≤ ∑ ω ∈ F, q ω := Finset.sum_nonneg (fun ω _ => hq ω)
  have hlogF : (∑ ω ∈ F, q ω) * Real.log (∑ ω ∈ F, p ω) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hqF (Real.log_nonpos hpF hpF1)
  have hE := homogeneous_log_sum E p q (fun ω _ => hp ω)
    (fun ω _ => hq ω) (fun ω _ => hsupport ω)
  have hF := homogeneous_log_sum F p q (fun ω _ => hp ω)
    (fun ω _ => hq ω) (fun ω _ => hsupport ω)
  have hbin := Real.binEntropy_le_log_two (p := ∑ ω ∈ E, q ω)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] at hbin
  simp only [Real.negMulLog, neg_mul] at hbin
  have hFq : (∑ ω ∈ F, q ω) = 1 - ∑ ω ∈ E, q ω := by linarith
  rw [← hFq] at hbin
  rw [mul_sub] at hE hF
  linarith

/-- A retained event has substantial original reference mass when its
retention and information budgets fit the requested power. -/
theorem event_mass_ge_rpow_of_relative_entropy {Ω : Type*} [Fintype Ω]
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpsum : ∑ ω, p ω ≤ 1) (hqsum : ∑ ω, q ω = 1)
    (hsupport : ∀ ω, 0 < q ω → 0 < p ω) (E : Finset Ω)
    {θ δ ε : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hret : θ ≤ ∑ ω ∈ E, q ω)
    (hbudget : relativeEntropy p q + Real.log 2 ≤ θ * ε * Real.log (1 / δ)) :
    δ ^ ε ≤ ∑ ω ∈ E, p ω := by
  have hqE : 0 < ∑ ω ∈ E, q ω := hθ.trans_le hret
  have hpE : 0 < ∑ ω ∈ E, p ω := by
    obtain ⟨ω, hω, hqω⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun ω _ => hq ω)).mp hqE
    exact (hsupport ω hqω).trans_le (Finset.single_le_sum (fun ω _ => hp ω) hω)
  have hpE1 : (∑ ω ∈ E, p ω) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      (fun ω _ _ => hp ω)).trans hpsum
  have hcost := event_neg_log_mass_le_relative_entropy p q hp hq hpsum hqsum hsupport E
  have hsmall : -Real.log (∑ ω ∈ E, p ω) ≤ ε * Real.log (1 / δ) := by
    apply (mul_le_mul_iff_right₀ hθ).mp
    calc
      θ * -Real.log (∑ ω ∈ E, p ω) ≤
          (∑ ω ∈ E, q ω) * -Real.log (∑ ω ∈ E, p ω) :=
        mul_le_mul_of_nonneg_right hret
          (neg_nonneg.mpr (Real.log_nonpos hpE.le hpE1))
      _ ≤ _ := by simpa only [mul_assoc] using hcost.trans hbudget
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hδ ε) hpE).mp
  rw [Real.log_rpow hδ, one_div, Real.log_inv] at *
  linarith

end Submission.Lib.BR3ABCTools
