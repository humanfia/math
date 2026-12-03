/-
Adapted from: here:o071

Finite pair cap helpers written by session x0270 on o071;
PairInformation was written by session x0303 (commit d13489b).
The library form has no dependency on any obligation module.
-/

import Submission.Lib.BR3Packet.LogSum
import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_pair_intersection_information

open Finset
open scoped Classical

/-- Finite Gibbs variational bound with the partition sum restricted to the
positive support of the law. The reference weights need not sum to one. -/
theorem gibbs_variational_bound {Ω : Type*} [Fintype Ω]
    (p q V : Ω → ℝ) {M : ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hq : ∀ ω, 0 ≤ q ω) (hsupport : ∀ ω, 0 < p ω → 0 < q ω)
    (hpartition : (∑ ω, if 0 < p ω then q ω * Real.exp (V ω) else 0) ≤ M) :
    (∑ ω, p ω * V ω) ≤
      (∑ ω, p ω * Real.log (p ω / q ω)) + Real.log M := by
  let w (ω : Ω) : ℝ := if 0 < p ω then q ω * Real.exp (V ω) else 0
  have hw (ω : Ω) : 0 ≤ w ω := by
    dsimp only [w]
    split_ifs
    · exact mul_nonneg (hq ω) (Real.exp_pos _).le
    · exact le_rfl
  have hpos (ω : Ω) (hω : 0 < p ω) : 0 < w ω := by
    simp only [w, ite_eq_left hω]
    exact mul_pos (hsupport ω hω) (Real.exp_pos _)
  have hg := Submission.Lib.BR3Packet.finite_log_sum_le_log_bound univ p w
    (fun ω _ => hp ω) hprob (fun ω _ => hw ω)
    (fun ω _ hω => hpos ω hω) hpartition
  have hpoint (ω : Ω) : p ω * (Real.log (w ω) - Real.log (p ω)) =
      p ω * V ω - p ω * Real.log (p ω / q ω) := by
    rcases (hp ω).eq_or_lt with hz | hω
    · simp [← hz]
    · have hqω := hsupport ω hω
      simp only [w, ite_eq_left hω]
      rw [Real.log_mul hqω.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_div hω.ne' hqω.ne']
      ring
  simp_rw [hpoint] at hg
  rw [sum_sub_distrib] at hg
  linarith

/-- A power tilt is the same variational estimate in normalized precision
units. This is convenient when the partition sum is bounded by cap geometry. -/
theorem gibbs_rpow_bound {Ω : Type*} [Fintype Ω]
    (p q W : Ω → ℝ) {ρ M : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hq : ∀ ω, 0 ≤ q ω) (hsupport : ∀ ω, 0 < p ω → 0 < q ω)
    (hpartition : (∑ ω, if 0 < p ω then q ω * ρ ^ (-W ω) else 0) ≤ M) :
    (∑ ω, p ω * W ω) ≤
      (∑ ω, p ω * Real.log (p ω / q ω)) / Real.log (1 / ρ) +
        Real.log M / Real.log (1 / ρ) := by
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hpower (ω : Ω) : Real.exp (Real.log (1 / ρ) * W ω) = ρ ^ (-W ω) := by
    rw [Real.rpow_def_of_pos hρ, one_div, Real.log_inv]
    congr 1
    ring
  have hg := gibbs_variational_bound p q (fun ω => Real.log (1 / ρ) * W ω)
    hp hprob hq hsupport (by simpa only [hpower] using hpartition)
  have heq : (∑ ω, p ω * (Real.log (1 / ρ) * W ω)) =
      Real.log (1 / ρ) * ∑ ω, p ω * W ω := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [heq] at hg
  have hd := div_le_div_of_nonneg_right hg hell.le
  rw [mul_div_cancel_left₀ _ hell.ne', add_div] at hd
  exact hd

end Submission.Obl.br3_pair_intersection_information
