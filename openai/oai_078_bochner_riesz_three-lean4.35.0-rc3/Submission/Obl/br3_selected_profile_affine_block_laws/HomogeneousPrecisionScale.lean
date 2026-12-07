/-
Adapted from this LOT tree, obligation o134, branch x0483, commit d842484f.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousPrecisionScale.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousApproximation

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.FiniteObservations
open Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Classical

theorem log_inverse_rpow {ε : ℝ} (hε : 0 < ε) (h : ℝ) :
    Real.log (1 / ε ^ h) = h * Real.log (1 / ε) := by
  rw [one_div, Real.log_inv, Real.log_rpow hε, one_div, Real.log_inv]
  ring

theorem surprise_precision_rpow {Ω A B : Type*}
    [Fintype Ω] [Fintype A] [Fintype B]
    (p : Ω → ℝ) (parent : Ω → A) (child : Ω → B)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ) (ω : Ω) :
    surprise (ε ^ h) p parent child ω = surprise ε p parent child ω / h := by
  unfold surprise Submission.Lib.BR3Homogenization.Homogenization.conditionalSurprise
  rw [log_inverse_rpow hε]
  simp only [div_div]
  congr 1
  ring

/-- Passing from the original precision ε to the block precision ε^h
rescales the entropy exponent and the sampled surprise by exactly 1/h.
The law, observations and original samples are unchanged. -/
theorem homogeneous_precision_rpow {Ω A B : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    (ε : ℕ → ℝ) (p : ∀ n, Ω n → ℝ)
    (parent : ∀ n, Ω n → A n) (child : ∀ n, Ω n → B n)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (hε : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n < 1)
    {h a : ℝ} (hh : 0 < h) (H : Homogeneous ε p parent child a) :
    Homogeneous (fun n => (ε n) ^ h) p parent child (a / h) := by
  apply (homogeneous_iff_l1 _ _ _ _ hp hp1
    (fun n => Real.rpow_pos_of_pos (hε n) h)
    (fun n => Real.rpow_lt_one (hε n).le (hε1 n) hh) _).mpr
  have hmean := (homogeneous_iff_l1 _ _ _ _ hp hp1 hε hε1 a).mp H
  have hdiv := hmean.div_const h
  simp only [zero_div] at hdiv
  apply hdiv.congr
  intro n
  simp only [surprise_precision_rpow _ _ _ (hε n), ← sub_div, abs_div,
    abs_of_pos hh, mul_div_assoc, sum_div]

end Submission.Obl.br3_selected_profile_affine_block_laws
