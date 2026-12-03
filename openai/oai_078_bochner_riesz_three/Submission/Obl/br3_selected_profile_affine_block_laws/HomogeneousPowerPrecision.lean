/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousPowerPrecision.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 63969d82f3d36565a66183fc0aecc938afa19460.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/HomogeneousPowerPrecision.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Lib.BR3Homogenization.ProfileSelection

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.FiniteObservations
open Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Classical

theorem log_inv_rpow_eq {ε : ℝ} (hε : 0 < ε) (h : ℝ) :
    Real.log (1 / ε ^ h) = h * Real.log (1 / ε) := by
  rw [one_div, Real.log_inv, Real.log_rpow hε, one_div, Real.log_inv]
  ring

/-- Changing from original precision epsilon to block precision
epsilon^h divides every entropy and sampled-surprise exponent by h. -/
theorem homogeneous_power_precision {Ω P Q : ℕ → Type*}
    [∀ l, Fintype (Ω l)] [∀ l, Fintype (P l)] [∀ l, Fintype (Q l)]
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (p : ∀ l, Ω l → ℝ)
    (parent : ∀ l, Ω l → P l) (child : ∀ l, Ω l → Q l)
    {α h : ℝ} (hh : 0 < h) (H : Homogeneous ε p parent child α) :
    Homogeneous (fun l => (ε l) ^ h) p parent child (α / h) := by
  have hsurprise (l : ℕ) (ω : Ω l) :
      surprise ((ε l) ^ h) (p l) (parent l) (child l) ω =
        surprise (ε l) (p l) (parent l) (child l) ω / h := by
    unfold surprise Submission.Lib.BR3Homogenization.Homogenization.conditionalSurprise
    rw [log_inv_rpow_eq (hε l)]
    ring
  constructor
  · apply (H.1.div_const h).congr
    intro l
    rw [log_inv_rpow_eq (hε l)]
    ring
  · intro δ hδ
    apply (H.2 (δ * h) (mul_pos hδ hh)).congr
    intro l
    apply sum_congr rfl
    intro ω _
    have heq : δ < |surprise ((ε l) ^ h) (p l) (parent l) (child l) ω - α / h| ↔
        δ * h < |surprise (ε l) (p l) (parent l) (child l) ω - α| := by
      rw [hsurprise, ← sub_div, abs_div, abs_of_pos hh, lt_div_iff₀ hh]
    simp only [heq] <;> split_ifs <;> rfl

end Submission.Obl.br3_selected_profile_affine_block_laws
