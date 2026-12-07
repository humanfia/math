/-
Adapted from this LOT tree, o134/x0483 at 816af6ce246dc5efa8c94c79dbfa5a54fcc08539,
Submission/Obl/br3_selected_critical_information_profile/ExponentLoss.lean. Earlier attribution: BlockLawRelaxation and ExponentLoss developed by x0483.
-/

import Mathlib

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open scoped Classical

theorem rpow_prefix_exponent_loss {ρ ℓ η a b : ℝ}
    (hρ : 0 < ρ) (hρℓ : ρ ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hη : 0 ≤ η) (hab : b ≤ a + η) :
    ρ ^ η * ℓ ^ a ≤ ℓ ^ b := by
  have hℓ : 0 < ℓ := hρ.trans_le hρℓ
  calc
    _ ≤ ℓ ^ η * ℓ ^ a := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hρ.le hρℓ hη) (Real.rpow_nonneg hℓ.le a)
    _ = ℓ ^ (a + η) := by rw [← Real.rpow_add hℓ, add_comm]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hℓ hℓ1 hab

theorem rpow_frostman_exponent_loss {ρ ℓ κ κ' η a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρℓ : ρ ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hη : 0 ≤ η) (hκ : κ + η ≤ κ') (hab : b ≤ a + η) :
    ρ ^ (-κ) * ℓ ^ a ≤ ρ ^ (-κ') * ℓ ^ b := by
  have hℓ : 0 < ℓ := hρ.trans_le hρℓ
  have heq : ρ ^ (-(κ + η)) * ρ ^ η = ρ ^ (-κ) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  calc
    _ = ρ ^ (-(κ + η)) * (ρ ^ η * ℓ ^ a) := by rw [← mul_assoc, heq]
    _ ≤ ρ ^ (-(κ + η)) * ℓ ^ b := mul_le_mul_of_nonneg_left
      (rpow_prefix_exponent_loss hρ hρℓ hℓ1 hη hab) (Real.rpow_nonneg hρ.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_le_neg hκ)) (Real.rpow_nonneg hℓ.le b)

/-- A small change of Frostman exponent costs only its precision power.
Large intervals are handled by total mass and a nonnegative target
exponent, so the estimate remains valid at EVERY radius above rho. -/
theorem interval_frostman_exponent_loss {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (value : Ω → ℝ) {M ρ κ κ' η a b : ℝ}
    (hM : 0 ≤ M) (htotal : ∑ ω, p ω ≤ M)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ0 : 0 ≤ κ) (hη : 0 ≤ η)
    (hκ : κ + η ≤ κ') (hb : 0 ≤ b) (hab : b ≤ a + η)
    (hsource : ∀ t ℓ : ℝ, ρ ≤ ℓ →
      (∑ ω ∈ univ.filter (fun ω => |value ω - t| ≤ ℓ), p ω) ≤ ρ ^ (-κ) * ℓ ^ a * M) :
    ∀ t ℓ : ℝ, ρ ≤ ℓ →
      (∑ ω ∈ univ.filter (fun ω => |value ω - t| ≤ ℓ), p ω) ≤ ρ ^ (-κ') * ℓ ^ b * M := by
  intro t ℓ hρℓ
  by_cases hℓ : ℓ ≤ 1
  · exact (hsource t ℓ hρℓ).trans (mul_le_mul_of_nonneg_right
      (rpow_frostman_exponent_loss hρ hρ1.le hρℓ hℓ hη hκ hab) hM)
  · have hℓ1 : 1 ≤ ℓ := (lt_of_not_ge hℓ).le
    have hpow : 1 ≤ ℓ ^ b := Real.one_le_rpow hℓ1 hb
    have hκ' : 0 ≤ κ' := (add_nonneg hκ0 hη).trans hκ
    have hfactor : 1 ≤ ρ ^ (-κ') :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (neg_nonpos.mpr hκ')
    have hprod : 1 ≤ ρ ^ (-κ') * ℓ ^ b := by
      calc
        _ = 1 * 1 := by ring
        _ ≤ _ := mul_le_mul hfactor hpow zero_le_one (Real.rpow_nonneg hρ.le _)
    calc
      _ ≤ ∑ ω, p ω := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun ω _ _ => hp ω)
      _ ≤ M := htotal
      _ = 1 * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod hM

end Submission.Obl.br3_selected_profile_affine_block_laws
