/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/GroupWidthBudget.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/GroupWidthBudget.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Interface
import Submission.Obl.k4_profile_density_bounds.Common

/-! Scalar budgets for the actual midpoint intercept bins. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

noncomputable section

def groupWidth (Nk L ρ Ξ r : ℝ) : ℝ :=
  Nk ^ (ρ * Ξ * L) * delta Nk (r + Ξ * L)

/-- The grouping scale is fixed before the final loss tau. The unused own
fit horizon absorbs both dyadic rounding and the midpoint-bin error. -/
theorem groupWidth_budget {Nk L ρ Ξ r precision α : ℝ}
    (hNk : 2 ≤ Nk) (hL : 0 < L) (hΞ : 0 < Ξ) (hρ : 0 ≤ ρ)
    (hα : α ≤ ρ * Ξ * L) (hαΞ : α ≤ Ξ * L / 4)
    (hprecision : r + 2 * Ξ * L ≤ precision)
    (hdepth : L / 8 ≤ r + Ξ * L - ρ * Ξ * L)
    (hfour : 4 ≤ Nk ^ (Ξ * L / 2)) (htwo : 2 ≤ Nk ^ (L / 8)) :
    0 < groupWidth Nk L ρ Ξ r ∧ groupWidth Nk L ρ Ξ r ≤ 1 ∧
      ∀ τ : ℝ,0 ≤ τ → Nk ^ α ≤ Nk ^ (ρ * Ξ * L + τ) ∧
        Nk ^ α * delta Nk precision + groupWidth Nk L ρ Ξ r / 2 ≤
          Nk ^ (ρ * Ξ * L + τ) * delta Nk (r + Ξ * L) := by
  have hN0 : 0 < Nk := by linarith only [hNk]
  have hN1 : 1 ≤ Nk := by linarith only [hNk]
  have hρΞL : 0 ≤ ρ * Ξ * L := by positivity
  have hδ : 0 < delta Nk (r + Ξ * L) := by
    unfold delta Submission.Obl.k4_quadratic_finite_greedy_cover.δ
    positivity
  have hwidth : 0 < groupWidth Nk L ρ Ξ r :=
    mul_pos (Real.rpow_pos_of_pos hN0 _) hδ
  have htarget := Submission.Obl.k4_profile_density_bounds.width_bounds hN0 (r + Ξ * L)
  have hown := (Submission.Obl.k4_profile_density_bounds.width_bounds hN0 precision).2
  have hpow : Nk ^ (ρ * Ξ * L - (r + Ξ * L)) ≤ groupWidth Nk L ρ Ξ r := by
    calc
      _ = Nk ^ (ρ * Ξ * L) * Nk ^ (-(r + Ξ * L)) := by
        rw [← Real.rpow_add hN0,sub_eq_add_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left htarget.1 (Real.rpow_nonneg hN0.le _)
  have hupper : groupWidth Nk L ρ Ξ r ≤ 2 * Nk ^ (ρ * Ξ * L - (r + Ξ * L)) := by
    calc
      _ ≤ Nk ^ (ρ * Ξ * L) * (2 * Nk ^ (-(r + Ξ * L))) :=
        mul_le_mul_of_nonneg_left htarget.2 (Real.rpow_nonneg hN0.le _)
      _ = _ := by rw [mul_left_comm,← Real.rpow_add hN0,sub_eq_add_neg]
  have hownUpper : Nk ^ α * delta Nk precision ≤ 2 * Nk ^ (α - precision) := by
    calc
      _ ≤ Nk ^ α * (2 * Nk ^ (-precision)) :=
        mul_le_mul_of_nonneg_left hown (Real.rpow_nonneg hN0.le _)
      _ = _ := by rw [mul_left_comm,← Real.rpow_add hN0,sub_eq_add_neg]
  have hfour' : 4 * Nk ^ (α - precision) ≤ Nk ^ (ρ * Ξ * L - (r + Ξ * L)) := by
    calc
      _ ≤ Nk ^ (Ξ * L / 2) * Nk ^ (α - precision) :=
        mul_le_mul_of_nonneg_right hfour (Real.rpow_nonneg hN0.le _)
      _ = Nk ^ (Ξ * L / 2 + (α - precision)) := (Real.rpow_add hN0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by
        nlinarith only [hprecision,hαΞ,hρΞL,hΞ,hL])
  have hfit : Nk ^ α * delta Nk precision + groupWidth Nk L ρ Ξ r / 2 ≤
      groupWidth Nk L ρ Ξ r := by
    nlinarith only [hownUpper,hfour',hpow]
  refine ⟨hwidth,?_,?_⟩
  · apply hupper.trans
    calc
      _ ≤ 2 * Nk ^ (-(L / 8)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hdepth])) (by norm_num)
      _ ≤ 1 := by
        rw [Real.rpow_neg hN0.le,← div_eq_mul_inv]
        exact (div_le_one (Real.rpow_pos_of_pos hN0 _)).mpr htwo
  · intro τ hτ
    refine ⟨Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hα,hτ]),?_⟩
    have hτpow : 1 ≤ Nk ^ τ := Real.one_le_rpow hN1 hτ
    calc
      _ ≤ groupWidth Nk L ρ Ξ r := hfit
      _ ≤ Nk ^ τ * groupWidth Nk L ρ Ξ r := le_mul_of_one_le_left hwidth.le hτpow
      _ = _ := by unfold groupWidth; rw [Real.rpow_add hN0]; ring

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
