import Submission.Obl.k4_profile_adapted_degree_reduction.Defs
import Submission.Obl.k4_scalar_heavy_intercept_selection.InterceptLists

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set

noncomputable section

/-- Choose the coarse width as an integer multiple of the original
fine-group width. Whole fine groups then have ONE exact coarse label. -/
theorem original_group_coarsening (c fineWidth : ℝ) (multiple : ℕ) :
    (⌊c/(fineWidth*(multiple : ℝ))⌋ : ℤ) = (⌊c/fineWidth⌋ : ℤ)/(multiple : ℤ) := by
  rw [div_mul_eq_div_div,Int.floor_div_natCast]

/-- An integer multiple resolves any requested width with a factor at
most two, whenever the original fine fit is already smaller. -/
theorem exists_original_group_coarse_multiple {fineWidth requested : ℝ}
    (hf : 0 < fineWidth) (hr : 0 < requested) (hsmall : fineWidth ≤ requested) :
    ∃ multiple : ℕ, 0 < multiple ∧ requested ≤ fineWidth*(multiple : ℝ) ∧
      fineWidth*(multiple : ℝ) ≤ 2*requested := by
  let n : ℕ := ⌈requested/fineWidth⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos hr hf)
  refine ⟨n,hn,?_,?_⟩
  · nlinarith only [(div_le_iff₀ hf).mp (Nat.le_ceil (requested/fineWidth))]
  · have hh := (Nat.ceil_lt_add_one (div_nonneg hr.le hf.le)).le
    change (n : ℝ) ≤ requested/fineWidth+1 at hh
    have hmul := mul_le_mul_of_nonneg_left hh hf.le
    rw [mul_add,mul_div_cancel₀ _ hf.ne',mul_one] at hmul
    linarith

end
end Submission.Obl.k4_profile_adapted_degree_reduction
