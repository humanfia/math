import Mathlib
import ChallengeDeps
import Submission.Obl.P5s__feq_and_nonneg
import Submission.Obl.P5s__shift_bound
import Submission.Obl.P5s__shift_constant

/- The ⊇ direction of the result (child o003 `P5s.trans_admissible` was judged
   small in review and is proved here in the glue instead): a translation
   `x ↦ x + c` with `c ≥ 0` is admissible.
   With `F x = x + c` for `x > 0`, both admissibility inequalities reduce,
   after substituting and squaring (everything positive), to the single square
   `(X - Y - c)² ≥ 0`:
     `(X + Y + c)² - 4·X·(Y + c) = (X - Y - c)²` and
     `2·X² + 2·(Y + c)² - (X + Y + c)² = (X - Y - c)²`. -/
private theorem translation_admissible
    (f : IMO2026P5.PositiveReal → IMO2026P5.PositiveReal) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ (x : IMO2026P5.PositiveReal), (f x).1 = x.1 + c) :
    IMO2026P5.IsAdmissible f := by
  intro x y
  have hfx : (f x : ℝ) = (x : ℝ) + c := hf x
  have hfy : (f y : ℝ) = (y : ℝ) + c := hf y
  rw [hfx, hfy]
  let X : ℝ := (x : ℝ)
  let Y : ℝ := (y : ℝ)
  have hkey : 0 ≤ (X - Y - c) ^ 2 := sq_nonneg _
  have hpos : 0 ≤ (X + c + Y) / 2 := by linarith [x.2, y.2, hc]
  constructor
  · -- √((X² + (Y+c)²)/2) ≥ (X + c + Y)/2: both sides ≥ 0, so square
    have hL : ((X + c + Y) / 2) ^ 2 ≤ (X ^ 2 + (Y + c) ^ 2) / 2 := by
      nlinarith [hkey]
    exact Real.le_sqrt_of_sq_le hL
  · -- (X + c + Y)/2 ≥ √(X · (Y+c)): both sides ≥ 0, so square
    rw [ge_iff_le, Real.sqrt_le_iff]
    constructor
    · exact hpos
    · have hR : X * (Y + c) ≤ ((X + c + Y) / 2) ^ 2 := by
        nlinarith [hkey]
      exact hR

namespace Submission.IMO2026P5

open _root_.IMO2026P5

/-- The answer: the admissible functions are exactly the translations `x ↦ x + c` with `c ≥ 0`. -/
def answer : Set (PositiveReal → PositiveReal) :=
  {f | ∃ c : ℝ, 0 ≤ c ∧ ∀ x : PositiveReal, (f x).1 = x.1 + c}

/-- The characterization of the admissible functions. -/
theorem result : {f : PositiveReal → PositiveReal | IsAdmissible f} = answer := by
  ext f
  constructor
  · -- ⊆ : an admissible f is a translation
    intro hadm
    have h : IsAdmissible f := by simpa using hadm
    have hB := Submission.P5s.feq_and_nonneg f h
    have hC := Submission.P5s.shift_bound f h
    rcases (Submission.P5s.shift_constant f h hB.1 hB.2 hC) with ⟨c, hc0, hc⟩
    exact ⟨c, hc0, hc⟩
  · -- ⊇ : a translation is admissible
    rintro ⟨c, hc0, hf⟩
    exact translation_admissible f c hc0 hf

end Submission.IMO2026P5
