import Submission.Obl.br3_regular_rounded_affine_bit_capture.Accounting
import Submission.Obl.br3_regular_rounded_affine_bit_capture.Parameters
import Submission.Obl.br3_regular_rounded_affine_bit_capture.Profile

namespace Submission.Obl.br3_regular_rounded_affine_bit_capture

open scoped BigOperators

/-- The deterministic and spatial estimates together give the desired bit
capture once their numerical errors fit the chosen budget. -/
theorem capture_of_profile_budget {β e E : ℝ} (hβ : 0 < β)
    {r m l p : ℕ} (hr : 0 < r) (hm : 0 < m)
    {B : Finset ℝ} (hB : B.Nonempty) (W J : Finset ℕ)
    (hheavy : ∀ k ∈ W, (2 : ℝ) ^ (β * r) * sourceCount r B (k / r) ≤
      sourceCount r B (k / r + 1))
    (hspace : (∑ j ∈ Finset.range l \ J,
      (sourceProfile r B ((m * (j + 1) - p) / r) -
        sourceProfile r B ((m * j - p) / r))) ≤ E)
    (hbudget : E + β * r * l ≤ β * e * (m * l)) :
    (((((W.image (fun k => k + p)) ∩ Finset.range (m * l)) \
      (J.biUnion (fun j => Finset.Ico (m * j) (m * (j + 1))))).card : ℝ)) ≤
      e * (m * l) := by
  have hcount := missing_heavy_bits_le (sourceProfile r B) (sourceProfile_mono r hB)
    (l := l) (p := p) hβ.le hr hm W J (fun k hk => sourceProfile_heavy hB (hheavy k hk))
  have hfinal := hcount.trans (show _ ≤ β * e * (m * l) by linarith)
  apply (mul_le_mul_iff_right₀ hβ).mp
  convert hfinal using 1 <;> ring

end Submission.Obl.br3_regular_rounded_affine_bit_capture
