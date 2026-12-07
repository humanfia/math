import Mathlib

namespace Submission.Obl.br3_weighted_abc_projection

/-- Absolute interval counts normalize once the retained population absorbs
both the leading coefficient and the fixed rounding error. -/
lemma normalized_interval_count {δ r b β h H q L n N : ℝ}
    (hδ : 0 < δ) (hδr : δ ≤ r) (hr1 : r ≤ 1)
    (hβ : 0 ≤ β) (hβb : β ≤ b) (hq : 0 ≤ q) (hLn : L ≤ n)
    (hcount : N ≤ q * δ ^ (-h) * r ^ b + 2)
    (hmain : 2 * q * δ ^ (-h) ≤ δ ^ (-H) * L)
    (herror : 4 ≤ δ ^ (-H) * L * δ ^ β) :
    N ≤ δ ^ (-H) * r ^ β * n := by
  have hr : 0 < r := hδ.trans_le hδr
  have hbpow : r ^ b ≤ r ^ β := Real.rpow_le_rpow_of_exponent_ge hr hr1 hβb
  have hδpow : δ ^ β ≤ r ^ β := Real.rpow_le_rpow hδ.le hδr hβ
  have hL : 0 < L := by
    have hpos : 0 < δ ^ (-H) * L * δ ^ β := lt_of_lt_of_le (by norm_num) herror
    have hd1 : 0 < δ ^ (-H) := Real.rpow_pos_of_pos hδ _
    have hd2 : 0 < δ ^ β := Real.rpow_pos_of_pos hδ _
    exact (mul_pos_iff_of_pos_left hd1).mp ((mul_pos_iff_of_pos_right hd2).mp hpos)
  have hcount' : N ≤ q * δ ^ (-h) * r ^ β + 2 := by
    have hqb : 0 ≤ q * δ ^ (-h) := mul_nonneg hq (Real.rpow_nonneg hδ.le _)
    have hmul := mul_le_mul_of_nonneg_left hbpow hqb
    linarith only [hcount, hmul]
  have hmain' := mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg hr.le β)
  have herror' : 4 ≤ δ ^ (-H) * L * r ^ β :=
    herror.trans (mul_le_mul_of_nonneg_left hδpow (by positivity))
  have hn := mul_le_mul_of_nonneg_left hLn
    (show 0 ≤ δ ^ (-H) * r ^ β by positivity)
  nlinarith

end Submission.Obl.br3_weighted_abc_projection
