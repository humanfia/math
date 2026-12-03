-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/PaddingSize.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.FinitePadding

namespace Submission.Obl.br3_rw_epsilon_gain.FinitePadding

/-- A ceiling gives the padding multiplicity with an additive population error. -/
theorem exists_padding_size {A p : ℝ} (hA : 0 ≤ A) (hp : 0 < p) :
    ∃ n : ℕ, A ≤ ((n : ℝ) / 2) * p ∧
      (n : ℝ) * p ≤ 2 * A + p ∧ (n : ℝ) ≤ 2 * A / p + 1 := by
  refine ⟨⌈2 * A / p⌉₊, ?_, ?_, ?_⟩
  · have h := (div_le_iff₀ hp).mp (Nat.le_ceil (2 * A / p))
    linarith
  · have hpos : 0 ≤ 2 * A / p := div_nonneg (by positivity) hp.le
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hpos).le hp.le
    have heq : (2 * A / p + 1) * p = 2 * A + p := by field_simp
    simpa only [heq] using h
  · exact (Nat.ceil_lt_add_one (div_nonneg (by positivity) hp.le)).le

/-- Padding a population within a small power of the desired size costs only
that small power in its multiplicity. -/
theorem exists_power_padding_size {δ t ε ζ : ℝ} {p : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hζ : 0 ≤ ζ)
    (hlow : δ ^ (ε - t) ≤ p) (hupp : p ≤ δ ^ (-t - ζ)) :
    ∃ n : ℕ,
      δ ^ (-t) ≤ ((n : ℝ) / 2) * p ∧
      (n : ℝ) * p ≤ 3 * δ ^ (-t - ζ) ∧
      (n : ℝ) ≤ 3 * δ ^ (-ε) := by
  have hp : 0 < p := (Real.rpow_pos_of_pos hδ _).trans_le hlow
  obtain ⟨n, hnlow, hnupper, hn⟩ := exists_padding_size
    (Real.rpow_nonneg hδ.le (-t)) hp
  refine ⟨n, hnlow, ?_, ?_⟩
  · have hA : δ ^ (-t) ≤ δ ^ (-t - ζ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    linarith
  · have hratio : δ ^ (-t) / p ≤ δ ^ (-ε) := by
      apply (div_le_iff₀ hp).mpr
      have heq : δ ^ (-ε) * δ ^ (ε - t) = δ ^ (-t) := by
        rw [← Real.rpow_add hδ]
        congr 1
        ring
      calc
        _ = δ ^ (-ε) * δ ^ (ε - t) := heq.symm
        _ ≤ δ ^ (-ε) * p :=
          mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hδ.le _)
    have hone : 1 ≤ δ ^ (-ε) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
    rw [mul_div_assoc] at hn
    linarith

end Submission.Obl.br3_rw_epsilon_gain.FinitePadding
