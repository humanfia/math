import Mathlib

/-!
# Scalar parts of the alignment lemma

* `biased_entropy_bounds`: the near-sharp local root comparison `P_J ≥ A_J - δ` and the
  contributor upper bound of the trivial growth calculation give the two entropy lower
  bounds used by the alignment lemma (paper (11.alignment-biased-entropy)).  All
  quantities are normalized by `ℓ`.
* `misaligned_mass_le`: averaging the per-localizer aspect bound over a misaligned
  event (paper (11.alignment-misaligned-mass)).
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Alignment

open scoped BigOperators

/-- **The two entropy bounds of the score comparison.** In units of `ℓ`: if
`P ≤ H(T) + (3/2) log m + (1/2)(H(T|D) + W) + H(C|T) + err₁`,
`P ≥ log N + (3/2) log m + g/2 - δ`, `H(T) ≤ log N`, `H(T|D) + W ≤ g + err₂` and
`H(C|T) ≤ 2h + err₃`, then `H(T)` and `H(T|D)` are nearly maximal. -/
theorem biased_entropy_bounds {P HT HTD HCT W logN logm g δ h err₁ err₂ err₃ : ℝ}
    (hupper : P ≤ HT + (3 / 2) * logm + (1 / 2) * (HTD + W) + HCT + err₁)
    (hlower : logN + (3 / 2) * logm + g / 2 - δ ≤ P)
    (hT : HT ≤ logN) (hTD : HTD + W ≤ g + err₂) (hCT : HCT ≤ 2 * h + err₃) :
    logN - δ - (err₁ + err₂ / 2 + 2 * h + err₃) ≤ HT ∧
      g - W - 2 * δ - (2 * err₁ + 4 * h + 2 * err₃) ≤ HTD := by
  constructor <;> linarith

/-- **Averaging over the misaligned localizers.** If each misaligned localizer of
positive weight has `c ≤ d₁ + 3 δ`, then the misaligned weight times `c` is at most the
weighted mean of `d₁ + 3 δ` over all localizers (all deficits nonnegative). -/
theorem misaligned_mass_le {ι : Type*} [Fintype ι] (ν d₁ δ : ι → ℝ) (B : ι → Prop)
    [DecidablePred B] {c : ℝ} (hν : ∀ J, 0 ≤ ν J) (hd₁ : ∀ J, 0 ≤ d₁ J) (hδ : ∀ J, 0 ≤ δ J)
    (hgap : ∀ J, B J → 0 < ν J → c ≤ d₁ J + 3 * δ J) :
    (∑ J, if B J then ν J else 0) * c ≤ ∑ J, ν J * (d₁ J + 3 * δ J) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro J _
  by_cases hB : B J
  · rw [if_pos hB]
    rcases (hν J).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · exact mul_le_mul_of_nonneg_left (hgap J hB hpos) hpos.le
  · rw [if_neg hB, zero_mul]
    exact mul_nonneg (hν J) (by linarith [hd₁ J, hδ J])

/-- In particular, with a total deficit budget `R`, the misaligned probability is at most
`3 R / c` when `c > 0`. -/
theorem misaligned_prob_le {ι : Type*} [Fintype ι] (ν d₁ δ : ι → ℝ) (B : ι → Prop)
    [DecidablePred B] {c R : ℝ} (hc : 0 < c) (hν : ∀ J, 0 ≤ ν J) (hd₁ : ∀ J, 0 ≤ d₁ J)
    (hδ : ∀ J, 0 ≤ δ J) (hgap : ∀ J, B J → 0 < ν J → c ≤ d₁ J + 3 * δ J)
    (hbudget : ∑ J, ν J * (d₁ J + δ J) ≤ R) :
    (∑ J, if B J then ν J else 0) ≤ 3 * R / c := by
  have h1 := misaligned_mass_le ν d₁ δ B hν hd₁ hδ hgap
  have h2 : ∑ J, ν J * (d₁ J + 3 * δ J) ≤ 3 * ∑ J, ν J * (d₁ J + δ J) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro J _
    nlinarith [hν J, hd₁ J, hδ J, mul_nonneg (hν J) (hd₁ J)]
  rw [le_div_iff₀ hc]
  linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement.Alignment
