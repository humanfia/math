/-
Adapted from: here:o044
Finite packet credit and candidate laws, developed by session x0156.
-/

import Mathlib

/-!
The finite arithmetic at the end of Section 11. The analytic construction of
successive cuts is kept explicit in the hypotheses. The error sequence can
vary between cuts, and its full sum is retained.
-/

namespace Submission.Lib.BR3PacketCredit

open scoped BigOperators

/-- The two entropy chain inequalities and the aggregate and pointwise
coherence bounds cancel the candidate-fiber count exactly. All four errors
are retained with their actual coefficients. -/
theorem coherent_entropy_repayment
    {HZ HZD HT HTD HZQ S M B logm w k d h e1 e2 e3 e4 : ℝ}
    (hchain1 : HZ ≤ HT - B + S + HZQ + e1)
    (hchain2 : HZD + B ≤ HTD + e2)
    (haggregate : HZQ + M ≤ B + logm + e3)
    (hpointwise : M ≤ B + logm + k - d * h + e4) :
    HZ + (1 / 2 : ℝ) * HZD + (3 / 2 : ℝ) * M + (1 / 2 : ℝ) * w ≤
      HT + (3 / 2 : ℝ) * logm +
        (1 / 2 : ℝ) * (w + HTD + 2 * S + k - d * h) +
          e1 + (1 / 2 : ℝ) * e2 + e3 + (1 / 2 : ℝ) * e4 := by
  linarith

/-- The averaged coherent bound, faithful classical bound, incoming
information, and weight change imply the exact credit gain. The hypotheses
are scalar averages under one common law; no fiberwise incoming-credit
assumption is made here. -/
theorem repayment_from_coherent_classical_bound
    {P B beta gamma h k kf d wD wG HTD HTG S g Delta eC eT eI eW : ℝ}
    (hcoherent : P ≤ B +
      (1 / 2 : ℝ) * (wD + HTD + 2 * S - g + k - d * h) + eC)
    (hclassical : wG + HTG + 2 * S ≤ g + 2 * gamma * h + eT)
    (hincoming : HTD ≤ HTG - kf + eI)
    (hweight : wD - wG ≤ d * h + eW)
    (hsaturated : B + 2 * beta * h - Delta ≤ P) :
    P ≤ B + gamma * h + (1 / 2 : ℝ) * (k - kf) +
        eC + (1 / 2 : ℝ) * (eT + eI + eW) ∧
    kf + (4 * beta - 2 * gamma) * h - 2 * Delta -
        (2 * eC + eT + eI + eW) ≤ k := by
  constructor <;> nlinarith

/-- A bounded credit variable cannot sustain a succession of positive gains
unless the accumulated errors pay for their excess over the capacity. -/
theorem repayment_chain_capacity
    (q : ℕ) (k err : ℕ → ℝ) {gain cap last : ℝ}
    (hk0 : 0 ≤ k 0)
    (hstep : ∀ i, i < q → k i + gain - err i ≤ k (i + 1))
    (hcap : k q ≤ cap + last) :
    (q : ℝ) * gain ≤ cap + (∑ i ∈ Finset.range q, err i) + last := by
  have htel : ∀ j, j ≤ q →
      k 0 + (j : ℝ) * gain - (∑ i ∈ Finset.range j, err i) ≤ k j := by
    intro j hj
    induction j with
    | zero => simpa using (le_refl (k 0))
    | succ j ih =>
      have hprev := ih (by omega)
      have hnext := hstep j (by omega)
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      linarith
  have hfinal := htel q le_rfl
  linarith

/-- If finite backward chains with arbitrarily small total errors are
available at every prescribed length, their comparison rate is at most
`gamma / 2`. The cut length is fixed before the error tolerance. -/
theorem packet_rate_le_half_of_chains
    {beta gamma : ℝ}
    (hchains : ∀ q : ℕ, ∃ h : ℝ, 0 < h ∧ ∀ eta : ℝ, 0 < eta →
      ∃ k err : ℕ → ℝ,
        0 ≤ k 0 ∧
        (∀ i, i < q → k i + (4 * beta - 2 * gamma) * h - err i ≤ k (i + 1)) ∧
        k q ≤ 2 * h + eta ∧
        (∑ i ∈ Finset.range q, err i) ≤ eta) :
    beta ≤ gamma / 2 := by
  by_contra! hbeta
  have hc : 0 < 4 * beta - 2 * gamma := by linarith
  obtain ⟨q, hq⟩ := exists_nat_gt (2 / (4 * beta - 2 * gamma))
  have hqgain : 2 < (q : ℝ) * (4 * beta - 2 * gamma) :=
    (div_lt_iff₀ hc).mp hq
  obtain ⟨h, hh, hchains⟩ := hchains q
  let eta : ℝ := ((q : ℝ) * (4 * beta - 2 * gamma) - 2) * h / 4
  have heta : 0 < eta := div_pos (mul_pos (sub_pos.mpr hqgain) hh) (by norm_num)
  obtain ⟨k, err, hk0, hstep, hcap, herr⟩ := hchains eta heta
  have hbound := repayment_chain_capacity q k err hk0 hstep hcap
  dsimp [eta] at *
  nlinarith

end Submission.Lib.BR3PacketCredit
