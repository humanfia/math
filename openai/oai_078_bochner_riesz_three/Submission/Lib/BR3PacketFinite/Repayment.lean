/-
Adapted from: here:o033

Finite packet helper proofs developed by session x0111.
-/

import Mathlib

/-!
The finite backward-chain calculation completing Section 11. Constructing
the packet cuts and their errors is separate from this scalar calculation.
-/

namespace Submission.Lib.BR3PacketFinite

/-- Credit increments telescope with the actual finite errors of each cut. -/
theorem repayment_chain_le (q : ℕ) (k err : ℕ → ℝ) (c h E : ℝ)
    (hzero : k 0 = 0)
    (hstep : ∀ i < q, k i + c * h - err i ≤ k (i + 1))
    (hcap : k q ≤ 2 * h + E) :
    (q : ℝ) * c * h ≤ 2 * h + (∑ i ∈ Finset.range q, err i) + E := by
  have hprefix (n : ℕ) : n ≤ q →
      (n : ℝ) * c * h - (∑ i ∈ Finset.range n, err i) ≤ k n := by
    induction n with
    | zero => intro _; simp [hzero]
    | succ n ih =>
      intro hn
      have hp := ih (by omega)
      have hs := hstep n (by omega)
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith
  have hp := hprefix q le_rfl
  linarith

/-- Once the summed errors are smaller than the excess growth over capacity,
the proposed finite chain cannot exist. -/
theorem repayment_chain_impossible (q : ℕ) (k err : ℕ → ℝ) (c h E : ℝ)
    (hzero : k 0 = 0)
    (hstep : ∀ i < q, k i + c * h - err i ≤ k (i + 1))
    (hcap : k q ≤ 2 * h + E)
    (herror : (∑ i ∈ Finset.range q, err i) + E < ((q : ℝ) * c - 2) * h) : False := by
  have hb := repayment_chain_le q k err c h E hzero hstep hcap
  linarith

/-- A growth rate admitting arbitrarily long finite repayment chains with a
total error no greater than one step is at most `γ/2`. The construction
hypothesis is used only in the excess-growth case. -/
theorem rate_le_half_of_finite_repayment (β γ : ℝ)
    (hconstruct : γ / 2 < β → ∀ q : ℕ, ∃ h : ℝ, 0 < h ∧
      ∃ k err : ℕ → ℝ, ∃ E : ℝ, k 0 = 0 ∧
        (∀ i < q, k i + (4 * β - 2 * γ) * h - err i ≤ k (i + 1)) ∧
        k q ≤ 2 * h + E ∧ (∑ i ∈ Finset.range q, err i) + E ≤ h) :
    β ≤ γ / 2 := by
  by_contra hnot
  have hb : γ / 2 < β := lt_of_not_ge hnot
  let c := 4 * β - 2 * γ
  have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨q, hq⟩ := exists_nat_gt (3 / c)
  have hqc : 3 < (q : ℝ) * c := (div_lt_iff₀ hc).mp hq
  obtain ⟨h, hh, k, err, E, hzero, hstep, hcap, herror⟩ := hconstruct hb q
  have hchain := repayment_chain_le q k err c h E hzero hstep hcap
  have hlarge := mul_lt_mul_of_pos_right hqc hh
  linarith

end Submission.Lib.BR3PacketFinite
