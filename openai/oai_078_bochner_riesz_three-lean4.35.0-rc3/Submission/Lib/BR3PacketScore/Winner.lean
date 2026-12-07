/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib

/-!
# The winning-class mass estimate (Section 9, (packet-winner-mass))

An endpoint pairing `x` is, up to an error `e` with `‖e‖ ≤ q ‖x‖`, the sum of the
pairings `y k` with at most `S` class superpositions.  The class with the largest
pairing then carries a fixed fraction of the mass:
`‖x‖² ≤ (1 - q)⁻² S² ‖y k‖²`; for `q ≤ 1/2` this is `‖x‖² ≤ 4 S² ‖y k‖²`.
-/

namespace Submission.Lib.BR3PacketScore

/-- **Winner mass estimate.** -/
theorem winner_norm_sq_le {S : ℕ} (hS : 0 < S) (x e : ℂ) (y : Fin S → ℂ) {q : ℝ}
    (hq : q < 1) (hx : x = ∑ k, y k + e) (he : ‖e‖ ≤ q * ‖x‖) :
    ∃ k, ‖x‖ ^ 2 ≤ ((1 - q)⁻¹) ^ 2 * (S : ℝ) ^ 2 * ‖y k‖ ^ 2 := by
  have hne : (Finset.univ : Finset (Fin S)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => ‖y k‖) hne
  refine ⟨k, ?_⟩
  have hsum : ‖∑ k, y k‖ ≤ (S : ℝ) * ‖y k‖ := by
    calc
      _ ≤ ∑ k, ‖y k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin S, ‖y k‖ := Finset.sum_le_sum fun j _ => hk j (Finset.mem_univ j)
      _ = (S : ℝ) * ‖y k‖ := by simp
  have hmain : (1 - q) * ‖x‖ ≤ (S : ℝ) * ‖y k‖ := by
    have : ‖x‖ ≤ ‖∑ k, y k‖ + ‖e‖ := by
      rw [hx]
      exact norm_add_le _ _
    linarith
  have h1q : 0 < 1 - q := by linarith
  have hxle : ‖x‖ ≤ (1 - q)⁻¹ * ((S : ℝ) * ‖y k‖) := by
    rw [le_inv_mul_iff₀ h1q]
    exact hmain
  calc
    ‖x‖ ^ 2 ≤ ((1 - q)⁻¹ * ((S : ℝ) * ‖y k‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hxle 2
    _ = ((1 - q)⁻¹) ^ 2 * (S : ℝ) ^ 2 * ‖y k‖ ^ 2 := by ring

/-- With `q ≤ 1/2` the winning class keeps a quarter of the mass up to `S²`. -/
theorem winner_norm_sq_le_four {S : ℕ} (hS : 0 < S) (x e : ℂ) (y : Fin S → ℂ) {q : ℝ}
    (hq : q ≤ 1 / 2) (hx : x = ∑ k, y k + e) (he : ‖e‖ ≤ q * ‖x‖) :
    ∃ k, ‖x‖ ^ 2 ≤ 4 * (S : ℝ) ^ 2 * ‖y k‖ ^ 2 := by
  obtain ⟨k, hk⟩ := winner_norm_sq_le hS x e y (by linarith) hx he
  refine ⟨k, hk.trans ?_⟩
  have h1q : (1 / 2 : ℝ) ≤ 1 - q := by linarith
  have hinv : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hinv0 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
  have hsq : ((1 - q)⁻¹) ^ 2 ≤ 4 := by nlinarith
  have hS2 : 0 ≤ (S : ℝ) ^ 2 * ‖y k‖ ^ 2 := by positivity
  nlinarith

end Submission.Lib.BR3PacketScore
