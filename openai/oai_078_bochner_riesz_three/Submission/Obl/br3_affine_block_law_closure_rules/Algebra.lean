import Submission.Obl.br3_affine_block_law_closure_rules.Interface
import Submission.Obl.br3_affine_block_law_closure_rules.Clocks

/-!
The rate algebra below is adapted from this tree's o134, session x0484,
branch x0484 at 2f33578e, file
Submission/Obl/br3_selected_critical_information_profile/ClosureRules.lean.
That file credits o103, session x0379, commit 5d10307 (Closure.lean and
Adapters.lean). The rate inequalities themselves are imported from the
accepted BR3RateClosure library.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Submission.Lib.BR3RateClosure

/-- The distinct-clock transfer chains imply the frozen inequalities. -/
theorem rules_of_separate {m s x y w z : ℝ} (hm : 0 < m) (hs : 0 < s) (hs1 : s ≤ 1)
    (r : SeparateRates s x y w z) :
    FrozenRules m s x z (x + y + w + z - 2) (y + m * w + (1 + m) * z - m) := by
  have hscore : ∀ p, separateScore m p x y w z =
      y + m * w + (1 + m) * z - m - p * (x + y + w + z - 2) := by
    intro p; simp only [separateScore]; ring
  have hscore1 : ∀ p, separateScore m p x y w 1 =
      y + m * w + (1 + m) * z - m - p * (x + y + w + z - 2) +
        ((1 + m) - p) * (1 - z) := by
    intro p; simp only [separateScore]; ring
  refine ⟨fun hx hz => ?_, fun hx => ?_, fun hz => ?_, fun hx hz v hv hv' => ?_⟩
  · have h := r.midpoint hs hm hx hz
    rw [hscore] at h
    exact h
  · rcases r.z_le_one.eq_or_lt with hz | hz
    · have h := r.left_endpoint hs hs1 hm hx hz
      rw [hscore] at h
      rw [hz] at h ⊢; linarith
    · have h := r.capped_bound hs hm hx hz le_rfl (by linarith)
      rw [hscore1] at h
      linarith
  · have hw : w ≤ 1 - s := by
      rcases r.w_nonneg.eq_or_lt with hw | hw
      · linarith
      · rcases min_le_iff.mp (r.wz hw) with h | h
        · linarith
        · linarith
    have hy := mul_le_mul_of_nonneg_left r.y_le_one hm.le
    nlinarith
  · have h := r.capped_bound hs hm hx hz hv hv'
    rw [hscore1] at h
    exact h

/-- The three tied-clock transfer inequalities imply the frozen inequalities. -/
theorem rules_of_tied {s x q z : ℝ} (r : TiedRates s x q z) :
    FrozenRules 1 s x z (x + q + z - 2) (q + 2 * z - 1) := by
  have hscore : ∀ p, tiedScore p x q z = q + 2 * z - 1 - p * (x + q + z - 2) := by
    intro p; simp only [tiedScore]; ring
  have hscore1 : ∀ p, tiedScore p x q 1 =
      q + 2 * z - 1 - p * (x + q + z - 2) + ((1 + 1) - p) * (1 - z) := by
    intro p; simp only [tiedScore]; ring
  refine ⟨fun hx hz => ?_, fun hx => ?_, fun hz => ?_, fun hx hz v hv hv' => ?_⟩
  · have h := r.midpoint hx hz
    rw [hscore] at h
    norm_num at h ⊢
    exact h
  · rcases r.z_le_one.eq_or_lt with hz | hz
    · have h := r.left_endpoint hx hz
      rw [hscore] at h
      rw [hz] at h ⊢; linarith
    · have h := r.capped_bound hx hz le_rfl zero_le_one
      rw [hscore1] at h
      linarith
  · have h := r.zq hz
    norm_num
    linarith
  · have h := r.capped_bound hx hz hv (by norm_num at hv'; linarith)
    rw [hscore1] at h
    exact h

/-- Express the distinct-clock algebra directly in the frozen sorted data. -/
theorem rules_of_sorted_separate {m s : ℝ} {n : ℕ} {v : Fin n → ℝ}
    {r : Fin 4 → Fin n} (hm : 0 < m) (hm1 : m ≠ 1) (hv : StrictMono v)
    (hc : ∀ j, v (r j) = ![0, 1, m, 1 + m] j) (hr : ∀ i, ∃ j, r j = i)
    (hs : 0 < s) (hs1 : s ≤ 1) (A : Fin n → ℝ)
    (h : SeparateRates s (A (r 0)) (A (r 1)) (A (r 2)) (A (r 3))) :
    FrozenRules m s (A (r 0)) (A (r 3)) ((∑ i, A i) - 2)
      ((∑ i, v i * A i) - m) := by
  rw [weighted_sum_distinct hm hm1 hv hc hr, sum_distinct hm hm1 hv hc hr]
  exact rules_of_separate hm hs hs1 h

/-- Express the tied-clock algebra directly in the frozen sorted data. -/
theorem rules_of_sorted_tied {s : ℝ} {n : ℕ} {v : Fin n → ℝ}
    {r : Fin 4 → Fin n} (hv : StrictMono v)
    (hc : ∀ j, v (r j) = ![0, 1, (1 : ℝ), 1 + 1] j) (hr : ∀ i, ∃ j, r j = i)
    (A : Fin n → ℝ) (h : TiedRates s (A (r 0)) (A (r 1)) (A (r 3))) :
    FrozenRules 1 s (A (r 0)) (A (r 3)) ((∑ i, A i) - 2)
      ((∑ i, v i * A i) - 1) := by
  rw [weighted_sum_tied hv hc hr, sum_tied hv hc hr]
  exact rules_of_tied h

end Submission.Obl.br3_affine_block_law_closure_rules
