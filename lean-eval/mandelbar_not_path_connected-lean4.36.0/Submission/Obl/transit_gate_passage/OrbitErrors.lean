import Submission.Port.RealIrreducible
import Mathlib

/-!
# Summing errors during a finite passage

The two endpoint tails are summable uniformly in the passage length. An
additional error per step contributes the passage length times that error.
-/

open Finset

namespace Submission.Obl.transit_gate_passage

private theorem inv_sq_le_two_inv_sub {x : ℝ} (hx : 1 ≤ x) :
    1 / x ^ 2 ≤ 2 / x - 2 / (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hid : 2 / x - 2 / (x + 1) = 2 / (x * (x + 1)) := by
    field_simp
    ring
  rw [hid, div_le_div_iff₀ (sq_pos_of_pos hx0) (mul_pos hx0 hx1)]
  nlinarith

/-- A telescoping bound for a finite inverse-square tail. -/
theorem sum_inv_sq_le {X : ℝ} (hX : 1 ≤ X) (N : ℕ) :
    (∑ k ∈ range N, 1 / (X + (k : ℝ)) ^ 2) ≤ 2 / X - 2 / (X + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hx : 1 ≤ X + (N : ℝ) := by have := Nat.cast_nonneg (α := ℝ) N; linarith
    have hs := inv_sq_le_two_inv_sub hx
    calc _ ≤ (2 / X - 2 / (X + N)) + (2 / (X + N) - 2 / (X + N + 1)) :=
        add_le_add ih hs
      _ = 2 / X - 2 / (X + ((N : ℝ) + 1)) := by ring

/-- The estimate after discarding the nonnegative far endpoint. -/
theorem sum_inv_sq_le_two_div {X : ℝ} (hX : 1 ≤ X) (N : ℕ) :
    (∑ k ∈ range N, 1 / (X + (k : ℝ)) ^ 2) ≤ 2 / X := by
  have := sum_inv_sq_le hX N
  have hpos : 0 ≤ 2 / (X + (N : ℝ)) := by positivity
  linarith

/-- The error envelope for the two ends of a passage. -/
noncomputable def passageError (C X eta : ℝ) (N k : ℕ) : ℝ :=
  C * (1 / (X + (k : ℝ)) ^ 2 + 1 / (X + ((N - 1 - k : ℕ) : ℝ)) ^ 2) + eta

theorem passageError_nonneg {C X eta : ℝ} (hC : 0 ≤ C) (heta : 0 ≤ eta) (N k : ℕ) :
    0 ≤ passageError C X eta N k := by
  unfold passageError
  positivity

/-- Both endpoint tails together cost at most `4 C / X`, independently of `N`. -/
theorem sum_passageError_le {C X eta : ℝ} (hC : 0 ≤ C) (hX : 1 ≤ X) (N : ℕ) :
    (∑ k ∈ range N, passageError C X eta N k) ≤ 4 * C / X + N * eta := by
  have hs := sum_inv_sq_le_two_div hX N
  have href := sum_range_reflect (fun k : ℕ => 1 / (X + (k : ℝ)) ^ 2) N
  simp only [passageError, sum_add_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, href]
  calc C * ((∑ k ∈ range N, 1 / (X + (k : ℝ)) ^ 2) +
        ∑ k ∈ range N, 1 / (X + (k : ℝ)) ^ 2) + (N : ℝ) * eta
      ≤ C * (2 / X + 2 / X) + (N : ℝ) * eta := by gcongr
    _ = 4 * C / X + (N : ℝ) * eta := by ring

/-- Exact telescoping identity for approximate translations. -/
theorem translation_error_eq_sum (Z : ℕ → ℂ) (N : ℕ) :
    Z N - (Z 0 + (N : ℂ)) = ∑ k ∈ range N, (Z (k + 1) - Z k - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ← ih, Nat.cast_succ]
    ring

/-- Bounds on one-step errors control the total translation error. -/
theorem norm_translation_error_le_sum {Z : ℕ → ℂ} {e : ℕ → ℝ} {N : ℕ}
    (he : ∀ k < N, ‖Z (k + 1) - Z k - 1‖ ≤ e k) :
    ‖Z N - (Z 0 + (N : ℂ))‖ ≤ ∑ k ∈ range N, e k := by
  rw [translation_error_eq_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum (fun k hk => he k (mem_range.mp hk)))

/-- The same error budget controls every prefix of the orbit. -/
theorem norm_translation_prefix_le {Z : ℕ → ℂ} {e : ℕ → ℝ} {N n : ℕ}
    (he : ∀ k < N, ‖Z (k + 1) - Z k - 1‖ ≤ e k)
    (hn : n ≤ N) : ‖Z n - (Z 0 + (n : ℂ))‖ ≤ ∑ k ∈ range N, e k := by
  apply (norm_translation_error_le_sum (fun k hk => he k (hk.trans_le hn))).trans
  apply sum_le_sum_of_subset_of_nonneg (range_mono hn)
  intro k hk _
  exact (norm_nonneg _).trans (he k (mem_range.mp hk))

/-- Passage bounds are uniform through a prescribed terminal index, including any extra steps. -/
theorem norm_translation_prefix_le_of_envelope {Z : ℕ → ℂ} {C X eta : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hX : 1 ≤ X)
    (he : ∀ k < N, ‖Z (k + 1) - Z k - 1‖ ≤ passageError C X eta N k) :
    ∀ n ≤ N, ‖Z n - (Z 0 + (n : ℂ))‖ ≤ 4 * C / X + N * eta := by
  intro n hn
  exact (norm_translation_prefix_le he hn).trans (sum_passageError_le hC hX N)

/-- A uniform translation bound also controls imaginary drift. -/
theorem im_drift_le_of_translation_error {Z : ℕ → ℂ} {n : ℕ} {E : ℝ}
    (h : ‖Z n - (Z 0 + (n : ℂ))‖ ≤ E) : |(Z n).im - (Z 0).im| ≤ E := by
  have hi := Complex.abs_im_le_norm (Z n - (Z 0 + (n : ℂ)))
  simpa using hi.trans h

/-- A positive lower speed forces a first crossing with overshoot bounded by the upper speed. -/
theorem exists_first_crossing {x : ℕ → ℝ} {T h B : ℝ} (hh : 0 < h) (hx : x 0 < T)
    (hstep : ∀ n, (∀ k ≤ n, x k < T) →
      x n + h ≤ x (n + 1) ∧ x (n + 1) ≤ x n + B) :
    ∃ N : ℕ, 0 < N ∧ T ≤ x N ∧ x N < T + B ∧ ∀ k < N, x k < T := by
  classical
  have hex : ∃ N, T ≤ x N := by
    by_contra! hno
    have hbound : ∀ n : ℕ, x 0 + n * h ≤ x n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hn := (hstep n (fun k _ => hno k)).1
        rw [Nat.cast_succ]
        nlinarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((T - x 0) / h)
    have ht : T - x 0 < (n : ℝ) * h := (div_lt_iff₀ hh).mp hn
    have hb := hbound n
    have hnt := hno n
    linarith
  let N := Nat.find hex
  have hN : T ≤ x N := Nat.find_spec hex
  have hbefore : ∀ k < N, x k < T := by
    intro k hk
    exact lt_of_not_ge (Nat.find_min hex hk)
  have hN0 : 0 < N := by
    by_contra h
    have : N = 0 := by omega
    rw [this] at hN
    linarith
  have hlast := hstep (N - 1) (fun k hk => hbefore k (by omega))
  have heq : N - 1 + 1 = N := by omega
  rw [heq] at hlast
  refine ⟨N, hN0, hN, ?_, hbefore⟩
  have hb := hbefore (N - 1) (by omega)
  linarith

/-- A spatial speed bound can replace the inverse-square time envelope entirely. -/
theorem norm_translation_error_le_spatial_progress {Z : ℕ → ℂ} {x : ℕ → ℝ}
    {C : ℝ} {N : ℕ}
    (he : ∀ k < N, ‖Z (k + 1) - Z k - 1‖ ≤ C * (x (k + 1) - x k)) :
    ‖Z N - (Z 0 + (N : ℂ))‖ ≤ C * (x N - x 0) := by
  have hid : (∑ k ∈ range N, C * (x (k + 1) - x k)) = C * (x N - x 0) := by
    clear he
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; ring
  simpa only [hid] using norm_translation_error_le_sum he

end Submission.Obl.transit_gate_passage
