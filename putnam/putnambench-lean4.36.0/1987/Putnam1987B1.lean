import Mathlib

open MvPolynomial Real Nat MeasureTheory

abbrev putnam_1987_b1_solution : ℝ := 1

private noncomputable abbrev putnam_1987_b1_integrand (x : ℝ) : ℝ :=
  sqrt (log (9 - x)) / (sqrt (log (9 - x)) + sqrt (log (x + 3)))

private lemma putnam_1987_b1_left_log_pos {x : ℝ}
    (hx : x ∈ Set.uIcc (2 : ℝ) 4) : 0 < log (9 - x) := by
  have hxIcc : x ∈ Set.Icc (2 : ℝ) 4 := by
    simpa [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] using hx
  exact log_pos (by linarith [hxIcc.2])

private lemma putnam_1987_b1_right_log_pos {x : ℝ}
    (hx : x ∈ Set.uIcc (2 : ℝ) 4) : 0 < log (x + 3) := by
  have hxIcc : x ∈ Set.Icc (2 : ℝ) 4 := by
    simpa [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] using hx
  exact log_pos (by linarith [hxIcc.1])

private lemma putnam_1987_b1_denom_pos {x : ℝ}
    (hx : x ∈ Set.uIcc (2 : ℝ) 4) :
    0 < sqrt (log (9 - x)) + sqrt (log (x + 3)) := by
  exact add_pos
    (sqrt_pos_of_pos (putnam_1987_b1_left_log_pos hx))
    (sqrt_pos_of_pos (putnam_1987_b1_right_log_pos hx))

private lemma putnam_1987_b1_symm_point {x : ℝ}
    (hx : x ∈ Set.uIcc (2 : ℝ) 4) :
    putnam_1987_b1_integrand x + putnam_1987_b1_integrand (6 - x) = 1 := by
  have hden : sqrt (log (9 - x)) + sqrt (log (x + 3)) ≠ 0 :=
    ne_of_gt (putnam_1987_b1_denom_pos hx)
  unfold putnam_1987_b1_integrand
  rw [show 9 - (6 - x) = x + 3 by ring,
    show (6 - x) + 3 = 9 - x by ring]
  let A := sqrt (log (9 - x))
  let B := sqrt (log (x + 3))
  change A / (A + B) + B / (B + A) = 1
  calc
    A / (A + B) + B / (B + A) = A / (A + B) + B / (A + B) := by
      rw [add_comm B A]
    _ = (A + B) / (A + B) := by ring
    _ = 1 := div_self (by simpa [A, B] using hden)
-- 1
/--
Evaluate
\[
\int_2^4 \frac{\sqrt{\ln(9-x)}\,dx}{\sqrt{\ln(9-x)}+\sqrt{\ln(x+3)}}.
\]
-/
theorem putnam_1987_b1
: (∫ x in (2)..4, sqrt (log (9 - x)) / (sqrt (log (9 - x)) + sqrt (log (x + 3))) = putnam_1987_b1_solution) :=
by
  let f := putnam_1987_b1_integrand
  have hf_int : IntervalIntegrable f volume (2 : ℝ) 4 := by
    apply ContinuousOn.intervalIntegrable
    dsimp [f, putnam_1987_b1_integrand]
    have hleft_arg : ContinuousOn (fun x : ℝ ↦ 9 - x) (Set.uIcc (2 : ℝ) 4) := by
      exact continuousOn_const.sub continuousOn_id
    have hright_arg : ContinuousOn (fun x : ℝ ↦ x + 3) (Set.uIcc (2 : ℝ) 4) := by
      exact continuousOn_id.add continuousOn_const
    have hleft_ne : ∀ x ∈ Set.uIcc (2 : ℝ) 4, 9 - x ≠ 0 := by
      intro x hx
      have hxIcc : x ∈ Set.Icc (2 : ℝ) 4 := by
        simpa [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] using hx
      exact ne_of_gt (by linarith [hxIcc.2] : 0 < 9 - x)
    have hright_ne : ∀ x ∈ Set.uIcc (2 : ℝ) 4, x + 3 ≠ 0 := by
      intro x hx
      have hxIcc : x ∈ Set.Icc (2 : ℝ) 4 := by
        simpa [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] using hx
      exact ne_of_gt (by linarith [hxIcc.1] : 0 < x + 3)
    have hleft_sqrt : ContinuousOn (fun x : ℝ ↦ sqrt (log (9 - x)))
        (Set.uIcc (2 : ℝ) 4) :=
      (ContinuousOn.log hleft_arg hleft_ne).sqrt
    have hright_sqrt : ContinuousOn (fun x : ℝ ↦ sqrt (log (x + 3)))
        (Set.uIcc (2 : ℝ) 4) :=
      (ContinuousOn.log hright_arg hright_ne).sqrt
    exact hleft_sqrt.div (hleft_sqrt.add hright_sqrt)
      (fun x hx ↦ ne_of_gt (putnam_1987_b1_denom_pos hx))
  have hfs_int : IntervalIntegrable (fun x : ℝ ↦ f (6 - x)) volume (2 : ℝ) 4 := by
    convert (hf_int.comp_sub_left (c := (6 : ℝ))).symm using 1 <;> norm_num
  have hsubst :
      (∫ x in (2 : ℝ)..4, f (6 - x)) = ∫ x in (2 : ℝ)..4, f x := by
    rw [intervalIntegral.integral_comp_sub_left]
    norm_num
  have hsum :
      (∫ x in (2 : ℝ)..4, f x) + (∫ x in (2 : ℝ)..4, f (6 - x)) = 2 := by
    calc
      (∫ x in (2 : ℝ)..4, f x) + (∫ x in (2 : ℝ)..4, f (6 - x))
          = ∫ x in (2 : ℝ)..4, (f x + f (6 - x)) := by
              rw [← intervalIntegral.integral_add hf_int hfs_int]
      _ = ∫ _ in (2 : ℝ)..4, (1 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro x hx
              exact putnam_1987_b1_symm_point hx
      _ = 2 := by
              norm_num [intervalIntegral.integral_const]
  have hmain : (∫ x in (2 : ℝ)..4, f x) = 1 := by
    rw [hsubst] at hsum
    linarith
  simpa [f, putnam_1987_b1_integrand, putnam_1987_b1_solution] using hmain
