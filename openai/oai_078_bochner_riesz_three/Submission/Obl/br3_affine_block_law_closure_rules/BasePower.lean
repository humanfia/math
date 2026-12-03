import Submission.Obl.br3_affine_block_law_closure_rules.PowerBounds

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Filter
open scoped Topology

noncomputable def baseRHS (ρ κ C a t s f η : ℝ) : ℝ :=
  64 * (4 * C * ρ ^ (-κ)) ^ 3 *
    (80 * (32 / ρ ^ t + 4) * ρ ^ (-(f + 2 * η))) ^ 2 *
    ((9 * 2 ^ s * ρ ^ (-κ)) * (4 * ρ ^ a / ρ ^ t) ^ s)

theorem baseRHS_nonneg {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) (κ a t s f η : ℝ) :
    0 ≤ baseRHS ρ κ C a t s f η := by unfold baseRHS; positivity

/-- The entire two-pin counting cost has its predicted power exponent;
all selection, product and fixed geometric constants are subpower. -/
theorem baseRHS_powerBound {ρ C κ : ℕ → ℝ}
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n ≤ 1) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hC : ∀ n, 0 ≤ C n) (hCP : PowerBound ρ C 0) (hκ : Tendsto κ atTop (𝓝 0))
    (a t s f η : ℝ) (ht : 0 ≤ t) :
    PowerBound ρ (fun n => baseRHS (ρ n) (κ n) (C n) a t s f η)
      (2 * f + 4 * η + (2 + s) * t - s * a) := by
  let A := fun n => 4 * C n * (ρ n) ^ (-κ n)
  let B := fun n => 80 * (32 / (ρ n) ^ t + 4) * (ρ n) ^ (-(f + 2 * η))
  let P := fun n => 9 * 2 ^ s * (ρ n) ^ (-κ n)
  let R := fun n => (4 * (ρ n) ^ a / (ρ n) ^ t) ^ s
  have hA (n : ℕ) : 0 ≤ A n := by have := hρ n; have := hC n; dsimp [A]; positivity
  have hB (n : ℕ) : 0 ≤ B n := by have := hρ n; dsimp [B]; positivity
  have hP (n : ℕ) : 0 ≤ P n := by have := hρ n; dsimp [P]; positivity
  have hR (n : ℕ) : 0 ≤ R n := Real.rpow_nonneg
    (by have := hρ n; positivity : (0 : ℝ) ≤ 4 * (ρ n) ^ a / (ρ n) ^ t) _
  have hPκ := powerBound_vanishing_loss hρ hρ1 hκ
  have hCPκ : PowerBound ρ (fun n => C n * (ρ n) ^ (-κ n)) 0 := by
    simpa only [zero_add] using hCP.mul hρ hC (fun n => Real.rpow_nonneg (hρ n).le _) hPκ
  have hAP : PowerBound ρ A 0 := by
    simpa only [A, mul_assoc] using hCPκ.const_mul hρ hρlim
      (fun n => mul_nonneg (hC n) (Real.rpow_nonneg (hρ n).le _)) (by norm_num : (0 : ℝ) ≤ 4)
  have hA2 := hAP.mul hρ hA hA hAP
  have hA3 : PowerBound ρ (fun n => (A n) ^ 3) 0 := by
    have h := hA2.mul hρ (fun n => mul_nonneg (hA n) (hA n)) hA hAP
    simpa only [zero_add, pow_succ, pow_zero, one_mul] using h
  have hBP : PowerBound ρ B (t + f + 2 * η) := by
    have h := (powerBound_constant hρ hρlim (2880 : ℝ)).mul_rpow hρ hρ1
      (fun _ => by norm_num) (t + f + 2 * η)
    simp only [zero_add] at h
    apply h.mono (Eventually.of_forall (fun n => ?_))
    have hpow : 1 ≤ (ρ n) ^ (-t) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hρ n) (hρ1 n) (by linarith)
    have hc : 32 / (ρ n) ^ t + 4 ≤ 36 * (ρ n) ^ (-t) := by
      rw [Real.rpow_neg (hρ n).le]
      change 32 / (ρ n) ^ t + 4 ≤ 36 * ((ρ n) ^ t)⁻¹
      rw [div_eq_mul_inv]
      rw [Real.rpow_neg (hρ n).le] at hpow
      linarith
    calc
      B n ≤ 80 * (36 * (ρ n) ^ (-t)) * (ρ n) ^ (-(f + 2 * η)) := by
        dsimp [B]
        gcongr
        exact Real.rpow_nonneg (hρ n).le _
      _ = 2880 * (ρ n) ^ (-(t + f + 2 * η)) := by
        rw [show -(t + f + 2 * η) = -t + -(f + 2 * η) by ring, Real.rpow_add (hρ n)]
        ring
  have hB2 : PowerBound ρ (fun n => (B n) ^ 2) ((t + f + 2 * η) + (t + f + 2 * η)) := by
    simpa only [pow_two] using hBP.mul hρ hB hB hBP
  have hPP : PowerBound ρ P 0 := hPκ.const_mul hρ hρlim
    (fun n => Real.rpow_nonneg (hρ n).le _) (by positivity : (0 : ℝ) ≤ 9 * 2 ^ s)
  have hRP : PowerBound ρ R (-(s * (a - t))) := by
    have h := (powerBound_rpow hρ hρ1 (-(s * (a - t)))).const_mul hρ hρlim
      (fun n => Real.rpow_nonneg (hρ n).le _) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) s)
    apply h.mono (Eventually.of_forall (fun n => le_of_eq ?_))
    dsimp [R]
    rw [show 4 * (ρ n) ^ a / (ρ n) ^ t = 4 * (ρ n) ^ (a - t) by
      rw [Real.rpow_sub (hρ n)]; ring]
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (hρ n).le _), ← Real.rpow_mul (hρ n).le]
    congr 1
    ring
  have hPR := hPP.mul hρ hP hR hRP
  have hAB := hA3.mul hρ (fun n => pow_nonneg (hA n) _) (fun n => sq_nonneg (B n)) hB2
  have hAll := (hAB.mul hρ
    (fun n => mul_nonneg (pow_nonneg (hA n) _) (sq_nonneg (B n)))
    (fun n => mul_nonneg (hP n) (hR n)) hPR).const_mul hρ hρlim
    (fun n => mul_nonneg (mul_nonneg (pow_nonneg (hA n) _) (sq_nonneg (B n)))
      (mul_nonneg (hP n) (hR n))) (by norm_num : (0 : ℝ) ≤ 64)
  have he : (0 + ((t + f + 2 * η) + (t + f + 2 * η))) + (0 + -(s * (a - t))) =
      2 * f + 4 * η + (2 + s) * t - s * a := by ring
  rw [he] at hAll
  apply hAll.mono (Eventually.of_forall (fun n => le_of_eq ?_))
  dsimp [baseRHS, A, B, P, R]
  ring

end Submission.Obl.br3_affine_block_law_closure_rules
