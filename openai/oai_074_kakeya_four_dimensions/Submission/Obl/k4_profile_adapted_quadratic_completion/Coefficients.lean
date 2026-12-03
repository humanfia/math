import Submission.Obl.k4_profile_adapted_quadratic_completion.DirectCandidate
import Submission.Lib.K4ChartLifting.Sizes

namespace Submission.Obl.k4_profile_adapted_quadratic_completion

open MvPolynomial Set
open Submission.Lib.K4XInterface Submission.Lib.K4ChartLifting

noncomputable section

/-- The actual original line coordinates remain in a polynomial box on
unit time. This estimate includes the zero and linear potential cases. -/
theorem original_point_box {Nk : ℝ} {M : ℕ} (hNk : 1 ≤ Nk)
    (l : Line) (hl : ∀ e, |l.2 e| ≤ Nk ^ M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (e : Fin 4) : |gx l t e| ≤ 2 * Nk ^ M := by
  have hpow : 1 ≤ Nk ^ M := one_le_pow₀ hNk
  have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hab (i k : Fin 6) : |l.2 i + t * l.2 k| ≤ 2 * Nk ^ M := by
    calc
      _ ≤ |l.2 i| + |t| * |l.2 k| := by simpa only [abs_mul] using abs_add_le (l.2 i) (t * l.2 k)
      _ ≤ Nk ^ M + 1 * Nk ^ M :=
        add_le_add (hl i) (mul_le_mul ht' (hl k) (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  fin_cases e
  · change |t| ≤ _
    exact ht'.trans (by linarith)
  · exact hab 0 3
  · exact hab 1 4
  · exact hab 2 5

/-- A common original intercept has a uniform polynomial coefficient
budget. No bound on a selected group's probability is used here. -/
theorem intercept_coefficient_budget {Nk : ℝ} {Mp Mf : ℕ} (hNk : 2 ≤ Nk)
    (R : MvPolynomial (Fin 4) ℝ) (P : MvPolynomial (Fin 3) ℝ)
    (hR : R.totalDegree ≤ 2) (hP : P.totalDegree ≤ 2)
    (hRcoeff : ∀ e, |R.coeff e| ≤ Nk ^ Mp)
    (hPcoeff : ∀ e, |P.coeff e| ≤ Nk ^ Mf)
    (l : Line) (hl : ∀ e, |l.2 e| ≤ Nk ^ Mp) {start center width : ℝ}
    (hstart : start ∈ Icc (0 : ℝ) 1) (hwidth : width ≤ 1)
    (hcenter : |(eval (gx l start) R -
      eval (fun a : Fin 3 => (gx l start) a.castSucc) P) - center| ≤ width) :
    Nk ^ Mp + Nk ^ Mf + |center| ≤ Nk ^ (3 * (Mp + Mf) + 9) := by
  let z : ℝ := Nk ^ (Mp + Mf)
  have hNk1 : 1 ≤ Nk := by linarith
  have hz : 1 ≤ z := one_le_pow₀ hNk1
  have hMp : Nk ^ Mp ≤ z := pow_le_pow_right₀ hNk1 (Nat.le_add_right Mp Mf)
  have hMf : Nk ^ Mf ≤ z := pow_le_pow_right₀ hNk1 (Nat.le_add_left Mf Mp)
  have hcoord (e : Fin 4) : |gx l start e| ≤ 2 * z :=
    (original_point_box hNk1 l hl hstart e).trans (by gcongr)
  have hRnorm : coeffL1 R ≤ 81 * z := by
    have hc := coeffL1_le_of_coeff_le R hR z (fun e => (hRcoeff e).trans hMp)
    norm_num at hc
    exact hc
  have hPnorm : coeffL1 P ≤ 27 * z := by
    have hc := coeffL1_le_of_coeff_le P hP z (fun e => (hPcoeff e).trans hMf)
    norm_num at hc
    exact hc
  have hRV : |eval (gx l start) R| ≤ 324 * z ^ 3 := by
    calc
      _ ≤ coeffL1 R * (2 * z) ^ R.totalDegree :=
        abs_eval_le_coeffL1 R (gx l start) (2 * z) (by linarith) hcoord
      _ ≤ (81 * z) * (2 * z) ^ 2 :=
        mul_le_mul hRnorm (pow_le_pow_right₀ (by linarith) hR)
          (by positivity) (by positivity)
      _ = _ := by ring
  have hPV : |eval (fun a : Fin 3 => (gx l start) a.castSucc) P| ≤ 108 * z ^ 3 := by
    calc
      _ ≤ coeffL1 P * (2 * z) ^ P.totalDegree :=
        abs_eval_le_coeffL1 P _ (2 * z) (by linarith) (fun a => hcoord a.castSucc)
      _ ≤ (27 * z) * (2 * z) ^ 2 :=
        mul_le_mul hPnorm (pow_le_pow_right₀ (by linarith) hP)
          (by positivity) (by positivity)
      _ = _ := by ring
  have hc : |center| ≤ 432 * z ^ 3 + 1 := by
    calc
      _ ≤ |center - (eval (gx l start) R -
          eval (fun a : Fin 3 => (gx l start) a.castSucc) P)| +
          |eval (gx l start) R - eval (fun a : Fin 3 => (gx l start) a.castSucc) P| :=
by
          simpa only [sub_add_cancel] using
            (abs_add_le (center - (eval (gx l start) R -
              eval (fun a : Fin 3 => (gx l start) a.castSucc) P))
              (eval (gx l start) R - eval (fun a : Fin 3 => (gx l start) a.castSucc) P))
      _ ≤ width + (|eval (gx l start) R| +
          |eval (fun a : Fin 3 => (gx l start) a.castSucc) P|) :=
        add_le_add (by simpa only [abs_sub_comm] using hcenter) (abs_sub _ _)
      _ ≤ 432 * z ^ 3 + 1 := by linarith
  have hz3 : z ≤ z ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hz (show 1 ≤ 3 by omega)
  have hz31 : 1 ≤ z ^ 3 := one_le_pow₀ hz
  have h512 : (512 : ℝ) ≤ Nk ^ 9 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hNk 9
    norm_num at hp
    exact hp
  calc
    Nk ^ Mp + Nk ^ Mf + |center| ≤ 435 * z ^ 3 := by linarith
    _ ≤ Nk ^ 9 * z ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Nk ^ (3 * (Mp + Mf) + 9) := by
      dsimp [z]
      rw [← pow_mul, ← pow_add]
      congr 1
      omega

end
end Submission.Obl.k4_profile_adapted_quadratic_completion
