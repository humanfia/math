import Mathlib

open Set Filter
open scoped Topology

namespace Submission.Obl.iharm_step_drift_from_optimizers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The moving-center midpoint inequality controls both optimizer discrepancies. -/
lemma velocity_gap_of_path_midpoint {f F1 F2 : E → ℝ} {x Qp Qm Q0 : E}
    {eps t e : ℝ} (heps : 0 < eps) (ht : eps < t)
    (hpath : ∀ b d : E,
      -(Real.log 2 / (2 * eps)) * ‖b - d‖ ^ 2 ≤
        f (x + d) + F2 (x + b) - 2 * F1 (x + (1 / 2 : ℝ) • (b + d)))
    (hcomp : ∀ d : E, f (x + d) ≤ f x + e + inner ℝ Qm d + ‖d‖ ^ 2 / (2 * eps))
    (hupper : ∀ b : E, F2 (x + b) ≤ F2 x + inner ℝ Qp b + ‖b‖ ^ 2 / (2 * t))
    (hlower : ∀ h : E, F1 x + inner ℝ Q0 h - ‖h‖ ^ 2 / (2 * eps) ≤ F1 (x + h)) :
    eps / 8 * (‖Qp - Q0‖ ^ 2 + ‖Qm - Q0‖ ^ 2) ≤
      f x + F2 x - 2 * F1 x + e := by
  have hlin (b d : E) :
      inner ℝ (Q0 - Qp) b + inner ℝ (Q0 - Qm) d ≤
        f x + F2 x - 2 * F1 x + e + 2 / eps * (‖b‖ ^ 2 + ‖d‖ ^ 2) := by
    have hp := hpath b d
    have hc := hcomp d
    have hu := hupper b
    have hl := hlower ((1 / 2 : ℝ) • (b + d))
    have hsum : ‖b + d‖ ^ 2 ≤ 2 * (‖b‖ ^ 2 + ‖d‖ ^ 2) := by
      have hn := sq_nonneg ‖b - d‖
      rw [norm_sub_sq_real] at hn
      rw [norm_add_sq_real]
      linarith only [hn]
    have hdiff : ‖b - d‖ ^ 2 ≤ 2 * (‖b‖ ^ 2 + ‖d‖ ^ 2) := by
      have hn := sq_nonneg ‖b + d‖
      rw [norm_add_sq_real] at hn
      rw [norm_sub_sq_real]
      linarith only [hn]
    have hcost : ‖b‖ ^ 2 / (2 * t) ≤ ‖b‖ ^ 2 / (2 * eps) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      linarith only [ht]
    have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [h]
    have hlog : Real.log 2 / (2 * eps) * ‖b - d‖ ^ 2 ≤
        (‖b‖ ^ 2 + ‖d‖ ^ 2) / eps := by
      calc
        Real.log 2 / (2 * eps) * ‖b - d‖ ^ 2 ≤
            1 / (2 * eps) * (2 * (‖b‖ ^ 2 + ‖d‖ ^ 2)) := by gcongr
        _ = _ := by field_simp <;> ring
    have hhalf : ‖(1 / 2 : ℝ) • (b + d)‖ ^ 2 = (1 / 4 : ℝ) * ‖b + d‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
      <;> ring
    rw [inner_smul_right, inner_add_right, hhalf] at hl
    simp only [inner_sub_left, div_eq_mul_inv, mul_inv_rev] at hp hc hu hl hcost hlog ⊢
    nlinarith only [hp, hc, hu, hl, hcost, hlog,
      mul_nonneg (inv_nonneg.mpr heps.le) (sub_nonneg.mpr hsum)]
  have hi := hlin ((eps / 4) • (Q0 - Qp)) ((eps / 4) • (Q0 - Qm))
  simp only [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at hi
  have he : 2 / eps * ((eps / 4) ^ 2 * ‖Q0 - Qp‖ ^ 2 +
      (eps / 4) ^ 2 * ‖Q0 - Qm‖ ^ 2) =
      eps / 8 * (‖Q0 - Qp‖ ^ 2 + ‖Q0 - Qm‖ ^ 2) := by
    field_simp
    <;> ring
  rw [he] at hi
  rw [norm_sub_rev Qp Q0, norm_sub_rev Qm Q0]
  linarith only [hi]

/-- Cancellation of the two half-step costs in the discrete drift. -/
lemma one_step_algebra {eps S Fp Fm F0 F2 Gp Gm G0 G2 cp cm Jp Jm J0 : ℝ}
    (heps : 0 < eps)
    (hFp : F2 = Fp - cp) (hGm : G2 = Gm + cm)
    (hgap : eps / 8 * S ≤ F2 + Fm - 2 * F0 + cm)
    (hback : Gp + G2 ≤ 2 * G0 + cp)
    (hJp : Jp = (Fp - Gp) / (2 * eps))
    (hJm : Jm = (Fm - Gm) / (2 * eps))
    (hJ0 : J0 = (F0 - G0) / (2 * eps)) :
    J0 + (1 / 32 : ℝ) * S ≤ (Jp + Jm) / 2 := by
  have hden : 2 * eps ≠ 0 := by positivity
  have hjp := (eq_div_iff hden).mp hJp
  have hjm := (eq_div_iff hden).mp hJm
  have hj0 := (eq_div_iff hden).mp hJ0
  apply (mul_le_mul_iff_right₀ heps).mp
  nlinarith only [hFp, hGm, hgap, hback, hjp, hjm, hj0]

end Submission.Obl.iharm_step_drift_from_optimizers
