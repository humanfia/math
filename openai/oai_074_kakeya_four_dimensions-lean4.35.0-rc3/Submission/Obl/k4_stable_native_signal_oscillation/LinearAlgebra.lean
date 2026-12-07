import Submission.Obl.k4_stable_native_signal_oscillation.BasePolynomials

namespace Submission.Obl.k4_stable_native_signal_oscillation
open MvPolynomial
open Submission.Obl.k4_quadratic_atlas_normalization

noncomputable def baseSlope (P : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 3) ℝ :=
  restrictBase (pderiv 3 P)

lemma baseSlope_degree (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2) :
    (baseSlope P).totalDegree ≤ 1 :=
  (totalDegree_restrictBase _).trans
    ((Submission.Obl.k4_quadratic_slope_volume.totalDegree_pderiv_le P _).trans (by omega))

lemma eval_baseSlope (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (x : Fin 3 → ℝ) (w : ℝ) :
    eval (Fin.snoc x w) (pderiv 3 P) = eval x (baseSlope P) + curvature P 3 * w := by
  have hh := quadratic_coordinate_derivative P hP (Fin.snoc x 0) 3 w
  have hlast : (Fin.snoc x (0 : ℝ) : Fin 4 → ℝ) 3 = 0 := by rfl
  rw [hlast, zero_add] at hh
  rw [show Function.update (Fin.snoc x (0 : ℝ) : Fin 4 → ℝ) 3 w = Fin.snoc x w by
    exact update_snoc_hidden _ _ _] at hh
  simpa only [baseSlope, eval_restrictBase] using hh

/-- The numerator of the native signal after eliminating an affine hidden equation. -/
noncomputable def linearSignalNumerator (P S : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  C (curvature S 3 / 2) * (restrictBase P) ^ 2 -
    baseSlope S * restrictBase P * baseSlope P + restrictBase S * (baseSlope P) ^ 2

lemma linearSignalNumerator_degree (P S : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (hS : S.totalDegree ≤ 2) :
    (linearSignalNumerator P S).totalDegree ≤ 4 := by
  have hbp := baseSlope_degree P hP
  have hbs := baseSlope_degree S hS
  have hgp := (totalDegree_restrictBase P).trans hP
  have hgs := (totalDegree_restrictBase S).trans hS
  have hgp2 : ((restrictBase P) ^ 2).totalDegree ≤ 4 :=
    (totalDegree_pow _ _).trans (by omega)
  have hbp2 : ((baseSlope P) ^ 2).totalDegree ≤ 2 :=
    (totalDegree_pow _ _).trans (by omega)
  unfold linearSignalNumerator
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by simpa using hgp2)
    · have hh := totalDegree_mul (baseSlope S) (restrictBase P)
      exact (totalDegree_mul _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by omega)

lemma eval_linearSignalNumerator (P S : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (hS : S.totalDegree ≤ 2) (hc : curvature P 3 = 0)
    (x : Fin 3 → ℝ) (w : ℝ) (hz : eval (Fin.snoc x w) P = 0) :
    eval x (linearSignalNumerator P S) = (eval x (baseSlope P)) ^ 2 * eval (Fin.snoc x w) S := by
  have hp := eval_snoc_quadratic P hP x w
  have hc' : curvature P (Fin.last 3) = 0 := hc
  rw [hz, hc'] at hp
  simp only [zero_mul, zero_div, add_zero] at hp
  have hrel : eval x (restrictBase P) + eval x (baseSlope P) * w = 0 := hp.symm
  rw [eval_snoc_quadratic S hS x w]
  simp only [linearSignalNumerator, map_add, map_sub, map_mul, map_pow, eval_C]
  change curvature S 3 / 2 * (eval x (restrictBase P)) ^ 2 -
      eval x (baseSlope S) * eval x (restrictBase P) * eval x (baseSlope P) +
      eval x (restrictBase S) * (eval x (baseSlope P)) ^ 2 =
    (eval x (baseSlope P)) ^ 2 *
      (eval x (restrictBase S) + eval x (baseSlope S) * w + curvature S 3 * w ^ 2 / 2)
  linear_combination
    (curvature S 3 / 2 * (eval x (restrictBase P) - eval x (baseSlope P) * w) -
      eval x (baseSlope S) * eval x (baseSlope P)) * hrel

lemma linear_quotient_bound {K r Ln Lb sx sy bx byv nx ny : ℝ}
    (hK : 0 < K) (hr : 0 ≤ r) (hLb : 0 ≤ Lb)
    (hx : nx = bx ^ 2 * sx) (hy : ny = byv ^ 2 * sy)
    (hbx : K⁻¹ ≤ |bx|) (hbx' : |bx| ≤ K) (hby : |byv| ≤ K) (hsy : |sy| ≤ K)
    (hn : |nx - ny| ≤ Ln * r) (hb : |bx - byv| ≤ Lb * r) :
    |sx - sy| ≤ K ^ 2 * (Ln + 2 * K ^ 2 * Lb) * r := by
  have hpair : |bx + byv| ≤ 2 * K := (abs_add_le bx byv).trans (by linarith)
  have hsq : |bx ^ 2 - byv ^ 2| ≤ 2 * K * Lb * r := by
    calc
      |bx ^ 2 - byv ^ 2| = |bx - byv| * |bx + byv| := by rw [← abs_mul]; congr 1; ring
      _ ≤ (Lb * r) * (2 * K) := mul_le_mul hb hpair (abs_nonneg _) (by positivity)
      _ = 2 * K * Lb * r := by ring
  have hid : bx ^ 2 * (sx - sy) = (nx - ny) - sy * (bx ^ 2 - byv ^ 2) := by
    rw [hx, hy]
    ring
  have hv : bx ^ 2 * |sx - sy| ≤ (Ln + 2 * K ^ 2 * Lb) * r := by
    calc
      _ = |bx ^ 2 * (sx - sy)| := by rw [abs_mul, abs_of_nonneg (sq_nonneg bx)]
      _ = |(nx - ny) - sy * (bx ^ 2 - byv ^ 2)| := congrArg abs hid
      _ ≤ |nx - ny| + |sy * (bx ^ 2 - byv ^ 2)| := abs_sub _ _
      _ = |nx - ny| + |sy| * |bx ^ 2 - byv ^ 2| := by rw [abs_mul]
      _ ≤ Ln * r + K * (2 * K * Lb * r) := add_le_add hn
        (mul_le_mul hsy hsq (abs_nonneg _) hK.le)
      _ = (Ln + 2 * K ^ 2 * Lb) * r := by ring
  have hlower : 1 ≤ K * |bx| := by
    calc
      1 = K * K⁻¹ := (mul_inv_cancel₀ hK.ne').symm
      _ ≤ K * |bx| := mul_le_mul_of_nonneg_left hbx hK.le
  have hlower2 : 1 ≤ K ^ 2 * bx ^ 2 := by
    have hh := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hlower
    nlinarith [sq_abs bx]
  calc
    |sx - sy| ≤ (K ^ 2 * bx ^ 2) * |sx - sy| := by nlinarith [abs_nonneg (sx - sy)]
    _ = K ^ 2 * (bx ^ 2 * |sx - sy|) := by ring
    _ ≤ K ^ 2 * ((Ln + 2 * K ^ 2 * Lb) * r) := mul_le_mul_of_nonneg_left hv (sq_nonneg K)
    _ = K ^ 2 * (Ln + 2 * K ^ 2 * Lb) * r := by ring

end Submission.Obl.k4_stable_native_signal_oscillation
