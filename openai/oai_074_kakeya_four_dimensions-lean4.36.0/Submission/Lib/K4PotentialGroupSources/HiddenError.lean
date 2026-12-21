/- Adapted from: here:o267
   session x0945, OwnInterceptMenus.lean and
   NativeSheetResidual.lean (499d1f20). The replacement argument there follows
   same-tree o204/x0706 FineSheetComparison.lean (58fc2869). This standalone
   proof uses the accepted K4HiddenQuadratic exact Taylor identity directly. -/
import Submission.Lib.K4PotentialGroupSources.Basic
import Submission.Lib.K4HiddenQuadratic

namespace Submission.Lib.K4PotentialGroupSources.HiddenError

open MvPolynomial

noncomputable section

theorem coordinate_difference_bound (R : Quad) (hR : R.totalDegree ≤ 2)
    (v : Fin 4 → ℝ) {w d M C : ℝ} (hd : |v 3 - w| ≤ d)
    (hM : |eval v (pderiv 3 R)| ≤ M)
    (hC : |eval v (pderiv 3 (pderiv 3 R))| ≤ C) :
    |eval v R - eval (Function.update v 3 w) R| ≤ M * d + C * d ^ 2 / 2 := by
  let s := w - v 3
  have hs : |s| ≤ d := by simpa only [s, abs_sub_comm] using hd
  have ht := Submission.Lib.K4HiddenQuadratic.eval_update_add R hR v 3 s
  have hv : v 3 + s = w := by dsimp only [s]; ring
  rw [hv] at ht
  have heq : eval v R - eval (Function.update v 3 w) R =
      (-s) * eval v (pderiv 3 R) - eval v (pderiv 3 (pderiv 3 R)) / 2 * s ^ 2 := by
    rw [ht]
    ring
  rw [heq]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_neg, abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hd0 := (abs_nonneg _).trans hd
  have hM0 := (abs_nonneg _).trans hM
  have hC0 := (abs_nonneg _).trans hC
  calc
    _ ≤ d * M + C / 2 * d ^ 2 := by gcongr
    _ = M * d + C * d ^ 2 / 2 := by ring

theorem hidden_replacement_error (R : Quad) (hR : R.totalDegree ≤ 2)
    (p : Event) (w : ℝ) {K B aOld err : ℝ}
    (hK : 0 ≤ K) (hB : 0 < B) (haOld : 0 < aOld) (herr : 0 ≤ err)
    (hsmall : err ≤ aOld) (hfit : |B * point p.1 p.2 3 - w| ≤ err)
    (hfirst : |eval (point p.1 p.2) (pderiv 3 R)| ≤ K * B)
    (hsecond : |eval (point p.1 p.2) (pderiv 3 (pderiv 3 R))| ≤ K * B ^ 2 / aOld) :
    |eval (point p.1 p.2) R - eval (Function.update (point p.1 p.2) 3 (w / B)) R| ≤
      2 * K * err := by
  have hdist : |point p.1 p.2 3 - w / B| ≤ err / B := by
    have heq : point p.1 p.2 3 - w / B = (B * point p.1 p.2 3 - w) / B := by
      field_simp
    rw [heq, abs_div, abs_of_pos hB]
    exact div_le_div_of_nonneg_right hfit hB.le
  have hquad := coordinate_difference_bound R hR (point p.1 p.2) hdist hfirst hsecond
  have hratio : err / aOld ≤ 1 := (div_le_one haOld).mpr hsmall
  have hident : (K * B) * (err / B) + (K * B ^ 2 / aOld) * (err / B) ^ 2 / 2 =
      K * err + (K * err) * (err / aOld) / 2 := by field_simp
  rw [hident] at hquad
  have hterm : 0 ≤ K * err := mul_nonneg hK herr
  have hbound := mul_le_mul_of_nonneg_left hratio hterm
  nlinarith

end
end Submission.Lib.K4PotentialGroupSources.HiddenError
