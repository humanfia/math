import Submission.Obl.Root.CaffarelliFiniteDifference
import Submission.Obl.Root.QuadraticPenalization

open Set Filter
open scoped Matrix MatrixOrder Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.CaffarelliPenalized

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- The Hessian order at a penalized maximum includes only a scalar matrix error. -/
theorem matrix_order_at_max {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {J : E → Mat} (hJ : ∀ x, (J x).IsHermitian)
    (hquad : ∀ x (v : E), v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v)
    {ε : ℝ} {x h : E}
    (hmax : IsLocalMax (fun y => CentralDifference.value φ h y - ε * ‖y‖ ^ 2) x) :
    J (x + h) + J (x - h) ≤ (2 : ℝ) • J x + (2 * ε) • (1 : Mat) := by
  have hc : ContDiff ℝ 2 (CentralDifference.value φ h) :=
    ((hφ.comp (contDiff_id.add contDiff_const)).add
      (hφ.comp (contDiff_id.sub contDiff_const))).sub (contDiff_const.mul hφ)
  apply Matrix.le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (((hJ x).smul (by simp : IsSelfAdjoint (2 : ℝ)) |>.add
      (Matrix.isHermitian_one.smul (by simp [isSelfAdjoint_iff] : IsSelfAdjoint (2 * ε)))).sub ((hJ _).add (hJ _)))
  intro v
  have hb := QuadraticPenalization.hessian_at_maximum hc hmax (WithLp.toLp 2 v)
  rw [CentralDifference.second_derivative hφ, ← hquad, ← hquad, ← hquad] at hb
  have hnorm : v ⬝ᵥ v = ‖(WithLp.toLp 2 v : E)‖ ^ 2 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      (real_inner_self_eq_norm_sq (WithLp.toLp 2 v : E))
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, star_trivial,
    smul_eq_mul, hnorm]
  linarith

/-- The target potential's centered values have a quadratic lower bound with the contact error. -/
theorem target_lower {V : E → ℝ} (hV : ContDiff ℝ 2 V) {b : ℝ} (hb : 0 ≤ b)
    (hVb : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    {p q z : E} {ε : ℝ} {x : E} (hε : 0 ≤ ε)
    (hsum : p + q - (2 : ℝ) • z = (2 * ε) • x) :
    b / 4 * ‖p - q‖ ^ 2 ≤ V p + V q - 2 * V z + 2 * ε * ‖gradient V z‖ * ‖x‖ := by
  have hp := HessianTaylor.quadratic_lower hV hVb z (p - z)
  have hq := HessianTaylor.quadratic_lower hV hVb z (q - z)
  simp only [add_sub_cancel] at hp hq
  have hs : (p - z) + (q - z) = (2 * ε) • x := by
    calc
      (p - z) + (q - z) = p + q - (2 : ℝ) • z := by module
      _ = _ := hsum
  have hin : fderiv ℝ V z (p - z) + fderiv ℝ V z (q - z) =
      2 * ε * inner ℝ (gradient V z) x := by
    rw [← map_add, hs, map_smul, smul_eq_mul, inner_gradient_left]
  have hinner : -‖gradient V z‖ * ‖x‖ ≤ inner ℝ (gradient V z) x := by
    simpa only [neg_mul] using neg_le_of_abs_le (abs_real_inner_le_norm (gradient V z) x)
  have hpar := parallelogram_law_with_norm ℝ (p - z) (q - z)
  have he : (p - z) - (q - z) = p - q := by abel
  rw [he] at hpar
  have hnorm : ‖p - q‖ ^ 2 ≤ 2 * (‖p - z‖ ^ 2 + ‖q - z‖ ^ 2) := by
    nlinarith [sq_nonneg ‖(p - z) + (q - z)‖]
  have hi := mul_le_mul_of_nonneg_left hinner (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε)
  have hn := mul_le_mul_of_nonneg_left hnorm hb
  nlinarith

/-- A penalized local maximum controls the gradient increment, with vanishing errors. -/
theorem gradient_increment_bound {φ U V : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {a b K C ε : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ a * ‖v‖ ^ 2)
    (hVb : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hquad : ∀ x (v : E), v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v)
    (hMA : ∀ x, Real.log (J x).det = V (gradient φ x) - U x)
    (htrace : ∀ x, (J x)⁻¹.trace ≤ K)
    (hgrowth : ∀ x, ‖gradient V (gradient φ x)‖ ≤ C * (1 + ‖x‖))
    {x h : E} (hmax : IsLocalMax (fun y => CentralDifference.value φ h y - ε * ‖y‖ ^ 2) x) :
    b / 4 * ‖gradient φ (x + h) - gradient φ (x - h)‖ ^ 2 ≤
      a * ‖h‖ ^ 2 + 2 * ε * K + 2 * C * (ε * ‖x‖ * (1 + ‖x‖)) := by
  have hc : ContDiff ℝ 2 (CentralDifference.value φ h) :=
    ((hφ.comp (contDiff_id.add contDiff_const)).add
      (hφ.comp (contDiff_id.sub contDiff_const))).sub (contDiff_const.mul hφ)
  have hgrad := QuadraticPenalization.gradient_at_maximum
    (hc.differentiable (by norm_num)) hmax
  rw [CentralDifference.gradient_formula (hφ.differentiable (by norm_num))] at hgrad
  have htarget := target_lower hV hb hVb hε hgrad
  have horder := matrix_order_at_max hφ (fun y => (hJ y).isHermitian) hquad hmax
  have hlog := LogDetOrder.logdet_sum_le_trace_error (hJ (x + h)) (hJ (x - h)) (hJ x) horder
  simp only [hMA, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at hlog
  have hsource := HessianTaylor.central_upper hU hUb x h
  have hi := mul_le_mul_of_nonneg_left (htrace x) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε)
  have hg := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hgrowth x) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε))
    (norm_nonneg x)
  nlinarith

/-- Penalization removes attainment for bounded centered differences.
The trace-inverse and target-gradient growth bounds are explicit auxiliary hypotheses. -/
theorem central_bound {φ U V : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {a b K C : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ a * ‖v‖ ^ 2)
    (hVb : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hquad : ∀ x (v : E), v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v)
    (hMA : ∀ x, Real.log (J x).det = V (gradient φ x) - U x)
    (htrace : ∀ x, (J x)⁻¹.trace ≤ K)
    (hgrowth : ∀ x, ‖gradient V (gradient φ x)‖ ≤ C * (1 + ‖x‖))
    (h : E) (hbounded : BddAbove (range (CentralDifference.value φ h))) (x : E) :
    CentralDifference.value φ h x ≤ 2 * Real.sqrt (a / b) * ‖h‖ ^ 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdc : Continuous (CentralDifference.value φ h) :=
    ((hφ.continuous.comp (continuous_id.add continuous_const)).add
      (hφ.continuous.comp (continuous_id.sub continuous_const))).sub
        (continuous_const.mul hφ.continuous)
  choose z hz using fun n => QuadraticPenalization.exists_maximum hdc hbounded (hε n)
  let err : ℕ → ℝ := fun n => 2 * ε n * K + 2 * C * (ε n * ‖z n‖ * (1 + ‖z n‖))
  have herr : Tendsto err atTop (𝓝 0) := by
    have hw := QuadraticPenalization.weighted_norm_tendsto_zero hbounded (fun n => (hε n).le) hlim hz
    simpa [err] using ((hlim.const_mul 2).mul_const K).add (hw.const_mul (2 * C))
  have hp (n : ℕ) : CentralDifference.value φ h (z n) ≤
      Real.sqrt ((4 / b) * (a * ‖h‖ ^ 2 + err n)) * ‖h‖ := by
    have hg := gradient_increment_bound hφ hU hV hb.le (hε n).le hUb hVb hJ hquad hMA
      htrace hgrowth (Filter.Eventually.of_forall (hz n))
    have hs : ‖gradient φ (z n + h) - gradient φ (z n - h)‖ ^ 2 ≤
        (4 / b) * (a * ‖h‖ ^ 2 + err n) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hb).mpr
      dsimp [err]
      nlinarith [hg]
    calc
      CentralDifference.value φ h (z n) ≤
          inner ℝ (gradient φ (z n + h) - gradient φ (z n - h)) h :=
        CaffarelliFiniteDifference.central_le_inner_gradient hcφ (hφ.differentiable (by norm_num)) _ _
      _ ≤ ‖gradient φ (z n + h) - gradient φ (z n - h)‖ * ‖h‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hs) (norm_nonneg h)
  have hvalue := QuadraticPenalization.values_tendsto_sup hbounded (fun n => (hε n).le) hlim hz
  have hrhs : Tendsto (fun n => Real.sqrt ((4 / b) * (a * ‖h‖ ^ 2 + err n)) * ‖h‖) atTop
      (𝓝 (Real.sqrt ((4 / b) * (a * ‖h‖ ^ 2)) * ‖h‖)) := by
    convert! (((tendsto_const_nhds.add herr).const_mul (4 / b)).sqrt.mul_const ‖h‖) using 1 <;> simp
  have hsup := le_of_tendsto_of_tendsto hvalue hrhs (Filter.Eventually.of_forall hp)
  have hfinal : Real.sqrt ((4 / b) * (a * ‖h‖ ^ 2)) * ‖h‖ =
      2 * Real.sqrt (a / b) * ‖h‖ ^ 2 := by
    rw [show (4 / b) * (a * ‖h‖ ^ 2) = 4 * (a / b) * ‖h‖ ^ 2 by ring,
      Real.sqrt_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (div_nonneg ha hb.le)),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq (norm_nonneg h)]
    norm_num
    ring
  rw [hfinal] at hsup
  exact (le_csSup hbounded (mem_range_self x)).trans hsup

/-- The global Hessian estimate needs no attained maximum under the auxiliary bounds. -/
theorem hessian_bound {φ U V : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {a b K C : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ a * ‖v‖ ^ 2)
    (hVb : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hquad : ∀ x (v : E), v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v)
    (hMA : ∀ x, Real.log (J x).det = V (gradient φ x) - U x)
    (htrace : ∀ x, (J x)⁻¹.trace ≤ K)
    (hgrowth : ∀ x, ‖gradient V (gradient φ x)‖ ≤ C * (1 + ‖x‖))
    (hbounded : ∀ h, BddAbove (range (CentralDifference.value φ h))) (x v : E) :
    fderiv ℝ (fderiv ℝ φ) x v v ≤ 2 * Real.sqrt (a / b) * ‖v‖ ^ 2 := by
  apply CentralHessianBound.hessian_le hφ
  intro h
  exact central_bound hφ hcφ hU hV ha hb hUb hVb hJ hquad hMA htrace hgrowth h (hbounded h) x

end Submission.Obl.Root.CaffarelliPenalized
