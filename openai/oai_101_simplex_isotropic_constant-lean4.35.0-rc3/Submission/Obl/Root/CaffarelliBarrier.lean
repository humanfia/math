import Submission.Obl.Root.CaffarelliPenalized
import Submission.Obl.Root.BarrierPenalization
import Submission.Obl.Root.BarrierDifferential

open Set Filter
open scoped Matrix MatrixOrder Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.CaffarelliBarrier

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- Penalizing by the transport potential gives a multiplicative Hessian error. -/
theorem matrix_order_at_max {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {J : E → Mat} (hJ : ∀ x, (J x).IsHermitian)
    (hquad : ∀ x (v : E), v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v)
    {ε : ℝ} {x h : E}
    (hmax : IsLocalMax (fun y => CentralDifference.value φ h y - ε * φ y) x) :
    J (x + h) + J (x - h) ≤ (2 : ℝ) • J x + ε • J x := by
  have hc : ContDiff ℝ 2 (CentralDifference.value φ h) :=
    ((hφ.comp (contDiff_id.add contDiff_const)).add
      (hφ.comp (contDiff_id.sub contDiff_const))).sub (contDiff_const.mul hφ)
  apply Matrix.le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (((hJ x).smul (by simp : IsSelfAdjoint (2 : ℝ)) |>.add
      ((hJ x).smul (by simp [isSelfAdjoint_iff] : IsSelfAdjoint ε))).sub ((hJ _).add (hJ _)))
  intro v
  have hb := BarrierPenalization.hessian_at_maximum hc hφ hmax (WithLp.toLp 2 v)
  rw [CentralDifference.second_derivative hφ, ← hquad, ← hquad, ← hquad] at hb
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, star_trivial, smul_eq_mul]
  linarith

/-- The log-determinant error is epsilon times the dimension, with no inverse-trace bound. -/
theorem gradient_increment_bound {φ U V : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {a b C ε : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ a * ‖v‖ ^ 2)
    (hVb : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hquad : ∀ x (v : E), v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v)
    (hMA : ∀ x, Real.log (J x).det = V (gradient φ x) - U x)
    (hgrowth : ∀ x, ‖gradient V (gradient φ x)‖ * ‖gradient φ x‖ ≤ C * (1 + φ x))
    {x h : E} (hmax : IsLocalMax (fun y => CentralDifference.value φ h y - ε * φ y) x) :
    b / 4 * ‖gradient φ (x + h) - gradient φ (x - h)‖ ^ 2 ≤
      a * ‖h‖ ^ 2 + ε * (m : ℝ) + C * ε * (1 + φ x) := by
  have hc : ContDiff ℝ 2 (CentralDifference.value φ h) :=
    ((hφ.comp (contDiff_id.add contDiff_const)).add
      (hφ.comp (contDiff_id.sub contDiff_const))).sub (contDiff_const.mul hφ)
  have hgrad := BarrierPenalization.gradient_at_maximum
    (hc.differentiable (by norm_num)) (hφ.differentiable (by norm_num)) hmax
  rw [CentralDifference.gradient_formula (hφ.differentiable (by norm_num))] at hgrad
  have hsum : gradient φ (x + h) + gradient φ (x - h) - (2 : ℝ) • gradient φ x =
      (2 * (ε / 2)) • gradient φ x := by simpa only [mul_div_cancel₀ ε (by norm_num : (2 : ℝ) ≠ 0)] using hgrad
  have htarget := CaffarelliPenalized.target_lower hV hb hVb (by positivity : 0 ≤ ε / 2) hsum
  have horder := matrix_order_at_max hφ (fun y => (hJ y).isHermitian) hquad hmax
  have hlog := LogDetOrder.logdet_sum_le_trace_error (hJ (x + h)) (hJ (x - h)) (hJ x) horder
  rw [Matrix.mul_smul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hJ x).det_pos.ne'),
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at hlog
  simp only [hMA, smul_eq_mul] at hlog
  have hsource := HessianTaylor.central_upper hU hUb x h
  have hg := mul_le_mul_of_nonneg_left (hgrowth x) hε
  nlinarith

/-- Convexity converts the gradient-increment bound into a bound on the squared centered difference. -/
theorem central_square_bound {φ U V : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {a b C ε : ℝ} (hb : 0 < b) (hε : 0 ≤ ε)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ a * ‖v‖ ^ 2)
    (hVb : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hquad : ∀ x (v : E), v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v)
    (hMA : ∀ x, Real.log (J x).det = V (gradient φ x) - U x)
    (hgrowth : ∀ x, ‖gradient V (gradient φ x)‖ * ‖gradient φ x‖ ≤ C * (1 + φ x))
    {x h : E} (hmax : IsLocalMax (fun y => CentralDifference.value φ h y - ε * φ y) x) :
    (CentralDifference.value φ h x) ^ 2 ≤
      (4 / b) * (a * ‖h‖ ^ 2 + ε * (m : ℝ) + C * ε * (1 + φ x)) * ‖h‖ ^ 2 := by
  have hi := gradient_increment_bound hφ hU hV hb.le hε hUb hVb hJ hquad hMA hgrowth hmax
  have hnonneg : 0 ≤ CentralDifference.value φ h x := by
    have hh := HessianTaylor.central_lower hφ
      (c := 0) (fun y v => by simpa only [zero_mul] using
        Submission.Obl.Entropy__mollified_convex_sequence.convex_hessian_nonneg hφ hcφ y v) x h
    simpa only [zero_mul, CentralDifference.value] using hh
  have hv : CentralDifference.value φ h x ≤
      ‖gradient φ (x + h) - gradient φ (x - h)‖ * ‖h‖ :=
    (CaffarelliFiniteDifference.central_le_inner_gradient hcφ
      (hφ.differentiable (by norm_num)) x h).trans (real_inner_le_norm _ _)
  have hs := pow_le_pow_left₀ hnonneg hv 2
  have hd : ‖gradient φ (x + h) - gradient φ (x - h)‖ ^ 2 ≤
      (4 / b) * (a * ‖h‖ ^ 2 + ε * (m : ℝ) + C * ε * (1 + φ x)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    nlinarith
  rw [mul_pow] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))

/-- The potential barrier first bounds every centered difference, then its
vanishing penalty proves the quantitative bound. No global Hessian bound is assumed. -/
theorem central_bound {φ U V : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {a b C c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hC : 0 ≤ C) (hc : 0 < c)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ a * ‖v‖ ^ 2)
    (hVb : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hquad : ∀ x (v : E), v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v)
    (hMA : ∀ x, Real.log (J x).det = V (gradient φ x) - U x)
    (hgrowth : ∀ x, ‖gradient V (gradient φ x)‖ * ‖gradient φ x‖ ≤ C * (1 + φ x))
    (hcoercive : ∀ x, c * ‖x‖ ^ 2 ≤ φ x)
    (h : E) (hδgrowth : ∃ D B : ℝ, ∀ x, CentralDifference.value φ h x ≤ D + B * ‖x‖)
    (x : E) : CentralDifference.value φ h x ≤ 2 * Real.sqrt (a / b) * ‖h‖ ^ 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε1 (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    rw [div_le_one (by positivity : 0 < (n : ℝ) + 1)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdc : Continuous (CentralDifference.value φ h) :=
    ((hφ.continuous.comp (continuous_id.add continuous_const)).add
      (hφ.continuous.comp (continuous_id.sub continuous_const))).sub
        (continuous_const.mul hφ.continuous)
  obtain ⟨D, B, hδbound⟩ := hδgrowth
  choose z hz using fun n => BarrierPenalization.exists_maximum hdc hφ.continuous
    hc hδbound hcoercive (hε n)
  have hφnonneg (y : E) : 0 ≤ φ y := (mul_nonneg hc.le (sq_nonneg _)).trans (hcoercive y)
  let A₀ := (4 / b) * (a * ‖h‖ ^ 2 + (m : ℝ) + C) * ‖h‖ ^ 2
  let B₀ := (4 / b) * C * ‖h‖ ^ 2
  have hsq (n : ℕ) : (CentralDifference.value φ h (z n)) ^ 2 ≤
      A₀ + B₀ * (ε n * φ (z n)) := by
    have hh := central_square_bound hφ hcφ hU hV hb (hε n).le hUb hVb hJ hquad hMA
      hgrowth (Filter.Eventually.of_forall (hz n))
    have hsmall : ε n * (m : ℝ) + C * ε n ≤ (m : ℝ) + C := by
      have h1 := mul_le_mul_of_nonneg_right (hε1 n) (Nat.cast_nonneg (α := ℝ) m)
      have h2 := mul_le_mul_of_nonneg_left (hε1 n) hC
      nlinarith
    have hp := mul_le_mul_of_nonneg_left hsmall
      (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hb.le) (sq_nonneg ‖h‖))
    dsimp [A₀, B₀]
    nlinarith
  have hbounded : BddAbove (range (CentralDifference.value φ h)) :=
    BarrierPenalization.bounded_of_quadratic_at_maxima hφnonneg (fun n => (hε n).le)
      hε1 hlim hz (show 0 ≤ A₀ by dsimp [A₀]; positivity)
      (show 0 ≤ B₀ by dsimp [B₀]; positivity) hsq
  have hpen := BarrierPenalization.penalty_tendsto_zero hbounded hφnonneg
    (fun n => (hε n).le) hlim hz
  let err (n : ℕ) := ε n * (m : ℝ) + C * ε n * (1 + φ (z n))
  have herr : Tendsto err atTop (𝓝 0) := by
    have hh := (hlim.mul_const ((m : ℝ) + C)).add (hpen.const_mul C)
    convert! hh using 1
    · funext n
      dsimp [err]
      ring
    · ring
  have hp (n : ℕ) : CentralDifference.value φ h (z n) ≤
      Real.sqrt ((4 / b) * (a * ‖h‖ ^ 2 + err n) * ‖h‖ ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    convert! central_square_bound hφ hcφ hU hV hb (hε n).le hUb hVb hJ hquad hMA
      hgrowth (Filter.Eventually.of_forall (hz n)) using 1
    dsimp [err]
    ring
  have hvalue := BarrierPenalization.values_tendsto_sup hbounded hφnonneg
    (fun n => (hε n).le) hlim hz
  have hrhs : Tendsto (fun n => Real.sqrt ((4 / b) * (a * ‖h‖ ^ 2 + err n) * ‖h‖ ^ 2)) atTop
      (𝓝 (Real.sqrt ((4 / b) * (a * ‖h‖ ^ 2) * ‖h‖ ^ 2))) := by
    convert! ((((tendsto_const_nhds.add herr).const_mul (4 / b)).mul_const (‖h‖ ^ 2)).sqrt) using 1 <;> simp
  have hsup := le_of_tendsto_of_tendsto hvalue hrhs (Filter.Eventually.of_forall hp)
  have hfinal : Real.sqrt ((4 / b) * (a * ‖h‖ ^ 2) * ‖h‖ ^ 2) =
      2 * Real.sqrt (a / b) * ‖h‖ ^ 2 := by
    rw [show (4 / b) * (a * ‖h‖ ^ 2) * ‖h‖ ^ 2 = 4 * (a / b) * (‖h‖ ^ 2) ^ 2 by ring,
      Real.sqrt_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (div_nonneg ha hb.le)),
      Real.sqrt_sq (sq_nonneg ‖h‖), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  exact (le_csSup hbounded (mem_range_self x)).trans (hsup.trans_eq hfinal)

end Submission.Obl.Root.CaffarelliBarrier
