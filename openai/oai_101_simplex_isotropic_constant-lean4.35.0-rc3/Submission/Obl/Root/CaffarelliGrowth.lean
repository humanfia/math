import Submission.Obl.Root.CaffarelliBarrier
import Submission.Obl.Root.HessianGradient

open Set
open scoped Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.CaffarelliGrowth

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- Linear gradient growth bounds centered differences by a linear function of position. -/
theorem central_growth {φ : E → ℝ} (hφ : Differentiable ℝ φ)
    (hcφ : ConvexOn ℝ univ φ) {L : ℝ} (hL : 0 ≤ L)
    (hgrowth : ∀ x, ‖gradient φ x‖ ≤ L * (1 + ‖x‖)) (h : E) :
    ∃ D B : ℝ, ∀ x, CentralDifference.value φ h x ≤ D + B * ‖x‖ := by
  refine ⟨2 * L * (1 + ‖h‖) * ‖h‖, 2 * L * ‖h‖, ?_⟩
  intro x
  have h1 := hgrowth (x + h)
  have h2 := hgrowth (x - h)
  have hp := mul_le_mul_of_nonneg_left (norm_add_le x h) hL
  have hm := mul_le_mul_of_nonneg_left (norm_sub_le x h) hL
  have hn := norm_sub_le (gradient φ (x + h)) (gradient φ (x - h))
  have ht : ‖gradient φ (x + h) - gradient φ (x - h)‖ ≤
      2 * L * (1 + ‖x‖ + ‖h‖) := by nlinarith
  calc
    CentralDifference.value φ h x ≤
        ‖gradient φ (x + h) - gradient φ (x - h)‖ * ‖h‖ :=
      (CaffarelliFiniteDifference.central_le_inner_gradient hcφ hφ x h).trans (real_inner_le_norm _ _)
    _ ≤ 2 * L * (1 + ‖x‖ + ‖h‖) * ‖h‖ :=
      mul_le_mul_of_nonneg_right ht (norm_nonneg h)
    _ = _ := by ring

/-- Linear growth of both gradients is controlled by a coercive potential barrier. -/
theorem score_growth {φ V : E → ℝ} {c L B D : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hcoercive : ∀ x, c * ‖x‖ ^ 2 ≤ φ x)
    (hφgrowth : ∀ x, ‖gradient φ x‖ ≤ L * (1 + ‖x‖))
    (hVgrowth : ∀ y, ‖gradient V y‖ ≤ B * ‖y‖ + D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖gradient V (gradient φ x)‖ * ‖gradient φ x‖ ≤ C * (1 + φ x) := by
  let K := 2 * B * L ^ 2 + 2 * D * L
  refine ⟨K * (1 + c⁻¹), by dsimp [K]; positivity, ?_⟩
  intro x
  let t := ‖gradient φ x‖
  let r := ‖x‖
  have ht0 : 0 ≤ t := norm_nonneg _
  have hr0 : 0 ≤ r := norm_nonneg _
  have ht : t ≤ L * (1 + r) := hφgrowth x
  have htsq : t ^ 2 ≤ 2 * L ^ 2 * (1 + r ^ 2) := by
    have hh := pow_le_pow_left₀ ht0 ht 2
    have haux := mul_nonneg (sq_nonneg L) (sq_nonneg (r - 1))
    nlinarith
  have htlinear : t ≤ 2 * L * (1 + r ^ 2) := by
    have hh := mul_nonneg hL (sq_nonneg (r - 1 / 2))
    nlinarith
  have hnorm : ‖gradient V (gradient φ x)‖ * t ≤ K * (1 + r ^ 2) := by
    have hh := mul_le_mul_of_nonneg_right (hVgrowth (gradient φ x)) ht0
    have h1 := mul_le_mul_of_nonneg_left htsq hB
    have h2 := mul_le_mul_of_nonneg_left htlinear hD
    dsimp [K]
    nlinarith
  have hφ0 : 0 ≤ φ x := (mul_nonneg hc.le (sq_nonneg _)).trans (hcoercive x)
  have hr : r ^ 2 ≤ c⁻¹ * φ x := by
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    simpa only [r, mul_comm] using hcoercive x
  have hbound : 1 + r ^ 2 ≤ (1 + c⁻¹) * (1 + φ x) := by
    nlinarith [inv_nonneg.mpr hc.le]
  exact hnorm.trans (by
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hh := mul_le_mul_of_nonneg_left hbound hK
    simpa only [mul_assoc] using hh)

/-- A smooth transport with linear gradient growth and a quadratic potential floor
satisfies the global contraction estimate, without any prior Hessian interval. -/
theorem hessian_bound {φ U V : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {a b B c L : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hB : 0 ≤ B) (hc : 0 < c) (hL : 0 ≤ L)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ a * ‖v‖ ^ 2)
    (hVb : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    (hVB : ∀ x v, fderiv ℝ (fderiv ℝ V) x v v ≤ B * ‖v‖ ^ 2)
    (hcoercive : ∀ x, c * ‖x‖ ^ 2 ≤ φ x)
    (hφgrowth : ∀ x, ‖gradient φ x‖ ≤ L * (1 + ‖x‖))
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hquad : ∀ x (v : E), v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v)
    (hMA : ∀ x, Real.log (J x).det = V (gradient φ x) - U x) (x v : E) :
    fderiv ℝ (fderiv ℝ φ) x v v ≤ 2 * Real.sqrt (a / b) * ‖v‖ ^ 2 := by
  have hVlip : LipschitzWith ⟨B, hB⟩ (gradient V) :=
    HessianGradient.lipschitz_gradient hV
      (fun y w => (mul_nonneg hb.le (sq_nonneg _)).trans (hVb y w)) hVB
  obtain ⟨C, hC, hscore⟩ := score_growth hc hL hB (norm_nonneg (gradient V 0))
    hcoercive hφgrowth (HessianGradient.norm_gradient_le hVlip)
  apply CentralHessianBound.hessian_le hφ
  intro h
  exact CaffarelliBarrier.central_bound hφ hcφ hU hV ha hb hC hc hUb hVb hJ hquad hMA
    hscore hcoercive h (central_growth (hφ.differentiable (by norm_num)) hcφ hL hφgrowth h) x

/-- Adding a constant to a potential leaves its gradient unchanged. -/
theorem gradient_add_const (φ : E → ℝ) (D : ℝ) :
    gradient (fun x => φ x + D) = gradient φ := by
  funext x
  simp only [gradient, fderiv_add_const]

/-- Adding a constant leaves the Hessian unchanged. -/
theorem hessian_add_const (φ : E → ℝ) (D : ℝ) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => φ y + D)) x u v = fderiv ℝ (fderiv ℝ φ) x u v := by
  have he : fderiv ℝ (fun y => φ y + D) = fderiv ℝ φ := funext fun y => fderiv_add_const D
  rw [he]

/-- The potential may have an arbitrary additive constant in its quadratic lower envelope. -/
theorem hessian_bound_of_lower_envelope {φ U V : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {a b B c L D : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hB : 0 ≤ B) (hc : 0 < c) (hL : 0 ≤ L)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ a * ‖v‖ ^ 2)
    (hVb : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    (hVB : ∀ x v, fderiv ℝ (fderiv ℝ V) x v v ≤ B * ‖v‖ ^ 2)
    (hcoercive : ∀ x, c * ‖x‖ ^ 2 ≤ φ x + D)
    (hφgrowth : ∀ x, ‖gradient φ x‖ ≤ L * (1 + ‖x‖))
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hquad : ∀ x (v : E), v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v)
    (hMA : ∀ x, Real.log (J x).det = V (gradient φ x) - U x) (x v : E) :
    fderiv ℝ (fderiv ℝ φ) x v v ≤ 2 * Real.sqrt (a / b) * ‖v‖ ^ 2 := by
  have hh := hessian_bound (φ := fun y => φ y + D) (hφ.add contDiff_const) (hcφ.add_const D)
    hU hV ha hb hB hc hL hUb hVb hVB hcoercive
    (by simpa only [gradient_add_const] using hφgrowth) hJ
    (by simpa only [hessian_add_const] using hquad)
    (by simpa only [gradient_add_const] using hMA) x v
  simpa only [hessian_add_const] using hh

end Submission.Obl.Root.CaffarelliGrowth
