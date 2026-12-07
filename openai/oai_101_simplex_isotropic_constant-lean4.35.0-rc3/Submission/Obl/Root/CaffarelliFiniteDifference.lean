import Submission.Obl.Root.CentralDifference
import Submission.Obl.Root.CentralHessianBound
import Submission.Obl.Root.HessianTaylor
import Submission.Obl.Root.LogDetOrder
import Submission.Obl.Root.FenchelBasic

open Set
open scoped Matrix MatrixOrder

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.CaffarelliFiniteDifference

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- A second-difference maximum gives the required order inequality for Hessian matrices. -/
theorem matrix_order_at_max {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {J : E → Mat} (hJ : ∀ x, (J x).IsHermitian)
    (hquad : ∀ x (v : E), v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v)
    {x h : E} (hmax : IsLocalMax (CentralDifference.value φ h) x) :
    J (x + h) + J (x - h) ≤ (2 : ℝ) • J x := by
  apply Matrix.le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((hJ x).smul (by simp : IsSelfAdjoint (2 : ℝ)) |>.sub ((hJ _).add (hJ _)))
  intro v
  have hb := CentralDifference.hessian_sum_le_at_max hφ hmax (WithLp.toLp 2 v)
  rw [← hquad, ← hquad, ← hquad] at hb
  simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, star_trivial, WithLp.ofLp_toLp,
    smul_eq_mul, sub_nonneg] using hb

/-- Convexity bounds the centered difference by its gradient increment. -/
theorem central_le_inner_gradient {φ : E → ℝ} (hcφ : ConvexOn ℝ univ φ)
    (hdφ : Differentiable ℝ φ) (x h : E) :
    CentralDifference.value φ h x ≤ inner ℝ (gradient φ (x + h) - gradient φ (x - h)) h := by
  have hp := convex_gradient_tangent hcφ (hdφ (x + h)) x
  have hm := convex_gradient_tangent hcφ (hdφ (x - h)) x
  have heplus : x - (x + h) = -h := by abel
  have heminus : x - (x - h) = h := by abel
  rw [heplus, inner_neg_right] at hp
  rw [heminus] at hm
  dsimp [CentralDifference.value]
  rw [inner_sub_left]
  linarith

/-- The local finite-difference part of Caffarelli's contraction argument.
The maximum, smoothness and Monge--Ampere identity are explicit assumptions. -/
theorem estimate_at_max {φ U V : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ a * ‖v‖ ^ 2)
    (hVb : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hquad : ∀ x (v : E), v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v)
    (hMA : ∀ x, Real.log (J x).det = V (gradient φ x) - U x)
    {x h : E} (hmax : IsLocalMax (CentralDifference.value φ h) x) :
    CentralDifference.value φ h x ≤ 2 * Real.sqrt (a / b) * ‖h‖ ^ 2 := by
  let T := gradient φ
  have hdφ := hφ.differentiable (by norm_num)
  have hsum : T (x + h) + T (x - h) = (2 : ℝ) • T x :=
    CentralDifference.gradient_sum_at_max hdφ hmax
  have horder := matrix_order_at_max hφ (fun y => (hJ y).isHermitian) hquad hmax
  have hlog := LogDetOrder.logdet_sum_le (hJ (x + h)) (hJ (x - h)) (hJ x) horder
  simp only [hMA] at hlog
  have hsource := HessianTaylor.central_upper hU hUb x h
  let d := T (x + h) - T x
  have hp : T x + d = T (x + h) := by dsimp [d]; abel
  have hm : T x - d = T (x - h) := by
    calc
      T x - d = (2 : ℝ) • T x - T (x + h) := by dsimp [d]; module
      _ = T (x - h) := by rw [← hsum]; abel
  have htarget := HessianTaylor.central_lower hV hVb (T x) d
  rw [hp, hm] at htarget
  have hd2 : b * ‖d‖ ^ 2 ≤ a * ‖h‖ ^ 2 := by
    dsimp [T] at htarget
    linarith
  have hsq : ‖d‖ ^ 2 ≤ (a / b) * ‖h‖ ^ 2 := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hb).mpr
    nlinarith [hd2]
  have hsqrt : ‖d‖ ≤ Real.sqrt (a / b) * ‖h‖ := by
    have hs := Real.sq_sqrt (div_nonneg ha hb.le)
    have hn := mul_nonneg (Real.sqrt_nonneg (a / b)) (norm_nonneg h)
    nlinarith [sq_nonneg (‖d‖ - Real.sqrt (a / b) * ‖h‖)]
  have hupper : CentralDifference.value φ h x ≤ inner ℝ (T (x + h) - T (x - h)) h :=
    central_le_inner_gradient hcφ hdφ x h
  have hdiff : T (x + h) - T (x - h) = (2 : ℝ) • d := by
    rw [← hp, ← hm]
    module
  calc
    CentralDifference.value φ h x ≤ inner ℝ (T (x + h) - T (x - h)) h := hupper
    _ ≤ ‖T (x + h) - T (x - h)‖ * ‖h‖ := real_inner_le_norm _ _
    _ = 2 * ‖d‖ * ‖h‖ := by rw [hdiff, norm_smul]; norm_num
    _ ≤ 2 * (Real.sqrt (a / b) * ‖h‖) * ‖h‖ := by gcongr
    _ = 2 * Real.sqrt (a / b) * ‖h‖ ^ 2 := by ring

/-- If every centered difference attains its global maximum, the local estimate
bounds the Hessian throughout the space. The attainment condition is explicit. -/
theorem hessian_bound_of_attainment {φ U V : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ a * ‖v‖ ^ 2)
    (hVb : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hquad : ∀ x (v : E), v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v)
    (hMA : ∀ x, Real.log (J x).det = V (gradient φ x) - U x)
    (hattain : ∀ h : E, ∃ z, ∀ y, CentralDifference.value φ h y ≤ CentralDifference.value φ h z)
    (x v : E) :
    fderiv ℝ (fderiv ℝ φ) x v v ≤ 2 * Real.sqrt (a / b) * ‖v‖ ^ 2 := by
  apply CentralHessianBound.hessian_le hφ
  intro h
  obtain ⟨z, hz⟩ := hattain h
  exact (hz x).trans (estimate_at_max hφ hcφ hU hV ha hb hUb hVb hJ hquad hMA
    (Filter.Eventually.of_forall hz))

end Submission.Obl.Root.CaffarelliFiniteDifference
