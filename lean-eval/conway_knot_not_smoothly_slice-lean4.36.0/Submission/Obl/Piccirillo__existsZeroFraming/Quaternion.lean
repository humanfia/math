import Submission.Lib.KnotTrace

namespace Submission.Obl.Piccirillo__existsZeroFraming

open LeanEval.KnotTheory Function Quaternion
open scoped ContDiff RealInnerProductSpace

noncomputable section

/-- Regard a three-vector as a purely imaginary quaternion. -/
def quatOf : R3 →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := fun x => ⟨0, x 0, x 1, x 2⟩
    map_add' := fun _ _ => Quaternion.ext _ _ (by simp) rfl rfl rfl
    map_smul' := fun _ _ => Quaternion.ext _ _ (by simp) rfl rfl rfl }

def vecOf : ℍ →L[ℝ] R3 := LinearMap.toContinuousLinearMap
  { toFun := fun q => !₂[q.imI, q.imJ, q.imK]
    map_add' := by intro a b; ext i; fin_cases i <;> rfl
    map_smul' := by intro a b; ext i; fin_cases i <;> rfl }

theorem vec_quat (v : R3) : vecOf (quatOf v) = v := by
  ext i; fin_cases i <;> rfl

theorem quat_vec {q : ℍ} (hq : q.re = 0) : quatOf (vecOf q) = q :=
  Quaternion.ext _ _ hq.symm rfl rfl rfl

theorem quat_ne_zero {v : R3} (hv : v ≠ 0) : quatOf v ≠ 0 := by
  intro h
  apply hv
  simpa [vec_quat] using congrArg vecOf h

def unitQ (q : ℍ) := ‖q‖⁻¹ • q

theorem unitQ_norm {q : ℍ} (hq : q ≠ 0) : ‖unitQ q‖ = 1 := by
  simp [unitQ, norm_smul, hq]

theorem unitQ_smooth {q : ℍ} (hq : q ≠ 0) : ContDiffAt ℝ ∞ unitQ q :=
  ((contDiffAt_id.norm ℝ hq).inv (norm_ne_zero_iff.mpr hq)).smul contDiffAt_id

theorem unitQ_sq {q : ℍ} (hp : q.re = 0) (hq : q ≠ 0) :
    unitQ q * unitQ q = -1 := by
  have h := Quaternion.sq_eq_neg_normSq.mpr (show (unitQ q).re = 0 by simp [unitQ, hp])
  simpa only [sq, normSq_eq_norm_mul_self, unitQ_norm hq, one_mul, coe_one] using h

/-- The short rotation taking one imaginary unit to another, with an irrelevant real scale. -/
def rotor (x y : ℍ) : ℍ := (1 / 2 : ℝ) • (1 - y*x)

theorem rotor_self {x : ℍ} (hx : x*x = -1) : rotor x x = 1 := by
  simp only [rotor, hx, sub_neg_eq_add, smul_add]
  rw [← add_smul]; norm_num

theorem rotor_intertwines {x y : ℍ} (hx : x*x = -1) (hy : y*y = -1) :
    rotor x y * x = y * rotor x y := by
  simp [rotor, sub_mul, mul_sub, mul_assoc, hx,
    ← mul_assoc y y x, hy, add_comm]

/-- Conjugation with the norm-square scale left in. -/
def spin (a d : ℍ) := a*d*star a

theorem spin_pure {d : ℍ} (hd : d.re = 0) (a : ℍ) : (spin a d).re = 0 := by
  apply Quaternion.star_eq_neg.mp
  simp [spin, star_mul, Quaternion.star_eq_neg.mpr hd, mul_assoc]

theorem spin_ne_zero {d a : ℍ} (hd : d ≠ 0) (ha : a ≠ 0) : spin a d ≠ 0 :=
  mul_ne_zero (mul_ne_zero ha hd) (star_ne_zero.mpr ha)

theorem spin_eq {a d x : ℍ} (h : a*d = x*a) : spin a d = normSq a • x := by
  rw [spin,h,mul_assoc, self_mul_star, mul_coe_eq_smul]

private theorem re_mul_swap (x y : ℍ) : (x*y).re = (y*x).re := by
  simp only [Quaternion.re_mul]; ring

private theorem pure_of_anti {t a : ℍ} (ht : t.re = 0) (hn : t ≠ 0)
    (ha : t*a = -(a*t)) : a.re = 0 := by
  have hs := congrArg star ha
  simp only [star_mul, star_neg, Quaternion.star_eq_neg.mpr ht, mul_neg, neg_mul, neg_neg] at hs
  have he : t * (a + star a) = -((a + star a) * t) := by
    rw [mul_add, add_mul, ha, ← hs]; abel
  rw [self_add_star',mul_coe_eq_smul,coe_mul_eq_smul] at he
  have hz : ((2*a.re)+(2*a.re)) • t = 0 := by rw [add_smul, eq_neg_iff_add_eq_zero.mp he]
  have := (smul_eq_zero.mp hz).resolve_right hn
  linarith

/-- Three independent imaginary directions at the common endpoint of two
lifts whose transported tangent directions are opposite. -/
structure EndFrame (d t a b : ℍ) : Prop where
  d_pure : d.re = 0
  t_pure : t.re = 0
  t_ne : t ≠ 0
  a_ne : a ≠ 0
  b_ne : b ≠ 0
  upper : a*d = t*a
  lower : b*d = (-t)*b

namespace EndFrame

variable {d t a b : ℍ} (h : EndFrame d t a b)
include h

theorem anti : t*(a*star b) = -((a*star b)*t) := by
  have e := congrArg star h.lower
  simp only [star_mul, star_neg, Quaternion.star_eq_neg.mpr h.d_pure,
    Quaternion.star_eq_neg.mpr h.t_pure, neg_neg, neg_mul, mul_neg] at e
  calc
    t*(a*star b) = (a*d)*star b := by rw [h.upper, mul_assoc]
    _ = a*(d*star b) := mul_assoc .. 
    _ = -((a*star b)*t) := by rw [neg_eq_iff_eq_neg.mp e, mul_neg, mul_assoc]

theorem axis_pure : (a*star b).re = 0 := pure_of_anti h.t_pure h.t_ne h.anti

theorem normal_pure : (t*(a*star b)).re = 0 := by
  have e := congrArg QuaternionAlgebra.re h.anti
  rw [re_neg, re_mul_swap (a*star b) t] at e
  linarith

theorem independent {u v w : ℝ}
    (he : u • t + v • (t*(a*star b)) + w • (a*star b) = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  let k := a*star b
  have hk : k ≠ 0 := mul_ne_zero h.a_ne (star_ne_zero.mpr h.b_ne)
  have ak : t*k = -(k*t) := h.anti
  let j := t*k
  have aj : t*j = -(j*t) := by
    change t*(t*k) = -((t*k)*t)
    conv_lhs => rw [ak,mul_neg,← mul_assoc]
  change u • t + v • j + w • k = 0 at he
  have e := congrArg (fun q : ℍ => t*q + q*t) he
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul, add_zero,
    aj, ak, smul_neg] at e
  have e' : (u+u) • (t*t) = 0 := by rw [add_smul]; abel_nf at e ⊢; exact e
  have hu : u = 0 := by
    have := (smul_eq_zero.mp e').resolve_right (mul_ne_zero h.t_ne h.t_ne)
    linarith
  rw [hu, zero_smul, zero_add] at he
  have e₁ : (v • t + (w : ℍ))*k = 0 := by
    rwa [add_mul,smul_mul_assoc,coe_mul_eq_smul]
  have e₂ := (mul_eq_zero.mp e₁).resolve_right hk
  have hw := congrArg QuaternionAlgebra.re e₂
  simp only [re_add, re_smul, h.t_pure, smul_zero, zero_add, re_coe, re_zero] at hw
  refine ⟨hu, ?_, hw⟩
  rw [hw, coe_zero, add_zero] at e₂
  exact (smul_eq_zero.mp e₂).resolve_right h.t_ne

theorem spin_mix (u v : ℝ) :
    spin (u • a + v • b) d =
      (u*u*normSq a-v*v*normSq b) • t + (2*u*v) • (t*(a*star b)) := by
  have ea := spin_eq h.upper
  have eb := spin_eq h.lower
  change a*d*star a = _ at ea
  change b*d*star b = _ at eb
  have ec : a*d*star b = t*(a*star b) := by rw [h.upper,mul_assoc]
  have ed : b*d*star a = t*(a*star b) := by
    have hh : b*star a = -(a*star b) := by
      simpa only [star_mul,star_star] using Quaternion.star_eq_neg.mpr h.axis_pure
    rw [h.lower,neg_mul,neg_mul,mul_assoc,hh,mul_neg,neg_neg]
  simp only [spin, star_add, Quaternion.star_smul, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, ea, eb, ec, ed, smul_smul, smul_neg, sub_smul]
  module

end EndFrame

end
end Submission.Obl.Piccirillo__existsZeroFraming
