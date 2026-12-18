import Submission.Lib.CliffordStripSpeed
import Submission.Lib.CliffordStripPrincipal
import Submission.Lib.CliffordSliceFit.Jet

/-! # The driven linearized equation, pointwise on the strip

For an amplitude `A` put `b = shape A` (so `b (r,z) = √r * A (r,r*z)`) and for a
variation `V` put `v = shape V`. Along the family `A + u • V` at the parameter
`t + u*d` the strip residual is the explicit function `Phi` of `u`, built from the
jets `P = jet b (r,z)` and `Q = jet v (r,z)` only. At a solution, `Linearized`
says exactly that `Phi` has derivative zero at `u = 0` (`strong`). Splitting off
the three second order slots of `Q` gives the equation with the cofactor form of
`CliffordStripPrincipal` on the left (`principal`). `force_deriv` computes the
variation of the prescribed term, and `rim` is the relation at the outer face,
where the radial diffusion vanishes and the radial drift `2(1+l)` remains: it
gives the radial derivative of the variation there from angular jets alone.
`linearized_principal` and `linearized_rim` state both in the setting of a
`Reference`. All statements hold at every index `k` with `0 ≤ scale k`, in
particular at `k = 1`, where `scale 1 = 0`.
-/

open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 Jet jet dr dt)
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordTriangle.Cylinder (radial area area_pos jet_prod)
open Submission.Lib.CliffordSupport.Quadratic (T)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordProfile (scale)
open Submission.Lib.CliffordStripPrincipal (h rr rz zz split)
open Submission.Lib.CliffordSliceFit (jet_sum plus)

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStripVariation

theorem rr_eq (B z : ℝ) (p : Jet) : rr B z p =
    B*h p*(Submission.Lib.CliffordStripPrincipal.P z p +
      (1-z^2)*(Submission.Lib.CliffordStripPrincipal.J z p)^2) := rfl

theorem rz_eq (B z : ℝ) (p : Jet) : rz B z p =
    -2*B*z*h p*(1-z^2)*p.a*Submission.Lib.CliffordStripPrincipal.J z p := rfl

theorem zz_eq (B z : ℝ) (p : Jet) : zz B z p =
    4*(1-z^2)*(Submission.Lib.CliffordStripPrincipal.P z p + B*h p*z^2*p.a^2) := rfl

/-- An affine function of the parameter and its derivative at zero. -/
theorem affine_deriv (a b : ℝ) : HasDerivAt (fun u : ℝ => a + u*b) b 0 :=
  (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a).congr_deriv (one_mul b)

/-- The jet `P` moved by `u` times the jet `Q`. -/
def line (P Q : Jet) (u : ℝ) : Jet :=
  ⟨P.y+u*Q.y, P.a+u*Q.a, P.b+u*Q.b, P.c+u*Q.c, P.d+u*Q.d, P.e+u*Q.e⟩

/-- Only the value and the first derivatives move; the second order slots of `P` stay. -/
def low (P Q : Jet) (u : ℝ) : Jet :=
  ⟨P.y+u*Q.y, P.a+u*Q.a, P.b+u*Q.b, P.c, P.d, P.e⟩

/-- The prescribed term on the strip, along the family. -/
def force (l : ℝ) (f : Function2) (t d r z : ℝ) (P Q : Jet) (u : ℝ) : ℝ :=
  (t+u*d) * √r * f (r, √r * z * (P.y+u*Q.y)) *
    (√(area (radial l r) z (P.y+u*Q.y) (P.a+u*Q.a) (P.b+u*Q.b)))^3

/-- The strip residual of `A + u • V` at the parameter `t + u*d`, from the jets. -/
def Phi (l : ℝ) (f : Function2) (t d r z : ℝ) (P Q : Jet) (u : ℝ) : ℝ :=
  Triangle.op l r z (line P Q u) - force l f t d r z P Q u

theorem shape_line (A V : Function2) (u : ℝ) :
    Triangle.shape (A + u • V) = Triangle.shape A + u • Triangle.shape V := by
  funext x
  simp only [Triangle.shape, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem jet_const (u : ℝ) (p : ℝ × ℝ) : jet (fun _ : ℝ × ℝ => u) p = ⟨u,0,0,0,0,0⟩ := by
  have h1 : dr (fun _ : ℝ × ℝ => u) = fun _ => 0 := by
    funext x
    delta dr
    rw [fderiv_const_apply]
    rfl
  have h2 : dt (fun _ : ℝ × ℝ => u) = fun _ => 0 := by
    funext x
    delta dt
    rw [fderiv_const_apply]
    rfl
  have h3 : dr (fun _ : ℝ × ℝ => (0:ℝ)) p = 0 := by
    delta dr
    rw [fderiv_const_apply]
    rfl
  have h4 : dt (fun _ : ℝ × ℝ => (0:ℝ)) p = 0 := by
    delta dt
    rw [fderiv_const_apply]
    rfl
  delta jet
  rw [h1, h2, h3, h4, add_zero]

theorem jet_line {F G : Function2} {p : ℝ × ℝ} (hF : ContDiffAt ℝ ∞ F p)
    (hG : ContDiffAt ℝ ∞ G p) (u : ℝ) :
    jet (F + u • G) p = line (jet F p) (jet G p) u := by
  have e : u • G = fun x => (fun _ : ℝ × ℝ => u) x * G x := by
    funext x
    simp
  have hc : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => u) p := contDiffAt_const
  have hm : ContDiffAt ℝ ∞ (fun x => (fun _ : ℝ × ℝ => u) x * G x) p := hc.mul hG
  rw [e, jet_sum hF hm, jet_prod hc hG, jet_const]
  delta plus Cylinder.prod line
  congr 1 <;> ring

variable {k : ℕ} {f A V : Function2} {t d r z : ℝ}

/-- `Phi` is the defect of the family times a positive factor. -/
theorem phi_eq (hA : ContDiff ℝ ∞ A) (hV : ContDiff ℝ ∞ V) (hr : 0 < r) (z u : ℝ) :
    let P := jet (Triangle.shape A) (r,z)
    let Q := jet (Triangle.shape V) (r,z)
    Phi (scale k) f t d r z P Q u =
      √r * (1 + (P.y+u*Q.y)^2)^3 * defect k f (t+u*d) (A + u • V) (r,r*z) := by
  intro P Q
  have hAV : ContDiff ℝ ∞ (A + u • V) := hA.add (contDiff_const.smul hV)
  have hb := Submission.Lib.CliffordStripModel.Scalar.shape_regular hA hr z
  have hv := Submission.Lib.CliffordStripModel.Scalar.shape_regular hV hr z
  have hj : jet (Triangle.shape (A + u • V)) (r,z) = line P Q u := by
    rw [shape_line, jet_line hb hv]
  have key := Submission.Lib.CliffordStripSpeed.residual_formula k f (t+u*d) hAV hr z
  dsimp only at key
  have hy : Triangle.shape (A + u • V) (r,z) = P.y + u*Q.y := congrArg Jet.y hj
  have ha : dr (Triangle.shape (A + u • V)) (r,z) = P.a + u*Q.a := congrArg Jet.a hj
  have hb' : dt (Triangle.shape (A + u • V)) (r,z) = P.b + u*Q.b := congrArg Jet.b hj
  have hT : T (A + u • V) (r,r*z) = √r * z * (P.y+u*Q.y) := by
    have hs : √r * √r = r := Real.mul_self_sqrt hr.le
    change r*z*(A (r,r*z) + u * V (r,r*z)) =
      √r * z * (√r * A (r,r*z) + u*(√r * V (r,r*z)))
    linear_combination (-(z * A (r,r*z)) - z*u*V (r,r*z)) * hs
  rw [hj, hy, ha, hb', hT] at key
  rw [Phi, force, ← key]

/-- Differentiability of the polynomial part. -/
theorem op_line_diff (l r z : ℝ) (P Q : Jet) :
    Differentiable ℝ (fun u => Triangle.op l r z (line P Q u)) := by
  simp only [Triangle.op, Cylinder.strip, Cylinder.latitude, Cylinder.block, Cylinder.prod,
    Cylinder.tAxis, Cylinder.rAxis, Cylinder.pair, Cylinder.lower, Cylinder.lengthSq, line]
  fun_prop

theorem op_low_diff (l r z : ℝ) (P Q : Jet) :
    Differentiable ℝ (fun u => Triangle.op l r z (low P Q u)) := by
  simp only [Triangle.op, Cylinder.strip, Cylinder.latitude, Cylinder.block, Cylinder.prod,
    Cylinder.tAxis, Cylinder.rAxis, Cylinder.pair, Cylinder.lower, Cylinder.lengthSq, low]
  fun_prop

/-- Differentiability of the prescribed term where the area does not vanish. -/
theorem force_diff (l : ℝ) (hf : Differentiable ℝ f) (t d r z : ℝ) (P Q : Jet)
    (hm : area (radial l r) z P.y P.a P.b ≠ 0) :
    DifferentiableAt ℝ (force l f t d r z P Q) 0 := by
  have h1 : DifferentiableAt ℝ (fun u : ℝ => f (r, √r * z * (P.y+u*Q.y))) 0 :=
    (hf _).comp (0:ℝ) (by fun_prop)
  have h2 : DifferentiableAt ℝ
      (fun u : ℝ => area (radial l r) z (P.y+u*Q.y) (P.a+u*Q.a) (P.b+u*Q.b)) 0 := by
    simp only [area]
    fun_prop
  have h3 : DifferentiableAt ℝ
      (fun u : ℝ => √(area (radial l r) z (P.y+u*Q.y) (P.a+u*Q.a) (P.b+u*Q.b))) 0 :=
    h2.sqrt (by
      rw [zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
      exact hm)
  have h4 : DifferentiableAt ℝ (fun u : ℝ => (t+u*d) * √r) 0 := by fun_prop
  exact (h4.mul h1).mul (h3.pow 3)

/-- The linearized driven equation at a solution, at a point of the strip:
the residual of the family is stationary. -/
theorem strong (hl : 0 ≤ scale k) (hf : Differentiable ℝ f) (hA : ContDiff ℝ ∞ A)
    (hV : ContDiff ℝ ∞ V) (hr : 0 < r) (hr1 : r ≤ 1) (hz : |z| ≤ 1)
    (hu : |r*z| * A (r,r*z)^2 < 1)
    (hS : defect k f t A (r,r*z) = 0)
    (hL : deriv (fun u : ℝ => defect k f (t+u*d) (A + u • V) (r,r*z)) 0 = 0) :
    HasDerivAt (Phi (scale k) f t d r z (jet (Triangle.shape A) (r,z))
      (jet (Triangle.shape V) (r,z))) 0 0 := by
  set P := jet (Triangle.shape A) (r,z) with hP
  set Q := jet (Triangle.shape V) (r,z) with hQ
  have hB : 0 ≤ radial (scale k) r := by
    have h1 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    have h2 : 0 ≤ scale k * r := mul_nonneg hl hr.le
    unfold radial
    positivity
  have hy : P.y = √r * A (r,r*z) := rfl
  have hb : |z * P.y^2| < 1 := by
    rw [hy, mul_pow, Real.sq_sqrt hr.le, ← mul_assoc, mul_comm z r, abs_mul,
      abs_of_nonneg (sq_nonneg (A (r,r*z)))]
    exact hu
  have hm : area (radial (scale k) r) z P.y P.a P.b ≠ 0 := (area_pos hB hz hb _ _).ne'
  have hΦ : DifferentiableAt ℝ (Phi (scale k) f t d r z P Q) 0 :=
    ((op_line_diff (scale k) r z P Q) 0).sub (force_diff (scale k) hf t d r z P Q hm)
  let g : ℝ → ℝ := fun u => √r * (1 + (P.y+u*Q.y)^2)^3
  have hg : DifferentiableAt ℝ g 0 := by
    dsimp only [g]
    fun_prop
  have hg0 : ∀ u, g u ≠ 0 := fun u =>
    mul_ne_zero (Real.sqrt_pos.mpr hr).ne' (by positivity)
  have he : ∀ u, Phi (scale k) f t d r z P Q u =
      g u * defect k f (t+u*d) (A + u • V) (r,r*z) := fun u => phi_eq hA hV hr z u
  have hD : DifferentiableAt ℝ (fun u : ℝ => defect k f (t+u*d) (A + u • V) (r,r*z)) 0 := by
    have : (fun u : ℝ => defect k f (t+u*d) (A + u • V) (r,r*z)) =
        fun u => Phi (scale k) f t d r z P Q u / g u := by
      funext u
      rw [he u, mul_div_cancel_left₀ _ (hg0 u)]
    rw [this]
    exact hΦ.div hg (hg0 0)
  have hD' := hD.hasDerivAt
  rw [hL] at hD'
  have hprod := hg.hasDerivAt.mul hD'
  have h0 : defect k f (t+0*d) (A + (0:ℝ) • V) (r,r*z) = 0 := by
    rw [zero_mul, add_zero, zero_smul, add_zero]
    exact hS
  rw [h0, mul_zero, mul_zero, add_zero] at hprod
  exact hprod.congr_of_eventuallyEq (Eventually.of_forall he)

/-- The residual along the full line and along the first order line differ
by the cofactor form applied to the second order slots of `Q`. -/
theorem op_line_low (l r z : ℝ) (P Q : Jet) (u : ℝ) :
    Triangle.op l r z (line P Q u) = Triangle.op l r z (low P Q u) -
      u * (z * h (low P Q u) * (rr (radial l r) z (low P Q u) * Q.c +
        rz (radial l r) z (low P Q u) * Q.d + zz (radial l r) z (low P Q u) * Q.e)) := by
  have h1 := split l r z (line P Q u)
  have h2 := split l r z (low P Q u)
  dsimp only at h1 h2
  rw [h1, h2]
  simp only [line, low, h, rr_eq, rz_eq, zz_eq, Submission.Lib.CliffordStripPrincipal.P,
    Submission.Lib.CliffordStripPrincipal.J]
  ring

/-- The linearized driven equation with its principal part isolated: the cofactor
form of the solution applied to the second derivatives of the variation equals
the first order variation of the residual (second order slots of the solution
frozen) minus the variation of the prescribed term. -/
theorem principal (hl : 0 ≤ scale k) (hf : Differentiable ℝ f) (hA : ContDiff ℝ ∞ A)
    (hV : ContDiff ℝ ∞ V) (hr : 0 < r) (hr1 : r ≤ 1) (hz : |z| ≤ 1)
    (hu : |r*z| * A (r,r*z)^2 < 1)
    (hS : defect k f t A (r,r*z) = 0)
    (hL : deriv (fun u : ℝ => defect k f (t+u*d) (A + u • V) (r,r*z)) 0 = 0) :
    let P := jet (Triangle.shape A) (r,z)
    let Q := jet (Triangle.shape V) (r,z)
    let B := radial (scale k) r
    z * h P * (rr B z P * Q.c + rz B z P * Q.d + zz B z P * Q.e) =
      deriv (fun u => Triangle.op (scale k) r z (low P Q u)) 0 -
        deriv (force (scale k) f t d r z P Q) 0 := by
  intro P Q B
  have hs := strong hl hf hA hV hr hr1 hz hu hS hL
  have hB : 0 ≤ radial (scale k) r := by
    have h1 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    have h2 : 0 ≤ scale k * r := mul_nonneg hl hr.le
    unfold radial
    positivity
  have hy : P.y = √r * A (r,r*z) := rfl
  have hb : |z * P.y^2| < 1 := by
    rw [hy, mul_pow, Real.sq_sqrt hr.le, ← mul_assoc, mul_comm z r, abs_mul,
      abs_of_nonneg (sq_nonneg (A (r,r*z)))]
    exact hu
  have hm : area (radial (scale k) r) z P.y P.a P.b ≠ 0 := (area_pos hB hz hb _ _).ne'
  have hF := (force_diff (scale k) hf t d r z P Q hm).hasDerivAt
  have hO := ((op_low_diff (scale k) r z P Q) 0).hasDerivAt
  -- the cofactor term, as a function of `u`
  let Kf : ℝ → ℝ := fun u => z * h (low P Q u) * (rr B z (low P Q u) * Q.c +
        rz B z (low P Q u) * Q.d + zz B z (low P Q u) * Q.e)
  have hK : DifferentiableAt ℝ Kf 0 := by
    dsimp only [Kf]
    simp only [low, h, rr_eq, rz_eq, zz_eq, Submission.Lib.CliffordStripPrincipal.P,
      Submission.Lib.CliffordStripPrincipal.J]
    fun_prop
  have huK : HasDerivAt (fun u : ℝ => u * Kf u) (Kf 0) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => u) 1 0 := hasDerivAt_id' 0
    exact (h1.fun_mul hK.hasDerivAt).congr_deriv (by ring)
  have hsum : HasDerivAt (Phi (scale k) f t d r z P Q)
      (deriv (fun u => Triangle.op (scale k) r z (low P Q u)) 0 - Kf 0 -
        deriv (force (scale k) f t d r z P Q) 0) 0 := by
    refine ((hO.sub huK).sub hF).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    simp only [Phi, Pi.sub_apply]
    rw [op_line_low]
  have hk0 : Kf 0 = z * h P * (rr B z P * Q.c + rz B z P * Q.d + zz B z P * Q.e) := by
    have hl0 : low P Q 0 = P := by simp [low]
    simp only [Kf, hl0]
  have := hs.unique hsum
  rw [hk0] at this
  linarith

/-- The first variation of the area along the first order slots. -/
def areaVar (B z : ℝ) (P Q : Jet) : ℝ :=
  2 * Cylinder.source B z P.y P.a P.b * Q.y + 2*B*z^2*(1+P.y^2)^2*P.a * Q.a +
    4*z*(1+P.y^2)*(1-z^2)*(P.y+2*z*P.b) * Q.b

theorem area_hasDerivAt (B z : ℝ) (P Q : Jet) :
    HasDerivAt (fun u : ℝ => area B z (P.y+u*Q.y) (P.a+u*Q.a) (P.b+u*Q.b))
      (areaVar B z P Q) 0 := by
  have hy := affine_deriv P.y Q.y
  have ha := affine_deriv P.a Q.a
  have hb := affine_deriv P.b Q.b
  have h1 := (hy.fun_pow 2).const_add 1
  have h2 := (hy.fun_add ((hb.const_mul z).const_mul 2)).fun_pow 2
  have h3 := ((hy.fun_pow 4).const_mul (z^2)).const_sub 1
  have h4 := h1.fun_mul ((h2.const_mul (1-z^2)).fun_add h3)
  have h5 := ((h1.fun_pow 2).const_mul (B*z^2)).fun_mul (ha.fun_pow 2)
  have h6 := h4.fun_add h5
  refine (h6.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  · simp only [areaVar, Cylinder.source, zero_mul, add_zero, Nat.cast_ofNat]
    norm_num
    ring
  · simp only [area]
    ring

/-- The variation of the prescribed term. -/
theorem force_deriv (l : ℝ) (hf : Differentiable ℝ f) (t d r z : ℝ) (P Q : Jet)
    (hm : area (radial l r) z P.y P.a P.b ≠ 0) :
    let s := √(area (radial l r) z P.y P.a P.b)
    let y : ℝ × ℝ := (r, √r * z * P.y)
    HasDerivAt (force l f t d r z P Q)
      (d * √r * f y * s^3 + t * √r * (√r * z * Q.y * dt f y) * s^3 +
        t * √r * f y * (3 * s^2 * (areaVar (radial l r) z P Q / (2*s)))) 0 := by
  intro s y
  have hc : HasDerivAt (fun u : ℝ => ((r, √r * z * (P.y+u*Q.y)) : ℝ × ℝ))
      ((0, √r * z * Q.y) : ℝ × ℝ) 0 := by
    have h2 : HasDerivAt (fun u : ℝ => √r * z * (P.y+u*Q.y)) (√r * z * Q.y) 0 :=
      (affine_deriv P.y Q.y).const_mul (√r * z)
    exact (hasDerivAt_const (0:ℝ) r).prodMk h2
  have hy0 : ((r, √r * z * (P.y+0*Q.y)) : ℝ × ℝ) = y := by
    rw [zero_mul, add_zero]
  have h1 : HasDerivAt (fun u : ℝ => f (r, √r * z * (P.y+u*Q.y)))
      (√r * z * Q.y * dt f y) 0 := by
    have hfd : HasFDerivAt f (fderiv ℝ f y) ((r, √r * z * (P.y+0*Q.y)) : ℝ × ℝ) := by
      rw [hy0]
      exact (hf y).hasFDerivAt
    have := hfd.comp_hasDerivAt (0:ℝ) hc
    have he : fderiv ℝ f y ((0, √r * z * Q.y) : ℝ × ℝ) = √r * z * Q.y * dt f y := by
      have : ((0, √r * z * Q.y) : ℝ × ℝ) = (√r * z * Q.y) • ((0,1) : ℝ × ℝ) := by
        rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul]
      rfl
    rw [he] at this
    exact this
  have h2 := area_hasDerivAt (radial l r) z P Q
  have hm0 : area (radial l r) z (P.y+0*Q.y) (P.a+0*Q.a) (P.b+0*Q.b) ≠ 0 := by
    rw [zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
    exact hm
  have h3 := h2.sqrt hm0
  have h4 : HasDerivAt (fun u : ℝ => (t+u*d) * √r) (d * √r) 0 :=
    (affine_deriv t d).mul_const (√r)
  have h5 := (h4.mul h1).mul (h3.pow 3)
  refine (h5.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  · simp only [zero_mul, add_zero, Pi.mul_apply, Pi.pow_apply, s, y]
    ring
  · simp only [force, Pi.mul_apply, Pi.pow_apply]

/-- At the outer face the radial diffusion vanishes. What remains of the linearized
equation gives the radial slot `Q.a` of the variation from its angular slots, the
first variation of the purely angular residual and the prescribed term. -/
theorem rim (hl : 0 ≤ scale k) (hf : Differentiable ℝ f) (hA : ContDiff ℝ ∞ A)
    (hV : ContDiff ℝ ∞ V) (hz : |z| ≤ 1) (hu : |1*z| * A (1,1*z)^2 < 1)
    (hS : defect k f t A (1,1*z) = 0)
    (hL : deriv (fun u : ℝ => defect k f (t+u*d) (A + u • V) (1,1*z)) 0 = 0) :
    let P := jet (Triangle.shape A) (1,z)
    let Q := jet (Triangle.shape V) (1,z)
    let l := scale k
    2*(1+l)*z*h P*Submission.Lib.CliffordStripPrincipal.M 0 z P*Q.a =
      z*h P*zz 0 z P*Q.e
        - deriv (fun u : ℝ => Triangle.op l 1 z ⟨P.y+u*Q.y,0,P.b+u*Q.b,0,0,P.e⟩) 0
        - 2*(1+l)*z*P.a*deriv (fun u : ℝ => h (low P Q u) *
            Submission.Lib.CliffordStripPrincipal.M 0 z (low P Q u)) 0
        + deriv (force l f t d 1 z P Q) 0 := by
  intro P Q l
  have hp := principal hl hf hA hV (r := 1) (z := z) one_pos le_rfl hz hu hS hL
  dsimp only at hp
  have hB : radial (scale k) 1 = 0 := by
    simp [radial]
  rw [hB] at hp
  have hrr : rr 0 z P = 0 := by rw [rr_eq]; ring
  have hrz : rz 0 z P = 0 := by rw [rz_eq]; ring
  rw [hrr, hrz] at hp
  -- the two pieces of the residual at the outer face
  let Ang : ℝ → ℝ := fun u => Triangle.op l 1 z ⟨P.y+u*Q.y,0,P.b+u*Q.b,0,0,P.e⟩
  let G : ℝ → ℝ := fun u => h (low P Q u) * Submission.Lib.CliffordStripPrincipal.M 0 z (low P Q u)
  have hAng : DifferentiableAt ℝ Ang 0 := by
    dsimp only [Ang]
    simp only [Triangle.op, Cylinder.strip, Cylinder.latitude, Cylinder.block, Cylinder.prod,
      Cylinder.tAxis, Cylinder.rAxis, Cylinder.pair, Cylinder.lower, Cylinder.lengthSq]
    fun_prop
  have hG : DifferentiableAt ℝ G 0 := by
    dsimp only [G]
    simp only [low, h, Submission.Lib.CliffordStripPrincipal.M, area]
    fun_prop
  have hlin : HasDerivAt (fun u : ℝ => P.a + u*Q.a) Q.a 0 := affine_deriv P.a Q.a
  have hsum : HasDerivAt (fun u : ℝ => Triangle.op l 1 z (low P Q u))
      (deriv Ang 0 + 2*(1+l)*z*(deriv G 0 * (P.a+0*Q.a) + G 0 * Q.a)) 0 := by
    have h1 := (hG.hasDerivAt.mul hlin).const_mul (2*(1+l)*z)
    refine (hAng.hasDerivAt.add h1).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    have e := Submission.Lib.CliffordStripPrincipal.rim l z (low P Q u)
    simp only [Pi.add_apply, Pi.mul_apply, Ang, G]
    rw [e]
    simp only [low]
    ring
  have hG0 : G 0 = h P * Submission.Lib.CliffordStripPrincipal.M 0 z P := by
    have hl0 : low P Q 0 = P := by simp [low]
    simp only [G, hl0]
  rw [hsum.deriv, hG0] at hp
  simp only [zero_mul, add_zero, zero_add] at hp
  linarith

open Submission.Lib.CliffordStripTrials (domain Margins)

theorem allowance_nonneg (j : ℕ) : 0 ≤ allowance j := by
  delta allowance
  positivity

/-- Points of the closed strip land in the triangle. -/
theorem strip_mem {r z : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hz : |z| ≤ 1) :
    (r,r*z) ∈ domain := by
  refine ⟨?_, hr1⟩
  change |r*z| ≤ r
  rw [abs_mul, abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le hz

/-- The margins and the bounds through order three of every amplitude on the path. -/
theorem room_of_near {a : Function2} (R : Reference k a f)
    (ht : t ∈ Ioc (0:ℝ) 1) (hA : Amplitude A) (hn : Near a A (1-t)) :
    Margins (1/100) A ∧ Bound A (10^9) :=
  R.room A hA (fun j hj p hp => (hn j hj p hp).trans
    (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (allowance_nonneg j)))

/-- The pointwise linearized equation in the setting of a reference, for any
velocity `d` and any index with nonnegative scale. -/
theorem linearized_principal (hl : 0 ≤ scale k) {a : Function2}
    (R : Reference k a f) (ht : t ∈ Ioc (0:ℝ) 1) (hA : Amplitude A)
    (hn : Near a A (1-t)) (hs : Solves k f t A) (hv : Linearized k f t A V d)
    (hr : 0 < r) (hr1 : r ≤ 1) (hz : |z| ≤ 1) :
    let P := jet (Triangle.shape A) (r,z)
    let Q := jet (Triangle.shape V) (r,z)
    let B := radial (scale k) r
    z * h P * (rr B z P * Q.c + rz B z P * Q.d + zz B z P * Q.e) =
      deriv (fun u => Triangle.op (scale k) r z (low P Q u)) 0 -
        deriv (force (scale k) f t d r z P Q) 0 := by
  have hp := strip_mem hr hr1 hz
  have hm := (room_of_near R ht hA hn).1
  have hu : |r*z| * A (r,r*z)^2 < 1 :=
    lt_of_le_of_lt (hm.upper (r,r*z) hp) (by norm_num)
  exact principal hl (R.smooth.differentiable (by simp)) hA.1 hv.1.1 hr hr1 hz hu
    (hs (r,r*z) hp) (hv.2 (r,r*z) hp)

/-- The relation at the outer face in the setting of a reference. -/
theorem linearized_rim (hl : 0 ≤ scale k) {a : Function2}
    (R : Reference k a f) (ht : t ∈ Ioc (0:ℝ) 1) (hA : Amplitude A)
    (hn : Near a A (1-t)) (hs : Solves k f t A) (hv : Linearized k f t A V d)
    (hz : |z| ≤ 1) :
    let P := jet (Triangle.shape A) (1,z)
    let Q := jet (Triangle.shape V) (1,z)
    let l := scale k
    2*(1+l)*z*h P*Submission.Lib.CliffordStripPrincipal.M 0 z P*Q.a =
      z*h P*zz 0 z P*Q.e
        - deriv (fun u : ℝ => Triangle.op l 1 z ⟨P.y+u*Q.y,0,P.b+u*Q.b,0,0,P.e⟩) 0
        - 2*(1+l)*z*P.a*deriv (fun u : ℝ => h (low P Q u) *
            Submission.Lib.CliffordStripPrincipal.M 0 z (low P Q u)) 0
        + deriv (force l f t d 1 z P Q) 0 := by
  have hp := strip_mem (r := 1) (z := z) one_pos le_rfl hz
  have hm := (room_of_near R ht hA hn).1
  have hu : |1*z| * A (1,1*z)^2 < 1 :=
    lt_of_le_of_lt (hm.upper (1,1*z) hp) (by norm_num)
  exact rim hl (R.smooth.differentiable (by simp)) hA.1 hv.1.1 hz hu
    (hs (1,1*z) hp) (hv.2 (1,1*z) hp)

end Submission.Lib.CliffordStripVariation
