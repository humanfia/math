import Submission.Lib.CliffordGraph
import Submission.Lib.CliffordElliptic

/-! # The principal symbol of the graph residual in the plane of (q,y)

The residual of `CliffordGraph` is affine in the second derivatives of the
graph. Its coefficients form a positive definite matrix exactly where both
blocks are nonzero and the time coordinate is positive. -/
open Submission.Lib.CliffordAngular.Angular Submission.Lib.CliffordElliptic
open Set
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordInteriorJets

abbrev Pl := ℝ × ℝ

/-- The angular value on a jet whose level is the value of the graph. -/
def val (v a b c d e r t : ℝ) : ℝ := value 0 ⟨v,a,b,c,d,e⟩ r t v
def kc (v a b r t : ℝ) : ℝ := val v a b 1 0 0 r t - val v a b 0 0 0 r t
def kd (v a b r t : ℝ) : ℝ := val v a b 0 1 0 r t - val v a b 0 0 0 r t
def ke (v a b r t : ℝ) : ℝ := val v a b 0 0 1 r t - val v a b 0 0 0 r t
def mm (v a b r t : ℝ) : ℝ := speed ⟨v,a,b,0,0,0⟩ r t v
def NN (v a b r t : ℝ) : ℝ := square r t v (mm v a b r t) b
def cc (v a b r t : ℝ) : ℝ := axial r t v (mm v a b r t) b

theorem val_split (v a b c d e r t : ℝ) :
    val v a b c d e r t = val v a b 0 0 0 r t + c * kc v a b r t + d * kd v a b r t
      + e * ke v a b r t := by
  delta kc kd ke
  delta val
  delta value
  delta speed
  delta drift square axial laplace quadratic difference
  dsimp only
  ring

theorem sos (v a b r t X Y : ℝ) :
    r^2 * (r - t^2) * (kc v a b r t * X^2 + 2 * kd v a b r t * X * Y + ke v a b r t * Y^2) =
      (((r-t^2)*b + 2*t*v) * (1-r) * (2*r*X + t*Y) - cc v a b r t * (r-t^2) * Y)^2 +
        4 * r * ((r-t^2)^2 - v^2) * ((1-r)^2 * (2*r*X + t*Y)^2 + (r-t^2) * Y^2) := by
  delta kc kd ke cc
  delta val mm
  delta value
  delta speed
  delta drift square axial laplace quadratic difference
  dsimp only
  ring

/-- Positivity of the form at an interior state. -/
theorem form_pos {v a b r t X Y : ℝ} (hq : |v| < r - t^2) (hr : r < 1)
    (hn : X ≠ 0 ∨ Y ≠ 0) :
    0 < kc v a b r t * X^2 + 2 * kd v a b r t * X * Y + ke v a b r t * Y^2 := by
  have hq0 : 0 < r - t^2 := (abs_nonneg v).trans_lt hq
  have hr0 : 0 < r := by nlinarith [sq_nonneg t]
  have hD : 0 < (r-t^2)^2 - v^2 := by
    have := abs_lt.mp hq
    nlinarith
  have hs : 0 < (1-r)^2 := by have : 0 < 1 - r := by linarith
                              positivity
  have hpos : 0 < (1-r)^2 * (2*r*X + t*Y)^2 + (r-t^2) * Y^2 := by
    by_cases hY : Y = 0
    · have hX : X ≠ 0 := hn.resolve_right (not_not.mpr hY)
      subst hY
      have : 0 < (2*r*X)^2 := by positivity
      simpa using mul_pos hs this
    · have : 0 < (r-t^2) * Y^2 := mul_pos hq0 (by positivity)
      nlinarith [mul_nonneg hs.le (sq_nonneg (2*r*X + t*Y))]
  have h := sos v a b r t X Y
  have hR : 0 < r^2 * (r - t^2) * (kc v a b r t * X^2 + 2 * kd v a b r t * X * Y
      + ke v a b r t * Y^2) := by
    rw [h]
    have h1 : 0 < 4 * r * ((r-t^2)^2 - v^2) * ((1-r)^2 * (2*r*X + t*Y)^2 + (r-t^2) * Y^2) := by
      positivity
    nlinarith [sq_nonneg (((r-t^2)*b + 2*t*v) * (1-r) * (2*r*X + t*Y) - cc v a b r t * (r-t^2) * Y)]
  have hp : 0 < r^2 * (r - t^2) := by positivity
  exact (pos_iff_pos_of_mul_pos hR).mp hp

/-- The squared gradient is positive at an interior state. -/
theorem NN_pos {v a b r t : ℝ} (hq : |v| < r - t^2) : 0 < NN v a b r t := by
  have hq0 : 0 < r - t^2 := (abs_nonneg v).trans_lt hq
  have hr0 : 0 < r := by nlinarith [sq_nonneg t]
  have hD : 0 < (r-t^2)^2 - v^2 := by
    have := abs_lt.mp hq
    nlinarith
  have h1 := det_gram r t v (mm v a b r t) b
  have h2 := gram_split r t v b
  have hg : 0 < gram b r t v := by
    have : 0 < (r-t^2) * gram b r t v := by
      rw [h2]
      nlinarith [sq_nonneg ((r-t^2)*b + 2*t*v), mul_pos hr0 hD]
    exact (pos_iff_pos_of_mul_pos this).mp hq0
  have : 0 < r * NN v a b r t := by
    unfold NN
    nlinarith [sq_nonneg (axial r t v (mm v a b r t) b)]
  exact (pos_iff_pos_of_mul_pos this).mp hr0

/-- Evaluate a Hessian on two fixed vectors. -/
def ev (a b : Pl) : Symb Pl :=
  (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (Dual Pl) a)

theorem ev_apply (a b : Pl) (B : Hess Pl) : ev a b B = B a b := rfl

def symb (x y z : ℝ) : Symb Pl :=
  x • ev (1,0) (1,0) + y • (ev (1,0) (0,1) + ev (0,1) (1,0)) + z • ev (0,1) (0,1)

theorem symb_apply (x y z : ℝ) (B : Hess Pl) :
    symb x y z B = x * B (1,0) (1,0) + y * (B (1,0) (0,1) + B (0,1) (1,0)) + z * B (0,1) (0,1) := by
  simp only [symb, add_apply, smul_apply, ev_apply, smul_eq_mul]

theorem dual_apply (z : Dual Pl) (p : Pl) : z p = p.1 * z (1,0) + p.2 * z (0,1) := by
  have h : p = p.1 • ((1:ℝ),(0:ℝ)) + p.2 • ((0:ℝ),(1:ℝ)) := by
    ext <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul]

theorem symb_ell {x y z : ℝ}
    (h : ∀ X Y : ℝ, (X ≠ 0 ∨ Y ≠ 0) → 0 < x * X^2 + 2 * y * X * Y + z * Y^2) :
    Ell (symb x y z) := by
  have hx : 0 < x := by simpa using h 1 0 (Or.inl one_ne_zero)
  have hd : 0 < x * z - y^2 := by
    have h' := h (-y) x (Or.inr hx.ne')
    have : x * (-y)^2 + 2 * y * (-y) * x + z * x^2 = x * (x * z - y^2) := by ring
    rw [this] at h'
    exact (pos_iff_pos_of_mul_pos h').mp hx
  refine ⟨fun B hB => ?_, fun w hw => ?_⟩
  · have h1 := hB ((1:ℝ), y/x)
    have h2 := hB ((0:ℝ), (1:ℝ))
    have e : ((1:ℝ), y/x) = ((1:ℝ),(0:ℝ)) + (y/x) • ((0:ℝ),(1:ℝ)) := by ext <;> simp
    have e2 : B (1, y/x) (1, y/x) = B (1,0) (1,0) + y/x * (B (1,0) (0,1) + B (0,1) (1,0))
        + (y/x)^2 * B (0,1) (0,1) := by
      rw [e]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [e2] at h1
    rw [symb_apply]
    have key : x * B (1,0) (1,0) + y * (B (1,0) (0,1) + B (0,1) (1,0)) + z * B (0,1) (0,1) =
        x * (B (1,0) (1,0) + y/x * (B (1,0) (0,1) + B (0,1) (1,0))
        + (y/x)^2 * B (0,1) (0,1)) + (x*z - y^2)/x * B (0,1) (0,1) := by
      field_simp
      ring
    rw [key]
    have h3 := mul_nonpos_of_nonneg_of_nonpos hx.le h1
    have h4 : (x*z - y^2)/x * B (0,1) (0,1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_pos hd hx).le h2
    linarith
  · have hne : w (1,0) ≠ 0 ∨ w (0,1) ≠ 0 := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      apply hw
      refine ContinuousLinearMap.ext fun p => ?_
      rw [dual_apply, hc.1, hc.2]
      simp
    have := h (w (1,0)) (w (0,1)) hne
    rw [symb_apply]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    nlinarith

end Submission.Lib.CliffordInteriorJets
