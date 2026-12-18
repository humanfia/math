import Submission.Obl.Clifford__gaussianFirstBarrier.Drift

/-! ## Absorption of the mixed derivative in the quadratic test -/
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open scoped N

theorem N.floor_two (b : N) : ((2:N).floor b).real = 2*b.real := by
  have h : (2*N.scale)*b.val/N.scale = 2*b.val := by
    rw [mul_right_comm,Nat.mul_div_cancel _ (by decide : 0 < N.scale)]
  change ((↑((2*N.scale)*b.val/N.scale:ℕ):ℝ)/N.scale) = _
  rw [h,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
  rfl

theorem spread {x y p q : ℝ} {u v w : N} (hx : u.Has x) (hy : v.Has y)
    (hp : w.Has p) (hq : w.Has q) : ((u+v)*w).Has (x*p+y*q) := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  apply le_trans _ (N.real_mul (u+v) w)
  rw [N.real_add,add_mul]
  exact add_le_add (mul_le_mul hx hp (abs_nonneg _) u.nn) (mul_le_mul hy hq (abs_nonneg _) v.nn)

theorem mixed {y t b : ℝ} {H S T : N} (hy : 0 ≤ y) (h : H.Has y)
    (ht : T.Has t) (hs : 0 < S.real) :
    y*t*b ≤ (H*(T*T)/N.floor 2 S).real+y*(S.real/2)*b^2 := by
  have h₂ : 0 < (N.floor 2 S).real := by rw [N.floor_two]; positivity
  have hj := (h.mul (ht.mul ht)).div (N.floor_two S).le h₂
  apply le_trans _ (add_le_add_left hj.upper _)
  field_simp
  linarith only [mul_nonneg hy (sq_nonneg (t-S.real*b))]

namespace Fit
variable {z : Row} {a : Data} (h : Fit z a)
include h

theorem du : (z.κ+(z.d+z.tilt)).Has a.du := by
  rw [Data.du,add_sub_assoc]
  exact h.k.add (h.d.sub h.tilt)
theorem dv : (z.κ*z.b+(z.d+z.tilt)).Has a.dv := by
  rw [Data.dv,add_assoc]
  exact (h.k.mul h.b).add (h.d.add h.tilt)

theorem T₁ :
    z.T₁.Has (4*(a.result.X.slope-a.g*a.result.X.finish)*a.du +
      8*Cartesian.y a.r a.q*(a.result.B.slope-a.g*a.result.B.finish)*a.dv) :=
  (((N.numeral 4).mul ((h.output.X.slope h.e h.k).sub (h.g.mul (h.output.X.finish h.e)))).mul
    h.du).add ((((N.numeral 8).mul h.y).mul
      ((h.output.B.slope h.e h.k).sub (h.g.mul (h.output.B.finish h.e)))).mul h.dv)

theorem T₂ : z.T₂.Has (8*a.result.B.finish*a.k) :=
  ((N.numeral 8).mul (h.output.B.finish h.e)).mul h.k

theorem crossed :
    ((4*z.result.X.finish+8*z.hi*z.result.B.finish)*(z.d+z.tilt)).Has
      (4*a.result.X.finish*(a.d-a.tilt)+8*Cartesian.y a.r a.q*a.result.B.finish*(a.d+a.tilt)) :=
  spread ((N.numeral 4).mul (h.output.X.finish h.e))
    (((N.numeral 8).mul h.y).mul (h.output.B.finish h.e)) (h.d.sub h.tilt) (h.d.add h.tilt)

theorem first :
    4*a.result.X.finish*a.k ≤ -(4*z.X₀.real*z.κ₀.real) := by
  have hx := h.small
  rw [← a.x_finish h.angle] at hx
  have hk := h.neg
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 4))
    hk z.κ₀.nn (mul_nonneg (by norm_num) (z.X₀.nn.trans hx))
  linarith only [hh]

set_option maxHeartbeats 400000 in
theorem second :
    a.secondCost ≤ -(4*z.X₀.real*z.κ₀.real) +
      ((4*z.result.X.finish+8*z.hi*z.result.B.finish)*(z.d+z.tilt)).real +
      Cartesian.x a.r a.q*z.T₁.real + (z.hi*(z.T₂*z.T₂)/N.floor 2 z.S).real +
      Cartesian.y a.r a.q*(z.S.real/2)*a.b^2 := by
  obtain ⟨hx,hy,_⟩ := halves h.dom
  have h₁ := mul_le_mul_of_nonneg_left h.T₁.upper hx
  have h₂ := mixed (b := a.b) hy h.y h.T₂ h.Spos
  have h₃ := add_le_add (add_le_add (add_le_add h.first h.crossed.upper) h₁) h₂
  rw [add_assoc _ _ (Cartesian.y a.r a.q*(z.S.real/2)*a.b^2)]
  apply le_trans _ h₃
  unfold Data.secondCost Data.du Data.dv
  exact le_of_eq (by ring)

end Fit
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
