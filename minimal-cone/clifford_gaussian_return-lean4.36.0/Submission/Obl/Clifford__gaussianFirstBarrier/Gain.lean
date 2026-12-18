import Submission.Obl.Clifford__gaussianFirstBarrier.Cross

/-! ## The differential inequality is strict throughout a checked row -/
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open scoped N
open N (dec)

theorem N.floor_le {a b : N} {x y : ℝ} (h : a.real ≤ x) (k : b.real ≤ y) :
    (a.floor b).real ≤ x*y :=
  (a.real_floor b).trans (mul_le_mul h k b.nn (a.nn.trans h))

theorem four : (4:N).real = 4 := (N.num 4).trans (by norm_num)
theorem quarter : (dec 25 2).real = 0.25 := by norm_num [N.real,dec,N.scale]
theorem threeQuarters : (dec 75 2).real = 0.75 := by norm_num [N.real,dec,N.scale]

namespace Fit
variable {z : Row} {a : Data} (h : Fit z a)
include h

theorem force :
    (0.05+6.4*form a.r a.q a.after 1 1 1)/|a.e| ≤ ((dec 5 2+dec 64 1*z.Z)/z.m).real := by
  have h₁ : (dec 5 2).Has 0.05 := by norm_num [N.Has,N.real,dec,N.scale]
  have h₂ : (dec 64 1).Has 6.4 := by norm_num [N.Has,N.real,dec,N.scale]
  exact ((h₁.add (h₂.mul h.Z)).div h.mass h.mp).upper

theorem base : z.C₀.real < 4*z.X₀.real*z.κ₀.real + 0.25*z.S.real*z.slack.real := by
  have hh : z.C₀.val < z.gain.val := h.ok.2.2.2.2.2.2.2.2.2.2
  apply (N.strict hh).trans_le
  rw [Row.gain,N.real_add]
  exact add_le_add (N.floor_le (N.floor_le four.le le_rfl) le_rfl)
    (N.floor_le (N.floor_le quarter.le le_rfl) le_rfl)

theorem linear : z.C₁.real ≤ 0.75*z.S.real := by
  have hh : z.C₁.val ≤ ((dec 75 2).floor z.S).val := h.ok.2.2.2.2.2.2.2.2.2.1
  exact (N.mono hh).trans (N.floor_le threeQuarters.le le_rfl)

theorem size : z.S.real ≤ 4*0.0199*(1-a.r)^2*z.μ.real*|a.e| := by
  have hy := (y₀ z).trans (mul_le_mul_of_nonneg_left h.w₂ (by norm_num))
  rw [mul_assoc 4 0.0199]
  exact N.floor_le (N.floor_le (N.floor_le four.le hy) le_rfl) h.mass

set_option maxHeartbeats 400000 in
theorem cost :
    a.error + (0.05+6.4*form a.r a.q a.after 1 1 1)/|a.e| ≤
    z.C₀.real + Cartesian.x a.r a.q*z.C₁.real + Cartesian.y a.r a.q*(z.S.real/2)*a.b^2 -
      4*z.X₀.real*z.κ₀.real := by
  have hs := add_le_add (add_le_add (add_le_add h.L.upper h.second) h.drift) h.force
  unfold Data.error
  apply hs.trans
  simp only [Row.C₀,Row.C₁,N.real_add]
  exact le_of_eq (by ring)

omit h in
theorem combine {x y b s c d u v w t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < s)
    (hc : c < u + 0.25*s*v) (hd : d ≤ 0.75*s) (hv : v ≤ x+y*b^2) (hw : s ≤ w)
    (ht : t ≤ c+x*d+y*(s/2)*b^2-u) : t < w*(x+y*b^2) := by
  have hh := mul_le_mul_of_nonneg_left hv hs.le
  have hl := mul_le_mul_of_nonneg_left hd hx
  have hn := mul_nonneg hs.le (mul_nonneg hy (sq_nonneg b))
  apply ht.trans_lt
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hw (by positivity))
  linarith only [hc,hh,hl,hn]

attribute [local irreducible] Data.error Data.result
theorem strict :
    a.error + (0.05+6.4*form a.r a.q a.after 1 1 1)/|a.e| <
    4*0.0199*(1-a.r)^2*z.μ.real*|a.e| *(Cartesian.x a.r a.q+Cartesian.y a.r a.q*a.b^2) :=
  combine (halves h.dom).1 (halves h.dom).2.1 h.Spos h.base h.linear h.slack h.size h.cost

omit h in
theorem negate {e r σ m f l a b x y p : ℝ} (hs : σ*e = |e|) (hf : σ*f ≤ 0.05)
    (he : 0 ≤ σ*e*a + σ*f + σ*l)
    (hl : σ*l ≤ 6.4*p - m*4*0.0199*(1-r)^2*(x*e^2+y*(e*b)^2)) (hα : 0 < |e|)
    (ha : a+(0.05+6.4*p)/|e| < 4*0.0199*(1-r)^2*m*|e| *(x+y*b^2)) : False := by
  have hh := mul_lt_mul_of_pos_right ha hα
  rw [add_mul,div_mul_cancel₀ _ hα.ne',mul_right_comm _ (x+y*b^2),mul_assoc _ |e| |e|,
    ← sq |e|,sq_abs] at hh
  rw [hs] at he
  linarith only [he,hf,hl,hh]

theorem impossible {l F σ : ℝ} (hs : σ*a.e = |a.e|) (hf : σ*F ≤ 0.05)
    (he : 0 ≤ σ*a.e*a.error + σ*F + σ*l)
    (hl : σ*l ≤ 6.4*form a.r a.q a.after 1 1 1 -
      z.μ.real*4*0.0199*(1-a.r)^2*(Cartesian.x a.r a.q*a.e^2+Cartesian.y a.r a.q*(a.e*a.b)^2)) :
    False :=
  negate hs hf he hl (h.mp.trans_le h.mass) h.strict

end Fit
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
