import Mathlib
namespace Submission.Obl.Mazur__conductor_thirtyfive_quotient_points
/-- The three-isogeny with kernel at abscissa −7/3 maps the level-35 elliptic
quotient to the model of discriminant −35. -/
theorem conductor35_image {x y : ℚ} (hx : x ≠ 0) (he : y^2+(4*x+7)*y=x^3) :
    ∃ u v : ℚ, u ≠ 0 ∧ v^2+v=u^3+u^2-u := by
  have hd : 3*x+7 ≠ 0 := by
    intro h
    rw [show x = -7/3 by linarith] at he
    nlinarith [sq_nonneg (6*y-7)]
  let u := x*(x^2+3*x+21)/(3*x+7)^2
  let h := x^3+7*x^2-7*x+49
  let v := (y+2*x+7/2)*h/(3*x+7)^3-1/2
  refine ⟨u,v,div_ne_zero (mul_ne_zero hx (by nlinarith [sq_nonneg (2*x+3)])) (pow_ne_zero 2 hd),?_⟩
  dsimp only [u,v]
  have hd' : x*3+7 ≠ 0 := by simpa only [mul_comm x 3] using hd
  field_simp [hd,hd']
  dsimp only [h]
  linear_combination 4*(x^3+7*x^2-7*x+49)^2*he
end Submission.Obl.Mazur__conductor_thirtyfive_quotient_points
