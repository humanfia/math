import Submission.Obl.Mazur__five_division_eigenline
import Submission.Obl.Mazur__level_twentyFive_quintic
namespace Submission.Obl.Mazur__exclude_odd_composite_orders
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Submission.Lib.TateNormalForm
/-- Eliminate the ordinate after scaling the coordinates by powers of the fifth root. -/
private theorem quintic_contradiction {h x y : ℚ} (hh : h ≠ 0) (hx : x ≠ 0)
    (hdisc : h^10 - 11*h^5 - 1 ≠ 0)
    (he : y^2 + (1-h^5)*x*y - h^5*y = x^3 - h^5*x^2)
    (hline : h*((h^2-h+1)*x - h^5)*y = x*((x-h^4)*(x-h^5) - h^7*x)) : False := by
  let z := x / h^4
  have hz : z ≠ 0 := div_ne_zero hx (pow_ne_zero 4 hh)
  have hx' : h^4*z = x := by dsimp only [z]; field_simp
  let w := y / (h^7*z)
  have hy' : h^7*z*w = y := by dsimp only [w]; field_simp
  rw [← hx', ← hy'] at he hline
  let n := z^2 - (h^3+h+1)*z + h
  let d := (h^2-h+1)*z - h
  have hl : d*w = n := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 12 hh) hz)
    dsimp only [d, n]
    linear_combination hline
  have hc : h^3*z*w^2 + ((1-h^5)*z-h)*w = h*z*(z-h) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 11 hh) hz)
    linear_combination he
  apply Submission.Mazur.level_twentyFive_quintic h z n d hh hdisc rfl rfl
  rw [← hl]
  linear_combination d^2 * hc
/-- Normalize at the order-five point and apply the two level-25 inputs to its fifth preimage. -/
theorem order_ne_twentyFive (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point) :
    addOrderOf P ≠ 25 := by
  intro hP
  let Q := 5 • P
  have hQ : addOrderOf Q = 5 := by
    dsimp only [Q]
    rw [addOrderOf_nsmul' P (by decide : 5 ≠ 0), hP]
    decide
  have hn {k : ℕ} (hpos : 0 < k) (hlt : k < 5) : k • Q ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt hpos hlt (hQ ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
  obtain ⟨t,c,ht,hell,e,he⟩ := exists_tate_normal_form E Q
    (by simpa using hn (by decide : 0 < 1) (by decide))
    (hn (by decide) (by decide)) (hn (by decide) (by decide))
  have hS : addOrderOf (tatePoint t c ht) = 5 := (e.addOrderOf_eq _).symm.trans (he ▸ hQ)
  have htc := tate_odd_order_equation (k := 0) ht hS
  change t^3 = t*(t*c) at htc
  have hcoeff : t = c := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination htc
  subst c
  let A := e.symm (-P)
  have ho : addOrderOf A = 25 := (e.symm.addOrderOf_eq _).trans (by simpa using hP)
  have hf : 5 • A = -(tatePoint t t ht) := by
    apply e.injective
    simp [A, he, Q]
  rcases hA : A with _ | ⟨x,y,hxy⟩
  · rw [hA] at ho
    norm_num [← zero_def] at ho
  · rw [hA] at ho hf
    have hx : x ≠ 0 := by
      intro hz
      rcases (X_eq_iff (h₁ := hxy) (h₂ := tate_nonsingular t t ht)).mp hz with heq | heq
      · rw [heq] at ho
        exact (by decide : 25 ≠ 5) (ho.symm.trans hS)
      · rw [heq, addOrderOf_neg] at ho
        exact (by decide : 25 ≠ 5) (ho.symm.trans hS)
    obtain ⟨h,hroot,hline⟩ := Submission.Mazur.five_division_eigenline ℚ t ht x y hxy hf
    subst t
    have hh : h ≠ 0 := fun h0 => ht (by rw [h0]; norm_num)
    have hdisc : h^10 - 11*h^5 - 1 ≠ 0 := by
      have hnΔ := (tateCurve (h^5) (h^5)).isUnit_Δ.ne_zero
      rw [tate_discriminant] at hnΔ
      intro hd
      apply hnΔ
      linear_combination h^25 * hd
    apply quintic_contradiction hh hx hdisc _ hline
    have hcurve := ((tateCurve (h^5) (h^5)).toAffine.equation_iff x y).mp hxy.1
    change y^2 + (1-h^5)*x*y + -(h^5)*y = x^3 + -(h^5)*x^2 + 0*x + 0 at hcurve
    linear_combination hcurve
end Submission.Obl.Mazur__exclude_odd_composite_orders
