import Submission.Lib.TateNormalForm
namespace Submission.Obl.Mazur__exclude_odd_composite_orders
open Submission.Lib.TateNormalForm
/-- The parameters of the Tate normal form for a point of order nine. -/
theorem tate_nine_parameters {b c : ℚ} {hb : b ≠ 0}
    (ho : addOrderOf (tatePoint b c hb) = 9) :
    ∃ d : ℚ, d ≠ 0 ∧ d ≠ 1 ∧ c = d^2*(d-1) ∧ b = c*(d^2-d+1) := by
  have h₃ : tateCoords b c 1 = (c,b-c) := by
    simp [tateCoords, tateStep, field, hb]
  have hc := tateCoords_x_ne_zero hb 1 (by omega : 1+3 < addOrderOf (tatePoint b c hb))
  rw [h₃] at hc
  change c ≠ 0 at hc
  let r := b/c
  have hr : r ≠ 0 := div_ne_zero hb hc
  have hb' : b = r*c := (div_mul_cancel₀ b hc).symm
  have h₄ : tateCoords b c 2 = (r*(r-1), b-(r-c)*(r*(r-1))) := by
    rw [show 2 = 1 + 1 by decide, tateCoords, h₃, tateStep]
    rw [hb']
    congr 1 <;> field_simp [hc]; ring
  have hs := tateCoords_x_ne_zero hb 2 (by omega : 2+3 < addOrderOf (tatePoint b c hb))
  rw [h₄] at hs
  have hs' : r-1 ≠ 0 := right_ne_zero_of_mul hs
  have he := tate_odd_order_equation (k := 2) hb ho
  dsimp only at he
  rw [h₄] at he
  change (r*(r-1))^3 = b*(b-(r-c)*(r*(r-1))) at he
  rw [hb'] at he
  have he' : (r-1)^3 = c*(c-(r-1)) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hr)
    linear_combination he
  let d := c/(r-1)
  have hcd : d*(r-1) = c := div_mul_cancel₀ c hs'
  have hrd : r-1 = d*(d-1) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hs')
    rw [← hcd] at he'
    linear_combination he'
  have hd₀ : d ≠ 0 := div_ne_zero hc hs'
  have hd₁ : d ≠ 1 := by
    intro h
    exact hs' (by simpa [h] using hrd)
  refine ⟨d,hd₀,hd₁,?_,?_⟩
  · linear_combination -hcd + d*hrd
  · linear_combination hb' + c*hrd
end Submission.Obl.Mazur__exclude_odd_composite_orders
