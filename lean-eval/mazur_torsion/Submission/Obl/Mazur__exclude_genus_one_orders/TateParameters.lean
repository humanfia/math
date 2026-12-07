import Submission.Lib.TateNormalForm
namespace Submission.Obl.Mazur__exclude_genus_one_orders
open Submission.Lib.TateNormalForm
private lemma tate_three {b c : ℚ} (hb : b ≠ 0) :
    tateCoords b c 1 = (c, b-c) := by
  simp only [tateCoords, tateStep, Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp
    ring
private lemma tate_four {r c : ℚ} (hc : c ≠ 0) (hr : r ≠ 0) :
    tateCoords (r*c) c 2 = (r*(r-1), r*c - (r-c)*(r*(r-1))) := by
  rw [tateCoords, tate_three (mul_ne_zero hr hc)]
  simp only [tateStep, Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp
    ring
private lemma tate_five {r s : ℚ} (hr : r ≠ 0) (hs : s ≠ 0) (hr' : r-1 ≠ 0) :
    let c := s*(r-1)
    tateCoords (r*c) c 3 = (r*s*(s-1), r*s^2*(r-s)) := by
  dsimp only
  rw [tateCoords, tate_four (mul_ne_zero hs hr') hr]
  simp only [tateStep, Prod.mk.injEq]
  constructor <;> field_simp <;> ring
private lemma exists_rs {b c : ℚ} (hb : b ≠ 0) (h : 7 < addOrderOf (tatePoint b c hb)) :
    ∃ r s : ℚ, r ≠ 0 ∧ s ≠ 0 ∧ r-1 ≠ 0 ∧ s-1 ≠ 0 ∧
      b = r*c ∧ c = s*(r-1) := by
  have hc := tateCoords_x_ne_zero (c := c) hb 1 (by omega)
  rw [tate_three hb] at hc
  change c ≠ 0 at hc
  let r := b/c
  have hbc : b = r*c := (div_mul_cancel₀ b hc).symm
  have hr : r ≠ 0 := div_ne_zero hb hc
  have hr' := tateCoords_x_ne_zero (c := c) hb 2 (by omega)
  rw [hbc, tate_four hc hr] at hr'
  have hr₁ : r-1 ≠ 0 := right_ne_zero_of_mul hr'
  let s := c/(r-1)
  have hcr : c = s*(r-1) := (div_mul_cancel₀ c hr₁).symm
  have hs : s ≠ 0 := div_ne_zero hc hr₁
  have hs' := tateCoords_x_ne_zero (c := c) hb 3 (by omega)
  rw [hbc, hcr, tate_five hr hs hr₁] at hs'
  exact ⟨r,s,hr,hs,hr₁,right_ne_zero_of_mul hs',hbc,hcr⟩
/-- A rational point of order 11 gives a solution on the conductor 11 curve
away from its four affine cusps. -/
theorem model_of_order_eleven (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) (hN : addOrderOf P = 11) :
    ∃ x y : ℚ, y^2 + y = x^3 - x^2 ∧ y ≠ 0 ∧ y ≠ -1 := by
  obtain ⟨b,c,hb,_,h⟩ := exists_tate_point_of_order E P hN (by decide)
  obtain ⟨r,s,hr,hs,hr₁,hs₁,hb',hc⟩ := exists_rs (c := c) hb (by omega)
  have he := tate_odd_order_equation (c := c) hb (k := 3) h
  dsimp only at he
  rw [hb', hc, tate_five hr hs hr₁] at he
  change (r*s*(s-1))^3 = r*(s*(r-1))*(r*s^2*(r-s)) at he
  have eq : r*(s-1)^3 = (r-1)*(r-s) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 3 hs))
    linear_combination he
  refine ⟨(r-1)/(s-1), r-1, ?_, hr₁, fun he => hr (by linarith)⟩
  field_simp
  linear_combination eq
/-- The parameters t and v record the successive slopes in the Tate addition
recurrence. Keeping their defining relations factored controls the degrees. -/
private lemma seven_params {b c : ℚ} (hb : b ≠ 0) (hN : 9 < addOrderOf (tatePoint b c hb)) :
    ∃ s t v : ℚ, s ≠ 0 ∧ t ≠ 0 ∧ t-1 ≠ 0 ∧ v ≠ 0 ∧ v-1 ≠ 0 ∧
      (v-1)*(t-1) = s*(t*s-(2*t-1)) ∧
      b = s*(t-1)*t*v ∧ c = (t-1)*(v+s-1) ∧
      tateCoords b c 5 = (t*v*(v-1), b-(v-(t-1)*s)*(t*v*(v-1))) := by
  obtain ⟨r,s,hr,hs,hr₁,hs₁,hb',hc⟩ := exists_rs (c := c) hb (by omega)
  let t := (r-1)/(s-1)
  have ht : t ≠ 0 := div_ne_zero hr₁ hs₁
  have hrt : r-1 = t*(s-1) := (div_mul_cancel₀ _ hs₁).symm
  have hr' : r = 1+t*(s-1) := by linarith
  have h5 : tateCoords b c 3 = (r*s*(s-1), r*s^2*(r-s)) := by
    rw [hb', hc, tate_five hr hs hr₁]
  have h6 : tateCoords b c 4 =
      (s*t*(t-1), s*t^2*(r*(s-1)-(t-1))) := by
    rw [tateCoords, h5]
    simp only [tateStep, Prod.mk.injEq]
    rw [hb', hc]
    constructor <;> field_simp <;> rw [hr'] <;> ring
  have ht₁ := tateCoords_x_ne_zero (c := c) hb 4 (by omega)
  rw [h6] at ht₁
  replace ht₁ : t-1 ≠ 0 := right_ne_zero_of_mul ht₁
  let v := r*(s-1)/(t-1)
  have hv : v ≠ 0 := div_ne_zero (mul_ne_zero hr hs₁) ht₁
  have hvt : v*(t-1) = r*(s-1) := div_mul_cancel₀ _ ht₁
  have hvs : (v-1)*(t-1) = s*(t*s-(2*t-1)) := by
    rw [sub_mul, hvt, hr']; ring
  have hbc : b = s*(t-1)*t*v := by
    rw [hb', hc, hrt]
    linear_combination -s*t*hvt
  have hcc : c = (t-1)*(v+s-1) := by
    rw [hc, hr'] at *
    linear_combination -hvt
  have h6' : tateCoords b c 4 = (s*t*(t-1), (s*t*(t-1))*(t*(v-1))) := by
    rw [h6, ← hvt]; congr 1; ring
  have h7 : tateCoords b c 5 =
      (t*v*(v-1), b-(v-(t-1)*s)*(t*v*(v-1))) := by
    rw [tateCoords, h6']
    simp only [tateStep, Prod.mk.injEq]
    rw [hbc,hcc]
    constructor
    · field_simp
    · field_simp
      ring
  have hv₁ := tateCoords_x_ne_zero (c := c) hb 5 (by omega)
  rw [h7] at hv₁
  exact ⟨s,t,v,hs,ht,ht₁,hv,right_ne_zero_of_mul hv₁,hvs,hbc,hcc,h7⟩
private lemma final_parameters {s t v : ℚ} (hs : s ≠ 0) (ht : t-1 ≠ 0) (hv : v-1 ≠ 0)
    (h : (v-1)*(t-1) = s*(t*s-(2*t-1))) :
    ∃ x z : ℚ, x ≠ 0 ∧ z ≠ 0 ∧ (t-1)*s = x*(v-1) ∧ t = 1+x*z ∧
      t*(v-1) = x*(z^3+2*z^2)+z := by
  let x := (t-1)*s/(v-1)
  have hx : x ≠ 0 := div_ne_zero (mul_ne_zero ht hs) hv
  have hxa : x*(v-1) = (t-1)*s := div_mul_cancel₀ _ hv
  let z := (t-1)/x
  have hz : z ≠ 0 := div_ne_zero ht hx
  have htx : t-1 = x*z := by dsimp [z]; field_simp
  have hsz : s*z = v-1 := by
    apply mul_left_cancel₀ hx
    linear_combination -hxa - s*htx
  refine ⟨x,z,hx,hz,hxa.symm,by linarith,?_⟩
  have h' : z*(t-1) = t*s-(2*t-1) := by
    apply mul_left_cancel₀ hs
    linear_combination h + (t-1)*hsz
  calc
    t*(v-1) = (t*s)*z := by rw [← hsz]; ring
    _ = x*(z^3+2*z^2)+z := by
      linear_combination -z*h' + (z^2+2*z)*htx
/-- Plane model obtained from the condition that the seventh multiple is an
involution, before completing the square. -/
theorem quartic_of_order_fourteen (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) (hN : addOrderOf P = 14) :
    ∃ x z : ℚ, x ≠ 0 ∧ z ≠ 0 ∧ 1+x*z ≠ 0 ∧
      z*(z^3+z^2-2*z-1)*x^2 + (2*z^3+5*z^2-1)*x + 2*z+1 = 0 := by
  obtain ⟨b,c,hb,_,h⟩ := exists_tate_point_of_order E P hN (by decide)
  obtain ⟨s,t,v,hs,ht,ht',hv,hv',hvs,hbc,hcc,hq⟩ := seven_params (c := c) hb (by omega)
  have he := tate_even_order_equation (c := c) hb (k := 5) h
  dsimp only at he
  rw [hq] at he
  dsimp only at he
  obtain ⟨x,z,hx,hz,ha,htx,hw⟩ := final_parameters hs ht' hv' hvs
  have h' : (t+1-x)*(v-1) = x-1 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ht hv) hv')
    rw [hbc,hcc] at he
    linear_combination -he + t*v^2*ha
  refine ⟨x,z,hx,hz,htx ▸ ht,?_⟩
  have h'' : (t+1-x)*(x*(z^3+2*z^2)+z) = t*(x-1) := by
    linear_combination t*h' - (t+1-x)*hw
  rw [htx] at h''
  linear_combination h''
theorem quartic_of_order_fifteen (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) (hN : addOrderOf P = 15) :
    ∃ x z : ℚ, x ≠ 0 ∧ z ≠ 0 ∧ 1+x*z ≠ 0 ∧
      x^2 - (1+z^3+2*z^2)*x-z = 0 := by
  obtain ⟨b,c,hb,_,h⟩ := exists_tate_point_of_order E P hN (by decide)
  obtain ⟨s,t,v,hs,ht,ht',hv,hv',hvs,hbc,hcc,hq⟩ := seven_params (c := c) hb (by omega)
  have he := tate_odd_order_equation (c := c) hb (k := 5) h
  dsimp only at he
  rw [hq] at he
  dsimp only at he
  obtain ⟨x,z,hx,hz,ha,htx,hw⟩ := final_parameters hs ht' hv' hvs
  have h' : t*(v-1) = x*(x-1) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ht)
      (mul_ne_zero (pow_ne_zero 3 hv) (pow_ne_zero 2 hv')))
    rw [hbc, mul_comm s (t-1), ha] at he
    linear_combination he
  exact ⟨x,z,hx,hz,htx ▸ ht,by linear_combination hw - h'⟩
end Submission.Obl.Mazur__exclude_genus_one_orders
