import Submission.Lib.TateNormalForm
namespace Submission.Obl.Mazur__exclude_odd_composite_orders
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Submission.Lib.TateNormalForm
private theorem j_three (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (ho : addOrderOf P = 3) :
    ∃ t : ℚ, t ≠ 0 ∧ E.c₄^3*t = E.Δ*(t+27)*(t+3)^3 := by
  rcases P with _ | ⟨x,y,h⟩
  · simp [← zero_def] at ho
  have hthree : 3 • some x y h = 0 := ho ▸ addOrderOf_nsmul_eq_zero _
  have htwo : some x y h + some x y h = -some x y h :=
    eq_neg_of_add_eq_zero_left (by simpa only [show 3 = 2+1 by decide, succ_nsmul, two_nsmul, zero_nsmul, zero_add]
      using hthree)
  have hy : y ≠ E.toAffine.negY x y := by
    intro he
    have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (show 2 • some x y h = 0 by rw [two_nsmul,add_self_of_Y_eq he])
    rw [ho] at hdiv
    contradiction
  rw [add_self_of_Y_ne hy, neg_some, some.injEq] at htwo
  obtain ⟨m, hm_def⟩ : ∃ m : ℚ, m = E.toAffine.slope x x y y := ⟨_, rfl⟩
  let C : VariableChange ℚ := ⟨1,x,m,y⟩
  let W := C • E
  have h₂ : W.a₂ = 0 := by
    have hh := htwo.1
    change E.toAffine.slope x x y y ^ 2 + E.a₁ * E.toAffine.slope x x y y - E.a₂ - x - x = x at hh
    rw [← hm_def] at hh
    simp [W,variableChange_a₂,C]
    linear_combination -hh
  have h₄ : W.a₄ = 0 := by
    have hs := (eq_div_iff (sub_ne_zero.mpr hy)).mp (slope_of_Y_ne (W := E.toAffine) rfl hy)
    change E.toAffine.slope x x y y * (y - (-y - E.a₁ * x - E.a₃)) = _ at hs
    rw [← hm_def] at hs
    simp [W,variableChange_a₄,C]
    linear_combination -hs
  have h₆ : W.a₆ = 0 := by
    simp [W,variableChange_a₆,C]
    linear_combination -(E.toAffine.equation_iff x y).mp h.1
  obtain ⟨a, ha_def⟩ : ∃ a : ℚ, a = W.a₁ := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℚ, b = W.a₃ := ⟨_, rfl⟩
  have hΔ : E.Δ = b^3*(a^3-27*b) := by
    calc E.Δ = W.Δ := by simp [W,variableChange_Δ,C]
         _ = _ := by simp only [Δ,b₂,b₄,b₆,b₈,h₂,h₄,h₆,ha_def,hb_def]; ring
  have hb : b ≠ 0 := by
    intro he
    exact E.isUnit_Δ.ne_zero (by simp [hΔ,he])
  have hΔ' : a^3-27*b ≠ 0 := by
    intro he
    exact E.isUnit_Δ.ne_zero (by simp [hΔ,he])
  have hc₄ : E.c₄ = a*(a^3-24*b) := by
    calc E.c₄ = W.c₄ := by simp [W,variableChange_c₄,C]
         _ = _ := by simp only [c₄,b₂,b₄,h₂,h₄,ha_def,hb_def]; ring
  refine ⟨(a^3-27*b)/b,div_ne_zero hΔ' hb,?_⟩
  rw [hc₄,hΔ]
  field_simp [hb]
  ring
theorem three_seven_parameters (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) (ho : addOrderOf P = 21) :
    ∃ d s t : ℚ, d ≠ 0 ∧ d ≠ 1 ∧ s ≠ 0 ∧ t ≠ 0 ∧
      s*(d*(d-1)) = d^3-8*d^2+5*d+1 ∧
      (t+27)*(t+3)^3*s = (s^2+13*s+49)*(s^2+5*s+1)^3*t := by
  let Q := 3 • P
  have hQ : addOrderOf Q = 7 := by
    dsimp only [Q]
    rw [addOrderOf_nsmul' P (by decide : 3 ≠ 0), ho]; decide
  have hn {k : ℕ} (h₀ : 0 < k) (hk : k < 7) : k • Q ≠ 0 := by
    intro he
    exact Nat.not_dvd_of_pos_of_lt h₀ hk (hQ ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr he)
  obtain ⟨b,c,hb,hE,e,he⟩ := exists_tate_normal_form E Q
    (by simpa using hn (by decide : 0 < 1) (by decide))
    (hn (by decide) (by decide)) (hn (by decide) (by decide))
  have hT : addOrderOf (tatePoint b c hb) = 7 := (e.addOrderOf_eq _).symm.trans (he ▸ hQ)
  have h₃ : tateCoords b c 1 = (c,b-c) := by simp [tateCoords,tateStep,field,hb]
  have hc := tateCoords_x_ne_zero hb 1 (by omega : 1+3 < addOrderOf (tatePoint b c hb))
  rw [h₃] at hc
  change c ≠ 0 at hc
  have heq := tate_odd_order_equation (k := 1) hb hT
  dsimp only at heq
  rw [h₃] at heq
  change c^3 = b*(b-c) at heq
  obtain ⟨d, hd_def⟩ : ∃ d : ℚ, d = b/c := ⟨b/c, rfl⟩
  have hb' : b = d*c := by rw [hd_def]; exact (div_mul_cancel₀ b hc).symm
  have hc' : c = d*(d-1) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hc)
    rw [hb'] at heq
    linear_combination heq
  have hd : d ≠ 0 := by rw [hd_def]; exact div_ne_zero hb hc
  have hd' : d ≠ 1 := fun hh => hc (by simp [hc',hh])
  have hP₃ : addOrderOf (e.symm (7 • P)) = 3 := by
    rw [e.symm.addOrderOf_eq, addOrderOf_nsmul' P (by decide : 7 ≠ 0),ho]; decide
  obtain ⟨t,ht,hjt⟩ := j_three _ _ hP₃
  obtain ⟨D, hD_def⟩ : ∃ D : ℚ, D = d^3-8*d^2+5*d+1 := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s : ℚ, s = D/c := ⟨_, rfl⟩
  have hs : s*c = D := by rw [hs_def]; exact div_mul_cancel₀ D hc
  have hΔ : (tateCurve b c).Δ = c^7*D := by
    rw [tate_discriminant,hb',hc',hD_def]; ring
  have hDn : D ≠ 0 := by
    intro hh
    exact (tateCurve b c).isUnit_Δ.ne_zero (by simp [hΔ,hh])
  have hs0 : s ≠ 0 := by rw [hs_def]; exact div_ne_zero hDn hc
  refine ⟨d,s,t,hd,hd',hs0,ht,by rw [← hc', hs, hD_def],?_⟩
  have hj : (tateCurve b c).c₄^3*s = (tateCurve b c).Δ*(s^2+13*s+49)*(s^2+5*s+1)^3 := by
    rw [hΔ]
    simp only [c₄,b₂,b₄,tateCurve,hs_def]
    field_simp [hc]
    rw [hb',hc',hD_def]
    ring
  apply mul_left_cancel₀ (tateCurve b c).isUnit_Δ.ne_zero
  linear_combination t*hj - s*hjt
end Submission.Obl.Mazur__exclude_odd_composite_orders
