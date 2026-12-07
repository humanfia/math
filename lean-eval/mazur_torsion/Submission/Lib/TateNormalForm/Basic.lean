import Submission.Lib.TateNormalForm.ChangePoints
namespace Submission.Lib.TateNormalForm
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {F : Type*} [Field F]
/-- Tate's normal form for a curve with a marked point at (0,0). -/
def tateCurve (b c : F) : WeierstrassCurve F := ⟨1 - c, -b, -b, 0, 0⟩
theorem tate_discriminant (b c : F) : (tateCurve b c).Δ =
    b^3 * (16*b^2 + (1 - 20*c - 8*c^2)*b - c*(1-c)^3) := by
  simp only [tateCurve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring
theorem tate_nonsingular (b c : F) (hb : b ≠ 0) : (tateCurve b c).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_zero]
  exact ⟨rfl, .inl (neg_ne_zero.mpr hb)⟩
def tatePoint (b c : F) (hb : b ≠ 0) : (tateCurve b c).toAffine.Point :=
  .some _ _ (tate_nonsingular b c hb)
variable [DecidableEq F]
/-- For a point with nonzero first three multiples, translating to the origin
and making the tangent horizontal leaves two nonzero coefficients, a₂ and a₃.
Scaling by their ratio makes them equal. -/
theorem exists_tate_normal_form (E : WeierstrassCurve F) [E.IsElliptic] (P : E.toAffine.Point)
    (h₁ : P ≠ 0) (h₂ : 2 • P ≠ 0) (h₃ : 3 • P ≠ 0) :
    ∃ (b c : F) (hb : b ≠ 0), (tateCurve b c).IsElliptic ∧
      ∃ e : (tateCurve b c).toAffine.Point ≃+ E.toAffine.Point, e (tatePoint b c hb) = P := by
  rcases P with _ | ⟨x,y,h⟩
  · exact (h₁ rfl).elim
  rw [two_nsmul] at h₂
  have hne : y ≠ E.toAffine.negY x y := fun he => h₂ (add_self_of_Y_eq he)
  let s := E.toAffine.slope x x y y
  let a := E.a₂ - s * E.a₁ + 3 * x - s ^ 2
  let d := E.a₃ + x * E.a₁ + 2 * y
  have ha : a ≠ 0 := by
    intro ha
    have hx : E.toAffine.addX x x s = x := by
      dsimp [a] at ha
      dsimp [addX]
      linear_combination -ha
    have hdup := add_self_of_Y_ne (h₁ := h) hne
    rcases (X_eq_iff (h₁ := _) (h₂ := h)).mp hx with he | he
    · have he' := hdup.trans he
      exact h₁ (add_eq_left.mp he')
    · apply h₃
      rw [show 3 = 2 + 1 by decide, add_nsmul, one_nsmul, two_nsmul, hdup, he, neg_add_cancel]
  have hd : d ≠ 0 := by
    intro he
    apply hne
    dsimp [d] at he
    unfold negY
    linear_combination he
  let u : Fˣ := Units.mk0 (d / a) (div_ne_zero hd ha)
  let C : VariableChange F := ⟨u,x,s,y⟩
  let W := C • E
  have hc₂ : W.a₂ ≠ 0 := by
    change (u⁻¹ : Fˣ).val ^ 2 * a ≠ 0
    exact mul_ne_zero (pow_ne_zero 2 u⁻¹.ne_zero) ha
  have hc₃ : W.a₃ = W.a₂ := by
    change (u⁻¹ : Fˣ).val ^ 3 * d = (u⁻¹ : Fˣ).val ^ 2 * a
    simp only [u, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [ha, hd]
  have hc₄ : W.a₄ = 0 := by
    change (u⁻¹ : Fˣ).val ^ 4 * _ = 0
    apply mul_eq_zero_of_right
    have hs := (eq_div_iff (sub_ne_zero.mpr hne)).mp (slope_of_Y_ne (W := E.toAffine) rfl hne)
    change s * (y - E.toAffine.negY x y) = _ at hs
    rw [negY] at hs
    dsimp only [C]
    linear_combination -hs
  have hc₆ : W.a₆ = 0 := by
    change (u⁻¹ : Fˣ).val ^ 6 * _ = 0
    apply mul_eq_zero_of_right
    dsimp only [C]
    linear_combination -(E.toAffine.equation_iff x y).mp h.1
  let b := -W.a₂
  let c := 1 - W.a₁
  have hb : b ≠ 0 := neg_ne_zero.mpr hc₂
  have hW : W = tateCurve b c := by
    ext <;> simp [b, c, tateCurve, hc₃, hc₄, hc₆]
  have hns : W.toAffine.Nonsingular 0 0 := hW ▸ tate_nonsingular b c hb
  have hmap : variableChangePointEquiv C E (.some 0 0 hns) = .some x y h := by
    rw [variableChangePointEquiv_some]
    simp [C]
  refine ⟨b,c,hb,hW ▸ (inferInstance : W.IsElliptic), ?_⟩
  have lift (V : WeierstrassCurve F) (hv : W = V) (hs : V.toAffine.Nonsingular 0 0) :
      ∃ e : V.toAffine.Point ≃+ E.toAffine.Point, e (.some 0 0 hs) = .some x y h := by
    subst V
    exact ⟨variableChangePointEquiv C E, hmap⟩
  exact lift _ hW (tate_nonsingular b c hb)
end Submission.Lib.TateNormalForm
