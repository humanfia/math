import Mathlib
namespace Submission.Lib.TateNormalForm
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {F : Type*} [Field F] (C : VariableChange F) (E : WeierstrassCurve F)
private def oldX (x : F) := (C.u : F) ^ 2 * x + C.r
private def oldY (x y : F) := (C.u : F) ^ 3 * y + C.s * (C.u : F) ^ 2 * x + C.t
private theorem change_equation (x y : F) :
    E.toAffine.Equation (oldX C x) (oldY C x y) ↔ (C • E).toAffine.Equation x y := by
  rw [equation_iff', equation_iff']
  simp only [oldX, oldY, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring_nf
private theorem oldX_injective : Function.Injective (oldX C) := by
  intro x y h
  exact mul_left_cancel₀ (pow_ne_zero 2 C.u.ne_zero) (add_right_cancel h)
private theorem oldY_injective (x : F) : Function.Injective (oldY C x) := by
  intro y z h
  exact mul_left_cancel₀ (pow_ne_zero 3 C.u.ne_zero) (add_right_cancel (add_right_cancel h))
private theorem change_negY (x y : F) :
    E.toAffine.negY (oldX C x) (oldY C x y) = oldY C x ((C • E).toAffine.negY x y) := by
  simp only [negY, oldX, oldY, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp
  ring
private theorem change_addX (x z l : F) :
    E.toAffine.addX (oldX C x) (oldX C z) ((C.u : F) * l + C.s) =
      oldX C ((C • E).toAffine.addX x z l) := by
  simp only [addX, oldX, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring
private theorem change_addY (x z y l : F) :
    E.toAffine.addY (oldX C x) (oldX C z) (oldY C x y) ((C.u : F) * l + C.s) =
      oldY C ((C • E).toAffine.addX x z l) ((C • E).toAffine.addY x z y l) := by
  rw [addY, addY, change_addX]
  unfold negAddY
  rw [change_addX]
  have hline (t : F) :
      ((C.u : F) * l + C.s) * (oldX C t - oldX C x) + oldY C x y =
        oldY C t (l * (t - x) + y) := by unfold oldX oldY; ring
  rw [hline, change_negY]
variable [DecidableEq F]
private theorem change_slope {x z y w : F} (h₁ : (C • E).toAffine.Equation x y)
    (h₂ : (C • E).toAffine.Equation z w) (hn : ¬(x = z ∧ y = (C • E).toAffine.negY z w)) :
    E.toAffine.slope (oldX C x) (oldX C z) (oldY C x y) (oldY C z w) =
      (C.u : F) * (C • E).toAffine.slope x z y w + C.s := by
  by_cases hx : x = z
  · subst z
    have hy : y ≠ (C • E).toAffine.negY x w := fun h => hn ⟨rfl, h⟩
    obtain rfl : y = w := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hy' : oldY C x y ≠ E.toAffine.negY (oldX C x) (oldY C x y) := by
      rw [change_negY]; exact (oldY_injective C x).ne hy
    rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy]
    have hd := sub_ne_zero.mpr hy
    have hd' := sub_ne_zero.mpr hy'
    field_simp [hd, hd']
    simp only [negY, oldX, oldY, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  · have hx' := (oldX_injective C).ne hx
    rw [slope_of_X_ne hx', slope_of_X_ne hx]
    field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hx']
    unfold oldX oldY
    ring
variable [E.IsElliptic]
/-- Apply the admissible linear coordinate change to an affine point. -/
private def oldPoint : (C • E).toAffine.Point → E.toAffine.Point
  | .zero => 0
  | .some x y h => .mk ((change_equation C E x y).mpr h.1)
private theorem oldPoint_add (P Q : (C • E).toAffine.Point) :
    oldPoint C E (P + Q) = oldPoint C E P + oldPoint C E Q := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← zero_def, oldPoint]
  rcases Q with _ | ⟨z, w, h'⟩
  · simp [← zero_def, oldPoint]
  by_cases hn : x = z ∧ y = (C • E).toAffine.negY z w
  · obtain ⟨rfl, hy⟩ := hn
    have hyo : oldY C x y = E.toAffine.negY (oldX C x) (oldY C x w) := by rw [change_negY, hy]
    simp only [add_of_Y_eq rfl hy, oldPoint, Point.mk, add_of_Y_eq rfl hyo]
  · have hno : ¬(oldX C x = oldX C z ∧ oldY C x y = E.toAffine.negY (oldX C z) (oldY C z w)) := by
      rintro ⟨he, hv⟩
      obtain rfl := oldX_injective C he
      exact hn ⟨rfl, oldY_injective C x ((change_negY C E x w) ▸ hv)⟩
    simp only [add_some hn, oldPoint, Point.mk, add_some hno, some.injEq]
    rw [change_slope C E h.1 h'.1 hn, change_addX, change_addY]
    exact ⟨rfl, rfl⟩
noncomputable def variableChangePointEquiv :
    (C • E).toAffine.Point ≃+ E.toAffine.Point := by
  apply AddEquiv.ofBijective (AddMonoidHom.mk' (oldPoint C E) (oldPoint_add C E))
  constructor
  · intro P Q he
    change oldPoint C E P = oldPoint C E Q at he
    rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨z, w, h'⟩
    · rfl
    · cases he
    · cases he
    · obtain ⟨hx, hy⟩ := some.inj he
      obtain rfl := oldX_injective C hx
      obtain rfl := oldY_injective C x hy
      rfl
  · rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, rfl⟩
    · let z := (x - C.r) / (C.u : F)^2
      let w := (y - C.t - C.s * (x - C.r)) / (C.u : F)^3
      have hx : oldX C z = x := by unfold oldX z; field_simp; ring
      have hy : oldY C z w = y := by unfold oldY z w; field_simp; ring
      have h' : (C • E).toAffine.Equation z w := (change_equation C E z w).mp (hx ▸ hy ▸ h.1)
      refine ⟨.mk h', ?_⟩
      change some _ _ _ = some _ _ _
      rw [some.injEq]
      exact ⟨hx, hy⟩
theorem variableChangePointEquiv_some (x y : F) (h : (C • E).toAffine.Nonsingular x y) :
    variableChangePointEquiv C E (.some x y h) =
      .some ((C.u : F)^2 * x + C.r) ((C.u : F)^3 * y + C.s * (C.u : F)^2 * x + C.t)
        (equation_iff_nonsingular.mp ((change_equation C E x y).mpr h.1)) := rfl
end Submission.Lib.TateNormalForm
