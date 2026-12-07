import Submission.Lib.VeluSevenChart.Chord
import Submission.Lib.TateNormalForm
namespace Submission.Lib.VeluSevenPoints
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Submission.Lib.TateNormalForm Submission.Lib.VeluSevenChart
noncomputable section
variable {F : Type*} [Field F] [CharZero F]
/-- The Tate family after completing the square and clearing its powers of two. -/
def curve (t : F) : WeierstrassCurve F := ⟨0,qa t,0,qb t,qc t⟩
variable [DecidableEq F]
omit [CharZero F] in
private theorem tate_change (E : WeierstrassCurve F) [E.IsElliptic] (R : E.toAffine.Point)
    (h7 : addOrderOf R = 7) :
    ∃ (C : VariableChange F) (b c : F), b ≠ 0 ∧ C • E = tateCurve b c ∧
      ∃ h : E.toAffine.Nonsingular C.r C.t, R = some C.r C.t h := by
  have hn (n : ℕ) (h : 0 < n) (h' : n < 7) : n • R ≠ 0 := fun he =>
    Nat.not_dvd_of_pos_of_lt h h' (h7 ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr he)
  rcases R with _ | ⟨x,y,h⟩
  · exact (hn 1 (by decide) (by decide) (by simp [← zero_def])).elim
  have h₂ : y ≠ E.toAffine.negY x y := fun he =>
    hn 2 (by decide) (by decide) (by rw [two_nsmul, add_self_of_Y_eq he])
  let l := E.toAffine.slope x x y y
  let a := x-E.toAffine.addX x x l
  let d := y-E.toAffine.negY x y
  have hd : d ≠ 0 := sub_ne_zero.mpr h₂
  have ha : a ≠ 0 := by
    intro he
    have hx : E.toAffine.addX x x l = x := (sub_eq_zero.mp he).symm
    have he₂ := add_self_of_Y_ne (h₁ := h) h₂
    rcases (X_eq_iff (h₁ := _) (h₂ := h)).mp hx with hp | hp
    · exact hn 1 (by decide) (by decide) (by simpa using add_eq_left.mp (he₂.trans hp))
    · apply hn 3 (by decide) (by decide)
      rw [show 3=2+1 by decide, add_nsmul, two_nsmul, one_nsmul, he₂, hp, neg_add_cancel]
  let u := Units.mk0 (d/a) (div_ne_zero hd ha)
  let C : VariableChange F := ⟨u,x,l,y⟩
  let W := C • E
  have hA : W.a₂ = (u:F)⁻¹^2 * a := by
    dsimp [W, C, variableChange_a₂, a, addX]
    rw [Units.val_inv_eq_inv_val]
    ring
  have hD : W.a₃ = (u:F)⁻¹^3 * d := by
    dsimp [W, C, variableChange_a₃, d, negY]
    rw [Units.val_inv_eq_inv_val]
    ring
  have h23 : W.a₃ = W.a₂ := by
    rw [hA, hD]
    simp only [u, Units.val_mk0]
    field_simp [ha,hd]
  have h4 : W.a₄ = 0 := by
    have hs := (eq_div_iff hd).mp (slope_of_Y_ne (W := E.toAffine) rfl h₂)
    change l*d = _ at hs
    dsimp [W, C, variableChange_a₄]
    apply mul_eq_zero_of_right
    dsimp [d,negY] at hs
    linear_combination -hs
  have h6 : W.a₆ = 0 := by
    dsimp [W, C, variableChange_a₆]
    apply mul_eq_zero_of_right
    linear_combination -(E.toAffine.equation_iff x y).mp h.1
  refine ⟨C,-W.a₂,1-W.a₁,?_,?_,h,rfl⟩
  · rw [hA]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero u.ne_zero)) ha)
  · change W = _
    ext <;> simp [tateCurve,h23,h4,h6]
omit [CharZero F] in
private theorem tate_parameter {b c : F} (hb : b ≠ 0) (h7 : addOrderOf (tatePoint b c hb) = 7) :
    ∃ t : F, tb t = b ∧ tc t = c := by
  have hc₃ : tateCoords b c 1 = (c,b-c) := by
    simp only [tateCoords,tateStep]
    ext <;> field_simp [hb]
    ring
  have hc := tateCoords_x_ne_zero hb 1 (by omega : 1+3 < addOrderOf (tatePoint b c hb))
  rw [hc₃] at hc
  have h := tate_odd_order_equation (k := 1) hb h7
  dsimp only at h
  rw [hc₃] at h
  change c^3 = b*(b-c) at h
  change c ≠ 0 at hc
  have he : tc (b/c) = c := by
    unfold tc
    field_simp [hc]
    linear_combination -h
  exact ⟨b/c,by rw [tb,he,div_mul_cancel₀ b hc],he⟩
private def completion (b c : F) : VariableChange F :=
  ⟨(Units.mk0 2 (by norm_num))⁻¹, 0, -(1-c)/2, b/2⟩
omit [DecidableEq F] in
private theorem completion_curve (t : F) :
    completion (tb t) (tc t) • tateCurve (tb t) (tc t) = curve t := by
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, completion, inv_inv, Units.val_mk0,
    tateCurve, curve, qa, qb, qc] <;> ring
omit [CharZero F] [DecidableEq F] in
private theorem marked_equation (t : F) : (curve t).toAffine.Equation 0 (-4*tb t) := by
  rw [equation_iff]
  simp only [curve,qc]
  ring
/-- An admissible change carries the completed Tate family and its marked point to
the original elliptic curve and the specified generator of its order-seven kernel. -/
theorem exists_chart (E : WeierstrassCurve F) [E.IsElliptic] (R : E.toAffine.Point)
    (h7 : addOrderOf R = 7) :
    ∃ (t : F) (C : VariableChange F), tb t ≠ 0 ∧ C • E = curve t ∧
      ∃ h : (C • E).toAffine.Nonsingular 0 (-4*tb t),
        variableChangePointEquiv C E (some 0 (-4*tb t) h) = R := by
  obtain ⟨C,b,c,hb,hE,hR,rfl⟩ := tate_change E R h7
  have sameOrder (W : WeierstrassCurve F) (hW : W = C • E) (h : W.toAffine.Nonsingular 0 0) :
      addOrderOf (some 0 0 h) = 7 := by
    subst W
    rw [← (variableChangePointEquiv C E).addOrderOf_eq, variableChangePointEquiv_some]
    simpa using h7
  obtain ⟨t,rfl,rfl⟩ := tate_parameter hb (sameOrder _ hE.symm (tate_nonsingular b c hb))
  let D := completion (tb t) (tc t)
  have he : (D*C) • E = curve t := by rw [mul_smul,hE]; exact completion_curve t
  have hh : ((D*C) • E).toAffine.Nonsingular 0 (-4*tb t) :=
    equation_iff_nonsingular.mp (he ▸ marked_equation t)
  refine ⟨t,D*C,hb,he,hh,?_⟩
  rw [variableChangePointEquiv_some, some.injEq]
  simp only [VariableChange.mul_def, D, completion, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_mk0]
  constructor <;> ring
/-- Reduce a property of a marked elliptic curve, invariant under admissible
changes, to the marked point in the single-parameter completed Tate family. -/
theorem induction_on_chart (G : (E : WeierstrassCurve F) → E.toAffine.Point → Prop)
    (hchange : ∀ (E : WeierstrassCurve F) [E.IsElliptic] (C : VariableChange F)
      (P : (C • E).toAffine.Point), addOrderOf P = 7 → G (C • E) P →
        G E (variableChangePointEquiv C E P))
    (hchart : ∀ (t : F) [(curve t).IsElliptic], tb t ≠ 0 →
      ∀ h : (curve t).toAffine.Nonsingular 0 (-4*tb t),
        addOrderOf (some 0 (-4*tb t) h) = 7 → G (curve t) (some 0 (-4*tb t) h))
    (E : WeierstrassCurve F) [E.IsElliptic] (R : E.toAffine.Point) (h7 : addOrderOf R = 7) :
    G E R := by
  obtain ⟨t,C,hb,hC,h,hP⟩ := exists_chart E R h7
  rw [← hP] at h7 ⊢
  rw [AddEquiv.addOrderOf_eq] at h7
  apply hchange _ _ _ h7
  have aux (W : WeierstrassCurve F) [W.IsElliptic] (hW : W = curve t)
      (hw : W.toAffine.Nonsingular 0 (-4*tb t)) (ho : addOrderOf (some _ _ hw)=7) :
      G W (some _ _ hw) := by
    subst W; exact hchart t hb hw ho
  exact aux _ hC h h7
theorem equiv_mem_zmultiples {A B : Type*} [AddGroup A] [AddGroup B] (e : A ≃+ B) (R Q : A) :
    Q ∈ AddSubgroup.zmultiples R ↔ e Q ∈ AddSubgroup.zmultiples (e R) := by
  simp only [AddSubgroup.mem_zmultiples_iff, ← map_zsmul, e.injective.eq_iff]
end
end Submission.Lib.VeluSevenPoints
