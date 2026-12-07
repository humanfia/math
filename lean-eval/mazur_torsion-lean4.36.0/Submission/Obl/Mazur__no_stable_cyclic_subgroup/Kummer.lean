import Mathlib
namespace Submission.Obl.Mazur__no_stable_cyclic_subgroup
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {F : Type*} [Field F] [CharZero F] {W : WeierstrassCurve F}
/-- Coefficients after completing the square and translating the x-coordinate by `r`. -/
def translatedA (W : WeierstrassCurve F) (r : F) := W.b₂ / 4 + 3*r
def translatedB (W : WeierstrassCurve F) (r : F) := W.b₄ / 2 + W.b₂*r / 2 + 3*r^2
section
variable [DecidableEq F] {T : W.toAffine.Point} (ht : T ≠ 0) (ht2 : T + T = 0)
include ht ht2
omit [CharZero F] in
theorem two_root_eq :
    W.b₆ = -(4 * (T.xRep 0)^3 + W.b₂ * (T.xRep 0)^2 + 2 * W.b₄ * (T.xRep 0)) := by
  rcases T with _ | ⟨x,y,h⟩
  · exact (ht rfl).elim
  have hr := isRoot_twoTorsionPolynomial_of_add_self h ht2
  rw [Polynomial.IsRoot.def, eval_toPoly_twoTorsionPolynomial] at hr
  change W.b₆ = -(4*x^3+W.b₂*x^2+2*W.b₄*x)
  linear_combination hr
theorem translated_discriminant :
    let r := T.xRep 0
    W.Δ = 16*(translatedB W r)^2*((translatedA W r)^2-4*(translatedB W r)) := by
  have hr := two_root_eq ht ht2
  have h₈ : W.b₈ = (W.b₂*W.b₆-W.b₄^2)/4 := by linear_combination W.b_relation / 4
  dsimp only [translatedA, translatedB, WeierstrassCurve.Δ]
  rw [h₈, hr]
  ring
/-- Duplication on the x-line with the chosen involution moved to the origin. -/
theorem translated_double {P : W.toAffine.Point} (h2 : P+P ≠ 0) :
    let r := T.xRep 0
    let x := P.xRep 0 - r
    let X := (P+P).xRep 0 - r
    let a := translatedA W r
    let b := translatedB W r
    4*x*(x^2+a*x+b)*X = (x^2-b)^2 := by
  rcases P with _ | ⟨u,v,h⟩
  · exact (h2 (zero_add 0)).elim
  have hn : v ≠ W.toAffine.negY u v := fun hy => h2 (add_self_of_Y_eq hy)
  have hx := congrFun (xRep_add_self_of_Y_ne h hn) 0
  change _ = _ / _ at hx
  have he := (eq_div_iff ((den_duplication_eq_zero_iff h.1).not.mpr hn)).mp hx
  have h₈ : W.b₈ = (W.b₂*W.b₆-W.b₄^2)/4 := by linear_combination W.b_relation / 4
  rw [h₈, two_root_eq ht ht2] at he
  dsimp only [translatedA, translatedB]
  simp only [show (some u v h).xRep 0 = u from rfl]
  linear_combination he
/-- Translation by the involution sends the shifted x-coordinate to b/x. -/
theorem translated_add_two {P : W.toAffine.Point} (hp : P ≠ 0)
    (hx : P.xRep 0 ≠ T.xRep 0) :
    ((P+T).xRep 0 - T.xRep 0) * (P.xRep 0 - T.xRep 0) = translatedB W (T.xRep 0) := by
  rcases T with _ | ⟨r,t,hT⟩
  · exact (ht rfl).elim
  rcases P with _ | ⟨x,y,hP⟩
  · exact (hp rfl).elim
  change x ≠ r at hx
  have ht' := (some.inj (eq_neg_of_add_eq_zero_left ht2)).2
  change t = -t-W.a₁*r-W.a₃ at ht'
  have hy : W.a₃ = -2*t-W.a₁*r := by linear_combination ht'
  have ep := (W.toAffine.equation_iff x y).mp hP.1
  have et := (W.toAffine.equation_iff r t).mp hT.1
  have he := congrFun (xRep_add_of_X_ne hP hT hx) 0
  change _ = _ / _ at he
  dsimp only [translatedB]
  change ((some x y hP + some r t hT).xRep 0 - r) * (x - r) = W.b₄ / 2 + W.b₂*r/2+3*r^2
  rw [he]
  unfold WeierstrassCurve.b₄ WeierstrassCurve.b₂
  rw [hy] at ep et ⊢
  field_simp
  linear_combination 2*ep - 2*et
end
end Submission.Obl.Mazur__no_stable_cyclic_subgroup
