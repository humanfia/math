import Submission.Obl.Mazur__geometric_seven_torsion_card.PeriodicPoints
import Submission.Lib.TateNormalForm.ChangePoints
namespace Submission.Obl.Mazur__geometric_seven_torsion_card
namespace Periodic
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Polynomial Submission.Lib.RationalTwoIsogeny Submission.Lib.TateNormalForm
/-- Over an algebraically closed characteristic-zero field the fixed points on
the x-line give exactly 49 geometric seven-torsion points. -/
theorem seven_torsion_card {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] [DecidableEq F]
    (E : WeierstrassCurve F) [E.IsElliptic] : Nat.card {P : E.toAffine.Point // (7:ℕ) • P = 0} = 49 := by
  have hf : E.twoTorsionPolynomial.toPoly.natDegree = 3 :=
    Cubic.natDegree_of_a_ne_zero (by norm_num [twoTorsionPolynomial])
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root E.twoTorsionPolynomial.toPoly
    (fun h => by rw [natDegree_eq_of_degree_eq_some h] at hf; contradiction)
  obtain ⟨y,hy,hT⟩ := (isRoot_twoTorsionPolynomial_iff (by infer_instance) E.isUnit_Δ.ne_zero x).mp hx
  have hneg := (some.inj (eq_neg_of_add_eq_zero_left hT)).2
  change y = -y-E.a₁*x-E.a₃ at hneg
  let C : VariableChange F := ⟨1,x,-E.a₁/2,y⟩
  let W := C • E
  let a := W.a₂
  let b := W.a₄
  have hw : W = twoModel a b := by
    ext
    · simp [W,C,twoModel,variableChange_a₁]; ring
    · rfl
    · simp only [W,C,twoModel,variableChange_a₃,inv_one,Units.val_one,one_pow,one_mul]
      linear_combination hneg
    · rfl
    · simp only [W,C,twoModel,variableChange_a₆,inv_one,Units.val_one,one_pow,one_mul]
      linear_combination -(E.toAffine.equation_iff x y).mp hy.1
  have hdisc := W.isUnit_Δ.ne_zero
  rw [hw,twoModel_discriminant] at hdisc
  have hb : b ≠ 0 := fun h => hdisc (by simp [h])
  have hd : a^2-4*b ≠ 0 := fun h => hdisc (by simp [h])
  have hn : Nat.card {P : W.toAffine.Point // (7:ℕ) • P=0} = 49 := by
    rw [hw]; exact card_seven_model a b hb hd
  let e := variableChangePointEquiv C E
  let f : {P : W.toAffine.Point // (7:ℕ) • P=0} ≃ {P : E.toAffine.Point // (7:ℕ) • P=0} :=
    e.toEquiv.subtypeEquiv (fun P => by
      change (7:ℕ) • P=0 ↔ (7:ℕ) • e P = 0
      rw [← map_nsmul,e.map_eq_zero_iff])
  exact (Nat.card_congr f).symm.trans hn
end Periodic
end Submission.Obl.Mazur__geometric_seven_torsion_card
