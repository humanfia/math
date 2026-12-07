import Submission.Lib.Velu
import Submission.Lib.TateNormalForm.ChangePoints
namespace Submission.Lib.VeluChange
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Submission.Lib.Velu Submission.Lib.TateNormalForm
noncomputable section
variable {F : Type*} [Field F]
/-- Coordinates on the original affine curve from coordinates on the changed one. -/
def oldCoords (C : VariableChange F) (p : F × F) : F × F :=
  ((C.u : F)^2*p.1+C.r, (C.u : F)^3*p.2+C.s*(C.u : F)^2*p.1+C.t)
theorem oldCoords_equation (C : VariableChange F) (E : WeierstrassCurve F) (p : F × F) :
    E.toAffine.Equation (oldCoords C p).1 (oldCoords C p).2 ↔ (C • E).toAffine.Equation p.1 p.2 := by
  rw [equation_iff', equation_iff']
  simp only [oldCoords, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring_nf
/-- The group-law formulas for an ordinary secant commute with the affine change. -/
theorem oldCoords_secant (C : VariableChange F) (E : WeierstrassCurve F) (p q : F × F)
    (hx : p.1 ≠ q.1) :
    let a := oldCoords C p
    let b := oldCoords C q
    let l := (p.2-q.2)/(p.1-q.1)
    let m := (a.2-b.2)/(a.1-b.1)
    (E.toAffine.addX a.1 b.1 m, E.toAffine.addY a.1 b.1 a.2 m) =
      oldCoords C ((C • E).toAffine.addX p.1 q.1 l, (C • E).toAffine.addY p.1 q.1 p.2 l) := by
  let l := (p.2-q.2)/(p.1-q.1)
  have hd : (oldCoords C p).1-(oldCoords C q).1 = (C.u:F)^2*(p.1-q.1) := by
    simp only [oldCoords]; ring
  have hs : ((oldCoords C p).2-(oldCoords C q).2)/((oldCoords C p).1-(oldCoords C q).1) =
      (C.u:F)*l+C.s := by
    rw [hd]
    simp only [oldCoords, l]
    field_simp [sub_ne_zero.mpr hx]
    ring
  dsimp only
  rw [hs]
  simp only [oldCoords, addY, negAddY, negY, addX, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, Units.val_inv_eq_inv_val, Prod.mk.injEq]
  change _ = _ ∧ _ = _
  rw [show (p.2-q.2)/(p.1-q.1) = l by rfl]
  constructor <;> field_simp <;> ring
variable [DecidableEq F] (C : VariableChange F) (E : WeierstrassCurve F) [E.IsElliptic]
private theorem change_coeffTerm (P : (C • E).toAffine.Point) :
    coeffTerm E (variableChangePointEquiv C E P) =
      ((C.u : F)^4*(coeffTerm (C • E) P).1,
       (C.u : F)^6*(coeffTerm (C • E) P).2 + C.r*(C.u : F)^4*(coeffTerm (C • E) P).1) := by
  cases P with
  | zero =>
    rw [← zero_def, _root_.map_zero]
    change (0,0) = (_, _)
    simp [coeffTerm]
  | some x y h =>
    rw [variableChangePointEquiv_some]
    simp only [coeffTerm, variableChange_b₂, variableChange_b₄, variableChange_b₆,
      Units.val_inv_eq_inv_val, Prod.mk.injEq]
    constructor <;> field_simp <;> ring
variable (H : AddSubgroup (C • E).toAffine.Point) (J : AddSubgroup E.toAffine.Point)
  [Fintype H] [Fintype J]
  (hmem : ∀ P, P ∈ H ↔ variableChangePointEquiv C E P ∈ J)
include hmem in
/-- The same change of variables on the source and the quotient. -/
theorem model_change : model (C • E) H = C • model E J := by
  classical
  let e : H ≃ J := (variableChangePointEquiv C E).toEquiv.subtypeEquiv hmem
  let c := ∑ P : H, coeffTerm (C • E) P.val
  have hsum : (∑ Q : J, coeffTerm E Q.val) =
      ((C.u : F)^4*c.1, (C.u : F)^6*c.2+C.r*(C.u : F)^4*c.1) := by
    rw [← e.sum_comp (fun Q : J => coeffTerm E Q.val)]
    change (∑ P : H, coeffTerm E (variableChangePointEquiv C E P.val)) = _
    simp_rw [change_coeffTerm]
    ext <;> simp [c, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, Finset.sum_add_distrib]
  change (⟨_, _, _, (C • E).a₄-5*(c.1/2), (C • E).a₆-(C • E).b₂*(c.1/2)-7*(c.2/2)⟩ :
    WeierstrassCurve F) = _
  unfold model
  rw [hsum]
  ext
  · rfl
  · rfl
  · rfl
  · simp only [variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  · simp only [variableChange_a₆, variableChange_b₂, Units.val_inv_eq_inv_val]
    field_simp
    ring
private theorem coords_change_of_ne {P : (C • E).toAffine.Point} (h : P ≠ 0) :
    coords (variableChangePointEquiv C E P) = oldCoords C (coords P) := by
  cases P with
  | zero => exact (h rfl).elim
  | some x y h => rfl
include hmem in
/-- The translations in an affine change of variables contribute once to the trace,
from the kernel element at infinity. -/
theorem traceCoords_change (P : (C • E).toAffine.Point) (hP : P ∉ H) :
    traceCoords J (variableChangePointEquiv C E P) = oldCoords C (traceCoords H P) := by
  classical
  let e := variableChangePointEquiv C E
  let f : H ≃ J := e.toEquiv.subtypeEquiv hmem
  let diff (Q : H) := coords (P+Q.val) - coords Q.val
  have term (Q : H) :
      coords (e P + e Q.val) - coords (e Q.val) =
        (((C.u : F)^2*(diff Q).1 + if Q=0 then C.r else 0),
         (C.u : F)^3*(diff Q).2 + C.s*(C.u : F)^2*(diff Q).1 + if Q=0 then C.t else 0) := by
    have hn : P+Q.val ≠ 0 := fun he => hP (eq_neg_of_add_eq_zero_left he ▸ H.neg_mem Q.2)
    rw [← map_add, coords_change_of_ne C E hn]
    by_cases hQ : Q=0
    · subst Q
      simp only [AddSubgroup.coe_zero, _root_.map_zero, ite_true, diff, add_zero]
      change _ - (0,0) = _
      simp [oldCoords, coords]
    · rw [coords_change_of_ne C E (fun he => hQ (Subtype.ext he))]
      simp [oldCoords, diff, hQ]
      constructor <;> ring
  unfold traceCoords
  rw [← f.sum_comp (fun Q : J => coords (e P+Q.val) - coords Q.val)]
  change (∑ Q : H, (coords (e P+e Q.val) - coords (e Q.val))) = oldCoords C (∑ Q : H, diff Q)
  simp_rw [term]
  ext <;> simp [oldCoords, Prod.fst_sum, Prod.snd_sum, Finset.sum_add_distrib, Finset.mul_sum]
end
end Submission.Lib.VeluChange
