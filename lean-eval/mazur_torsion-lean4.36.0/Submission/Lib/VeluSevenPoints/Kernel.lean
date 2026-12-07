import Submission.Lib.VeluSevenPoints.Normalize
import Submission.Lib.Velu
namespace Submission.Lib.VeluSevenPoints
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Submission.Lib.Velu Submission.Lib.VeluSevenChart
noncomputable section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]
theorem kernel_pairs (t : F) (hb : tb t ≠ 0) (h : (curve t).toAffine.Nonsingular 0 (-4*tb t)) :
    let R := some _ _ h
    ∃ (h₂ : (curve t).toAffine.Nonsingular (q₁ t) (4*tb t*tc t))
      (h₃ : (curve t).toAffine.Nonsingular (q₂ t) (4*(tb t-tc t-(tc t)^2))),
      2 • R = some _ _ h₂ ∧ 3 • R = some _ _ h₃ := by
  let W := (curve t).toAffine
  let y := -4*tb t
  have hy : y ≠ W.negY 0 y := by
    simp only [W, curve, negY, y, zero_mul, sub_zero, neg_mul, neg_neg]
    intro he
    apply hb
    linear_combination -he/8
  have hs : W.slope 0 0 y y = 1-tc t := by
    rw [slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.mpr hy)]
    simp only [W, y, curve, qb, negY]
    ring
  have hx₂ : W.addX 0 0 (W.slope 0 0 y y) = q₁ t := by
    rw [hs]; dsimp [W,curve,addX,qa,q₁]; ring
  have hy₂ : W.addY 0 0 y (W.slope 0 0 y y) = 4*tb t*tc t := by
    rw [addY, negAddY, hx₂, hs]
    simp only [W, curve, negY, y, q₁]
    ring
  have hn₂ := nonsingular_add h h (fun he => hy he.2)
  have h₂ : W.Nonsingular (q₁ t) (4*tb t*tc t) := hx₂ ▸ hy₂ ▸ hn₂
  have hp₂ : 2 • some _ _ h = some _ _ h₂ := by
    rw [two_nsmul,add_self_of_Y_ne hy,some.injEq]; exact ⟨hx₂,hy₂⟩
  have hq : q₁ t ≠ 0 := mul_ne_zero (by norm_num) hb
  have hs' : W.slope (q₁ t) 0 (4*tb t*tc t) y = 1+tc t := by
    rw [slope_of_X_ne hq,div_eq_iff (sub_ne_zero.mpr hq)]
    dsimp [q₁,y]; ring
  have hx₃ : W.addX (q₁ t) 0 (W.slope (q₁ t) 0 (4*tb t*tc t) y) = q₂ t := by
    rw [hs']; dsimp [addX,W,curve,qa,q₁,q₂]; ring
  have hy₃ : W.addY (q₁ t) 0 (4*tb t*tc t) (W.slope (q₁ t) 0 (4*tb t*tc t) y) =
      4*(tb t-tc t-(tc t)^2) := by
    rw [addY,negAddY,hx₃,hs']
    simp only [W,curve,negY,q₁,q₂]
    ring
  have hn₃ := nonsingular_add h₂ h (fun he => hq he.1)
  have h₃ : W.Nonsingular _ _ := hx₃ ▸ hy₃ ▸ hn₃
  refine ⟨h₂,h₃,hp₂,?_⟩
  rw [show (3:ℕ) • some _ _ h = 2 • some _ _ h + some _ _ h from succ_nsmul _ _,hp₂,add_of_X_ne hq,some.injEq]
  exact ⟨hx₃,hy₃⟩
/-- Pair the six nonidentity elements of a cyclic group of order seven. -/
theorem seven_sum {A M : Type*} [AddGroup A] [AddCommMonoid M] (R : A)
    [Fintype (AddSubgroup.zmultiples R)] (h7 : addOrderOf R = 7) (f : A → M) :
    (∑ Q : AddSubgroup.zmultiples R, f Q.val) = f 0 + (f R + f (-R)) +
      (f (2 • R) + f (-(2 • R))) + (f (3 • R) + f (-(3 • R))) := by
  have hf : IsOfFinAddOrder R := addOrderOf_ne_zero_iff.mp (by omega)
  have hm (n m : ℕ) (h : n+m=7) : n • R = -(m • R) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← add_nsmul,h,← h7,addOrderOf_nsmul_eq_zero]
  calc
    _ = ∑ i : Fin (addOrderOf R), f ((i:ℕ) • R) :=
      ((finEquivZMultiples hf).sum_comp (fun Q => f Q.val)).symm
    _ = ∑ i : Fin 7, f ((i:ℕ) • R) := by rw [h7]
    _ = _ := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
      change f (0 • R) + (f (1 • R) + (f (2 • R) + (f (3 • R) + (f (4 • R) +
        (f (5 • R) + f (6 • R)))))) = _
      rw [hm 4 3 rfl,hm 5 2 rfl,hm 6 1 rfl,one_nsmul,zero_nsmul]
      abel
/-- The quotient coefficients in the completed chart. -/
def target (t : F) : WeierstrassCurve F := ⟨0,qa t,0,newB t,newC t⟩
theorem model_chart (t : F) (hb : tb t ≠ 0) (h : (curve t).toAffine.Nonsingular 0 (-4*tb t))
    [Fintype (AddSubgroup.zmultiples (some _ _ h))] (h7 : addOrderOf (some _ _ h) = 7) :
    model (curve t) (AddSubgroup.zmultiples (some _ _ h)) = target t := by
  obtain ⟨h₂,h₃,h2,h3⟩ := kernel_pairs t hb h
  have pair (r z : F) (hz : (curve t).toAffine.Nonsingular r z) :
      coeffTerm (curve t) (some _ _ hz) + coeffTerm (curve t) (-some _ _ hz) =
        (2*vt (qa t) (qb t) r, 2*vw (qa t) (qb t) (qc t) r) := by
    rw [neg_some]
    simp only [coeffTerm,curve,b₂,b₄,b₆,vt,vw,vu,cubic,Prod.mk_add_mk,Prod.mk.injEq]
    constructor <;> ring
  unfold model
  rw [seven_sum _ h7, h2, h3, pair, pair, pair]
  ext
  all_goals simp [coeffTerm,curve,target,newB,newC,totalT,totalW,b₂]
  all_goals ring
end
end Submission.Lib.VeluSevenPoints
