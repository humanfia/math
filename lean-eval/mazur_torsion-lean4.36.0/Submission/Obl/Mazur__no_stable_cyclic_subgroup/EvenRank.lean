import Submission.Lib.TwoDescentArithmetic
import Submission.Lib.TwoIsogenyDescent.Finite
import Submission.Lib.TwoIsogenyDescent.Halving
namespace Submission.Obl.Mazur__no_stable_cyclic_subgroup
open Submission.Lib.TwoDescentArithmetic Submission.Lib.TwoIsogenyDescent
open Submission.Lib.RationalTwoIsogeny
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
/-- Reduction of a primitive quartic cover modulo 16 excludes the even
squareclasses for the three models of conductors 20, 24, and 49. -/
theorem quartic_even_obstruction {a d e u v w : ℤ} (hc : IsCoprime u v)
    (hw : w^2 = d*u^4+a*u^2*v^2+e*v^4)
    (hA : (a : ZMod 16) = 4 ∨ (a : ZMod 16) = -4 ∨ (a : ZMod 16) = 5)
    (hD : (d : ZMod 16) = 2 ∨ (d : ZMod 16) = -2) (hE : (e : ZMod 16) = 8) : False := by
  have mod_test (A D U V W : ZMod 16) (hA : A = 4 ∨ A = -4 ∨ A = 5) (hD : D = 2 ∨ D = -2)
      (hW : W^2 = D*U^4 + A*U^2*V^2 + 8*V^4) : 8*U = 0 ∧ 8*V = 0 := by
    rcases hA with rfl | rfl | rfl <;> rcases hD with rfl | rfl <;> revert U V W <;> decide
  have hm := congrArg (Int.cast (R := ZMod 16)) hw
  push_cast at hm
  rw [hE] at hm
  obtain ⟨hu,hv⟩ := mod_test _ _ _ _ _ hA hD hm
  obtain ⟨s,t,hst⟩ := hc
  have hst' := congrArg (Int.cast (R := ZMod 16)) hst
  push_cast at hst'
  have hfalse : (8 : ZMod 16) = 0 := by
    linear_combination -8*hst' + (s : ZMod 16)*hu + (t : ZMod 16)*hv
  exact (by decide : (8 : ZMod 16) ≠ 0) hfalse
private theorem dual_classes {a b : ℤ} (ha : a = 4 ∨ a = -4) (hb : b = 16 ∨ b = -16)
    {x y : ℚ} (hx : x ≠ 0) (he : y^2 = x^3+a*x^2+b*x) :
    IsSquare x ∨ IsSquare (-x) := by
  obtain ⟨d,e,u,v,w,hd,hde,_,_,hc,hx',hw⟩ := quartic_cover a b (y := y) hx (by linear_combination he)
  have hdvd : d ∣ 16 := by
    rcases hb with rfl | rfl
    · exact ⟨e,hde⟩
    · exact ⟨-e,by linear_combination -hde⟩
  have habs : d.natAbs ≤ 16 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hdvd)
  have hnot := Int.squarefree_iff_prime_sq_not_dvd.mp hd 2 Nat.prime_two
  have hds : d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 := by
    have hbound : -16 ≤ d ∧ d ≤ 16 := by omega
    obtain ⟨hl,hr⟩ := hbound
    interval_cases d <;> norm_num at *
  rcases hds with rfl | rfl | h
  · left; simpa [hx'] using IsSquare.sq ((u : ℚ)/v)
  · right; simpa [hx'] using IsSquare.sq ((u : ℚ)/v)
  exfalso
  have he8 : e = 8 ∨ e = -8 := by rcases h with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
  apply quartic_even_obstruction hc hw
  · rcases ha with rfl | rfl <;> norm_num
  · rcases h with rfl | rfl <;> norm_num
  · rcases he8 with rfl | rfl <;> decide
theorem level20_finite : Finite (twoModel (-2 : ℚ) 5).toAffine.Point := by
  let E := twoModel (-2 : ℚ) 5
  let hb : (5 : ℚ) ≠ 0 := by decide
  let hD : (-2 : ℚ)^2-4*5 ≠ 0 := by norm_num
  let : E.IsElliptic := twoModel_isElliptic hb hD
  apply finite_points_of_torsion_mod_doubles E
  apply torsion_mod_doubles_of_squareclasses hb hD
  · intro x y h₀ he
    have hh : y^2 = x^3+(4 : ℤ)*x^2+(-16 : ℤ)*x := by push_cast; linear_combination he
    rcases dual_classes (Or.inl rfl) (Or.inr rfl) h₀ hh with hs | ⟨z,hz⟩
    · exact .inl hs
    · right
      refine ⟨4/z,?_⟩
      have hz₀ : z ≠ 0 := fun e => h₀ (by rw [e] at hz; linarith)
      field_simp
      linear_combination 16*hz
  · intro x y hx he
    have hpos : 0 < x := by
      by_contra! hn
      have hneg : x < 0 := lt_of_le_of_ne hn hx
      nlinarith [mul_neg_of_neg_of_pos hneg (show 0 < (x-1)^2+4 by positivity),sq_nonneg y]
    obtain ⟨d,e,u,v,_,_,hde,_,_,_,he',_⟩ := quartic_cover (-2) 5 (y := y) hx (by push_cast; linear_combination he)
    have hd : 0 < d := by
      by_contra! h
      exact hpos.not_ge (he' ▸ mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (sq_nonneg _))
    have h5 : d ∣ 5 := ⟨e,hde⟩
    have hds : d = 1 ∨ d = 5 := by
      have hh : d ≤ 5 := Int.le_of_dvd (by decide) h5
      interval_cases d <;> norm_num at *
    rcases hds with rfl | rfl
    · exact .inl (by simpa [he'] using IsSquare.sq ((u : ℚ)/v))
    · right; left
      exact ⟨((u : ℚ)/v)⁻¹, by rw [he']; push_cast; rw [div_eq_mul_inv, mul_inv, ← inv_pow]; ring⟩
private theorem level24_four {x y : ℚ} (g : (twoModel 2 (-3)).toAffine.Nonsingular x y)
    (hy : y ≠ 0) (hx : (x^2+3)^2 = 4*y^2) : IsOfFinAddOrder (some x y g) := by
  let E := twoModel (2 : ℚ) (-3)
  let : E.IsElliptic := twoModel_isElliptic (by norm_num) (by norm_num)
  have gt : E.toAffine.Nonsingular 1 0 := equation_iff_nonsingular.mp ((twoModel_equation ..).mpr (by norm_num))
  let T := some 1 0 gt
  have ht : T+T = 0 := add_self_of_Y_eq (by norm_num [E,twoModel])
  have hn : y ≠ E.toAffine.negY x y := by simp only [E,negY,twoModel,zero_mul,sub_zero]; intro h; exact hy (by linarith)
  have hcoord : (2 • some x y g).xRep = T.xRep := by
    rw [two_nsmul,xRep_add_self_of_Y_ne g hn,den_duplication_eq g.1,show T = some 1 0 gt from rfl,xRep_some]
    congr 1
    simp only [twoModel,b₄,b₆,b₈]
    field_simp
    linear_combination hx
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨4,by decide,?_⟩
  rw [show 4=2*2 by decide,mul_smul,two_nsmul (2 • some x y g)]
  rcases eq_or_eq_neg_of_xRep_eq_xRep hcoord with h | h
  · rwa [h]
  · rw [h,← neg_add,ht,_root_.neg_zero]
theorem level24_finite : Finite (twoModel (2 : ℚ) (-3)).toAffine.Point := by
  let E := twoModel (2 : ℚ) (-3)
  let hb : (-3 : ℚ) ≠ 0 := by norm_num
  let hD : (2 : ℚ)^2-4*(-3) ≠ 0 := by norm_num
  let : E.IsElliptic := twoModel_isElliptic hb hD
  apply finite_points_of_torsion_mod_doubles E
  apply torsion_mod_doubles_of_squareclasses hb hD
  · intro x y hx he
    have hh : y^2 = x^3+(-4 : ℤ)*x^2+(16 : ℤ)*x := by push_cast; linear_combination he
    rcases dual_classes (Or.inr rfl) (Or.inl rfl) hx hh with hs | ⟨z,hz⟩
    · exact .inl hs
    · exfalso
      have hneg : x < 0 := lt_of_le_of_ne (by nlinarith [sq_nonneg z]) hx
      nlinarith [mul_neg_of_neg_of_pos hneg (show 0 < (x-2)^2+12 by positivity),sq_nonneg y]
  · intro x y hx he
    obtain ⟨d,e,u,v,_,_,hde,_,_,_,he',_⟩ :=
      quartic_cover 2 (-3) (y := y) hx (by push_cast; linear_combination he)
    have h3 : d ∣ 3 := ⟨-e,by linear_combination -hde⟩
    have habs : d.natAbs ≤ 3 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr h3)
    have hds : d = 1 ∨ d = -3 ∨ d = -1 ∨ d = 3 := by
      have hl : -3 ≤ d := by omega
      have hr : d ≤ 3 := by omega
      interval_cases d <;> norm_num at *
    rcases hds with rfl | rfl | rfl | rfl
    · exact .inl (by simpa [he'] using IsSquare.sq ((u : ℚ)/v))
    · right; left
      exact ⟨((u : ℚ)/v)⁻¹, by rw [he']; push_cast; rw [div_eq_mul_inv, mul_inv, ← inv_pow]; ring⟩
    · have g : E.toAffine.Nonsingular (-1) 2 := equation_iff_nonsingular.mp ((twoModel_equation ..).mpr (by norm_num))
      refine .inr (.inr ⟨-1,2,g,by norm_num,?_,(u : ℚ)/v,?_⟩)
      · exact level24_four g (by norm_num) (by norm_num)
      · rw [he']; push_cast; ring
    · have g : E.toAffine.Nonsingular 3 6 := equation_iff_nonsingular.mp ((twoModel_equation ..).mpr (by norm_num))
      refine .inr (.inr ⟨3,6,g,by norm_num,?_,3*((u : ℚ)/v),?_⟩)
      · exact level24_four g (by norm_num) (by norm_num)
      · rw [he']; push_cast; ring
end Submission.Obl.Mazur__no_stable_cyclic_subgroup
