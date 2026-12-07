import Submission.Lib.TwoDescentArithmetic
import Submission.Lib.TwoIsogenyDescent.Finite
import Submission.Lib.TwoIsogenyDescent.Halving
namespace Submission.Obl.Mazur__exclude_odd_composite_orders
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Submission.Lib.RationalTwoIsogeny Submission.Lib.TwoDescentArithmetic
open Submission.Lib.TwoIsogenyDescent
abbrev curveTwentyOne := twoModel (25 : ℚ) 144
theorem elliptic_twentyOne : curveTwentyOne.IsElliptic :=
  twoModel_isElliptic (by norm_num) (by norm_num)
private theorem odd_residues {u v : ℤ} (h : IsCoprime u v) :
    ((u : ZMod 16)^8 = 1 ∨ (v : ZMod 16)^8 = 1) := by
  obtain ⟨i,j,h⟩ := h
  have hh : (i : ZMod 2)*u+(j : ZMod 2)*v = 1 := by simpa using congrArg (Int.cast : ℤ → ZMod 2) h
  have hn : ¬(2 ∣ u ∧ 2 ∣ v) := by
    rintro ⟨⟨q,rfl⟩,⟨r,rfl⟩⟩
    simp [show (2 : ZMod 2) = 0 by decide] at hh
  have oddpow (a : ℤ) (ha : ¬2 ∣ a) : (a : ZMod 16)^8 = 1 := by
    obtain ⟨k,hk⟩ := Int.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using ha : ¬Even a)
    rw [hk]
    push_cast
    exact (by decide : ∀ k : ZMod 16, (2*k+1)^8 = 1) _
  by_cases hu : 2 ∣ u
  · exact Or.inr (oddpow _ (fun hv => hn ⟨hu,hv⟩))
  · exact Or.inl (oddpow _ hu)
set_option maxRecDepth 4096 in
private theorem source_class {x y : ℚ} (hx : x ≠ 0) (he : y^2 = x^3+25*x^2+144*x) :
    ∃ q : ℚ, x = q^2 ∨ x = -q^2 ∨ x = 3*q^2 ∨ x = -3*q^2 := by
  obtain ⟨d,e,u,v,w,hd,hde,_,_,huv,hx',hw⟩ := quartic_cover 25 144 (y := y) hx (by
    push_cast; linear_combination he)
  have hdiv : d.natAbs ∣ 144 := Int.natAbs_dvd_natAbs.mpr (show d ∣ (144 : ℤ) from ⟨e,hde⟩)
  have hbound : d.natAbs < 145 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdiv)
  have hsf := Int.squarefree_natAbs.mpr hd
  have h4 : ¬4 ∣ d.natAbs := fun h => (by decide : ¬IsUnit (2 : ℕ)) (hsf 2 h)
  have h9 : ¬9 ∣ d.natAbs := fun h => (by decide : ¬IsUnit (3 : ℕ)) (hsf 3 h)
  have hcases : ∀ i : Fin 145, i.val ∣ 144 → ¬4 ∣ i.val → ¬9 ∣ i.val →
      i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 6 := by decide +kernel
  have hh := hcases ⟨_,hbound⟩ hdiv h4 h9
  change d.natAbs = 1 ∨ d.natAbs = 2 ∨ d.natAbs = 3 ∨ d.natAbs = 6 at hh
  have hbad (D K : ℤ) (hd' : d = D) (he' : e = K)
      (ht : ∀ u v w : ZMod 16, u^8 = 1 ∨ v^8 = 1 →
        w^2 ≠ (D : ZMod 16)*u^4+25*u^2*v^2+(K : ZMod 16)*v^4) : False := by
    rw [hd',he'] at hw
    exact ht _ _ _ (odd_residues huv) (by simpa using congrArg (Int.cast : ℤ → ZMod 16) hw)
  have hgood : d=1 ∨ d= -1 ∨ d=3 ∨ d= -3 := by
    have hsign := Int.natAbs_eq d
    rcases hh with hh|hh|hh|hh <;> rw [hh] at hsign <;> rcases hsign with h|h <;> norm_num at h
    all_goals try omega
    all_goals exfalso; rw [h] at hde
    all_goals first
      | exact hbad 2 72 h (by omega) (by decide)
      | exact hbad (-2) (-72) h (by omega) (by decide)
      | exact hbad 6 24 h (by omega) (by decide)
      | exact hbad (-6) (-24) h (by omega) (by decide)
  refine ⟨(u : ℚ)/v,?_⟩
  rcases hgood with rfl | rfl | rfl | rfl <;> simp [hx']
private theorem dual_class {x y : ℚ} (hx : x ≠ 0) (he : y^2 = x^3-50*x^2+49*x) :
    IsSquare x := by
  obtain ⟨d,e,u,v,w,hd,hde,_,_,huv,hx',hw⟩ := quartic_cover (-50) 49 (y := y) hx (by
    push_cast; linear_combination he)
  have hx₀ : 0 < x := by
    by_contra! hh
    have hneg := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (lt_of_le_of_ne hh hx) (by linarith : x-1 < 0))
      (by linarith : x-49 < 0)
    nlinarith only [he,sq_nonneg y,hneg]
  have hd₀ : 0 < d := by
    by_contra! hh
    have hq : (d : ℚ) ≤ 0 := by exact_mod_cast hh
    exact hx₀.not_ge (hx' ▸ mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg _))
  have hdiv : d.natAbs ∣ 49 := Int.natAbs_dvd_natAbs.mpr (show d ∣ (49 : ℤ) from ⟨e,hde⟩)
  have hbound : d.natAbs < 50 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdiv)
  have h49 : ¬49 ∣ d.natAbs := fun h => (by decide : ¬IsUnit (7 : ℕ)) ((Int.squarefree_natAbs.mpr hd) 7 h)
  have hcases : ∀ i : Fin 50, i.val ∣ 49 → ¬49 ∣ i.val → i.val = 1 ∨ i.val = 7 := by decide
  have hh := hcases ⟨_,hbound⟩ hdiv h49
  change d.natAbs = 1 ∨ d.natAbs = 7 at hh
  have hval : d=1 ∨ d=7 := by omega
  rcases hval with rfl|rfl
  · exact ⟨(u : ℚ)/v,by simpa [sq] using hx'⟩
  · have he' : e = 7 := by omega
    rw [he'] at hw
    have htest : ∀ u v w : ZMod 16, u^8 = 1 ∨ v^8 = 1 →
       w^2 ≠ 7*u^4-50*u^2*v^2+7*v^4 := by decide
    exact (htest _ _ _ (odd_residues huv) (by
      simpa [sub_eq_add_neg] using congrArg (Int.cast : ℤ → ZMod 16) hw)).elim
theorem finite_twentyOne : Finite curveTwentyOne.toAffine.Point := by
  let : curveTwentyOne.IsElliptic := elliptic_twentyOne
  apply finite_points_of_torsion_mod_doubles
  apply torsion_mod_doubles_of_squareclasses (by norm_num) (by norm_num)
  · intro u v hu hv
    left
    exact dual_class (y := v) hu (by linear_combination hv)
  · intro x y hx he
    obtain ⟨q,hq|hq|hq|hq⟩ := source_class hx he
    · exact Or.inl ⟨q,by simpa [sq] using hq⟩
    all_goals right; right
    · have h : curveTwentyOne.toAffine.Nonsingular (-9) 0 :=
        equation_iff_nonsingular.mp <| (twoModel_equation ..).mpr (by norm_num)
      refine ⟨-9,0,h,by norm_num,?_,3*q,by rw [hq]; ring⟩
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,by rw [two_nsmul,add_self_of_Y_eq (by norm_num [twoModel])]⟩
    · have h : curveTwentyOne.toAffine.Nonsingular 12 84 :=
        equation_iff_nonsingular.mp <| (twoModel_equation ..).mpr (by norm_num)
      refine ⟨12,84,h,by norm_num,?_,6*q,by rw [hq]; ring⟩
      apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      refine ⟨4,by decide,?_⟩
      rw [show 4 = 2*2 by decide,mul_nsmul,two_nsmul (some _ _ h),add_self_of_Y_ne (by norm_num [twoModel])]
      rw [two_nsmul,add_self_of_Y_eq]
      norm_num [WeierstrassCurve.Affine.slope,negY,addY,twoModel]
    · have h : curveTwentyOne.toAffine.Nonsingular (-12) 12 :=
        equation_iff_nonsingular.mp <| (twoModel_equation ..).mpr (by norm_num)
      refine ⟨-12,12,h,by norm_num,?_,6*q,by rw [hq]; ring⟩
      apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      refine ⟨4,by decide,?_⟩
      rw [show 4 = 2*2 by decide,mul_nsmul,two_nsmul (some _ _ h),add_self_of_Y_ne (by norm_num [twoModel])]
      rw [two_nsmul,add_self_of_Y_eq]
      norm_num [WeierstrassCurve.Affine.slope,negY,addY,twoModel]
end Submission.Obl.Mazur__exclude_odd_composite_orders
