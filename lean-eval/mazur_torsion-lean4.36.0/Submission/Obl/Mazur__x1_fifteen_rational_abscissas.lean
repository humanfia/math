import Submission.Lib.TwoIsogenyHeight
import Submission.Lib.TwoIsogenyDescent.Finite
import Submission.Lib.TwoIsogenyDescent.Halving
namespace Submission.Obl.Mazur__x1_fifteen_rational_abscissas
open Submission.Lib.TwoDescentArithmetic Submission.Lib.TwoIsogenyDescent
open Submission.Lib.RationalTwoIsogeny WeierstrassCurve.Affine
private theorem impossible_cover (d a e : ℤ)
    (test : ∀ U V W : ZMod 16, W^2 = d*U^4+a*U^2*V^2+e*V^4 →
      8*U = 0 ∧ 8*V = 0) {u v w : ℤ} (hc : IsCoprime u v)
    (h : w^2 = d*u^4+a*u^2*v^2+e*v^4) : False := by
  obtain ⟨hu,hv⟩ := test u v w (by simpa using congrArg (Int.castRingHom (ZMod 16)) h)
  obtain ⟨p,q,hh⟩ := hc
  have hb : (p : ZMod 16)*u + q*v = 1 := by simpa using congrArg (Int.castRingHom (ZMod 16)) hh
  exact (by decide : (8:ZMod 16) ≠ 0) (by linear_combination -8*hb+(p:ZMod 16)*hu+(q:ZMod 16)*hv)
private lemma square_fifteen {x y : ℚ} (hx : x ≠ 0) (he : y^2 = x*(x^2-7*x+16)) :
    IsSquare x := by
  obtain ⟨d,e,u,v,w,hd,hde,hu,hv,hcop,hx',hw⟩ := quartic_cover (-7) 16 (y := y) hx
    (by push_cast; linear_combination he)
  have hxpos : 0 < x := by
    have : 0 < x^2-7*x+16 := by nlinarith [sq_nonneg (2*x-7)]
    exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_right this).mp (he ▸ sq_nonneg y)) (Ne.symm hx)
  have hdpos : 0 < d := by
    have : (0:ℚ) < d := pos_of_mul_pos_left (hx' ▸ hxpos) (sq_nonneg _)
    exact_mod_cast this
  have hdiv : d ∣ 2 := (hd.dvd_pow_iff_dvd (by decide : 4 ≠ 0)).mp ⟨e,hde⟩
  have hle := Int.le_of_dvd (by decide : (0:ℤ)<2) hdiv
  interval_cases d
  · exact ⟨(u:ℚ)/v,by simpa [pow_two] using hx'⟩
  · have h' : e = 8 := by linarith
    subst e
    exact (impossible_cover 2 (-7) 8 (by decide +kernel) hcop hw).elim
private abbrev dualModel := twoModel (14:ℚ) (-15)
private lemma dual_finite : Finite dualModel.toAffine.Point := by
  let : dualModel.IsElliptic := twoModel_isElliptic (by norm_num) (by norm_num)
  apply finite_points_of_torsion_mod_doubles
  apply torsion_mod_doubles_of_squareclasses (by norm_num) (by norm_num)
  · intro u v hu he
    have hh := square_fifteen (x := u/4) (y := v/8) (div_ne_zero hu (by decide))
      (by linear_combination he/64)
    obtain ⟨s,hs⟩ := hh
    exact .inl ⟨2*s,by linear_combination 4*hs⟩
  · intro x y hx he
    obtain ⟨d,e,u,v,w,hd,hde,hu,hv,hcop,hx',hw⟩ := quartic_cover 14 (-15) (y := y) hx
      (by push_cast; linear_combination he)
    have hdiv : d ∣ 15 := by simpa using (show d ∣ (-15:ℤ) from ⟨e,hde⟩)
    have hp := Int.le_of_dvd (by decide : (0:ℤ)<15) hdiv
    have hn := Int.le_of_dvd (by decide : (0:ℤ)<15) ((neg_dvd).mpr hdiv)
    have hlow : -15 ≤ d := by omega
    have hd' : d = 1 ∨ d = -15 ∨ d = 5 ∨ d = -3 ∨
        d = -1 ∨ d = 15 ∨ d = 3 ∨ d = -5 := by
      interval_cases d <;> norm_num at *
    rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨(u:ℚ)/v,by simpa [pow_two] using hx'⟩
    · refine .inr (.inl ⟨(v:ℚ)/u,?_⟩)
      have hu' : (u:ℚ) ≠ 0 := by exact_mod_cast hu
      have hv' : (v:ℚ) ≠ 0 := by exact_mod_cast hv
      rw [hx']; push_cast; field_simp
    · have hpt := equation_iff_nonsingular (W := dualModel.toAffine) (x := 5) (y := 20) |>.mp
        ((twoModel_equation ..).mpr (by norm_num))
      refine .inr (.inr ⟨5,20,hpt,by decide,?_,5*u/v,?_⟩)
      · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4,by decide,by
          rw [show 4 = 2*2 by rfl,mul_smul,two_nsmul,two_nsmul]
          rw [Point.add_self_of_Y_ne (by norm_num [dualModel,twoModel,negY])]
          apply Point.add_self_of_Y_eq
          norm_num [dualModel,twoModel,negY,addY,negAddY,addX,WeierstrassCurve.Affine.slope]⟩
      · rw [hx']; push_cast; ring
    · have hpt := equation_iff_nonsingular (W := dualModel.toAffine) (x := -3) (y := 12) |>.mp
        ((twoModel_equation ..).mpr (by norm_num))
      refine .inr (.inr ⟨-3,12,hpt,by decide,?_,(-3)*u/v,?_⟩)
      · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4,by decide,by
          rw [show 4 = 2*2 by rfl,mul_smul,two_nsmul,two_nsmul]
          rw [Point.add_self_of_Y_ne (by norm_num [dualModel,twoModel,negY])]
          apply Point.add_self_of_Y_eq
          norm_num [dualModel,twoModel,negY,addY,negAddY,addX,WeierstrassCurve.Affine.slope]⟩
      · rw [hx']; push_cast; ring
    all_goals
      obtain rfl : e = _ := by solve | exact (show e = 15 by linarith) |
        exact (show e = -1 by linarith) | exact (show e = -5 by linarith) |
        exact (show e = 3 by linarith)
      exact (impossible_cover _ _ _ (by decide +revert +kernel) hcop hw).elim
private abbrev primalModel := twoModel (-7:ℚ) 16
private lemma primal_finite : Finite primalModel.toAffine.Point := by
  let := dual_finite
  let g (P : dualModel.toAffine.Point) := (P.xRep 0 + 14 - 15/P.xRep 0)/4
  let f (P : primalModel.toAffine.Point) := P.xRep 0
  apply Set.finite_univ_iff.mp (Set.Finite.of_finite_fibers f ?_ ?_)
  · apply ((Set.finite_range g).insert 0 |>.insert 1).subset
    rintro _ ⟨P,_,rfl⟩
    rcases P with _ | ⟨x,y,h⟩
    · exact Set.mem_insert 1 _
    change x ∈ _
    by_cases hx : x = 0
    · exact .inr (.inl hx)
    have he : y^2 = x*(x^2-7*x+16) := by linear_combination (twoModel_equation ..).mp h.1
    obtain ⟨s,hs⟩ := square_fifteen hx he
    obtain ⟨z,w,hz,hw,hi,_⟩ := square_preimage 14 (-15) (by decide)
      (x := 4*x) (y := 8*y) (s := 2*s)
      (mul_ne_zero (by decide) (fun h => hx (by simp [hs,h])))
      (by linear_combination 4*hs) (by linear_combination 64*he)
    let : dualModel.IsElliptic := twoModel_isElliptic (by norm_num) (by norm_num)
    have hg : dualModel.toAffine.Nonsingular z w := equation_iff_nonsingular (W := dualModel.toAffine) |>.mp
      ((twoModel_equation ..).mpr (by linear_combination hw))
    refine .inr (.inr ⟨Point.some z w hg,?_⟩)
    change (z+14-15/z)/4 = x
    linear_combination -hi/4
  · intro z _
    simpa only [Set.univ_inter, f, Set.preimage, Set.mem_singleton_iff] using (finite_preimage_xRep0 (W := primalModel.toAffine) z)
private def possibleAbscissas : Finset ℚ := {0,4}
set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem small_abscissas : ∀ i : Fin (2*670+1), ∀ j : Fin (25+1),
    let m : ℤ := (i.val:ℤ)-670
    let v : ℤ := j.val
    0 < v → IsSquare (m^3+(-7)*m^2*v^2+16*m*v^4) → (m:ℚ)/v^2 ∈ possibleAbscissas := by
  decide +kernel
theorem model_fifteen_points (x y : ℚ) (he : y^2 = x*(x^2-7*x+16)) :
    x = 0 ∨ x = 4 := by
  let : primalModel.IsElliptic := twoModel_isElliptic (by norm_num) (by norm_num)
  let := primal_finite
  have hpt : primalModel.toAffine.Nonsingular x y := equation_iff_nonsingular (W := primalModel.toAffine) |>.mp
    ((twoModel_equation ..).mpr (by linear_combination he))
  have htor : IsOfFinAddOrder (Point.some x y hpt) := isOfFinAddOrder_of_finite (G := primalModel.toAffine.Point) _
  have hh := Submission.Lib.TwoIsogenyHeight.torsion_height_le (-7) 16 (by norm_num)
    (by norm_num) 670 (by decide) (by norm_num) (by norm_num)
    (Point.some x y hpt) htor
  change ratHeight x ≤ 670 at hh
  have hmem := Submission.Lib.TwoIsogenyHeight.x_mem_of_bounded_square_test (-7) 16 670 25
    (by decide) possibleAbscissas small_abscissas (y := y) (by push_cast; linear_combination he) hh
  simpa [possibleAbscissas] using hmem
end Submission.Obl.Mazur__x1_fifteen_rational_abscissas
theorem Submission.Mazur.x1_fifteen_rational_abscissas :
    ∀ x y : ℚ, y^2 = x*(x^2-7*x+16) → x = 0 ∨ x = 4 :=
  Submission.Obl.Mazur__x1_fifteen_rational_abscissas.model_fifteen_points
