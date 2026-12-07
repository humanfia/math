import Submission.Obl.Mazur__no_stable_cyclic_subgroup.EvenRank
import Submission.Lib.TwoIsogenyHeight
namespace Submission.Obl.Mazur__no_stable_cyclic_subgroup
open Submission.Lib.TwoDescentArithmetic Submission.Lib.TwoIsogenyDescent
open Submission.Lib.TwoIsogenyHeight Submission.Lib.RationalTwoIsogeny
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
private theorem quartic_at_seven {u v w : ℤ} (hc : IsCoprime u v)
    (hw : w^2 = -u^4-42*u^2*v^2+7*v^4) : False := by
  have hm : (w : ZMod 7)^2 = -(u : ZMod 7)^4 := by
    have hm := congrArg (Int.cast (R := ZMod 7)) hw
    push_cast at hm
    simpa only [show (42 : ZMod 7) = 0 by decide,show (7 : ZMod 7) = 0 by decide,
      zero_mul,add_zero,sub_zero] using hm
  have ht : ∀ u w : ZMod 7, w^2 = -u^4 → u = 0 ∧ w = 0 := by decide
  obtain ⟨hu,hw'⟩ := ht _ _ hm
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hu
  obtain ⟨l,hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hw'
  have hd : (7 : ℤ) ∣ v^4 := by
    refine ⟨l^2+49*k^4+42*k^2*v^2,?_⟩
    rw [hk,hl] at hw
    apply mul_left_cancel₀ (by decide : (7 : ℤ) ≠ 0)
    linear_combination -hw
  have h7 := hc.isUnit_of_dvd' (show (7 : ℤ) ∣ u from ⟨k,hk⟩) (Int.Prime.dvd_pow' (by decide : Nat.Prime 7) hd)
  exact (by decide : ¬ IsUnit (7 : ℤ)) h7
private theorem level49_source {x y : ℚ} (hx : x ≠ 0) (he : y^2 = x^3+21*x^2+112*x) :
    IsSquare x ∨ IsSquare (112/x) := by
  have hpos : 0 < x := by
    by_contra! hn
    have hneg : x < 0 := lt_of_le_of_ne hn hx
    nlinarith [mul_neg_of_neg_of_pos hneg (show 0 < (2*x+21)^2+7 by positivity),sq_nonneg y]
  obtain ⟨d,e,u,v,w,hsf,hde,_,_,hc,hx',hw⟩ :=
    quartic_cover 21 112 (y := y) hx (by push_cast; linear_combination he)
  have hd : 0 < d := by
    by_contra! h
    exact hpos.not_ge (hx' ▸ mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (sq_nonneg _))
  have hdvd : d ∣ 112 := ⟨e,hde⟩
  have hnot := Int.squarefree_iff_prime_sq_not_dvd.mp hsf 2 Nat.prime_two
  have hds : d = 1 ∨ d = 7 ∨ d = 2 ∨ d = 14 := by
    have hm := Int.le_of_dvd (by decide : (0 : ℤ) < 112) hdvd
    revert hdvd hnot
    interval_cases d <;> decide
  rcases hds with rfl | rfl | h
  · exact .inl (by simpa [hx'] using IsSquare.sq ((u : ℚ)/v))
  · refine .inr ⟨4*((u : ℚ)/v)⁻¹,?_⟩
    rw [hx']; push_cast; rw [div_eq_mul_inv,mul_inv,← inv_pow]; ring
  exfalso
  have he' : e = 56 ∨ e = 8 := by rcases h with rfl | rfl <;> omega
  exact quartic_even_obstruction hc hw (by decide) (by rcases h with rfl | rfl <;> decide)
    (by rcases he' with rfl | rfl <;> decide)
private theorem level49_finite : Finite (twoModel (21 : ℚ) 112).toAffine.Point := by
  let E := twoModel (21 : ℚ) 112
  let hb : (112 : ℚ) ≠ 0 := by norm_num
  let hD : (21 : ℚ)^2-4*112 ≠ 0 := by norm_num
  let : E.IsElliptic := twoModel_isElliptic hb hD
  apply finite_points_of_torsion_mod_doubles E
  apply torsion_mod_doubles_of_squareclasses hb hD
  · intro x y hx he
    obtain ⟨d,e,u,v,w,_,hde,_,_,hc,hx',hw⟩ :=
      quartic_cover (-42) (-7) (y := y) hx (by push_cast; linear_combination he)
    have hdvd : d ∣ 7 := ⟨-e,by linear_combination -hde⟩
    have hbnd : d.natAbs ≤ 7 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hdvd)
    have hds : d = 1 ∨ d = -7 ∨ d = -1 ∨ d = 7 := by
      have hl : -7 ≤ d := by omega
      have hr : d ≤ 7 := by omega
      revert hdvd
      interval_cases d <;> decide
    rcases hds with rfl | rfl | rfl | rfl
    · exact .inl (by simpa [hx'] using IsSquare.sq ((u : ℚ)/v))
    · refine .inr ⟨((u : ℚ)/v)⁻¹,?_⟩
      rw [hx']; push_cast; rw [div_eq_mul_inv,mul_inv,← inv_pow]; ring
    · exfalso
      apply quartic_at_seven hc (w := w)
      rw [show e = 7 by omega] at hw
      linear_combination hw
    · exfalso
      apply quartic_at_seven hc.symm (w := w)
      rw [show e = -1 by omega] at hw
      linear_combination hw
  · intro x y hx he
    rcases level49_source hx he with h | h
    · exact .inl h
    · exact .inr (.inl h)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem no_square49 {x y : ℚ} (hx : x ≠ 0) (he : y^2 = x^3+21*x^2+112*x)
    (hs : IsSquare x) : False := by
  let E := twoModel (21 : ℚ) 112
  let : E.IsElliptic := twoModel_isElliptic (by norm_num) (by norm_num)
  let : Finite E.toAffine.Point := level49_finite
  have h : E.toAffine.Nonsingular x y := equation_iff_nonsingular.mp ((twoModel_equation ..).mpr he)
  have ht : IsOfFinAddOrder (some x y h) := isOfFinAddOrder_of_finite _
  have hH := torsion_height_le 21 112 (by decide) (by decide) 6886 (by decide) (by decide) (by decide)
    (some x y h) ht
  obtain ⟨r,hr⟩ := hs
  replace hr : x = r^2 := by simpa only [sq] using hr
  have hr₀ : r ≠ 0 := fun e => hx (by simp [hr,e])
  change max |x.num| (x.den : ℤ) ≤ 6886 at hH
  rw [hr,Rat.num_pow,Rat.den_pow] at hH
  have hnu := le_trans (le_max_left ..) hH
  have hde := le_trans (le_max_right ..) hH
  rw [Int.abs_eq_natAbs,Int.natAbs_pow] at hnu
  have hnu' : r.num.natAbs^2 ≤ 6886 := by exact_mod_cast hnu
  have hde' : r.den^2 ≤ 6886 := by exact_mod_cast hde
  have bound (n : ℕ) (hn : n^2 ≤ 6886) : n < 83 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  let i : Fin 83 := ⟨r.num.natAbs,bound _ hnu'⟩
  let j : Fin 83 := ⟨r.den,bound _ hde'⟩
  have hquart : IsSquare (r.num^4 + 21*r.num^2*(r.den : ℤ)^2+112*(r.den : ℤ)^4) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨y*(r.den : ℚ)^2/r,?_⟩
    rw [hr] at he
    have hr' := r.num_div_den
    have hdn : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have hrn := (div_eq_iff hdn).mp hr'
    push_cast
    rw [hrn]
    field_simp
    linear_combination -he
  have test : ∀ i j : Fin 83, 0 < j.val →
      ¬ IsSquare ((i.val : ℤ)^4 + 21*(i.val : ℤ)^2*(j.val : ℤ)^2+112*(j.val : ℤ)^4) := by decide +kernel
  apply test i j r.den_pos
  dsimp only [i,j]
  simpa only [← Int.abs_eq_natAbs, Even.pow_abs (by decide : Even 4), Even.pow_abs (by decide : Even 2)] using hquart
theorem rational_points_49 (x y : ℚ) (he : y^2=x^3+21*x^2+112*x) : x = 0 := by
  by_contra hx
  rcases level49_source hx he with h | h
  · exact no_square49 hx he h
  · apply no_square49 (x := 112/x) (y := 112*y/x^2) (div_ne_zero (by norm_num) hx) _ h
    field_simp
    linear_combination he
end Submission.Obl.Mazur__no_stable_cyclic_subgroup
