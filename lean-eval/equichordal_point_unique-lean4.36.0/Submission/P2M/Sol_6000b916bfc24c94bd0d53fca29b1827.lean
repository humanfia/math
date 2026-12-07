import Submission.P2M.Context_6792b63158e44978874d580f2140279c
import Submission.Theorems.Thm_Geometry_Equichordal_fanWord_centers_reflected_separation
import Mathlib.Tactic
                                                                             
                     

open Geometry.Equichordal

private lemma horizontal_tube_bound (P Q A r : ℝ) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hr : 0 < r) (hsmall : A * r ^ 2 ≤ 1 / 2)
    (k : ℤ) (f : ℂ → ℂ × ℂ) (hf : FanMajorantBound P Q A r k f)
    (z : ℂ) (hz : ‖z‖ < r) : ‖(f z).1 - fanHalfCenter k‖ ≤ 4 * P * r ^ 2 := by
  have hsq : ‖z‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg z]
  have hnum : P * ‖z‖ ^ 2 ≤ P * r ^ 2 := mul_le_mul_of_nonneg_left hsq hP
  have hden : 1 / 2 ≤ 1 - A * ‖z‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq hA
    linarith
  refine (hf z hz).1.trans ?_
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 - A * ‖z‖ ^ 2))).2
  have hden2 : 0 ≤ (1 - A * ‖z‖ ^ 2) ^ 2 - 1 / 4 := by nlinarith
  have hprod := mul_nonneg (mul_nonneg hP (sq_nonneg r)) hden2
  nlinarith

theorem _root_.P2M_Sol_6000b916bfc24c94bd0d53fca29b1827.solution (P Q A r : ℝ) (hP : 0 ≤ P) (hA : 0 ≤ A) (hr : 0 < r)
    (hsmall : A * r ^ 2 ≤ 1 / 2) (hsep : 8 * P * r ^ 2 < 1)
    (u v : List Bool) (f g : ℂ → ℂ × ℂ)
    (hf : FanMajorantBound P Q A r (fanWordIndex 0 u) f)
    (hg : FanMajorantBound P Q A r (fanWordIndex 0 v) g)
    (b z t : ℂ)
    (heq : semiProjectivePoint b (f z).1 (f z).2 =
      -semiProjectivePoint b (g t).1 (g t).2) :
    r ≤ max ‖z‖ ‖t‖ := by
  by_contra h
  have hmax : max ‖z‖ ‖t‖ < r := lt_of_not_ge h
  have hz : ‖z‖ < r := (le_max_left _ _).trans_lt hmax
  have ht : ‖t‖ < r := (le_max_right _ _).trans_lt hmax
  have hfbound := horizontal_tube_bound P Q A r hP hA hr hsmall _ f hf z hz
  have hgbound := horizontal_tube_bound P Q A r hP hA hr hsmall _ g hg t ht
  have hx : (f z).1 = -(g t).1 := congrArg Prod.fst heq
  have hsum : fanHalfCenter (fanWordIndex 0 u) + fanHalfCenter (fanWordIndex 0 v) =
      (fanHalfCenter (fanWordIndex 0 u) - (f z).1) +
      (fanHalfCenter (fanWordIndex 0 v) - (g t).1) := by rw [hx]; ring
  have hbound : ‖fanHalfCenter (fanWordIndex 0 u) + fanHalfCenter (fanWordIndex 0 v)‖ ≤
      8 * P * r ^ 2 := by
    rw [hsum]
    have htri := norm_add_le (fanHalfCenter (fanWordIndex 0 u) - (f z).1)
      (fanHalfCenter (fanWordIndex 0 v) - (g t).1)
    rw [norm_sub_rev (fanHalfCenter (fanWordIndex 0 u)),
      norm_sub_rev (fanHalfCenter (fanWordIndex 0 v))] at htri
    linarith
  exact (not_lt_of_ge (fanWord_centers_reflected_separation.2 u v))
    (hbound.trans_lt hsep)

