import Submission.Obl.Mazur__no_stable_cyclic_subgroup.PrimeParameters
import Submission.Obl.Mazur__no_stable_cyclic_subgroup.RationalRoot
namespace Submission.Obl.Mazur__no_stable_cyclic_subgroup
namespace OddCoordinates
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Polynomial
variable {E : WeierstrassCurve ℚ}
private theorem invariants_ne [E.IsElliptic] {t : ℚ}
    (hj : E.j*t = (t^2+13*t+49)*(t^2+5*t+1)^3) : E.c₄ ≠ 0 ∧ E.c₆ ≠ 0 := by
  obtain ⟨h1,h2,h3⟩ := seven_regular t
  constructor
  · intro he
    rw [E.j_eq_zero he,zero_mul] at hj
    exact mul_ne_zero h1 (pow_ne_zero 3 h2) hj.symm
  · intro he
    have hc := E.c_relation
    rw [he,zero_pow (by decide),sub_zero] at hc
    have hJ : E.j = 1728 := by rw [WeierstrassCurve.j_eq,← hc]; field_simp [E.isUnit_Δ.ne_zero]
    rw [hJ] at hj
    exact pow_ne_zero 2 h3 (by linear_combination -hj)
private theorem same_orbit {d e : K} (hd : d ≠ 0) (hd' : d ≠ 1) (he : e ≠ 0) (he' : e ≠ 1)
    (h : traceSeven d = traceSeven e) : d = e ∨ d = (e-1)/e ∨ d = 1/(1-e) := by
  have h1 := sub_ne_zero.mpr hd'
  have h2 := sub_ne_zero.mpr he'
  have h3 := sub_ne_zero.mpr he'.symm
  unfold traceSeven at h
  field_simp at h
  have hf : (d-e)*(e*d-e+1)*((e-1)*d+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hf with hh | hh
  · rcases mul_eq_zero.mp hh with hh | hh
    · exact Or.inl (sub_eq_zero.mp hh)
    · exact Or.inr (Or.inl ((eq_div_iff he).mpr (by linear_combination hh)))
  · exact Or.inr (Or.inr ((eq_div_iff h3).mpr (by linear_combination -hh)))
variable [DecidableEq K]
private theorem points_of_equal_d {P Q : Geom E} (hP : addOrderOf P = 7)
    (hQ : addOrderOf Q = 7) (h4 : E.c₄ ≠ 0) (h6 : E.c₆ ≠ 0) (h : dSeven P = dSeven Q) :
    P = Q ∨ P = -Q := by
  let W := E.baseChange K
  have hp : 4 < addOrderOf P := by omega
  have hq : 4 < addOrderOf Q := by omega
  obtain ⟨kp,bp⟩ := seven_coefficients hP
  obtain ⟨kq,bq⟩ := seven_coefficients hQ
  have hM : model P = model Q := by rw [tate_model hp,tate_model hq,kp,kq,bp,bq,h]
  have hgP := (model_equations hp).1
  have hgQ := (model_equations hq).1
  have hm4 := cubic_c₄ W (x P 1) hgP
  have hm6 := cubic_c₆ W (x P 1) hgP
  change (model P).c₄ * (gap P)^2 = W.c₄ at hm4
  change (model P).c₆ * (gap P)^3 = W.c₆ at hm6
  rw [hM] at hm4 hm6
  have hw4 : W.c₄ ≠ 0 := by
    change (E.map _).c₄ ≠ 0
    rw [map_c₄]; exact (_root_.map_ne_zero _).mpr h4
  have hw6 : W.c₆ ≠ 0 := by
    change (E.map _).c₆ ≠ 0
    rw [map_c₆]; exact (_root_.map_ne_zero _).mpr h6
  have h2 : (gap P)^2 = (gap Q)^2 :=
    mul_left_cancel₀ ((mul_ne_zero_iff.mp (hm4 ▸ hw4)).1) (hm4.trans (cubic_c₄ W _ hgQ).symm)
  have h3 : (gap P)^3 = (gap Q)^3 :=
    mul_left_cancel₀ ((mul_ne_zero_iff.mp (hm6 ▸ hw6)).1) (hm6.trans (cubic_c₆ W _ hgQ).symm)
  have he : gap P = gap Q := by
    rw [pow_succ (gap P) 2,pow_succ (gap Q) 2,h2] at h3
    exact mul_left_cancel₀ (pow_ne_zero 2 hgQ) h3
  have ha := congrArg WeierstrassCurve.a₂ hM
  change (W.b₂/4+3*x P 1)/gap P = (W.b₂/4+3*x Q 1)/gap Q at ha
  rw [he,div_left_inj₀ hgQ] at ha
  have hx : x P 1 = x Q 1 := by linear_combination ha / 3
  exact eq_or_neg_of_x (fun e => by simp [e] at hP) (fun e => by simp [e] at hQ)
    (by simpa only [x,one_nsmul] using hx)
/-- On one rational curve the descended order-seven parameter determines the line. -/
theorem same_line_of_trace [E.IsElliptic] {P Q : Geom E} (hP : addOrderOf P = 7)
    (hQ : addOrderOf Q = 7) {t : ℚ} (hj : E.j*t = (t^2+13*t+49)*(t^2+5*t+1)^3)
    (ht : traceSeven (dSeven P) = traceSeven (dSeven Q)) : P ∈ AddSubgroup.zmultiples Q := by
  obtain ⟨h4,h6⟩ := invariants_ne hj
  obtain ⟨d0,d1⟩ := dSeven_ne hP
  obtain ⟨e0,e1⟩ := dSeven_ne hQ
  have aux (i : ℕ) (hi : addOrderOf (i • Q) = 7) (h : dSeven P = dSeven (i • Q)) :
      P ∈ AddSubgroup.zmultiples Q := by
    have hm := (AddSubgroup.zmultiples Q).nsmul_mem (AddSubgroup.mem_zmultiples Q) i
    rcases points_of_equal_d hP hi h4 h6 h with h' | h'
    · exact h' ▸ hm
    · exact h' ▸ (AddSubgroup.zmultiples Q).neg_mem hm
  rcases same_orbit d0 d1 e0 e1 ht with h | h | h
  · apply aux 1
    · simpa only [one_nsmul] using hQ
    · simpa only [one_nsmul] using h
  · apply aux 2
    · rw [addOrderOf_nsmul' _ (by decide),hQ]; decide
    · rw [(dSeven_rotate hQ).1,h]
  · apply aux 3
    · rw [addOrderOf_nsmul' _ (by decide),hQ]; decide
    · rw [(dSeven_rotate hQ).2,h]
end OddCoordinates
end Submission.Obl.Mazur__no_stable_cyclic_subgroup
