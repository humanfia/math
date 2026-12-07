import Submission.Obl.Mazur__no_stable_cyclic_subgroup.Four
namespace Submission.Obl.Mazur__no_stable_cyclic_subgroup
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {E : WeierstrassCurve ℚ} [DecidableEq K]
/-- The two primitive x-coordinates of a stable eight-subgroup have product one in
the four-subgroup normalization. Their sum gives a square root of 4(A+2). -/
theorem eight_parameter {Q : Geom E} (hQ : addOrderOf Q = 8) (hs : Stable Q)
    (M : FourModel (Q+Q)) : ∃ t : ℚ, (t-2)^2 = 4*(M.A+2) := by
  obtain ⟨t,_,ht,_⟩ := M.rat_pair hQ (by decide) hs 3 (by decide)
  have hT : (Q+Q)+(Q+Q) = 4 • Q := by abel
  have hTo : addOrderOf ((Q+Q)+(Q+Q)) = 2 := by
    rw [hT, addOrderOf_nsmul_of_dvd (by decide) (by rw [hQ]; decide), hQ]
  have hQ₀ : Q ≠ 0 := fun h => by simp [h] at hQ
  have h2 : Q+Q ≠ 0 := fun h => M.two_ne (by rw [h, zero_add])
  have hx : Q.xRep 0 ≠ ((Q+Q)+(Q+Q)).xRep 0 := by
    intro he
    rcases eq_or_neg_of_x hQ₀ M.two_ne he with h | h
    · have hh := congrArg addOrderOf h
      omega
    · have hh := congrArg addOrderOf h
      rw [addOrderOf_neg] at hh
      omega
  have hprod := M.coord_add_two hQ₀ hx
  rw [hT, show Q+4 • Q = 5 • Q by abel] at hprod
  rw [M.coord_nsmul_congr (i := 5) (j := 3) hQ (by decide)] at hprod
  have hd := M.coord_double h2
  rw [M.one_coord, mul_one] at hd
  let u := M.coord Q
  let v := M.coord (3 • Q)
  change v*u = 1 at hprod
  change (t : K) = u+v at ht
  change 4*u*(u^2+M.A*u+1) = (u^2-1)^2 at hd
  have hu : u ≠ 0 := fun h => by simp [h] at hprod
  have hv : v = 1/u := (eq_div_iff hu).mpr hprod
  refine ⟨t, ?_⟩
  have he : ((t : K)-2)^2 = 4*((M.A : K)+2) := by
    rw [ht,hv]
    field_simp
    linear_combination -hd
  exact_mod_cast he
/-- The normalized x-coordinate of the stable three-subgroup satisfies the
three-division quartic. -/
theorem three_parameter {R S : Geom E} (hS : addOrderOf S = 3) (hs : Stable S)
    (M : FourModel R) :
    ∃ v : ℚ, 3*v^4+4*M.A*v^3+6*v^2-1 = 0 := by
  obtain ⟨v,hv⟩ := M.rat_coord (hs.rat_x hS (by decide) (by decide))
  have hz : 3 • S = 0 := hS ▸ addOrderOf_nsmul_eq_zero S
  have he : S+S = -S := eq_neg_of_add_eq_zero_left (by convert hz using 1; abel)
  have hS₀ : S ≠ 0 := fun h => by simp [h] at hS
  have hd := M.coord_double (P := S) (by simpa [he] using hS₀)
  rw [he, M.neg_coord, ← hv] at hd
  have he' : 3*(v : K)^4+4*(M.A : K)*(v : K)^3+6*(v : K)^2-1 = 0 := by
    linear_combination hd
  exact ⟨v, by exact_mod_cast he'⟩
/-- A stable generator of order 24 produces a point off the eight rational cusps
of the model y²=x(x+3)(x-1). -/
theorem level24_point [E.IsElliptic] {P : Geom E} (hP : addOrderOf P = 24) (hs : Stable P) :
    ∃ x y : ℚ, y^2 = x*(x+3)*(x-1) ∧ x ∉ ({0,1,-3,-1,3} : Finset ℚ) := by
  let Q := 3 • P
  let S := 8 • P
  let R := Q+Q
  have hQ : addOrderOf Q = 8 := by
    rw [show Q = 3 • P from rfl, addOrderOf_nsmul_of_dvd (by decide) (by rw [hP]; decide), hP]
  have hS : addOrderOf S = 3 := by
    rw [show S = 8 • P from rfl, addOrderOf_nsmul_of_dvd (by decide) (by rw [hP]; decide), hP]
  have hR : addOrderOf R = 4 := by
    rw [show R = 2 • Q from (two_nsmul Q).symm, addOrderOf_nsmul_of_dvd (by decide) (by rw [hQ]; decide), hQ]
  have hsQ := hs.nsmul 3
  have hsR : Stable R := by simpa only [R,Q,two_nsmul] using hsQ.nsmul 2
  obtain ⟨M⟩ := fourModel_exists hR hsR
  obtain ⟨t,ht⟩ := eight_parameter hQ hsQ M
  obtain ⟨v,hv⟩ := three_parameter hS (hs.nsmul 8) M
  have hdisc := M.disc
  have hn : -3*v ∉ ({0,1,-3,-1,3} : Finset ℚ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h|h|h|h|h)
    · have hv₀ : v = 0 := by linarith
      norm_num [hv₀] at hv
    all_goals
      apply hdisc
      first
      | have h' : v = -(1/3) := by linarith
      | have h' : v = 1 := by linarith
      | have h' : v = 1/3 := by linarith
      | have h' : v = -1 := by linarith
      rw [h'] at hv
      norm_num at hv
      first
      | rw [show M.A = 2 by linarith]; norm_num
      | rw [show M.A = -2 by linarith]; norm_num
  have hv₁ : 1-v ≠ 0 := fun e => hn (by simp [show v = 1 by linarith])
  refine ⟨-3*v, 3*(t-2)*v^2/(1-v), ?_, hn⟩
  field_simp
  linear_combination v^4*ht + v*hv
end Submission.Obl.Mazur__no_stable_cyclic_subgroup
