import Submission.Obl.Mazur__no_stable_cyclic_subgroup.Four
namespace Submission.Obl.Mazur__no_stable_cyclic_subgroup
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {E : WeierstrassCurve ℚ} [DecidableEq K]
/-- The two primitive x-coordinates of the five-subgroup are exchanged by
duplication. Reduce the duplication equation modulo their quadratic polynomial. -/
theorem five_parameters {R S : Geom E} (hS : addOrderOf S = 5) (hs : Stable S) (M : FourModel R) :
    ∃ s p : ℚ, s^3 - (6*p+2)*s - 4*p*M.A = 0 ∧ p*s^2 - 5*p^2 + 2*p - 1 = 0 := by
  let D := 2 • S
  have hS₀ : S ≠ 0 := fun h => by simp [h] at hS
  have hD : addOrderOf D = 5 := by
    rw [show D = 2 • S from rfl, addOrderOf_nsmul' _ (by decide), hS]
    decide
  have hD₀ : D ≠ 0 := fun h => by simp [h] at hD
  have hsum : D+D = 4 • S := by dsimp only [D]; abel
  have he : D+D = -S := by
    apply eq_neg_of_add_eq_zero_left
    rw [hsum, ← succ_nsmul, show 4+1=5 by decide, ← hS, addOrderOf_nsmul_eq_zero]
  obtain ⟨s,p,hsum',hprod⟩ := M.rat_pair hS (by decide) hs 2 (by decide)
  let u := M.coord S
  let v := M.coord D
  change (s : K) = u+v at hsum'
  change (p : K) = u*v at hprod
  have huv : u ≠ v := by
    intro huv
    have hd : (M.d : K) ≠ 0 := by exact_mod_cast M.d_ne
    have hx : S.xRep 0 = D.xRep 0 :=
      sub_left_inj.mp ((div_left_inj₀ hd).mp huv)
    rcases eq_or_neg_of_x hS₀ hD₀ hx with h | h
    · have hh := nsmul_inj_mod.mp ((one_nsmul S).trans h : 1 • S = 2 • S)
      norm_num [hS] at hh
    · have h3 : 3 • S = 0 := by rw [show 3 • S = S+D by dsimp only [D]; abel, h, neg_add_cancel]
      have hh := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h3
      norm_num [hS] at hh
  have h₁ := M.coord_double (P := S) (by simpa only [← two_nsmul] using hD₀)
  rw [← two_nsmul] at h₁
  have h₂ := M.coord_double (P := D) (by simpa [he] using hS₀)
  rw [he, M.neg_coord] at h₂
  change 4*u*(u^2+M.A*u+1)*v = (u^2-1)^2 at h₁
  change 4*v*(v^2+M.A*v+1)*u = (v^2-1)^2 at h₂
  have hlin : (s : K)^3 - (6*(p : K)+2)*(s : K) - 4*(p : K)*M.A = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr huv)
    rw [hsum',hprod]
    linear_combination h₂ - h₁
  have hconst : (p : K)*(s : K)^2 - 5*(p : K)^2 + 2*(p : K) - 1 = 0 := by
    rw [hsum',hprod] at hlin ⊢
    linear_combination u*hlin + h₁
  exact ⟨s,p,by exact_mod_cast hlin,by exact_mod_cast hconst⟩
/-- A stable generator of order 20 produces a point off the six rational cusps
of the model y²=x³-2x²+5x. -/
theorem level20_point [E.IsElliptic] {P : Geom E} (hP : addOrderOf P = 20) (hs : Stable P) :
    ∃ x y : ℚ, y^2 = x^3-2*x^2+5*x ∧ x ∉ ({0,1,5} : Finset ℚ) := by
  let R := 5 • P
  let S := 4 • P
  have hR : addOrderOf R = 4 := by
    rw [show R = 5 • P from rfl, addOrderOf_nsmul_of_dvd (by decide) (by rw [hP]; decide), hP]
  have hS : addOrderOf S = 5 := by
    rw [show S = 4 • P from rfl, addOrderOf_nsmul_of_dvd (by decide) (by rw [hP]; decide), hP]
  obtain ⟨M⟩ := fourModel_exists hR (hs.nsmul 5)
  obtain ⟨s,p,hlin,he⟩ := five_parameters hS (hs.nsmul 4) M
  refine ⟨5*p,5*p*s,?_,?_⟩
  · linear_combination 25*p*he
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h|h|h)
    · have hp : p = 0 := by linarith
      norm_num [hp] at he
    all_goals
      apply M.disc
      first | have hp : p = 1/5 := by linarith | have hp : p = 1 := by linarith
      rw [hp] at he hlin
      have hs2 : s^2 = 4 := by linarith
      rw [pow_succ s 2, hs2] at hlin
      first
      | rw [show M.A = s by linarith, hs2]
      | rw [show M.A = -s by linarith, neg_sq, hs2]
end Submission.Obl.Mazur__no_stable_cyclic_subgroup
