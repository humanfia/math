import Submission.Obl.Mazur__x13_affine_two_separation.SeedNorm
import Submission.Obl.Mazur__x13_affine_two_separation.SeedUnits
import Submission.Obl.Mazur__x13_affine_two_separation.Budget
import Submission.Obl.Mazur__x13_affine_two_separation.PairPowers
namespace Submission.Obl.Mazur__x13_affine_two_separation.Seed
open Polynomial QuadraticAlgebra Submission.Lib.LevelThirteenDescent Submission.Lib.LevelThirteenChartPairs
open Submission.Obl.Mazur__x13_chart_pair_class_transport (chart_domain two_dvd_chart_iff)
noncomputable section
/-- On the overlap the ratio of the two generators divides a power of the coordinate. -/
private theorem overlap {I : Ideal AffineRing} {a : Chart F} {b : Back F} (h₀ : a ≠ 0)
    (ha : (frontIdeal I).map redA = Ideal.span {a})
    (hb : (backIdeal I).map redB = Ideal.span {b}) :
    ∃ (m : ℕ) (v : Back ℤ) (τ : Chart F), Fits m v ∧ redB v = b ∧
      toFront m v ∈ frontIdeal I ∧ redA (toFront m v) = a*τ ∧ ∃ r, τ ∣ (scalar F X)^r := by
  let := chart_domain F
  obtain ⟨v,hv,ev⟩ := (Ideal.mem_map_iff_of_surjective redB redB_surjective).mp
    (hb ▸ Ideal.mem_span_singleton_self b : b ∈ (backIdeal I).map redB)
  obtain ⟨m,hm,hw⟩ := (show ∃ m, Fits m v ∧ toFront m v ∈ frontIdeal I from hv)
  obtain ⟨τ,hτ⟩ := Ideal.mem_span_singleton.mp (ha ▸ Ideal.mem_map_of_mem redA hw)
  refine ⟨m,v,τ,hm,ev,hw,hτ,?_⟩
  obtain ⟨u,hu,eu⟩ := (Ideal.mem_map_iff_of_surjective redA redA_surjective).mp
    (ha ▸ Ideal.mem_span_singleton_self a : a ∈ (frontIdeal I).map redA)
  obtain ⟨n,hn⟩ := fits_some u
  have huB : toBack n u ∈ backIdeal I := ⟨n,fits_back hn,by simpa using hu⟩
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (hb ▸ Ideal.mem_map_of_mem redB huB)
  rw [red_back,eu] at hc
  obtain ⟨l,hl⟩ := fits_some c
  have hm' : Fits m b := ev ▸ fits_redB hm
  have hn' : Fits n a := eu ▸ fits_redA hn
  have ea : toFront m b = a*τ := by rwa [red_front,ev] at hτ
  let j := n+l
  let r := m+l+3
  have ec : Fits j c := hl.mono (by dsimp [j]; omega)
  have e : (scalar F X)^r * a = (a*τ) * toFront j c := calc
    _ = toFront (r+n) (toBack n a) := by rw [front_pad (fits_back hn') r, front_back, map_pow]
    _ = toFront (m+j+3) (b*c) := by rw [hc]; congr 1; dsimp [r,j]; omega
    _ = _ := by rw [front_mul hm' ec,ea]
  exact ⟨r,toFront j c,mul_left_cancel₀ h₀ (by linear_combination e)⟩
private theorem seed_of_budget (hPID : IsPrincipalIdealRing (Chart F)) {I : Ideal AffineRing}
    {a : Chart F} {b : Back F}
    (ha : (frontIdeal I).map redA = Ideal.span {a})
    (hb : (backIdeal I).map redB = Ideal.span {b})
    (han : a.norm ≠ 0) (hbn : b.norm ≠ 0)
    (hbudget : a.norm.natDegree+b.norm.natTrailingDegree ≤ colength I) :
    ∃ (u w : Chart ℤ) (m : ℕ), ChartPair I 1 u w m := by
  let := chart_domain F
  have ha₀ : a ≠ 0 := fun hz ↦ han (hz ▸ QuadraticAlgebra.norm_zero)
  obtain ⟨m,v,τ,hv,ev,hvI,e,r,hτ⟩ := overlap ha₀ ha hb
  obtain ⟨h,f,k,ef,eh⟩ := lift_dvd_X_pow hPID hτ
  let w := toFront m v
  have ew : redA w = a*(redA h*f) := e.trans (congrArg (a*·) ef)
  have hf : a*(f : Chart F) ∈ (frontIdeal I).map redA := by
    rw [ha,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  obtain ⟨u,hu,eu⟩ := (Ideal.mem_map_iff_of_surjective redA redA_surjective).mp hf
  have hn : (redA h).norm = (X:P)^k := by
    rw [front_norm_red,eh,map_pow,map_neg]
    change (-((X:ℤ[X]).map _))^k = _
    rw [Polynomial.map_X,CharTwo.neg_eq]
  have em : redA (star h*w) = redA (x^k*u) := calc
    _ = ((redA h)*star (redA h))*(a*f) := by rw [map_mul,redA_star,ew]; ring
    _ = _ := by rw [← algebraMap_norm_eq_mul_star,hn,map_pow,map_mul,map_pow,redA_X,eu]
  refine ⟨u,star h*w,k,hu,(frontIdeal I).mul_mem_left _ hvI,?_,?_,?_⟩
  · rw [two_dvd_chart_iff]
    exact eu ▸ mul_ne_zero ha₀ f.ne_zero
  · rw [pow_one,two_dvd_chart_iff,map_sub,em,sub_self]
  · have hbnfit : Fits m b := ev ▸ fits_redB hv
    have er : redA w = toFront m b := (red_front m v).trans (congrArg (toFront m) ev)
    have hn' : IsUnit ((f:Chart F).norm) := f.isUnit.map QuadraticAlgebra.norm
    have hdeg : (redA w).norm.natDegree = a.norm.natDegree+k := by
      rw [ew,map_mul,map_mul,hn,natDegree_mul han (mul_ne_zero (pow_ne_zero _ X_ne_zero) hn'.ne_zero),
        natDegree_mul (pow_ne_zero _ X_ne_zero) hn'.ne_zero,natDegree_X_pow,
        natDegree_eq_zero_of_isUnit hn',add_zero]
    have erev := natDegree_reflect_add_trailing hbn (norm_back_bound hbnfit)
    rw [er,norm_front hbnfit] at hdeg
    have hwdeg := norm_front_bound (fits_front hv)
    change w.norm.natDegree ≤ _ at hwdeg
    rw [map_mul,QuadraticAlgebra.norm_star,eh]
    apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_neg,natDegree_X,mul_one]
    omega
/-- A reduced affine ideal has a primitive bounded pair of chart sections matching modulo two. -/
theorem reduced_seed (hPID : IsPrincipalIdealRing (Chart F)) (s t : ℚ[X])
    (hs : s.Monic) (hd : s.natDegree ≤ 2) (ht : s ∣ curvePolynomial-t^2) :
    ∃ (u w : Chart ℤ) (m : ℕ), ChartPair (pairIdeal s t) 1 u w m := by
  have := back_principal hPID
  obtain ⟨a,ha⟩ := (IsPrincipalIdealRing.principal ((frontIdeal (pairIdeal s t)).map redA)).principal
  obtain ⟨b,hb⟩ := (IsPrincipalIdealRing.principal ((backIdeal (pairIdeal s t)).map redB)).principal
  obtain ⟨han,hbn,hd'⟩ := seed_budget hs hd ht ha hb
  exact seed_of_budget hPID ha hb han hbn ((colength_pairIdeal ht).symm ▸ hd')
end
end Submission.Obl.Mazur__x13_affine_two_separation.Seed
