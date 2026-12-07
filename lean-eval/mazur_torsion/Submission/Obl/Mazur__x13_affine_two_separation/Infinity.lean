import Submission.Obl.Mazur__x13_affine_two_separation.Model
namespace Submission.Obl.Mazur__x13_affine_two_separation
open Submission.Lib.LevelThirteenChartPairs
open Polynomial QuadraticAlgebra HahnSeries
noncomputable section
abbrev Series := LaurentSeries ℚ
/-- The parameter on the branch chart at infinity. -/
def parameter : Series := single 1 1
theorem parameter_ne : parameter ≠ 0 := single_ne_zero one_ne_zero
private theorem exists_branch :
    ∃ s : PowerSeries ℚ, s^2 + (1 + PowerSeries.X + PowerSeries.X^3)*s =
      PowerSeries.X^4 + PowerSeries.X^5 := by
  let t := (PowerSeries.X : PowerSeries ℚ)
  let p : (PowerSeries ℚ)[X] := X^2 + Polynomial.C (1+t+t^3)*X - Polynomial.C (t^4+t^5)
  let J := Ideal.span {t}
  have hp : p.Monic := by dsimp only [p]; rw [add_sub_assoc]; apply monic_X_pow_add; compute_degree!
  have hz : p.eval 0 ∈ J := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [p,t]
  have hd : IsUnit (Ideal.Quotient.mk J (p.derivative.eval 0)) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [p,t, derivative_pow]
  obtain ⟨s,hs,_⟩ := HenselianRing.is_henselian (I := J) p hp 0 hz hd
  exact ⟨s,sub_eq_zero.mp (by simpa [Polynomial.IsRoot,p,t] using hs)⟩
/-- The two branches are exchanged by the quadratic involution. Only one
Hensel lift is required. -/
def ordinate : Series :=
  ofPowerSeries ℤ ℚ exists_branch.choose * parameter⁻¹^3
def polyAtInfinity : ℤ[X] →+* Series := (eval₂RingHom (Int.castRingHom Series) parameter⁻¹)
theorem ordinate_relation :
    ordinate*ordinate = polyAtInfinity (gPoly ℤ) + polyAtInfinity (-hPoly ℤ)*ordinate := by
  have h := congrArg (ofPowerSeries ℤ ℚ) exists_branch.choose_spec
  have ht : ofPowerSeries ℤ ℚ PowerSeries.X = parameter := PowerSeries.coe_X
  simp only [map_add, map_pow, map_one, map_mul, ht] at h
  have hx : polyAtInfinity X = parameter⁻¹ := eval₂_X ..
  simp only [ordinate, gPoly, hPoly, map_neg, map_mul, map_add, map_one, map_pow,
    hx]
  field_simp [parameter_ne]; linear_combination h
theorem polyAtInfinity_X : polyAtInfinity X = parameter⁻¹ := eval₂_X ..
theorem coeff_polyAtInfinity (p : ℤ[X]) (i : ℤ) :
    (polyAtInfinity p).coeff i = if i ≤ 0 then (p.coeff (-i).toNat : ℚ) else 0 := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add, HahnSeries.coeff_add, Polynomial.coeff_add, Int.cast_add, ha, hb]
    split <;> simp
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial, map_mul, map_pow, polyAtInfinity_X]
    have hC : polyAtInfinity (Polynomial.C a) = single 0 (a : ℚ) := eval₂_C ..
    rw [hC,parameter,inv_single, single_pow, single_mul_single, coeff_single]
    simp only [inv_one, one_pow, mul_one, zero_add, nsmul_eq_mul, mul_neg, mul_one,
      C_mul_X_pow_eq_monomial, coeff_monomial, Finsupp.single_apply]
    split_ifs <;> first | rfl | exfalso; omega
theorem orderTop_polyAtInfinity {p : ℤ[X]} (hp : p ≠ 0) :
    (polyAtInfinity p).orderTop = ((-(p.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  apply orderTop_eq_of_le
  · rw [HahnSeries.mem_support, coeff_polyAtInfinity]
    simpa using leadingCoeff_ne_zero.mpr hp
  · intro i hi
    rw [HahnSeries.mem_support, coeff_polyAtInfinity] at hi
    by_contra! h
    rw [ite_eq_left (by omega), coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero] at hi
    exact hi rfl
theorem orderTop_polyAtInfinity_ge (p : ℤ[X]) :
    ((-(p.natDegree : ℤ) : ℤ) : WithTop ℤ) ≤ (polyAtInfinity p).orderTop := by
  by_cases hp : p = 0
  · simp [hp]
  · exact (orderTop_polyAtInfinity hp).ge
/-- Evaluation in one completion of the function field above infinity. -/
def branch : Chart ℤ →+* Series where
  toFun y := polyAtInfinity y.re + polyAtInfinity y.im * ordinate
  map_one' := by simp
  map_zero' := by simp
  map_add' y z := by simp; ring
  map_mul' y z := by
    simp
    have h := ordinate_relation
    rw [map_neg] at h
    linear_combination -(polyAtInfinity y.im * polyAtInfinity z.im) * h
theorem branch_scalar (p : ℤ[X]) : branch (scalar ℤ p) = polyAtInfinity p := by
  simp [branch, scalar]
theorem branch_norm (f : Chart ℤ) :
    branch f * branch (star f) = polyAtInfinity f.norm := by
  rw [←map_mul, ←algebraMap_norm_eq_mul_star, ←branch_scalar]
end
end Submission.Obl.Mazur__x13_affine_two_separation
