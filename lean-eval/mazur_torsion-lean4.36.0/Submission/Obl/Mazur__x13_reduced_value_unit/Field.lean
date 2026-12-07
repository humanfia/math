import Submission.Lib.LevelThirteenDescent
namespace Submission.Obl.Mazur__x13_reduced_value_unit
open Polynomial Submission.Lib.LevelThirteenDescent
set_option linter.concreteInstances false
noncomputable section
def curveZ : ℤ[X] := X^6 + 2*X^5 + X^4 + 2*X^3 + 6*X^2 + 4*X + 1
theorem map_curveZ : curveZ.map (algebraMap ℤ ℚ) = curvePolynomial := by
  simp [curveZ, curvePolynomial]
theorem field_deg : fieldPolynomial.natDegree = 6 := by
  unfold fieldPolynomial
  compute_degree!
theorem curve_deg : curvePolynomial.natDegree = 6 := by
  unfold curvePolynomial
  compute_degree!
theorem curve_monic : curvePolynomial.Monic := by
  unfold curvePolynomial
  monicity!
abbrev tRoot := AdjoinRoot.root fieldPolynomial
theorem root_equation :
    tRoot^6 + 2*tRoot^5 + 3*tRoot^4 + 4*tRoot^3 + 4*tRoot^2 + 2*tRoot + 1 = 0 := by
  have h : aeval tRoot fieldPolynomial = 0 :=
    (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  change aeval tRoot (X^6 + 2*X^5 + 3*X^4 + 4*X^3 + 4*X^2 + 2*X + (1 : ℚ[X])) = 0 at h
  simpa only [map_add, map_mul, map_pow, aeval_X, map_ofNat, map_one] using h
theorem theta_equation : aeval theta curvePolynomial = 0 := by
  simp only [curvePolynomial, theta, map_add, map_mul, map_pow, aeval_X, map_ofNat, map_one]
  linear_combination (tRoot^6-2*tRoot^5+3*tRoot^4-4*tRoot^3+4*tRoot^2-2*tRoot+1) * root_equation
/-- Twice the power-basis generator, as a polynomial in its square. -/
def twiceRoot : ℤ[X] := -(X^5 + 2*X^4 + 2*X^2 + 7*X + 3)
theorem twice_root_eq : 2*tRoot = aeval theta twiceRoot := by
  simp only [twiceRoot, theta, map_neg, map_add, map_mul, map_pow, aeval_X, map_ofNat]
  linear_combination (tRoot^4-2*tRoot^3+3*tRoot^2-4*tRoot+3) * root_equation
theorem curveZ_at_gen (t : Integers) (ht : (t : RootField) = tRoot) :
    aeval (t^2) curveZ = 0 := by
  apply Subtype.val_injective (p := (· ∈ integralClosure ℤ RootField))
  change algebraMap Integers RootField (aeval (t^2) curveZ) = 0
  rw [← aeval_algebraMap_apply, map_pow]
  change aeval ((t : RootField)^2) curveZ = 0
  rw [ht, ← aeval_map_algebraMap ℚ, map_curveZ]
  exact theta_equation
theorem twice_root_at_gen (t : Integers) (ht : (t : RootField) = tRoot) :
    2*t = aeval (t^2) twiceRoot := by
  apply Subtype.val_injective (p := (· ∈ integralClosure ℤ RootField))
  change algebraMap Integers RootField (2*t) = algebraMap Integers RootField (aeval (t^2) twiceRoot)
  rw [← aeval_algebraMap_apply, map_mul, map_ofNat, map_pow]
  change 2*(t : RootField) = aeval ((t : RootField)^2) twiceRoot
  simpa only [ht, theta] using twice_root_eq
variable [Fact (Irreducible fieldPolynomial)]
scoped instance numberField : NumberField RootField := NumberField.mk
theorem finrank_rootField : Module.finrank ℚ RootField = 6 := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (Fact.out : Irreducible fieldPolynomial).ne_zero)]
  exact field_deg
theorem adjoin_theta : Algebra.adjoin ℚ {theta} = ⊤ := by
  have htop : Algebra.adjoin ℚ ({tRoot} : Set RootField) = ⊤ := AdjoinRoot.adjoinRoot_eq_top
  rw [← top_le_iff, ← htop, Algebra.adjoin_le_iff]
  apply Set.singleton_subset_iff.mpr
  have hm : aeval theta (twiceRoot.map (algebraMap ℤ ℚ)) ∈ Algebra.adjoin ℚ {theta} :=
    aeval_mem_adjoin_singleton _ _
  have h : aeval theta (twiceRoot.map (algebraMap ℤ ℚ)) = 2*tRoot := by
    rw [aeval_map_algebraMap, ← twice_root_eq]
  rw [h] at hm
  have := (Algebra.adjoin ℚ {theta}).smul_mem hm (1/2 : ℚ)
  have hh : (1/2 : ℚ) • (2*tRoot) = tRoot := by
    rw [Algebra.smul_def, map_div₀, map_one, map_ofNat]
    field_simp
  exact hh ▸ this
def thetaBasis : PowerBasis ℚ RootField :=
  PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral theta) adjoin_theta
@[simp] theorem thetaBasis_gen : thetaBasis.gen = theta := rfl
theorem minpoly_theta : minpoly ℚ theta = curvePolynomial := by
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral theta))
    curve_monic (minpoly.dvd ℚ theta theta_equation)
  rw [curve_deg, ← thetaBasis_gen, thetaBasis.natDegree_minpoly, ← thetaBasis.finrank,
    finrank_rootField]
end
end Submission.Obl.Mazur__x13_reduced_value_unit
