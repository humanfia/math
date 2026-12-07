import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.RiemannRochFunctionFields.Genus

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open FunctionField FunctionField.Chart

section FunctionField

variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra (Polynomial k) K] [Algebra (RatFunc k) K]
  [IsScalarTower k (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
  [FunctionField k K] [Algebra.IsSeparable (RatFunc k) K] [IsFullConstantField k K]

omit [IsFullConstantField k K] in
/-- A member of a Riemann--Roch space for an effective divisor has its poles bounded by it. -/
theorem polarDivisor_le_of_mem_RRspace (D : DivisorA k K) (hD : 0 ≤ D)
    (x : K) (hx : x ∈ RRspace k K D) : polarDivisor k K x ≤ D := by
  classical
  by_cases hx0 : x = 0
  · simpa only [hx0, polarDivisor_zero] using hD
  intro v
  have hv := (mem_RRspace_iff k K D x).mp hx v
  have hval := placeValuation_eq_exp_neg_principalDivisor k K
    (Additive.ofMul (Units.mk0 x hx0)) v
  change placeValuation k K v x =
    WithZero.exp (-(principalDivisorA k K (Additive.ofMul (Units.mk0 x hx0)) v)) at hval
  rw [hval] at hv
  have hord := WithZero.exp_le_exp.mp hv
  simp only [polarDivisor, dite_eq_right hx0, Finsupp.sup_apply, Finsupp.neg_apply,
    Finsupp.zero_apply]
  exact max_le hord (hD v)

/-- At genus zero, a degree-one place supplies a transcendental generator with a single
simple pole. This is the rationality step once the ramification argument has proved genus zero. -/
theorem exists_generator_of_genus_zero (hg : genus k K = 0)
    (v : PlaceA k K) (hv : placeDegree k K v = 1) :
    ∃ x : K, Transcendental k x ∧ IntermediateField.adjoin k {x} = ⊤ ∧
      polarDivisor k K x ≤ Finsupp.single v 1 := by
  classical
  let D : DivisorA k K := Finsupp.single v 1
  have hD : 0 ≤ D := Finsupp.single_nonneg.mpr (by norm_num)
  have hDdeg : deg k K D = 1 := by simp only [D, deg_single, hv, Nat.cast_one, mul_one]
  have hell : 2 ≤ ell k K D := by
    have h := riemann_ineq k K D
    rw [hDdeg, hg] at h
    omega
  have hnot : ¬ RRspace k K D ≤ RRspace k K 0 := by
    intro hle
    let := finiteDimensional_RRspace_aux k K (0 : DivisorA k K)
    have hle' : ell k K D ≤ ell k K 0 := Submodule.finrank_mono hle
    rw [ell_zero k K] at hle'
    omega
  obtain ⟨x, hxD, hx0⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  have hxt : Transcendental k x := by
    intro hxalg
    obtain ⟨c, hc⟩ := IsFullConstantField.algebraic_mem x hxalg
    apply hx0
    rw [mem_RRspace_iff, hc]
    intro w
    simpa only [Finsupp.zero_apply, WithZero.exp_zero] using
      placeValuation_algebraMap_le_one k K w c
  have hpoles := polarDivisor_le_of_mem_RRspace k K D hD x hxD
  have hbound : (Module.finrank (rationalSubfield k K x) K : ℤ) ≤ 1 :=
    (finrankAdjoin_le_deg_polar k K hxt).trans
      ((deg_mono k K hpoles).trans_eq hDdeg)
  let := finiteDimensional_rationalSubfield k K hxt
  have hpositive : 0 < Module.finrank (rationalSubfield k K x) K := Module.finrank_pos
  have hfinrank : Module.finrank (rationalSubfield k K x) K = 1 := by omega
  exact ⟨x, hxt, IntermediateField.finrank_eq_one_iff_eq_top.mp hfinrank, hpoles⟩

/-- A genus-zero function field with a degree-one place is a rational function field. -/
theorem ratFunc_equiv_of_genus_zero (hg : genus k K = 0)
    (v : PlaceA k K) (hv : placeDegree k K v = 1) :
    Nonempty (RatFunc k ≃ₐ[k] K) := by
  obtain ⟨x, hx, hgen, _⟩ := exists_generator_of_genus_zero k K hg v hv
  exact ⟨(RatFunc.algEquivOfTranscendental x hx).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)⟩

omit [Algebra k K] [IsScalarTower k (Polynomial k) K] [IsFullConstantField k K] in
/-- Over an algebraically closed constant field every place has degree one. -/
theorem placeDegree_eq_one_of_isAlgClosed [IsAlgClosed k] (v : PlaceA k K) :
    placeDegree k K v = 1 := by
  have hpos := placeDegree_pos k K v
  rcases v with w | w
  · let L := ringOfIntegers k K ⧸ w.asIdeal
    let : Field L := Ideal.Quotient.field w.asIdeal
    change Module.finrank k L = 1
    let : FiniteDimensional k L := FiniteDimensional.of_finrank_pos hpos
    let : Algebra.IsIntegral k L := ⟨fun z => IsIntegral.of_finite k z⟩
    let e : k ≃ₐ[k] L := AlgEquiv.ofBijective (Algebra.ofId k L)
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    simpa using e.toLinearEquiv.finrank_eq.symm
  · let L := infiniteIntegers k K ⧸ w.asIdeal
    let : Field L := Ideal.Quotient.field w.asIdeal
    change Module.finrank k L = 1
    let : FiniteDimensional k L := FiniteDimensional.of_finrank_pos hpos
    let : Algebra.IsIntegral k L := ⟨fun z => IsIntegral.of_finite k z⟩
    let e : k ≃ₐ[k] L := AlgEquiv.ofBijective (Algebra.ofId k L)
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    simpa using e.toLinearEquiv.finrank_eq.symm

/-- Over algebraically closed constants, genus zero suffices for rationality. -/
theorem ratFunc_equiv_of_genus_zero_of_isAlgClosed [IsAlgClosed k] (hg : genus k K = 0) :
    Nonempty (RatFunc k ≃ₐ[k] K) := by
  obtain ⟨v, _⟩ := exists_placeValuation_gt_one_of_not_algebraic k K
    (XK_ne_zero k K) (not_algebraic_XK k K)
  exact ratFunc_equiv_of_genus_zero k K hg v (placeDegree_eq_one_of_isAlgClosed k K v)

end FunctionField

/-- An algebraically closed base field is the full field of constants in every extension. -/
theorem fullConstantField_of_isAlgClosed (k K : Type*) [Field k] [Field K]
    [Algebra k K] [IsAlgClosed k] : IsFullConstantField k K :=
  (isFullConstantField_iff_algebraicClosure_eq_bot k K).mpr
    (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k K))

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
