import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.FieldDegree
import Submission.LeanPool.RiemannRochFunctionFields.CoordinateFree.Divisor

-- v4.36 port: noncomputable section
noncomputable section


namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open Polynomial FunctionField
open scoped WithZero

section Places

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A nontrivial integer-valued valuation trivial on constants defines an intrinsic place. -/
noncomputable def placeOfValuation (v : Valuation K ℤᵐ⁰)
    [v.IsNontrivial] [v.IsTrivialOn k] : Place k K := by
  let : v.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' v
  refine {
    toValuationSubring := v.valuationSubring
    ne_top := fun h => (Valuation.valuationSubring_eq_top_iff v).mp h inferInstance
    triv_on_k := ?_
    isDiscrete := ?_ }
  · intro c
    rw [Valuation.mem_valuationSubring_iff]
    by_cases hc : c = 0
    · simp [hc]
    · exact le_of_eq (Valuation.IsTrivialOn.eq_one c hc)
  · let h := Valuation.isEquiv_valuation_valuationSubring v
    exact ⟨h.orderMonoidIso₀.symm.trans
      (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v)⟩

theorem placeOfValuation_isEquiv (v : Valuation K ℤᵐ⁰)
    [v.IsNontrivial] [v.IsTrivialOn k] :
    v.IsEquiv (placeOfValuation (k := k) v).valuation := by
  rw [Valuation.isEquiv_iff_valuationSubring, Place.valuationSubring_valuation]
  rfl

/-- Restriction along a finite field embedding preserves nontriviality of a valuation. -/
theorem comap_isNontrivial (φ : K →ₐ[k] K) [FiniteDimensional φ.fieldRange K]
    (v : Valuation K ℤᵐ⁰) [v.IsNontrivial] :
    (v.comap φ.toRingHom).IsNontrivial := by
  let q := v.comap φ.toRingHom
  by_contra hq
  let : v.IsTrivialOn φ.fieldRange := {
    eq_one := fun a ha => by
      obtain ⟨b, hb⟩ := a.property
      change φ b = (a : K) at hb
      change v (a : K) = 1
      rw [← hb]
      by_contra hne
      apply hq
      refine ⟨b, ?_, hne⟩
      change v (φ b) ≠ 0
      rw [hb, Valuation.ne_zero_iff]
      exact Subtype.coe_ne_coe.mpr ha }
  obtain ⟨y, hy0, hy1⟩ := (inferInstance : v.IsNontrivial).exists_val_nontrivial
  exact (Valuation.transcendental_of_ne_one φ.fieldRange y
    (v.ne_zero_iff.mp hy0) hy1) (Algebra.IsAlgebraic.isAlgebraic y)

/-- Restricting a place along a finite endomorphism gives the image place on the curve. -/
noncomputable def placePullback (φ : K →ₐ[k] K) [FiniteDimensional φ.fieldRange K]
    (v : Place k K) : Place k K := by
  let q := v.valuation.comap φ.toRingHom
  let : q.IsNontrivial := comap_isNontrivial φ v.valuation
  let : q.IsTrivialOn k := {
    eq_one := fun c hc => by
      change v.valuation (φ (algebraMap k K c)) = 1
      rw [φ.commutes]
      exact Valuation.IsTrivialOn.eq_one c hc }
  exact placeOfValuation q

theorem placePullback_valuation_isEquiv (φ : K →ₐ[k] K)
    [FiniteDimensional φ.fieldRange K] (v : Place k K) :
    (v.valuation.comap φ.toRingHom).IsEquiv (placePullback φ v).valuation := by
  rw [Valuation.isEquiv_iff_valuationSubring, Place.valuationSubring_valuation]
  rfl

/-- A polynomial cannot create a pole where its argument is integral. -/
theorem valuation_aeval_le_one (v : Valuation K ℤᵐ⁰) [v.IsTrivialOn k]
    (x : K) (hx : v x ≤ 1) (F : Polynomial k) : v (F.aeval x) ≤ 1 := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact (v.map_add _ _).trans (max_le hp hq)
  | monomial n c =>
    rw [aeval_monomial, map_mul, map_pow]
    have hc : v (algebraMap k K c) ≤ 1 := by
      by_cases h : c = 0
      · simp [h]
      · exact le_of_eq (Valuation.IsTrivialOn.eq_one c h)
    exact (mul_le_mul' hc (pow_le_one₀ zero_le hx)).trans_eq (one_mul 1)

/-- A nonconstant polynomial has precisely the same pole set as its argument. -/
theorem one_lt_valuation_aeval_iff (v : Valuation K ℤᵐ⁰) [v.IsTrivialOn k]
    (x : K) (F : Polynomial k) (hF : 0 < F.natDegree) :
    1 < v (F.aeval x) ↔ 1 < v x := by
  constructor
  · intro h
    by_contra hx
    exact (not_le_of_gt h) (valuation_aeval_le_one v x (le_of_not_gt hx) F)
  · intro hx
    rw [valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hx
      (ne_zero_of_natDegree_gt hF)]
    exact one_lt_pow₀ hx hF.ne'

/-- The poles of a coordinate are totally invariant when the coordinate transforms
by a nonconstant polynomial. -/
theorem placePullback_pole_iff (φ : K →ₐ[k] K) [FiniteDimensional φ.fieldRange K]
    (v : Place k K) (x : K) (F : Polynomial k) (hF : 0 < F.natDegree)
    (hφ : φ x = F.aeval x) :
    1 < (placePullback φ v).valuation x ↔ 1 < v.valuation x := by
  have heq := placePullback_valuation_isEquiv φ v
  have h : 1 < (placePullback φ v).valuation x ↔ 1 < v.valuation (φ x) := by
    exact (heq.one_lt_iff_one_lt (x := x)).symm
  rw [h, hφ, one_lt_valuation_aeval_iff v.valuation x F hF]

end Places

section PoleSets

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- The intrinsic pole set of a function. -/
def poleSet (x : K) : Set (Place k K) := {v | 1 < v.valuation x}

variable [Algebra (Polynomial k) K] [Algebra (RatFunc k) K]
  [IsScalarTower k (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
  [FunctionField k K] [Algebra.IsSeparable (RatFunc k) K]

theorem poleSet_finite (x : K) : (poleSet k K x).Finite := by
  have hc : {v : Chart.PlaceA k K | 1 < Chart.placeValuation k K v x}.Finite := by
    simpa only [Chart.placeValuationSubring, Valuation.mem_valuationSubring_iff, not_le] using
      Filter.eventually_cofinite.mp (Chart.eventually_mem_placeValuationSubring k K x)
  apply (hc.image (chartToPlace k K)).subset
  intro v hv
  obtain ⟨w, rfl⟩ := (chartToPlace k K).surjective v
  refine ⟨w, ?_, rfl⟩
  simpa only [poleSet, Set.mem_ofPred_eq, placeValuation_eq] using hv

theorem poleSet_nonempty_of_transcendental (x : K) (hx : Transcendental k x) :
    (poleSet k K x).Nonempty := by
  obtain ⟨v, hv⟩ := Chart.exists_placeValuation_gt_one_of_not_algebraic k K hx.ne_zero hx
  refine ⟨chartToPlace k K v, ?_⟩
  change 1 < ((chartToPlace k K) v).valuation x
  rwa [placeValuation_eq]

end PoleSets

/-- Places at infinity of the affine plane curve are poles of at least one coordinate. -/
def curveInfinity (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)] : Set (Place ℂ (CurveField R)) :=
  poleSet ℂ (CurveField R) (curveX R) ∪ poleSet ℂ (CurveField R) (curveY R)

theorem curveInfinity_finite (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)] : (curveInfinity R).Finite :=
  (poleSet_finite ℂ (CurveField R) (curveX R)).union
    (poleSet_finite ℂ (CurveField R) (curveY R))

theorem curveInfinity_nonempty (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)] : (curveInfinity R).Nonempty :=
  (poleSet_nonempty_of_transcendental ℂ (CurveField R) (curveX R)
    (curveX_transcendental R)).mono Set.subset_union_left

/-- The finite nonempty infinity set is totally invariant under the lifted split map. -/
theorem curveInfinity_totally_invariant (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)]
    (hdiv : R ∣ splitSubstitution F G R) (hF : 0 < F.natDegree) (hG : 0 < G.natDegree)
    (v : Place ℂ (CurveField R)) :
    placePullback (curveFieldAlgEndomorphism F G R hdiv hF) v ∈ curveInfinity R ↔
      v ∈ curveInfinity R := by
  simp only [curveInfinity, Set.mem_union, poleSet, Set.mem_ofPred_eq]
  rw [placePullback_pole_iff _ v (curveX R) F hF
    (curveFieldAlgEndomorphism_X F G R hdiv hF),
    placePullback_pole_iff _ v (curveY R) G hG
    (curveFieldAlgEndomorphism_Y F G R hdiv hF)]

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
