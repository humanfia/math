import Submission.Lib.PrimeChartCusps.Fricke
import Submission.Lib.PrimeModularResultant
import Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial.Irreducibility
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Polynomial
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Lib.ModularPolynomialChart Submission.Lib.PrimeModularPolynomial
open Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
open scoped PowerSeries
noncomputable section
private abbrev Series := PowerSeries BaseRing
private abbrev Ambient := FractionRing Series
local instance : CharZero Series := PowerSeries.constantCoeff.charZero
local instance : CharZero Ambient := IsFractionRing.charZero Series
theorem source_j_transcendental (p : ℕ) : Transcendental ℚ (sourceParameter p)⁻¹ := by
  let : Algebra ℤ Series := Ring.toIntAlgebra _
  let : Algebra ℤ Ambient := Ring.toIntAlgebra _
  let : Algebra ℤ (functionField p) := Ring.toIntAlgebra _
  let := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have h : Transcendental ℤ invJ :=
    Submission.Lib.PrimeChartNormalization.invJ_transcendental.restrictScalars
      (by exact Int.cast_injective (α := BaseRing))
  apply Transcendental.extendScalars (R := ℤ)
  intro ha
  have hm := (IsAlgebraic.inv_iff.mp ha).algHom ((functionField p).subtype.toIntAlgHom)
  exact h ((isAlgebraic_algHom_iff (algebraMap Series Ambient).toIntAlgHom
    (IsFractionRing.injective Series Ambient)).mp hm)
private def genericPhi (p : ℕ) [Fact p.Prime] : (RatFunc ℚ)[X] :=
  ((phi p).map (mapRingHom (Int.castRingHom ℚ))).map (algebraMap ℚ[X] (RatFunc ℚ))
private theorem genericPhi_irreducible (p : ℕ) [Fact p.Prime] : Irreducible (genericPhi p) :=
  phi_irreducible_of_separable (1/2) (Submission.Lib.PrimeModularResultant.separable_at_nonintegral p
    (by norm_num : (1/2 : ℚ).den ≠ 1))
private def ratMap {K : Type*} [Field K] [CharZero K] (x : K) (h : Transcendental ℚ x) :
    RatFunc ℚ →+* K :=
  (IntermediateField.adjoin ℚ {x}).val.toRingHom.comp (RatFunc.algEquivOfTranscendental x h).toRingHom
private theorem ratMap_X {K : Type*} [Field K] [CharZero K] (x : K) (h : Transcendental ℚ x) :
    ratMap x h RatFunc.X = x := RatFunc.algEquivOfTranscendental_X x h
private theorem eval_genericPhi {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    (g : RatFunc ℚ →+* K) (y : K) :
    (genericPhi p).eval₂ g y = bivarEval (phi p) (g RatFunc.X) y := by
  unfold genericPhi bivarEval
  rw [eval₂_map,eval₂_map]
  congr 1
  apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
  simp [coe_eval₂RingHom]
/-- Every modular root over a transcendental j gives an embedding of the
q-expansion field preserving both marked j-invariants. -/
theorem embedding_of_modular_root {K : Type*} [Field K] [CharZero K] (p : ℕ) [Fact p.Prime]
    {x y : K} (hx : Transcendental ℚ x) (hy : bivarEval (phi p) x y = 0) :
    ∃ e : functionField p →+* K, e (sourceParameter p)⁻¹ = x ∧ e (targetParameter p)⁻¹ = y := by
  let : Fact (Irreducible (genericPhi p)) := ⟨genericPhi_irreducible p⟩
  let j := (sourceParameter p)⁻¹
  let t := (targetParameter p)⁻¹
  let φ := ratMap j (source_j_transcendental p)
  have hj : φ RatFunc.X = j := ratMap_X ..
  have hm : (genericPhi p).eval₂ φ t = 0 := by
    rw [eval_genericPhi,hj]
    apply (functionField p).subtype.injective
    rw [map_bivarEval, map_zero]
    exact chart_modular_equation p
  let u := AdjoinRoot.lift φ t hm
  have hu : u (AdjoinRoot.of _ RatFunc.X) = j := (AdjoinRoot.lift_of hm).trans hj
  have ht : u (AdjoinRoot.root _) = t := AdjoinRoot.lift_root hm
  have surj : Function.Surjective u := by
    apply RingHom.fieldRange_eq_top_iff.mp
    apply parameter_generators
    · have : j ∈ u.fieldRange := ⟨_,hu⟩
      simpa only [j,inv_inv] using u.fieldRange.inv_mem this
    · have : t ∈ u.fieldRange := ⟨_,ht⟩
      simpa only [t,inv_inv] using u.fieldRange.inv_mem this
  let e := RingEquiv.ofBijective u ⟨u.injective,surj⟩
  let ψ := ratMap x hx
  have hψ : ψ RatFunc.X = x := ratMap_X ..
  have hm' : (genericPhi p).eval₂ ψ y = 0 := by rw [eval_genericPhi,hψ,hy]
  let v := AdjoinRoot.lift ψ y hm'
  refine ⟨v.comp e.symm.toRingHom,?_,?_⟩
  · change v (e.symm j) = x
    rw [e.symm_apply_eq.mpr (show j = e (AdjoinRoot.of _ RatFunc.X) from hu.symm)]
    exact (AdjoinRoot.lift_of hm').trans hψ
  · change v (e.symm t) = y
    rw [e.symm_apply_eq.mpr (show t = e (AdjoinRoot.root _) from ht.symm)]
    exact AdjoinRoot.lift_root hm'
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
