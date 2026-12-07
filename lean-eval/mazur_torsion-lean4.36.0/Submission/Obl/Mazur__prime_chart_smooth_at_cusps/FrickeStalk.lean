import Submission.Obl.Mazur__prime_chart_smooth_at_cusps.CuspEtale
import Submission.Lib.PrimeChartCusps
import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Coordinate
namespace Submission.Obl.Mazur__prime_chart_smooth_at_cusps
open Polynomial Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open Submission.Lib.PrimeChartCusps Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
open Submission.Obl.Mazur__x0_section_reducing_to_infinity
open scoped PowerSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]
/-- The equation for the second reciprocal parameter after the poles of both
j-invariants have been cleared. Its specialized equation at t=0 is X^(p+1). -/
private def reciprocalEquation {B : Type*} [CommRing B] (t : B) : B[X] :=
  X ^ (p+1) + C ((phiCoeff p 0 (p+1) : B) * t^(p+1)) +
    ∑ i ∈ Finset.range (p+1), ∑ j ∈ Finset.range (p+1),
      C ((phiCoeff p i j : B) * t^(p+1-i)) * X^(p+1-j)
private theorem reciprocalEquation_map {B D : Type*} [CommRing B] [CommRing D]
    (f : B →+* D) (t : B) : (reciprocalEquation p t).map f = reciprocalEquation p (f t) := by
  simp [reciprocalEquation, Polynomial.map_sum]
private theorem reciprocalEquation_zero {B : Type*} [CommRing B] :
    reciprocalEquation p (0 : B) = X^(p+1) := by
  rw [reciprocalEquation]
  simp only [zero_pow (Nat.succ_ne_zero p), mul_zero, map_zero, add_zero, add_eq_left]
  apply Finset.sum_eq_zero
  intro i hi
  have hpos : p+1-i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
  simp [zero_pow hpos]
private theorem reciprocalEquation_degree {B : Type*} [CommRing B] (t : B) :
    (reciprocalEquation p t).natDegree ≤ p+1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp only [reciprocalEquation, coeff_add, coeff_X_pow, coeff_C, finsetSum_coeff,
    coeff_C_mul, ite_eq_right (by omega : k ≠ p+1), ite_eq_right (by omega : k ≠ 0), zero_add]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [show k ≠ p+1-j by omega]
private theorem reciprocalEquation_root {L : Type*} [Field L] {t u : L}
    (ht : t ≠ 0) (hu : u ≠ 0) (h : bivarEval (phi p) u⁻¹ t⁻¹ = 0) :
    (reciprocalEquation p t).eval u = 0 := by
  let N := p+1
  have cancel {x : L} (hx : x ≠ 0) {i : ℕ} (hi : i ≤ N) : x^N * x⁻¹^i = x^(N-i) := by
    nth_rw 1 [← Nat.sub_add_cancel hi]
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
  have h' := congrArg (fun a => (t^N*u^N)*a) h
  rw [eval_phi_box] at h'
  simp only [mul_zero, mul_add, Finset.mul_sum] at h'
  simp only [reciprocalEquation, eval_add, eval_pow, eval_C, eval_X, eval_finsetSum, eval_mul]
  convert h' using 2
  · have h1 := cancel ht (show N ≤ N from le_rfl)
    have h2 := cancel hu (show N ≤ N from le_rfl)
    simp only [Nat.sub_self, pow_zero] at h1 h2
    change u^N + _ * t^N = _
    linear_combination -u^N * h1 - (phiCoeff p 0 (p+1) : L) * t^N * h2
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [← cancel ht (Finset.mem_range.mp hi).le, ← cancel hu (Finset.mem_range.mp hj).le]
    ring
/-- A polynomial denominator equal to one over t=0 clears the second reciprocal
j-invariant into the integral chart. In particular this coordinate is regular
at every point lying over a cusp of the j-line. -/
theorem targetParameter_denominator :
    ∃ (D : BaseRing[X]) (b : chartAlgebra p), D.eval 0 = 1 ∧
      chartToFunction p b = algebraMap reciprocalLine (functionField p) (reciprocalLineEquiv D) * targetParameter p := by
  let T := sourceParameter p
  let U := targetParameter p
  let e := (functionField p).subtype
  let f := exists_fricke p
  have hT : T ≠ 0 := by
    intro ht
    have h := congrArg e ht
    change algebraMap (PowerSeries BaseRing) _ invJ = 0 at h
    exact invJ_transcendental (IsFractionRing.to_map_eq_zero_iff.mp h ▸ isAlgebraic_zero)
  have hU : U ≠ 0 := by
    change targetParameter p ≠ 0
    rw [← f.choose_spec.1]
    exact (map_ne_zero_iff _ f.choose.injective).mpr hT
  have hrel : bivarEval (phi p) U⁻¹ T⁻¹ = 0 := by
    apply (fricke_relation p (phi p)).mp
    apply e.injective
    rw [map_bivarEval, map_zero]
    exact chart_modular_equation p
  let P := reciprocalEquation p (X : BaseRing[X])
  let D := P.coeff (p+1)
  have hD : D.eval 0 = 1 := by
    rw [← show (P.map (evalRingHom (0 : BaseRing))).coeff (p+1) = D.eval 0 from coeff_map ..]
    simp [P, reciprocalEquation_map, reciprocalEquation_zero]
  let t : reciprocalLine := ⟨invJ, Algebra.subset_adjoin rfl⟩
  let Q := reciprocalEquation p t
  have hQ : P.map reciprocalLineEquiv.toRingHom = Q := by
    rw [reciprocalEquation_map]
    exact congrArg (reciprocalEquation p) (algEquivOfTranscendental_apply_X invJ invJ_transcendental)
  have hD₀ : reciprocalLineEquiv D ≠ 0 := by
    apply (map_ne_zero_iff _ reciprocalLineEquiv.injective).mpr
    intro hz
    simp [hz] at hD
  have htop : Q.leadingCoeff = reciprocalLineEquiv D := by
    have hcoeff : Q.coeff (p+1) = reciprocalLineEquiv D := by rw [← hQ, coeff_map]; rfl
    rw [← coeff_natDegree, natDegree_eq_of_le_of_coeff_ne_zero (reciprocalEquation_degree p t) (hcoeff ▸ hD₀), hcoeff]
  have hroot : aeval U Q = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, reciprocalEquation_map]
    exact reciprocalEquation_root p hT hU hrel
  have := chart_isIntegralClosure p
  obtain ⟨b, hb⟩ := IsIntegralClosure.isIntegral_iff (A := chartAlgebra p) |>.mp (isIntegral_leadingCoeff_smul Q U hroot)
  refine ⟨D, b, hD, ?_⟩
  rw [Algebra.smul_def, htop] at hb
  exact hb
local instance : IsFractionRing (chartAlgebra p) (functionField p) := chart_isFractionRing p
/-- The local ring at a chart prime as a subring of the modular function field. -/
abbrev chartLocalRing (I : Ideal (chartAlgebra p)) [I.IsPrime] :=
  Localization.subalgebra.ofField (functionField p) I.primeCompl I.primeCompl_le_nonZeroDivisors
private theorem chart_normal : IsIntegrallyClosed (chartAlgebra p) := by
  have := chart_isIntegralClosure p
  have := IsIntegralClosure.isIntegral_algebra (A := chartAlgebra p) reciprocalLine (functionField p)
  exact (isIntegrallyClosed_iff (functionField p)).mpr fun {x} hx =>
    IsIntegralClosure.isIntegral_iff (A := chartAlgebra p) |>.mp (isIntegral_trans (R := reciprocalLine) x hx)
/-- Every point with t=0 in its residue field has a regular dual-isogeny parameter. -/
theorem targetParameter_mem_chartLocalRing (I : Ideal (chartAlgebra p)) [I.IsPrime]
    (ht : parameter p ∈ I) : targetParameter p ∈ chartLocalRing p I := by
  obtain ⟨D, b, hD, hb⟩ := targetParameter_denominator p
  let d := lineToChart p (reciprocalLineEquiv D)
  let F := (lineToChart p).comp reciprocalLineEquiv.toAlgHom
  have hDX : F X = parameter p := congrArg (lineToChart p)
    (algEquivOfTranscendental_apply_X invJ invJ_transcendental)
  have hd : Ideal.Quotient.mk I d = 1 := by
    let G := (Ideal.Quotient.mk I).comp F.toRingHom
    have hg : G X = 0 := by
      change Ideal.Quotient.mk I (F X) = 0
      rw [hDX, Ideal.Quotient.eq_zero_iff_mem.mpr ht]
    change G D = 1
    rw [← D.divX_mul_X_add, map_add G, map_mul G, hg, mul_zero, zero_add,
      D.coeff_zero_eq_eval_zero, hD, map_one, map_one]
  have hdu : d ∈ I.primeCompl := fun h => one_ne_zero (hd.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  refine ⟨b, d, hdu, ?_⟩
  have hn : chartToFunction p d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp (I.primeCompl_le_nonZeroDivisors hdu))
  change targetParameter p = chartToFunction p b * (chartToFunction p d)⁻¹
  rw [hb]
  change _ = (chartToFunction p d * targetParameter p) * (chartToFunction p d)⁻¹
  field_simp
private abbrev W := (exists_fricke p).choose
private abbrev seriesField := FractionRing (PowerSeries BaseRing)
private abbrev seriesMap := algebraMap (PowerSeries BaseRing) seriesField
local instance : CharZero (PowerSeries BaseRing) := PowerSeries.constantCoeff.charZero
local instance : CharZero seriesField := IsFractionRing.charZero (PowerSeries BaseRing)
local instance : CharZero (functionField p) := (functionField p).subtype.charZero
/-- Both degeneracy parameters vanish at every geometric point over the pole of j. -/
theorem targetParameter_residue {k : Type*} [Field k] (I : Ideal (chartAlgebra p)) [I.IsPrime]
    (ht : parameter p ∈ I) (e : chartLocalRing p I →+* k)
    (he : e (algebraMap (chartAlgebra p) (chartLocalRing p I) (parameter p)) = 0) :
    e ⟨targetParameter p, targetParameter_mem_chartLocalRing p I ht⟩ = 0 := by
  let S := chartLocalRing p I
  let t := algebraMap (chartAlgebra p) S (parameter p)
  let u : S := ⟨targetParameter p, targetParameter_mem_chartLocalRing p I ht⟩
  have ht' : sourceParameter p ≠ 0 := by
    intro h
    have h₀ := congrArg (functionField p).subtype h
    change seriesMap invJ = 0 at h₀
    exact invJ_transcendental (IsFractionRing.to_map_eq_zero_iff.mp h₀ ▸ isAlgebraic_zero)
  have hu' : targetParameter p ≠ 0 := (exists_fricke p).choose_spec.1 ▸
    (map_ne_zero_iff _ (W p).injective).mpr ht'
  have hrel := (fricke_relation p (phi p)).mp <| (functionField p).subtype.injective <|
    show (functionField p).subtype (bivarEval (phi p) _ _) = (functionField p).subtype 0 by
      rw [map_bivarEval, map_zero]; exact chart_modular_equation p
  have hr : (reciprocalEquation p t).eval u = 0 := by
    apply Subtype.val_injective
    change S.val.toRingHom ((reciprocalEquation p t).eval u) = S.val.toRingHom 0
    rw [← eval₂_at_apply, ← eval_map, reciprocalEquation_map p S.val.toRingHom t, map_zero]
    exact reciprocalEquation_root p ht' hu' hrel
  have h := congrArg e hr
  rw [← eval₂_at_apply, ← eval_map, reciprocalEquation_map p e t, show e t = 0 from he,
    reciprocalEquation_zero, eval_pow, eval_X, map_zero] at h
  by_contra h₀
  exact pow_ne_zero _ h₀ h
/-- Dual isogeny sends every regular chart function into the stalk at any point
above t=0. The image is integral over the line generated by the opposite parameter. -/
theorem fricke_chart_regular (I : Ideal (chartAlgebra p)) [I.IsPrime]
    (ht : parameter p ∈ I) (b : chartAlgebra p) : W p (chartToFunction p b) ∈ chartLocalRing p I := by
  let S := chartLocalRing p I
  have := chart_normal p
  have : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization S I.primeCompl I.primeCompl_le_nonZeroDivisors
  let wf := (W p).toRingHom.comp (algebraMap reciprocalLine (functionField p))
  have hc (r : BaseRing) : wf (algebraMap BaseRing reciprocalLine r) =
      chartToFunction p (algebraMap BaseRing (chartAlgebra p) r) :=
    (map_baseRat (wf.comp (algebraMap BaseRing reciprocalLine)) r).trans
      (map_baseRat ((chartToFunction p).comp (algebraMap BaseRing (chartAlgebra p))) r).symm
  have hg (a : reciprocalLine) : wf a ∈ S := by
    obtain ⟨P, rfl⟩ := reciprocalLineEquiv.surjective a
    induction P using Polynomial.induction_on' with
    | add a b ha hb => simpa only [map_add] using S.add_mem ha hb
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      apply S.mul_mem
      · rw [show reciprocalLineEquiv (C r) = _ from reciprocalLineEquiv.commutes r, hc]
        exact S.algebraMap_mem _
      · apply S.pow_mem
        rw [show reciprocalLineEquiv X = _ from algEquivOfTranscendental_apply_X invJ invJ_transcendental]
        change W p (sourceParameter p) ∈ S
        rw [(exists_fricke p).choose_spec.1]
        exact targetParameter_mem_chartLocalRing p I ht
  let g := wf.codRestrict S hg
  have := chart_isIntegralClosure p
  let ψ := (W p).toRingHom.comp (chartToFunction p)
  have he : (algebraMap S (functionField p)).comp g = ψ.comp (lineToChart p).toRingHom := rfl
  have hint := IsIntegral.map_of_comp_eq (T := S) g ψ he
    (IsIntegralClosure.isIntegral reciprocalLine (functionField p) b)
  obtain ⟨x, hx⟩ := (IsIntegrallyClosed.isIntegral_iff (R := S)).mp hint
  exact hx ▸ x.property
private abbrev Series := PowerSeries BaseRing
private abbrev expansionPrime (χ : chartAlgebra p →ₐ[BaseRing] Series) :=
  (IsLocalRing.maximalIdeal BaseRing).comap (PowerSeries.constantCoeff.comp χ.toRingHom)
omit [Fact p.Prime] in
private theorem denominator_iff (χ : chartAlgebra p →ₐ[BaseRing] Series) (a : chartAlgebra p) :
    a ∈ (expansionPrime p χ).primeCompl ↔ IsUnit (χ a) :=
  IsLocalRing.notMem_maximalIdeal.trans PowerSeries.isUnit_iff_constantCoeff.symm
private theorem inv_mem_of_unit_expansion (χ : chartAlgebra p →ₐ[BaseRing] Series)
    (E : functionField p →+* seriesField) (hE : ∀ a, E (chartToFunction p a) = seriesMap (χ a))
    (x : functionField p) (hx : x ∈ chartLocalRing p (expansionPrime p χ))
    (s : Series) (hs : IsUnit s) (he : E x = seriesMap s) :
    x⁻¹ ∈ chartLocalRing p (expansionPrime p χ) := by
  obtain ⟨a, b, hb, hab⟩ := hx
  have hb' := (denominator_iff p χ b).mp hb
  have hn : chartToFunction p b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp ((expansionPrime p χ).primeCompl_le_nonZeroDivisors hb))
  have hm : x * chartToFunction p b = chartToFunction p a := (eq_mul_inv_iff_mul_eq₀ hn).mp hab
  have heq : s * χ b = χ a := IsFractionRing.injective Series seriesField <| by
    rw [map_mul, ← he, ← hE, ← hE, ← map_mul, hm]
  refine ⟨b, a, (denominator_iff p χ a).mpr (heq ▸ hs.mul hb'), ?_⟩
  rw [hab, mul_inv_rev, inv_inv]
private theorem fricke_mem_of_expansions (χ ψ : chartAlgebra p →ₐ[BaseRing] Series)
    (hψ : PowerSeries.constantCoeff (ψ (parameter p)) = 0) (E : functionField p →+* seriesField)
    (hE : ∀ a, E (chartToFunction p a) = seriesMap (ψ a))
    (hW : ∀ a, E (W p (chartToFunction p a)) = seriesMap (χ a))
    {x : functionField p} (hx : x ∈ chartLocalRing p (expansionPrime p χ)) :
    W p x ∈ chartLocalRing p (expansionPrime p ψ) := by
  have ht : parameter p ∈ expansionPrime p ψ := by
    change PowerSeries.constantCoeff (ψ (parameter p)) ∈ IsLocalRing.maximalIdeal BaseRing
    rw [hψ]; exact Ideal.zero_mem _
  obtain ⟨a, b, hb, hab⟩ := hx
  rw [hab, map_mul, map_inv₀]
  exact (chartLocalRing p (expansionPrime p ψ)).mul_mem (fricke_chart_regular p _ ht a)
    (inv_mem_of_unit_expansion p ψ E hE _ (fricke_chart_regular p _ ht b) (χ b)
      ((denominator_iff p χ b).mp hb) (hW b))
open AlgebraicGeometry IsLocalRing
open Submission.Lib.CuspTangent
/-- The point on the closed fiber at the cusp of width p. -/
abbrev zeroCuspPoint : PrimeSpectrum (chartAlgebra p) := (zeroCusp p).left (closedPoint BaseRing)
/-- The Fricke involution identifies the local rings of the two special cusps
inside their common function field. -/
theorem fricke_mem_cuspLocalRing (x : functionField p) :
    x ∈ chartLocalRing p (cuspPoint p).asIdeal ↔ W p x ∈ chartLocalRing p (zeroCuspPoint p).asIdeal := by
  let χ := (chartAlgebra p).val
  let ψ := zeroCuspSeries p
  have h₀ : PowerSeries.constantCoeff (χ (parameter p)) = 0 := invJ_const
  have h₁ : PowerSeries.constantCoeff (ψ (parameter p)) = 0 := zeroCuspChar_parameter p
  have he (a : chartAlgebra p) : seriesMap (ψ a) = (frickeExpansion p) (chartToFunction p a) :=
    (exists_fricke_series p).choose_spec a
  have hw := (exists_fricke p).choose_spec.2.2
  constructor
  · apply fricke_mem_of_expansions p χ ψ h₁ (frickeExpansion p) (fun a => (he a).symm)
    intro a
    change (functionField p).subtype (W p (W p _)) = _
    rw [hw]
    rfl
  · intro h
    have h' := fricke_mem_of_expansions p ψ χ h₀ (functionField p).subtype
      (fun _ => rfl) (fun a => (he a).symm) h
    rw [show W p (W p x) = x from hw x] at h'
    exact h'
/-- Dual isogeny on both cuspidal local rings of the normalized integral chart. -/
def frickeCuspLocalEquiv :
    chartLocalRing p (cuspPoint p).asIdeal ≃+* chartLocalRing p (zeroCuspPoint p).asIdeal := by
  let S := chartLocalRing p (cuspPoint p).asIdeal
  let T := chartLocalRing p (zeroCuspPoint p).asIdeal
  let f := ((W p).toRingHom.comp S.val.toRingHom).codRestrict T
    (fun s => (fricke_mem_cuspLocalRing p s).mp s.property)
  let h := (exists_fricke p).choose_spec.2.2
  refine { f with invFun := fun t => ⟨W p t, (fricke_mem_cuspLocalRing p _).mpr ?_⟩,
                  left_inv := fun s => Subtype.ext (h s), right_inv := fun t => Subtype.ext (h t) }
  rw [h]
  exact t.property
/-- The stalk on the chart is the corresponding local subring of its function field. -/
def stalkAsLocalRing (x : PrimeSpectrum (chartAlgebra p)) :
    (chart p).left.presheaf.stalk x ≃+* chartLocalRing p x.asIdeal :=
  let A := CommRingCat.of (chartAlgebra p)
  let S := (Spec.structureSheaf A).presheaf.stalk x
  (IsLocalization.algEquiv x.asIdeal.primeCompl S (chartLocalRing p x.asIdeal)).toRingEquiv
/-- The isomorphism of local rings at ∞ and 0 on the normalized integral chart. -/
def frickeCuspStalkEquiv : cuspStalk p ≃+* (chart p).left.presheaf.stalk (zeroCuspPoint p) :=
  ((stalkAsLocalRing p (cuspPoint p)).trans (frickeCuspLocalEquiv p)).trans
    (stalkAsLocalRing p (zeroCuspPoint p)).symm
def dualLineGerm : reciprocalLine →+* (chart p).left.presheaf.stalk (zeroCuspPoint p) :=
  (frickeCuspStalkEquiv p).toRingHom.comp (lineGerm p)
/-- The parameter from the other degeneracy map is formally étale at the closed width-p cusp. -/
theorem dualLineGerm_formallyEtale : (dualLineGerm p).FormallyEtale :=
  (lineGerm_formallyEtale p).comp (RingHom.Etale.of_bijective (frickeCuspStalkEquiv p).bijective).formallyEtale
end
end Submission.Obl.Mazur__prime_chart_smooth_at_cusps
