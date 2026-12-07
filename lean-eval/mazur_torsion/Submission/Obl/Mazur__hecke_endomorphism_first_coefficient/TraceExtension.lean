import Submission.Obl.Mazur__hecke_endomorphism_first_coefficient.ReciprocalBranches
import Submission.Obl.Mazur__hecke_endomorphism_first_coefficient.IntegralTrace
import Submission.Lib.ValuativeHomExtension
import Submission.Obl.Mazur__hecke_endomorphism_first_coefficient.GenericChart
import Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension.HeckeGenericTrace
/-! Adapted from: here:o037
Extending the descended prime Hecke trace on the reciprocal-j chart over the base. -/
namespace Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open Submission.Lib.HeckeCuspDisk
open Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
open Submission.Lib.AbelSumDetection (baseHom_ext)
open scoped PowerSeries Submission.Lib.PrimeChartNormalization nonZeroDivisors
noncomputable section
local instance : CharZero BaseRing⟦X⟧ := PowerSeries.constantCoeff.charZero
local instance : CharZero (FractionRing BaseRing⟦X⟧) := IsFractionRing.charZero _
local instance : CharZero ℂ⟦X⟧ := PowerSeries.constantCoeff.charZero
local instance : CharZero CuspLaurentField := IsFractionRing.charZero _
private abbrev ringMap {S T : Type} [CommRing S] [CommRing T]
    {r : BaseRing →+* S} {s : BaseRing →+* T} (f : S →+* T) : testScheme s ⟶ testScheme r :=
  testMap f (baseHom_ext _ _)
set_option backward.isDefEq.respectTransparency false in
private theorem over_section_of_finite_cover {A K L : Type} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    [Field L] [CharZero L] [Algebra A L] (r : BaseRing →+* A) (e : K →+* L)
    (he : e.comp (algebraMap A K) = algebraMap A L)
    (D : Subalgebra A L) [Module.Finite A D] {M : Over base}
    [IsSeparated M.hom] [LocallyOfFiniteType M.hom] (Q : fieldDomain K ⟶ M)
    (f : testScheme ((algebraMap A D).comp r) ⟶ M)
    (hw : ringMap D.val.toRingHom ≫ f = fieldDomainMap e ≫ Q) :
    ∃ s : testScheme r ⟶ M, ringMap (algebraMap A K) ≫ s = Q := by
  let U := testScheme r
  let V := testScheme ((algebraMap A D).comp r)
  let j : fieldDomain K ⟶ U := ringMap (algebraMap A K)
  let k : V ⟶ U := ringMap (algebraMap A D)
  let w : fieldDomain L ⟶ V := ringMap D.val.toRingHom
  let sY := pullback.fst U.hom M.hom
  let sM := pullback.snd U.hom M.hom
  let q := pullback.lift j.left Q.left (j.w.trans Q.w.symm)
  let v := pullback.lift k.left f.left (k.w.trans f.w.symm)
  have : IsFinite (v ≫ sY) := by
    rw [show v ≫ sY = k.left from pullback.lift_fst ..]
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have h : w.left ≫ v = (fieldDomainMap e).left ≫ q := by
    apply pullback.hom_ext
    · simp only [v,q,Category.assoc,pullback.lift_fst]
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
      exact CommRingCat.hom_ext he.symm
    · simp only [v,q,Category.assoc,pullback.lift_snd]
      exact congrArg (·.left) hw
  obtain ⟨s, hs, hk⟩ := section_of_finite_cover e sY q (pullback.lift_fst ..) v w.left h
  refine ⟨Over.homMk (s ≫ sM) ?_, Over.OverMorphism.ext ?_⟩
  · rw [Category.assoc, show sM ≫ M.hom = sY ≫ U.hom from pullback.condition.symm,
      ← Category.assoc, hs]
    exact Category.id_comp U.hom
  · change j.left ≫ s ≫ sM = Q.left
    rw [← Category.assoc, show j.left ≫ s = q from hk]
    exact pullback.lift_snd ..
set_option maxHeartbeats 420000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over a normal affine part of the chart with the same fraction field, invertibility
of the modular denominator suffices to extend the trace of any map to a commutative group. -/
theorem prime_trace_on_affine {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [Algebra A (functionField p)] [IsFractionRing A (functionField p)]
    (v : chartAlgebra p →+* A) (hv : (algebraMap A (functionField p)).comp v = chartToFunction p)
    (hu : IsUnit (v (heckeDenominator l (parameter p)))) {M : Over base}
    [MonObj M] [IsCommMonObj M] [IsSeparated M.hom] [LocallyOfFiniteType M.hom] (a : chart p ⟶ M)
    (Q : fieldDomain (functionField p) ⟶ M) (hQ : fieldDomainMap (genericHeckeBase p l) ≫ Q =
      ∏ i : PrimeHeckeIndex p l, fieldDomainMap (genericHeckeBranch p l i) ≫ genericChartPoint p ≫ a) :
    ∃ f : testScheme (v.comp (algebraMap BaseRing (chartAlgebra p))) ⟶ M,
      ringMap (algebraMap A (functionField p)) ≫ f = Q := by
  classical
  let e := genericHeckeBase p l
  let : Algebra A CuspLaurentField := (e.comp (algebraMap A (functionField p))).toAlgebra
  let r := v.comp (algebraMap BaseRing (chartAlgebra p))
  let b (i : PrimeHeckeIndex p l) := (genericHeckeBranch p l i).comp (chartToFunction p)
  have hbase : (algebraMap A CuspLaurentField).comp v = e.comp (chartToFunction p) := by
    change e.comp ((algebraMap A (functionField p)).comp v) = _
    rw [hv]
  obtain ⟨D, hD, hb⟩ := chart_branches_finite_cover p r b (genericHeckeBranch_integral p l v hbase hu)
  let u (i) : chartAlgebra p →+* D := (b i).codRestrict D (hb i)
  let P (i) : testScheme ((algebraMap A D).comp r) ⟶ chart p := ringMap (u i)
  refine over_section_of_finite_cover r e rfl D Q (∏ i, P i ≫ a) ?_
  rw [comp_prod_points, hQ]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl
private theorem five_closed : (5 : BaseRing) ∈ IsLocalRing.maximalIdeal BaseRing := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  apply (Valuation.mem_maximalIdeal_iff ℚ (Rat.padicValuation 5)).mpr
  change Rat.padicValuation 5 (5 : ℚ) < 1
  rw [show Rat.padicValuation 5 (5 : ℚ) = WithZero.exp (-1 : ℤ) from Rat.padicValuation_self 5, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  decide
private theorem denominator_ne (p l : ℕ) [Fact l.Prime] : heckeDenominator l (parameter p) ≠ 0 := by
  let k := IsLocalRing.ResidueField BaseRing
  have h5 : (5 : k) = 0 := by
    rw [← map_ofNat (IsLocalRing.residue BaseRing) 5]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr five_closed
  have : CharP k 5 := (CharP.charP_iff_prime_eq_zero Nat.prime_five).mpr h5
  let r := (IsLocalRing.residue BaseRing).comp (PowerSeries.constantCoeff.comp (chartAlgebra p).val.toRingHom)
  have H : r (heckeDenominator l (parameter p)) = 1 := by
    rw [heckeDenominator, map_homogenizeValue, map_one]
    exact reciprocal_constant_eval (R := k) l _
  intro h
  exact zero_ne_one ((r.map_zero).symm.trans ((congrArg r h).symm.trans H))
local instance chart_scheme_integral (p : ℕ) : IsIntegral (chart p).left :=
  inferInstanceAs (IsIntegral (Spec (.of (chartAlgebra p))))
private theorem valuation_off_denominator (p l : ℕ) [Fact p.Prime] [Fact l.Prime]
    (x : (chart p).left) (hx : heckeDenominator l (parameter p) ∈ x.asIdeal) :
    ValuationRing ((chart p).left.presheaf.stalk x) := by
  have hp := x.isPrime
  have h5 : (5 : chartAlgebra p) ∉ x.asIdeal := by
    intro h
    let B := chartAlgebra p ⧸ x.asIdeal
    let v := Ideal.Quotient.mk x.asIdeal
    have hz : (5 : B) = 0 := by
      rw [← map_ofNat v 5]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h
    have : CharP B 5 := (CharP.charP_iff_prime_eq_zero Nat.prime_five).mpr hz
    have he : v (heckeDenominator l (parameter p)) = 1 := by
      rw [heckeDenominator, map_homogenizeValue, map_one]
      exact reciprocal_constant_eval (R := B) l _
    exact zero_ne_one ((Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm.trans he)
  have := baseRing_isDiscreteValuationRing
  let z := (chart p).hom x
  have hz : z.asIdeal = ⊥ := by
    by_contra h
    have hun := ((IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime BaseRing).mp inferInstance).2
    have he := hun.unique ⟨h,z.isPrime⟩ ⟨IsDiscreteValuationRing.not_a_field BaseRing,
      (IsLocalRing.maximalIdeal.isMaximal BaseRing).isPrime⟩
    have hm : (5 : BaseRing) ∈ z.asIdeal := he.symm ▸ five_closed
    change algebraMap BaseRing (chartAlgebra p) 5 ∈ x.asIdeal at hm
    exact h5 (by simpa only [map_ofNat] using hm)
  let g := Submission.Lib.PrimeChartGenericFiber.genericInclusion
  let i := pullback.fst (chart p).hom g
  have : IsOpenImmersion g := Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic BaseRing ℚ
  have hr : x ∈ Set.range i := by
    rw [Scheme.Pullback.range_fst]
    refine ⟨⟨⊥,inferInstance⟩, PrimeSpectrum.ext (Eq.trans ?_ hz.symm)⟩
    exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective BaseRing ℚ)
  obtain ⟨y, rfl⟩ := hr
  let e := (asIso (i.stalkMap y)).symm.commRingCatIsoToRingEquiv
  have : PreValuationRing ((pullback (chart p).hom g).presheaf.stalk y) :=
    (rationalChart_valuation p y).toPreValuationRing
  exact Function.Surjective.valuationRing e.toRingHom e.surjective
set_option maxHeartbeats 480000 in
set_option backward.isDefEq.respectTransparency false in
/-- The generic prime trace extends to the full integral reciprocal-j chart. -/
theorem extend_prime_hecke_trace (p l : ℕ) [Fact p.Prime] [Fact l.Prime]
    {M : Over base} [MonObj M] [IsCommMonObj M] [IsProper M.hom] (a : chart p ⟶ M)
    (Q : fieldDomain (functionField p) ⟶ M) (hQ : fieldDomainMap (genericHeckeBase p l) ≫ Q =
      ∏ i : PrimeHeckeIndex p l, fieldDomainMap (genericHeckeBranch p l i) ≫ genericChartPoint p ≫ a) :
    ∃ f : chart p ⟶ M, genericChartPoint p ≫ f = Q := by
  let R := chartAlgebra p
  let K := functionField p
  let d := heckeDenominator l (parameter p)
  let A := Localization.Away d
  let v := algebraMap R A
  have hd : d ≠ 0 := denominator_ne p l
  have hnd := powers_le_nonZeroDivisors_of_noZeroDivisors hd
  have : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A hnd
  have : IsIntegrallyClosed R := chart_normal p
  have : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A _ hnd
  have := chart_isFractionRing p
  have hu : IsUnit (chartToFunction p d) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hd)
  let t : A →+* K := IsLocalization.Away.lift d hu
  let : Algebra A K := t.toAlgebra
  have ht : (algebraMap A K).comp v = chartToFunction p := IsLocalization.Away.lift_comp d hu
  let : SMul R A := (inferInstance : Algebra R A).toSMul
  let : SMul A K := (inferInstance : Algebra A K).toSMul
  let : SMul R K := (inferInstance : Algebra R K).toSMul
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq' (R := R) (S := A) (A := K) ht.symm
  have : IsFractionRing A K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers d) A K
  let V := testScheme (B := BaseRing) (R := A) (v.comp (algebraMap BaseRing R))
  let i : V ⟶ chart p := ringMap v
  have : IsOpenImmersion i.left := IsOpenImmersion.of_isLocalization d
  obtain ⟨s, hs⟩ := prime_trace_on_affine (A := A) p l v ht (IsLocalization.Away.algebraMap_isUnit (S := A) d) a Q hQ
  let j := i.left
  have hdense : Dense (j.opensRange : Set (chart p).left) := by
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical v).mpr
    exact ((RingHom.injective_iff_ker_eq_bot v).mp (IsLocalization.injective A hnd)).le.trans bot_le
  have hv (x : (chart p).left) (hx : x ∉ j.opensRange) : ValuationRing ((chart p).left.presheaf.stalk x) := by
    apply valuation_off_denominator p l x
    change x ∉ Set.range (PrimeSpectrum.comap v) at hx
    rw [PrimeSpectrum.localization_away_comap_range A d] at hx
    exact not_not.mp hx
  have : IsIntegral (chart p).left := inferInstanceAs (IsIntegral (Spec (.of R)))
  obtain ⟨g, ⟨hg, hg'⟩, _⟩ := Submission.Lib.SmoothCurveExtension.extend_from_open
    (chart p).hom M.hom j.opensRange hdense hv (j.isoOpensRange.inv ≫ s.left) (by
      rw [Category.assoc, s.w, ← i.w, Scheme.Hom.isoOpensRange_inv_comp_assoc])
  let f : chart p ⟶ M := Over.homMk g hg
  have hi : i ≫ f = s := by
    apply Over.OverMorphism.ext
    change j ≫ g = s.left
    rw [← j.isoOpensRange_hom_ι, Category.assoc, hg', j.isoOpensRange.hom_inv_id_assoc]
  have he : ringMap (algebraMap A K) ≫ i = genericChartPoint p := by
    apply Over.OverMorphism.ext
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext ht
  exact ⟨f, by rw [← he, Category.assoc, hi]; exact hs⟩
end
end Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
