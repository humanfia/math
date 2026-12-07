-- Adapted from: here:o050
import Submission.Lib.PrimeChartCusps.Fricke
import Submission.Lib.CuspDiskDescent.CuspParameter
namespace Submission.Lib.PrimeChartCusps
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open Submission.Lib.CuspDiskDescent
open AlgebraicGeometry CategoryTheory PowerSeries
open scoped PowerSeries
noncomputable section
private abbrev Series := PowerSeries BaseRing
private abbrev F := FractionRing Series
private abbrev ι := algebraMap Series F
local instance : CharZero Series := constantCoeff.charZero
local instance : CharZero F := IsFractionRing.charZero Series
variable (n : ℕ) [NeZero n]
/-- The embedding at the other cusp, before restriction to regular series. -/
def frickeExpansion : functionField n →+* F :=
  (functionField n).subtype.comp (exists_fricke n).choose.toRingHom
theorem fricke_source : frickeExpansion n (sourceParameter n) =
    ι (expand n (NeZero.ne n) invJ) := by
  rw [expand_apply]
  exact congrArg Subtype.val (exists_fricke n).choose_spec.1
theorem fricke_target : frickeExpansion n (targetParameter n) = ι invJ :=
  congrArg Subtype.val (exists_fricke n).choose_spec.2.1
private abbrev chartMap := (frickeExpansion n).comp (chartToFunction n)
private theorem line_comp :
    ι.comp ((expand n (NeZero.ne n)).comp reciprocalLine.val).toRingHom =
      (chartMap n).comp (lineToChart n).toRingHom := by
  let asAlg (f : reciprocalLine →+* F) : reciprocalLine →ₐ[BaseRing] F :=
    { f with commutes' := fun r =>
        (map_baseRat (f.comp (algebraMap _ _)) r).trans (map_baseRat (algebraMap _ F) r).symm }
  suffices h : asAlg (ι.comp ((expand n (NeZero.ne n)).comp reciprocalLine.val).toRingHom) =
      asAlg ((chartMap n).comp (lineToChart n).toRingHom) from congrArg AlgHom.toRingHom h
  apply AlgHom.adjoin_ext
  rintro a (rfl : a = invJ)
  exact (fricke_source n).symm
/-- Integral chart functions have regular series on the branch which exchanges
the two j-invariants. Its residue field is already the coefficient field
after passing to the generic fiber. -/
theorem exists_fricke_series :
    ∃ e : chartAlgebra n →ₐ[BaseRing] Series, ∀ b, ι (e b) = chartMap n b := by
  have := baseRing_isDiscreteValuationRing
  have := chart_isIntegralClosure n
  let line := (expand n (NeZero.ne n)).comp reciprocalLine.val
  have hregular (b : chartAlgebra n) : chartMap n b ∈ ι.range :=
    IsIntegrallyClosed.isIntegral_iff.mp
      (IsIntegral.map_of_comp_eq line.toRingHom (chartMap n) (line_comp n)
        (IsIntegralClosure.isIntegral reciprocalLine (functionField n) b))
  let g := (chartMap n).codRestrict ι.range hregular
  let i := RingEquiv.ofLeftInverse (f := ι)
    (Function.leftInverse_invFun (IsFractionRing.injective Series F))
  let e := i.symm.toRingHom.comp g
  have he (b : chartAlgebra n) : ι (e b) = chartMap n b :=
    congrArg Subtype.val (i.apply_symm_apply (g b))
  refine ⟨{ e with commutes' := fun r => IsFractionRing.injective Series F ?_ }, he⟩
  change (ι.comp (e.comp (algebraMap BaseRing (chartAlgebra n)))) r =
    (ι.comp (algebraMap BaseRing Series)) r
  rw [map_baseRat, map_baseRat]
/-- The q-expansion at the cusp 0 in the integral coordinate ring. -/
def zeroCuspSeries : chartAlgebra n →ₐ[BaseRing] Series := (exists_fricke_series n).choose
theorem zeroCuspSeries_parameter : zeroCuspSeries n (parameter n) =
    expand n (NeZero.ne n) invJ :=
  IsFractionRing.injective Series F (((exists_fricke_series n).choose_spec _).trans (fricke_source n))
theorem invJ_order : invJ.order = 1 := by
  apply (order_eq_nat (n := 1)).mpr
  exact ⟨by rw [invJ_initial.2]; exact one_ne_zero,
    fun k hk => by obtain rfl : k = 0 := by omega
                   exact (coeff_zero_eq_constantCoeff_apply _).trans invJ_initial.1⟩
/-- Evaluation at the second cusp. -/
def zeroCuspChar : chartAlgebra n →ₐ[BaseRing] BaseRing :=
  let e : Series →ₐ[BaseRing] BaseRing :=
    { constantCoeff with commutes' := fun r => constantCoeff_C r }
  e.comp (zeroCuspSeries n)
theorem zeroCuspChar_parameter : zeroCuspChar n (parameter n) = 0 := by
  change constantCoeff (zeroCuspSeries n (parameter n)) = 0
  rw [zeroCuspSeries_parameter, constantCoeff_expand, invJ_initial.1]
variable (p : ℕ) [Fact p.Prime]
variable (z : chartAlgebra p) (hz : (z : Series) * subst (X ^ p) invJ = invJ ^ p)
include hz in
/-- A chart function z = t^p j' has order p²−1 at the width-p cusp. -/
theorem zeroCuspSeries_order_of_mul :
    (zeroCuspSeries p z).order + 1 = (p * p : ℕ) := by
  have h : chartToFunction p z * targetParameter p = (sourceParameter p)^p := by
    apply Subtype.ext
    change ι (z : Series) * ι (subst (X^p) invJ) = (ι invJ)^p
    rw [← map_mul, hz, map_pow]
  have hseries : zeroCuspSeries p z * invJ =
      (expand p (NeZero.ne p) invJ)^p := by
    apply IsFractionRing.injective Series F
    have hv : ι (zeroCuspSeries p z) = chartMap p z :=
      (exists_fricke_series p).choose_spec _
    rw [map_mul, hv, map_pow, ← fricke_source p, ← fricke_target p]
    exact (map_mul (frickeExpansion p) ..).symm.trans
      ((congrArg (frickeExpansion p) h).trans (map_pow _ _ _))
  simpa only [order_mul, order_pow, order_expand, invJ_order, nsmul_eq_mul, mul_one, Nat.cast_mul]
    using congrArg order hseries
include hz in
theorem zeroCuspChar_of_mul : zeroCuspChar p z = 0 := by
  let s := zeroCuspSeries p z
  change constantCoeff s = 0
  rw [← coeff_zero_eq_constantCoeff_apply]
  apply coeff_of_lt_order
  have hp := (Fact.out : p.Prime).one_lt
  have hpos : 1 < p*p := by nlinarith
  have hs : s.order + 1 = ↑(p*p) := zeroCuspSeries_order_of_mul p z hz
  by_contra! hh
  have h₀ : s.order = 0 := nonpos_iff_eq_zero.mp (by simpa using hh)
  simp only [h₀, zero_add] at hs
  exact (ne_of_lt (show (1 : ℕ∞) < ↑(p*p) by exact_mod_cast hpos)) hs
/-- The cusp of width p as a section of the chart over the local base at five. -/
def zeroCusp : Section (chart n) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (zeroCuspChar n).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id, Spec.map_inj]
    exact CommRingCat.hom_ext (RingHom.ext (zeroCuspChar n).commutes))
end
end Submission.Lib.PrimeChartCusps
