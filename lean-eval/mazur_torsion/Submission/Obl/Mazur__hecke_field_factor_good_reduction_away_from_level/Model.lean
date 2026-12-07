import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticMark
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticFibers
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedHeckeOperator
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimeTrait
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.FiniteReturn
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.GeometricDivisors Submission.Lib.PrimaryHeckeDescent
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open ArithmeticCurve MarkedHeckeOperator
open scoped PrimeTrait
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev Integers (r : ℕ) [Fact r.Prime] := (Rat.padicValuation r).valuationSubring
theorem integers_localization (r : ℕ) [Fact r.Prime] :
    IsLocalization.AtPrime (Integers r) (PrimeTrait.I r) where
  map_units := by
    rintro ⟨a, ha⟩
    apply (Valuation.valuationSubring.integers (Rat.padicValuation r)).isUnit_iff_valuation_eq_one.mpr
    change Rat.padicValuation r (a : ℚ) = 1
    rw [Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
    exact fun h ↦ ha (Ideal.mem_span_singleton.mpr h)
  surj := by
    intro x
    refine ⟨⟨x.val.num, ⟨x.val.den, fun h ↦ Rat.padicValuation_le_one_iff.mp x.property
      (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp h))⟩⟩, Subtype.ext ?_⟩
    simp
  exists_of_eq := by
    intro a b h
    have h' : (a : ℚ) = (b : ℚ) := congrArg Subtype.val h
    obtain rfl : a = b := by exact_mod_cast h'
    exact ⟨1, rfl⟩
private theorem integers_dvr (r : ℕ) [Fact r.Prime] : IsDiscreteValuationRing (Integers r) := by
  have := integers_localization r
  apply IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (P := PrimeTrait.I r)
  rw [PrimeTrait.I, ne_eq, Ideal.span_singleton_eq_bot]
  exact_mod_cast (Fact.out : r.Prime).ne_zero
private theorem residue_perfect (r : ℕ) [Fact r.Prime] :
    PerfectField (IsLocalRing.ResidueField (Integers r)) := by
  let R := Integers r
  let k := IsLocalRing.ResidueField R
  have := integers_localization r
  obtain ⟨q, hq⟩ := ExpChar.exists k
  have : PerfectRing k q := PerfectRing.ofSurjective k q fun x ↦ by
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective x
    exact ⟨IsLocalRing.residue R z, RingHom.congr_fun
      (IsLocalization.ringHom_ext (PrimeTrait.I r).primeCompl
        (j := (frobenius k q).comp (IsLocalRing.residue R)) (k := IsLocalRing.residue R)
        (RingHom.ext_int _ _)) z⟩
  exact PerfectRing.toPerfectField k q
private def residueMap (r : ℕ) [Fact r.Prime] : Integers r →+* ZMod r :=
  letI := integers_localization r
  IsLocalization.lift (M := (PrimeTrait.I r).primeCompl) (g := Int.castRingHom (ZMod r)) fun d ↦
    isUnit_iff_ne_zero.mpr fun h ↦ d.property (Ideal.mem_span_singleton.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
private theorem fiber_char (r : ℕ) [Fact r.Prime] {K : Type} [Field K] (f : Integers r →+* K)
    (s : ℕ) (hs : s.Prime) [CharP K s] : s = r := by
  have := integers_localization r
  by_contra hn
  have hu : IsUnit (s : Integers r) := by
    have h := IsLocalization.AtPrime.isUnit_to_map_iff (Integers r) (PrimeTrait.I r) (s : ℤ)
    apply (show IsUnit (s : Integers r) ↔ _ from h).mpr
    exact fun h ↦ hn ((Nat.prime_dvd_prime_iff_eq Fact.out hs).mp <|
      Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp h)).symm
  exact (hu.map f).ne_zero (by simp)
private theorem fiber_dimension (p : ℕ) [Fact p.Prime] (r : ℕ) [Fact r.Prime]
    [Smooth (fiber p (Integers r)).hom] : SmoothOfRelativeDimension 1 (fiber p (Integers r)).hom := by
  let R := Integers r
  let v := generic (R := R)
  let X := fiber p R
  have := integral_generic p
  have := GeometricallyIntegral.isIntegral_of_subsingleton (fiber p ℚ).hom
  have : IsIntegral ((Over.pullback v).obj X).left := IsIntegral.of_isIso (iterated p v).inv.left
  have := Submission.Lib.GroupHomExtension.generic_point_schematically_dense R ℚ
  have : QuasiCompact v := inferInstanceAs (QuasiCompact (Spec.map _))
  let u := pullback.fst X.hom v
  have : IrreducibleSpace X.left := by
    rw [irreducibleSpace_def]
    change IsIrreducible Set.univ
    have h := (IrreducibleSpace.isIrreducible_univ ((Over.pullback v).obj X).left).image u u.continuous.continuousOn
    rw [Set.image_univ] at h
    exact u.denseRange.closure_range ▸ h.closure
  obtain ⟨n, hn⟩ := exists_smooth_relative_dimension X.hom
  let j := genericInclusionOver p v
  have := generic_open p v
  have hY : SmoothOfRelativeDimension n ((Over.pullback v).obj X).hom :=
    inferInstanceAs (SmoothOfRelativeDimension n (pullback.snd X.hom v))
  have hc : SmoothOfRelativeDimension n (chartQ p).hom := by
    rw [← j.w]
    exact Nat.zero_add n ▸ smoothOfRelativeDimension_comp 0 n j.left _
  have : Nonempty (chartQ p).left := ⟨(infinityQ p).left (IsLocalRing.closedPoint ℚ)⟩
  exact smooth_dimension_unique _ hc (RationalChartCurve.chart_dimension p) ▸ hn
local instance : ObjectProperty.IsClosedUnderIsomorphisms
    (AlgebraicGeometry.IsIntegral : ObjectProperty Scheme.{0}) where
  of_iso e _ := IsIntegral.of_isIso e.hom
private theorem fiber_integral (p : ℕ) [Fact p.Prime] (r : ℕ) [Fact r.Prime]
    [SmoothOfRelativeDimension 1 (fiber p (Integers r)).hom] : GeometricallyIntegral (fiber p (Integers r)).hom := by
  let R := Integers r
  let sp {k L : Type} [CommRing k] [CommRing L] (f : k →+* L) := Spec.map (CommRingCat.ofHom f)
  have extend {k L : Type} [Field k] [Field L] (f : k →+* L) (h : GeometricallyIntegral (fiber p k).hom) :
      IsIntegral (fiber p L).left := by
    have : IsIntegral ((Over.pullback (sp f)).obj (fiber p k)).left :=
      pullback_of_geometrically h.geometrically_isIntegral L (sp f)
    exact IsIntegral.of_isIso (iterated p (sp f)).hom.left
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ i ↦ ?_⟩
  obtain ⟨f,rfl⟩ := Spec.map_surjective i
  have : IsIntegral (fiber p K).left := by
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hs | h0
    · have hr := fiber_char r f.hom _ hs
      let v := sp (residueMap r)
      have h : SmoothOfRelativeDimension 1 ((Over.pullback v).obj (fiber p R)).hom :=
        inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd (fiber p R).hom v))
      have : SmoothOfRelativeDimension 1 (fiber p (ZMod r)).hom := by
        rw [← (iterated p v).inv.w]
        exact Nat.zero_add 1 ▸ smoothOfRelativeDimension_comp 0 1 (iterated p v).inv.left _
      exact extend (ZMod.castHom (hr ▸ dvd_refl (ringChar K)) K) (integral_closed p r)
    · have : CharP K 0 := h0 ▸ ringChar.charP K
      have := CharP.charP_to_charZero K
      exact extend (Rat.castHom K) (integral_generic p)
  exact IsIntegral.of_isIso (iterated p (Spec.map f)).inv.left
/-- Smoothness of the marked modular curve over the valuation ring supplies a
good model of each quotient, with its specified generic-fiber isomorphism. -/
theorem good_of_smooth (p : ℕ) [Fact p.Prime] (M : Model p) (D : FieldFactor M)
    (r : ℕ) [Fact r.Prime] [Smooth (fiber p (Integers r)).hom] :
    ∃ J : AbelianScheme (Spec (.of (Integers r))),
      Nonempty ((Submission.Lib.GeometricDivisors.baseChange (generic (R := Integers r)) J).group ≅ D.A.group) := by
  let R := Integers r
  let v := generic (R := R)
  have := integers_dvr r
  have := residue_perfect r
  have := fiber_dimension p r
  have := fiber_integral p r
  have := proper_fiber p R
  have := generic_open p v
  obtain ⟨J, _, e, _, _⟩ := marked_abel M (genericInclusionOver p v) (sectionOver p R) (generic_cusp p v)
  let q := e.hom ≫ D.q
  have : Surjective q.hom.hom.left := by
    have := D.onto
    have : IsIso e.hom.hom.hom.left := inferInstanceAs
      (IsIso (((Grp.forget _ ⋙ Over.forget _).mapIso e).hom))
    exact inferInstanceAs (Surjective (e.hom.hom.hom.left ≫ D.q.hom.hom.left))
  obtain ⟨m, hm⟩ := exists_finite_return (Submission.Lib.GeometricDivisors.baseChange v J) D.A q
  exact good_reduction_of_finite_return J J D.A q m
end
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
