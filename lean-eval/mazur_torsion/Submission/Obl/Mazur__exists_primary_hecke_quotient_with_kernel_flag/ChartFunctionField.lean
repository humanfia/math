import Submission.Obl.Mazur__hecke_endomorphism_first_coefficient.GenericChart
import Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension.HeckeGenericTrace
import Submission.Lib.RationalCurveConstancy.Affine
import Submission.Lib.ValuativeHomExtension
import Submission.Lib.PrimeEisensteinQuotient
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.PrimeChartGenericFiber Submission.Lib.PrimeChartNormalization
open Submission.Lib.HeckeCuspDisk Submission.Lib.PrimeEisensteinQuotient
open Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
open Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
open scoped PowerSeries nonZeroDivisors Submission.Lib.PrimeChartNormalization
noncomputable section
local instance : CharZero BaseRing⟦X⟧ := PowerSeries.constantCoeff.charZero
local instance : CharZero (FractionRing BaseRing⟦X⟧) := IsFractionRing.charZero _
abbrev fieldQ (K : Type) [Field K] [CharZero K] := testScheme (Rat.castHom K)
def fieldQMap {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (e : K →+* L) : fieldQ L ⟶ fieldQ K :=
  testMap e (RingHom.ext_rat _ _)
theorem fieldQMap_comp {K L D : Type} [Field K] [Field L] [Field D] [CharZero K]
    [CharZero L] [CharZero D] (f : K →+* L) (g : L →+* D) :
    fieldQMap (g.comp f) = fieldQMap g ≫ fieldQMap f :=
  Over.OverMorphism.ext (by change Spec.map _ = Spec.map _ ≫ Spec.map _
                            rw [CommRingCat.ofHom_comp, Spec.map_comp])
theorem fieldQMap_epi {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (f : K →+* L) : Epi (fieldQMap f) := by
  let := f.toAlgebra
  have h := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have := h.1
  have := h.2
  have : Epi (fieldQMap f).left :=
    Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  exact Over.epi_of_epi_left _
theorem spec_to_baseQ_unique {R : Type} [CommRing R] (f g : Spec (.of R) ⟶ baseQ) : f = g := by
  obtain ⟨x, rfl⟩ := Spec.map_surjective f
  obtain ⟨y, rfl⟩ := Spec.map_surjective g
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_rat x.hom y.hom))
def chartFunctionPoint (p : ℕ) : fieldQ (functionField p) ⟶ chartQ p :=
  Over.homMk (pullback.lift (genericChartPoint p).left (fieldQ (functionField p)).hom (by
    rw [(genericChartPoint p).w]
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    rfl)) (pullback.lift_snd _ _ _)
theorem chartFunctionPoint_fst (p : ℕ) : (chartFunctionPoint p).left ≫
    pullback.fst (chart p).hom genericInclusion = (genericChartPoint p).left :=
  pullback.lift_fst _ _ _
set_option backward.isDefEq.respectTransparency false in
/-- Properness and the Dedekind property extend points over the modular
function field through the entire rational chart. -/
theorem extend_chart_functionPoint (p : ℕ) [Fact p.Prime] (G : Over baseQ) [IsProper G.hom]
    (P : fieldQ (functionField p) ⟶ G) :
    ∃ f : chartQ p ⟶ G, chartFunctionPoint p ≫ f = P := by
  let R := chartAlgebra p
  let A := rationalChartRing p
  let K := functionField p
  let M := Algebra.algebraMapSubmonoid R BaseRing⁰
  let : Algebra R A := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization M A := IsLocalization.tensorRight ℚ BaseRing⁰
  have := chart_isFractionRing p
  have hinj : Function.Injective (algebraMap BaseRing R) :=
    fun _ _ h ↦ PowerSeries.C_injective (congrArg Subtype.val h)
  have hM : M ≤ R⁰ := map_le_nonZeroDivisors_of_injective _ hinj le_rfl
  have hu (m : M) : IsUnit (algebraMap R K m.val) :=
    isUnit_iff_ne_zero.mpr (fun h ↦ mem_nonZeroDivisors_iff_ne_zero.mp (hM m.property)
      (IsFractionRing.to_map_eq_zero_iff.mp h))
  let eqK : A →+* K := IsLocalization.lift hu
  let : Algebra A K := eqK.toAlgebra
  have hRA : (algebraMap A K).comp (algebraMap R A) = algebraMap R K :=
    IsLocalization.lift_comp hu
  let : SMul R A := (inferInstance : Algebra R A).toSMul
  let : SMul A K := (inferInstance : Algebra A K).toSMul
  let : SMul R K := (inferInstance : Algebra R K).toSMul
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq' hRA.symm
  have : IsFractionRing A K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M A K
  have : IsDedekindDomain A := rationalChartRing_dedekind p
  let e := rationalChartIso p
  let g := Spec.map (CommRingCat.ofHom (algebraMap A K))
  let π := pullback.fst (chart p).hom genericInclusion
  have hπ : e.inv ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    change ((pullbackSpecIso BaseRing ℚ R).inv ≫ (pullbackSymmetry _ _).inv) ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap BaseRing R))) (Spec.map (CommRingCat.ofHom (algebraMap BaseRing ℚ))) = _
    rw [Category.assoc, pullbackSymmetry_inv_comp_fst]
    exact pullbackSpecIso_inv_snd _ _ _
  have hfield : (chartFunctionPoint p).left = g ≫ e.inv := by
    have := baseRing_isDiscreteValuationRing
    have : IsOpenImmersion genericInclusion :=
      Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic BaseRing ℚ
    have : Mono π := inferInstanceAs (Mono (pullback.fst _ _))
    apply (cancel_mono π).mp
    rw [chartFunctionPoint_fst, Category.assoc, hπ]
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext hRA.symm
  let b := e.inv ≫ (chartQ p).hom
  obtain ⟨v, hv⟩ := Submission.Lib.RationalCurveConstancy.extend_dedekind_point A K b G P.left
    (spec_to_baseQ_unique _ _)
  refine ⟨Over.homMk (e.hom ≫ v.left) (by rw [Category.assoc, v.w]; exact e.hom_inv_id_assoc _), ?_⟩
  apply Over.OverMorphism.ext
  change (chartFunctionPoint p).left ≫ e.hom ≫ v.left = P.left
  rw [hfield, Category.assoc, e.inv_hom_id_assoc, hv]
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
