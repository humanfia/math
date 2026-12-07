import Submission.Lib.SpecialCuspExpansion
import Submission.Obl.Mazur__cotangent_expansion_injective_of_smooth_sum.SeriesArc
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.Parameter
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory Limits IsLocalRing PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.CuspTangent
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.CuspVelocity Submission.Lib.CuspCotangentMap Submission.Lib.AbelSum
open Submission.Lib.SpecialCuspExpansion Submission.Lib.AbelSumDetection
open Submission.Lib.AbelSumDetection.SpecialChart
open Submission.Obl.Mazur__cotangent_expansion_injective_of_smooth_sum.SpecialSeries
open scoped Submission.Lib.CuspTangent Submission.Lib.SpecialCuspExpansion
noncomputable section
private abbrev proj (p : ℕ) := pullback.fst (chart p).hom i
private theorem proj_c (p : ℕ) : proj p (c p) = cuspPoint p := by
  rw [← arc_center]
  change ((arc p).left ≫ proj p) (closedPoint S) = _
  rw [show (arc p).left ≫ proj p = _ from FiberPoint.up_fst ..]
  apply PrimeSpectrum.ext
  ext b
  change (PowerSeries.map r (b : PowerSeries BaseRing)) ∈ maximalIdeal S ↔
    constantCoeff (b : PowerSeries BaseRing) ∈ maximalIdeal BaseRing
  change (¬ IsUnit (PowerSeries.map r (b : PowerSeries BaseRing))) ↔ ¬IsUnit (constantCoeff (b : PowerSeries BaseRing))
  rw [PowerSeries.isUnit_iff_constantCoeff,
    ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
  exact not_congr (isUnit_map_iff r _)
private def verticalRestriction (p : ℕ) : cuspStalk p →+* B p :=
  (((chart p).left.presheaf.stalkCongr (.of_eq (proj_c p))).inv ≫ (proj p).stalkMap (c p)).hom
private theorem verticalRestriction_surjective (p : ℕ) : Function.Surjective (verticalRestriction p) := by
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ residue_surjective
  have : IsClosedImmersion (proj p) := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
  exact ((proj p).stalkMap_surjective (c p)).comp
    (ConcreteCategory.bijective_of_isIso (((chart p).left.presheaf.stalkCongr (.of_eq (proj_c p))).inv)).2
private theorem verticalRestriction_germ (p : ℕ) :
    (verticalRestriction p).comp (algebraMap (chartAlgebra p) (cuspStalk p)) = germ p := by
  apply congrArg CommRingCat.Hom.hom
    (α := CommRingCat.of (chartAlgebra p) ⟶ CommRingCat.of (B p))
  apply Spec.map_inj.mp
  change Spec.map (CommRingCat.ofHom (algebraMap (chartAlgebra p) (cuspStalk p)) ≫ _) =
    Spec.map (Spec.preimage _)
  rw [Spec.map_preimage, Spec.map_comp]
  change Spec.map (_ ≫ _) ≫ Spec.map _ = _
  rw [Spec.map_comp, Category.assoc]
  have hι : Spec.map (CommRingCat.ofHom (algebraMap (chartAlgebra p) (cuspStalk p))) =
      (chart p).left.fromSpecStalk (cuspPoint p) :=
    (Spec.fromSpecStalk_eq (.of (chartAlgebra p)) (cuspPoint p)).symm
  rw [hι]
  change Spec.map ((proj p).stalkMap (c p)) ≫ Spec.map ((chart p).left.presheaf.stalkSpecializes
    (specializes_of_eq (proj_c p))) ≫ (chart p).left.fromSpecStalk (cuspPoint p) = _
  exact (congrArg (Spec.map ((proj p).stalkMap (c p)) ≫ ·)
    ((chart p).left.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq (proj_c p)))).trans
    (Scheme.SpecMap_stalkMap_fromSpecStalk (proj p))
/-- Restriction from the vertical quotient at the cusp to the stalk of the
special fiber, compatible with the two presentations of the chart. -/
def specialRestriction (p : ℕ) : specialCuspRing p →+* B p :=
  Ideal.Quotient.lift _ (verticalRestriction p) (by
    change specialFiberIdeal p ≤ RingHom.ker (verticalRestriction p)
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    have h := baseHom_ext ((verticalRestriction p).comp
      ((algebraMap (chartAlgebra p) (cuspStalk p)).comp (algebraMap BaseRing (chartAlgebra p))))
      ((algebraMap k (B p)).comp r)
    exact (RingHom.congr_fun h b).trans (by simp [r, (residue_eq_zero_iff b).mpr hb]))
theorem specialRestriction_surjective (p : ℕ) : Function.Surjective (specialRestriction p) := by
  intro b
  obtain ⟨t, rfl⟩ := verticalRestriction_surjective p b
  exact ⟨Ideal.Quotient.mk _ t, rfl⟩
theorem series_specialRestriction (p : ℕ) :
    (series p).comp (specialRestriction p) = specialExpansion p := by
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (cuspPoint p).asIdeal.primeCompl
  apply RingHom.ext
  intro b
  change series p (verticalRestriction p (algebraMap (chartAlgebra p) (cuspStalk p) b)) = _
  rw [show verticalRestriction p _ = _ from RingHom.congr_fun (verticalRestriction_germ p) b]
  exact (RingHom.congr_fun (series_germ p) b).trans (specialExpansion_germ p b).symm
/-- Detection of differentials on the actual special chart uses only the local
reciprocal parameter at infinity. -/
theorem specialSlope_injective (p : ℕ) [Fact p.Prime] : Function.Injective (slope p) := by
  let Q := specialCuspRing p
  let T := B p
  let : Algebra Q T := (specialRestriction p).toAlgebra
  let : Algebra BaseRing T := ((algebraMap k T).comp r).toAlgebra
  have : IsScalarTower BaseRing k T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower BaseRing Q T := IsScalarTower.of_algebraMap_eq' (baseHom_ext _ _)
  let d := KaehlerDifferential.map BaseRing k Q T
  have hd : Function.Surjective d :=
    KaehlerDifferential.map_surjective_of_surjective BaseRing k Q T (specialRestriction_surjective p)
  have hc (ω : Ω[Q⁄BaseRing]) : slope p (d ω) = specialDifferentialExpansion p ω := by
    have hω : ω ∈ Submodule.span Q (Set.range (KaehlerDifferential.D BaseRing Q)) := by
      rw [KaehlerDifferential.span_range_derivation]
      exact Submodule.mem_top
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [show d _ = _ from KaehlerDifferential.map_D BaseRing k Q T b, slope_D]
      change derivative (series p (specialRestriction p b)) = _
      rw [show series p (specialRestriction p b) = _ from RingHom.congr_fun (series_specialRestriction p) b]
      let δ := ((derivative (R := k)).restrictScalars BaseRing).compAlgebraMap Q
      exact (Derivation.liftKaehlerDifferential_comp_D δ b).symm
    | zero => simp only [map_zero]
    | add x y hx hy ihx ihy => simp only [map_add, ihx, ihy]
    | smul b x hx ih =>
      rw [d.map_smul, (specialDifferentialExpansion p).map_smul, ← IsScalarTower.algebraMap_smul T b (d x)]
      change slope p (specialRestriction p b • d x) = specialExpansion p b * _
      rw [(slope p).map_smulₛₗ, ih]
      change series p (specialRestriction p b) * _ = _
      rw [show series p (specialRestriction p b) = _ from RingHom.congr_fun (series_specialRestriction p) b]
  intro ω η h
  obtain ⟨v, rfl⟩ := hd ω
  obtain ⟨w, rfl⟩ := hd η
  exact congrArg d (specialDifferentialExpansion_injective p (parameter_unramified p)
    ((hc v).symm.trans (h.trans (hc w))))
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
