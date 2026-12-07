import Submission.Obl.Mazur__normalized_finite_j_open_smooth.Overlap
import Submission.Lib.PrimeChartCusps.Fricke
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open CategoryTheory AlgebraicGeometry
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open Submission.Lib.PrimeChartCompactification Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.PrimeChartCusps Submission.Lib.FiniteProjectiveLineFiber
open scoped Polynomial nonZeroDivisors
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev fieldConstants (p : ℕ) := (chartToFunction p).comp (algebraMap BaseRing (chartAlgebra p))
/-- The polynomial coordinate X acts on the q-expansion field as j(q). -/
def jLineMap (p : ℕ) : BaseRing[X] →+* functionField p :=
  Polynomial.eval₂RingHom (fieldConstants p) (sourceParameter p)⁻¹
scoped instance (p : ℕ) : Algebra BaseRing[X] (functionField p) := (jLineMap p).toAlgebra
/-- The integral closure of the finite j-line in the field of the modular equation. -/
abbrev jIntegralAlgebra (p : ℕ) := integralClosure BaseRing[X] (functionField p)
abbrev jStructure (p : ℕ) :=
  (algebraMap BaseRing[X] (jIntegralAlgebra p)).comp (algebraMap BaseRing BaseRing[X])
private theorem parameter_ne (p : ℕ) : parameter p ≠ 0 := by
  intro h
  have h₀ : invJ = 0 := congrArg Subtype.val h
  exact invJ_transcendental (h₀.symm ▸ isAlgebraic_zero)
variable (p : ℕ) [Fact p.Prime]
private theorem sourceParameter_ne : sourceParameter p ≠ 0 := by
  have := chart_isFractionRing p
  exact (map_ne_zero_iff (algebraMap (chartAlgebra p) (functionField p))
    (IsFractionRing.injective _ _)).mpr (parameter_ne p)
local instance : IsLocalization.Away (parameter p) (overlapAlgebra p) := localization_overlap p
def overlapToField : overlapAlgebra p →+* functionField p :=
  IsLocalization.Away.lift (parameter p) (g := chartToFunction p) (isUnit_iff_ne_zero.mpr (sourceParameter_ne p))
theorem overlapToField_chart (a : chartAlgebra p) :
    overlapToField p (algebraMap (chartAlgebra p) _ a) = chartToFunction p a :=
  IsLocalization.Away.lift_eq _ _ _
theorem overlapToField_j :
    overlapToField p ((ChartModel.toProjectiveLine p).app _ (coordSection BaseRing 0 1)) =
      (sourceParameter p)⁻¹ := by
  have h := congrArg (overlapToField p) (jSection_mul_parameter p)
  rw [map_mul, map_one, overlapToField_chart] at h
  exact eq_inv_of_mul_eq_one_left h
private abbrev jOpen := coordOpen BaseRing 0
private abbrev baseSections := Γ(Proj (grading BaseRing), jOpen)
local instance : Algebra BaseRing baseSections := openScalars (structureMap BaseRing) jOpen
private abbrev chartPull := ((ChartModel.toProjectiveLine p).app jOpen).hom
private abbrev jPolynomial := (finiteLineSections BaseRing).toRingEquiv
omit [Fact p.Prime] in
private theorem pull_constant (r : BaseRing) :
    let := openScalars (structureMap BaseRing) jOpen
    chartPull p (algebraMap BaseRing baseSections r) =
      algebraMap (chartAlgebra p) (overlapAlgebra p) (algebraMap BaseRing (chartAlgebra p) r) := by
  let := openScalars (structureMap BaseRing) jOpen
  let := openScalars (ChartModel.toProjectiveLine p ≫ structureMap BaseRing) (overlapOpen p)
  have h := (sectionPull (structureMap BaseRing) (ChartModel.toProjectiveLine p) jOpen).commutes r
  refine h.trans ?_
  change ((Scheme.ΓSpecIso (.of BaseRing)).inv ≫
    (ChartModel.toProjectiveLine p ≫ structureMap BaseRing).appTop ≫ _) r = _
  rw [toLine_over_base]
  change ((Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap BaseRing (chartAlgebra p)))).appTop ≫ _) r = _
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl
theorem chartPull_comp :
    (jLineMap p).comp jPolynomial.toRingHom = (overlapToField p).comp (chartPull p) := by
  let := openScalars (structureMap BaseRing) jOpen
  have h : ((overlapToField p).comp (chartPull p)).comp jPolynomial.symm.toRingHom = jLineMap p := by
    apply Polynomial.ringHom_ext
    · intro r
      change overlapToField p (chartPull p ((finiteLineSections BaseRing).symm (algebraMap _ _ r))) = _
      rw [(finiteLineSections BaseRing).symm.commutes, pull_constant, overlapToField_chart]
      symm
      exact Polynomial.eval₂_C _ _
    · change overlapToField p (chartPull p (jPolynomial.symm Polynomial.X)) = _
      rw [show jPolynomial.symm Polynomial.X = coordSection BaseRing 0 1 from
        jPolynomial.symm_apply_eq.mpr (finiteLineSections_j BaseRing).symm]
      rw [overlapToField_j]
      exact (Polynomial.eval₂_X (fieldConstants p) (sourceParameter p)⁻¹).symm
  apply RingHom.ext
  intro a
  exact (RingHom.congr_fun h (jPolynomial a)).symm.trans <|
    congrArg ((overlapToField p).comp (chartPull p)) (jPolynomial.symm_apply_apply a)
private theorem overlap_normal : IsIntegrallyClosed (overlapAlgebra p) := by
  have := chart_isIntegralClosure p
  have := chart_isFractionRing p
  have : IsIntegrallyClosedIn (chartAlgebra p) (functionField p) :=
    IsIntegrallyClosedIn.of_isIntegralClosure reciprocalLine
  have : IsIntegrallyClosed (chartAlgebra p) :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn (functionField p)).mpr inferInstance
  exact isIntegrallyClosed_of_isLocalization _ (.powers (parameter p))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (parameter_ne p)))
/-- Changing the base of an integral closure along a ring isomorphism and embedding
the ambient normal ring in its fraction field gives the same integral elements. -/
private def closureEquiv {B B' S K : Type*} [CommRing B] [CommRing B'] [CommRing S] [Field K]
    [Algebra B S] [Algebra B' K] [Algebra S K] [IsFractionRing S K] [IsDomain S]
    [IsIntegrallyClosed S] (e : B ≃+* B')
    (h : (algebraMap B' K).comp e.toRingHom = (algebraMap S K).comp (algebraMap B S)) :
    integralClosure B S ≃+* integralClosure B' K := by
  letI : Algebra B K := ((algebraMap S K).comp (algebraMap B S)).toAlgebra
  letI : IsScalarTower B S K := IsScalarTower.of_algebraMap_eq' rfl
  have hi (x : S) : _root_.IsIntegral B x ↔ _root_.IsIntegral B' (algebraMap S K x) :=
    isIntegral_algebraMap_iff.symm.trans (e.isIntegral_iff h _)
  let i := (((algebraMap S K).comp (integralClosure B S).val.toRingHom).codRestrict
    (integralClosure B' K) fun x ↦ (hi x).mp x.2)
  apply RingEquiv.ofBijective i
  constructor
  · exact fun x y hxy => Subtype.ext <| IsFractionRing.injective S K <| congrArg Subtype.val hxy
  · intro x
    have hx := (e.isIntegral_iff h x.val).mpr x.2
    obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hx.tower_top (A := S))
    exact ⟨⟨y, (hi y).mpr (hy ▸ x.2)⟩, Subtype.ext hy⟩
private abbrev overlapClosure :=
  letI := (chartPull p).toAlgebra
  integralClosure baseSections (overlapAlgebra p)
/-- All elements integral over the finite j-line lie in the ring of the overlap. -/
def overlapClosureEquiv : overlapClosure p ≃+* jIntegralAlgebra p := by
  letI := (chartPull p).toAlgebra
  letI := (overlapToField p).toAlgebra
  haveI : IsScalarTower (chartAlgebra p) (overlapAlgebra p) (functionField p) :=
    IsScalarTower.of_algebraMap_eq fun a => (overlapToField_chart p a).symm
  have := chart_isFractionRing p
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers (parameter p))
    (overlapAlgebra p) (functionField p)
  have := IsLocalization.isDomain_of_le_nonZeroDivisors (overlapAlgebra p)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (parameter_ne p)))
  have := overlap_normal p
  exact closureEquiv jPolynomial (chartPull_comp p)
theorem overlapClosureEquiv_val (z : overlapClosure p) :
    (overlapClosureEquiv p z : functionField p) = overlapToField p z.val := rfl
theorem overlapClosureEquiv_scalar (r : BaseRing) :
    letI := (chartPull p).toAlgebra
    overlapClosureEquiv p (algebraMap baseSections (overlapClosure p)
      (algebraMap BaseRing baseSections r)) = jStructure p r := by
  apply Subtype.ext
  rw [overlapClosureEquiv_val]
  change overlapToField p (chartPull p (algebraMap BaseRing baseSections r)) =
    jLineMap p (Polynomial.C r)
  rw [pull_constant, overlapToField_chart]
  exact (Polynomial.eval₂_C (fieldConstants p) _).symm
local instance : IsAffine (chart p).left := inferInstanceAs (IsAffine (Spec (.of (chartAlgebra p))))
local instance : IsProper (structureMap BaseRing) := proper_structureMap _
local instance : QuasiSeparatedSpace (Proj (grading BaseRing)) :=
  quasiSeparatedSpace_of_quasiSeparated (structureMap BaseRing)
local instance : QuasiCompact (ChartModel.toProjectiveLine p) := by
  have : QuasiCompact (ChartModel.toProjectiveLine p ≫ structureMap BaseRing) := by
    rw [toLine_over_base]
    exact inferInstanceAs (QuasiCompact (Spec.map _))
  exact QuasiCompact.of_comp _ (structureMap BaseRing)
private abbrev coverMap :=
  (ChartModel.toProjectiveLine p).normalizationOpenCover.f ⟨jOpen, coordAffine BaseRing 0⟩
private def coverIso :
    (Submission.Lib.PrimeChartFiniteJ.finiteJ p).toScheme ≅ Spec (.of (overlapClosure p)) :=
  IsOpenImmersion.isoOfRangeEq _ (coverMap p) (by
    rw [Scheme.Opens.range_ι]
    exact congrArg (fun U : (ChartModel.curve p).left.Opens => U.carrier) ((ChartModel.toProjectiveLine p).fromNormalization_preimage
      ⟨jOpen, coordAffine BaseRing 0⟩))
private theorem coverIso_fac :
    (coverIso p).inv ≫ (Submission.Lib.PrimeChartFiniteJ.finiteJ p).ι = coverMap p :=
  IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
/-- The finite-j open is the spectrum of the integral closure in the q-expansion field. -/
def finiteJIso : (Submission.Lib.PrimeChartFiniteJ.finiteJ p).toScheme ≅
    Spec (.of (jIntegralAlgebra p)) :=
  coverIso p ≪≫ Scheme.Spec.mapIso (overlapClosureEquiv p).toCommRingCatIso.symm.op
private abbrev polyIntoClosure :
    letI := (chartPull p).toAlgebra
    baseSections ⟶ CommRingCat.of (overlapClosure p) :=
  letI := (chartPull p).toAlgebra
  CommRingCat.ofHom (algebraMap baseSections (overlapClosure p))
private theorem coverMap_over_projective : coverMap p ≫ Submission.Lib.PrimeChartFiniteJ.projection p =
    Spec.map (polyIntoClosure p) ≫ (coordAffine BaseRing 0).fromSpec :=
  (ChartModel.toProjectiveLine p).ι_fromNormalization ⟨jOpen, coordAffine BaseRing 0⟩
private abbrev modelBaseMap := CommRingCat.ofHom (R := BaseRing) (S := jIntegralAlgebra p) (jStructure p)
private abbrev compareRings : CommRingCat.of (overlapClosure p) ⟶ CommRingCat.of (jIntegralAlgebra p) :=
  CommRingCat.ofHom (overlapClosureEquiv p).toRingHom
private theorem scalar_comp_compare :
    CommRingCat.ofHom (algebraMap BaseRing baseSections) ≫ polyIntoClosure p ≫ compareRings p =
      modelBaseMap p := CommRingCat.hom_ext (RingHom.ext (overlapClosureEquiv_scalar p))
private theorem coverMap_over_base :
    coverMap p ≫ (ChartModel.curve p).hom =
      Spec.map (polyIntoClosure p) ≫ Spec.map (CommRingCat.ofHom (algebraMap BaseRing baseSections)) := by
  change coverMap p ≫ Submission.Lib.PrimeChartFiniteJ.projection p ≫ structureMap BaseRing = _
  rw [← Category.assoc, coverMap_over_projective, Category.assoc, fromSpec_over_base]
theorem finiteJIso_over_base : (finiteJIso p).inv ≫
    (Submission.Lib.PrimeChartFiniteJ.finiteJ p).ι ≫ (ChartModel.curve p).hom =
      Spec.map (modelBaseMap p) := by
  change (Spec.map (compareRings p) ≫ (coverIso p).inv) ≫ _ ≫ _ = _
  rw [Category.assoc, ← Category.assoc (coverIso p).inv, coverIso_fac, coverMap_over_base,
    ← Spec.map_comp_assoc, ← Spec.map_comp, scalar_comp_compare]
/-- Smoothness on the finite-j open can be checked on this explicit polynomial-line normalization. -/
theorem finiteJ_smooth_iff :
    SmoothOfRelativeDimension 1 ((Submission.Lib.PrimeChartFiniteJ.finiteJ p).ι ≫ (ChartModel.curve p).hom)
      ↔ SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (R := BaseRing) (S := jIntegralAlgebra p) (jStructure p))) := by
  rw [← finiteJIso_over_base p]
  exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1)
    (finiteJIso p).inv _).symm
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
