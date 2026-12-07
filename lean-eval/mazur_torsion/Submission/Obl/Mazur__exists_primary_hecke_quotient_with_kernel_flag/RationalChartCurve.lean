import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.RationalHeckeModel
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ChartFiniteness
import Submission.Obl.Mazur__hecke_endomorphism_first_coefficient.GenericChart
import Submission.Lib.ValuativeHomExtension
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.RationalChartCurve
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartGenericFiber
open Submission.Lib.PrimeChartNormalization Submission.Lib.PrimeChartFiniteJ
open Submission.Lib.PrimeChartCompactification.ChartModel Submission.Lib.PrimeEisensteinQuotient
open Submission.Obl.Mazur__prime_level_chart_compactification
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Submission.Obl.Mazur__prime_chart_smooth_at_cusps
open Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open scoped TensorProduct Polynomial
noncomputable section
local instance : IsZariskiLocalAtSource (@Smooth.{0}) :=
  HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0})
private abbrev F := Over.pullback genericInclusion
private theorem smooth_affine_generic (A : Type) [CommRing A] [Algebra BaseRing A]
    [Algebra.Smooth ℚ (ℚ ⊗[BaseRing] A)] :
    Smooth (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap BaseRing A))) genericInclusion) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap BaseRing A))
  let j := genericInclusion
  let e := pullbackSymmetry f j ≪≫ pullbackSpecIso BaseRing ℚ A
  let a := Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ ⊗[BaseRing] A)))
  have h : e.inv ≫ pullback.snd f j = a := by
    change ((pullbackSpecIso BaseRing ℚ A).inv ≫ (pullbackSymmetry f j).inv) ≫ _ = _
    rw [Category.assoc, pullbackSymmetry_inv_comp_snd, pullbackSpecIso_inv_fst']
  have ha : Smooth a := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  have : Smooth (e.inv ≫ pullback.snd f j) := h.symm ▸ ha
  exact e.hom_inv_id_assoc (pullback.snd f j) ▸ (inferInstanceAs (Smooth (e.hom ≫ e.inv ≫ pullback.snd f j)))
private theorem chartQ_smooth (p : ℕ) [Fact p.Prime] : Smooth (chartQ p).hom := by
  have := chart_finiteType p
  have := rationalChartRing_dedekind p
  have := Submission.Lib.NormalLineModel.smooth_of_dedekind ℚ (rationalChartRing p)
  exact smooth_affine_generic (chartAlgebra p)
variable (p : ℕ) [Fact p.Prime]
private abbrev affineJ : Over base :=
  Over.mk (Spec.map (CommRingCat.ofHom (R := BaseRing) (S := jIntegralAlgebra p) (jStructure p)))
private def inclusionJ : affineJ p ⟶ curve p :=
  Over.homMk ((finiteJIso p).inv ≫ (finiteJ p).ι) ((Category.assoc ..).trans (finiteJIso_over_base p))
private theorem smooth_affineJ : Smooth (F.obj (affineJ p)).hom := by
  let A := jIntegralAlgebra p
  let : Algebra BaseRing A := (jStructure p).toAlgebra
  have : IsScalarTower BaseRing BaseRing[X] A := IsScalarTower.of_algebraMap_eq' rfl
  have hpoly : Function.Injective (algebraMap BaseRing[X] A) := fun _ _ h ↦
    jLineMap_injective p (congrArg Subtype.val h)
  have : FaithfulSMul BaseRing A :=
    (faithfulSMul_iff_algebraMap_injective BaseRing A).mpr (hpoly.comp Polynomial.C_injective)
  have := finite_over_jFractionField p jFractionField
  have : IsIntegrallyClosed A := integralClosure.isIntegrallyClosedOfFiniteExtension jFractionField
  have := jIntegralAlgebra_finite p
  have := Submission.Lib.NormalLineModel.normal_finite_line_generic_smooth BaseRing A ℚ
  exact smooth_affine_generic A
private theorem range_baseChange {U C : Over base} (i : U ⟶ C) (x : (F.obj C).left)
    (hx : pullback.fst C.hom genericInclusion x ∈ Set.range i.left) :
    x ∈ Set.range (F.map i).left := by
  obtain ⟨y, hy⟩ := hx
  let H := Submission.Lib.GroupHomExtension.base_change_square genericInclusion i
  obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.fst C.hom genericInclusion)
    (g := i.left) x y hy.symm
  exact ⟨H.isoPullback.inv w, (congrArg (fun t : _ ⟶ (F.obj C).left ↦ t w) H.isoPullback_inv_fst).trans hw⟩
private theorem smooth_curve : Smooth (F.obj (curve p)).hom := by
  let C := F.obj (curve p)
  have ho {U : Over base} (i : U ⟶ curve p) [IsOpenImmersion i.left] [Smooth (F.obj U).hom]
      (x : C.left) (hx : pullback.fst (curve p).hom genericInclusion x ∈ Set.range i.left) :
      ∃ V : C.left.Opens, x ∈ V ∧ Smooth (V.ι ≫ C.hom) := by
    let g := (F.map i).left
    have : IsOpenImmersion g := MorphismProperty.overPullbackMap (P := @IsOpenImmersion)
      genericInclusion i inferInstance
    have hs : Smooth (g ≫ C.hom) := (F.map i).w.symm ▸ inferInstanceAs (Smooth (F.obj U).hom)
    refine ⟨g.opensRange, range_baseChange i x hx, ?_⟩
    rw [← g.isoOpensRange_inv_comp, Category.assoc]
    exact IsZariskiLocalAtSource.comp (P := @Smooth) hs _
  have h (x : C.left) : ∃ V : C.left.Opens, x ∈ V ∧ Smooth (V.ι ≫ C.hom) := by
    let y := pullback.fst (curve p).hom genericInclusion x
    by_cases hy : y ∈ finiteJ p
    · have : IsOpenImmersion (inclusionJ p).left := inferInstanceAs (IsOpenImmersion ((finiteJIso p).inv ≫ (finiteJ p).ι))
      have := smooth_affineJ p
      apply ho (inclusionJ p) x
      refine ⟨(finiteJIso p).hom ⟨y, hy⟩, ?_⟩
      exact congrArg (fun t : (finiteJ p).toScheme ⟶ (curve p).left ↦ t ⟨y, hy⟩)
        ((finiteJIso p).hom_inv_id_assoc (finiteJ p).ι)
    · obtain ⟨z, _, hz⟩ := exists_cusp_of_not_mem_finiteJ p y hy
      have := openImmersion_inclusion p
      have : Smooth (F.obj (chart p)).hom := chartQ_smooth p
      exact ho (inclusion p) x ⟨z, hz⟩
  choose V hx hs using h
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) V _ hs
  exact top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
/-- The cusp has a nonempty rational neighborhood of relative dimension one,
so the smooth connected compactification has dimension one throughout. -/
private theorem dimension_curve : SmoothOfRelativeDimension 1 (F.obj (curve p)).hom := by
  have := smooth_curve p
  have : GeometricallyIntegral (F.obj (curve p)).hom := geometricallyIntegral_generic_model p
  have := GeometricallyIntegral.isIntegral_of_subsingleton (F.obj (curve p)).hom
  obtain ⟨n, hn⟩ := exists_smooth_relative_dimension (F.obj (curve p)).hom
  obtain ⟨V, j, hj, hpt, hV⟩ := exists_curve_chart_at_infinity p
  let W := Over.mk (j ≫ (chart p).hom)
  let k : W ⟶ chart p := Over.homMk j rfl
  have : IsOpenImmersion k.left := hj
  have := baseRing_isDiscreteValuationRing
  have : IsOpenImmersion genericInclusion :=
    Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic BaseRing ℚ
  let g := pullback.fst (chart p).hom genericInclusion
  have : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion (pullback.fst _ _))
  have : IsIntegral (chart p).left := inferInstanceAs (IsIntegral (Spec (.of (chartAlgebra p))))
  have : Nonempty V := ⟨hpt.choose⟩
  have : Nonempty (chartQ p).left := ⟨(infinityQ p).left (IsLocalRing.closedPoint ℚ)⟩
  have : Nonempty ↑(pullback (chart p).hom genericInclusion) := ‹Nonempty (chartQ p).left›
  obtain ⟨_, ⟨x, hx⟩, y, hy⟩ := nonempty_preirreducible_inter g.isOpenEmbedding.isOpen_range
    j.isOpenEmbedding.isOpen_range (Set.range_nonempty g) (Set.range_nonempty j)
  have : Nonempty (F.obj W).left := ⟨(range_baseChange k x ⟨y, hy.trans hx.symm⟩).choose⟩
  have hw : SmoothOfRelativeDimension 1 W.hom := hV
  have hwQ : SmoothOfRelativeDimension 1 (F.obj W).hom := inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.snd W.hom genericInclusion))
  let t := k ≫ inclusion p
  have := openImmersion_inclusion p
  have : IsOpenImmersion t.left := inferInstanceAs (IsOpenImmersion (k.left ≫ (inclusion p).left))
  have : IsOpenImmersion (F.map t).left := MorphismProperty.overPullbackMap
    (P := @IsOpenImmersion) genericInclusion t inferInstance
  have hwN : SmoothOfRelativeDimension n (F.obj W).hom := by
    rw [← (F.map t).w]
    exact Nat.zero_add n ▸ smoothOfRelativeDimension_comp 0 n _ _
  exact smooth_dimension_unique _ hwN hwQ ▸ hn
/-- The rational prime-level normalization supplies a smooth proper geometrically
integral completion even at primes below the usual large-level bound. -/
theorem exists_compactification : ∃ (C : Over baseQ) (i : chartQ p ⟶ C),
    IsOpenImmersion i.left ∧ SmoothOfRelativeDimension 1 C.hom ∧
    IsProper C.hom ∧ GeometricallyIntegral C.hom := by
  have := dimension_curve p
  have := SmoothOfRelativeDimension.smooth 1 (F.obj (curve p)).hom
  have := separated_curve p
  have := universallyClosed_curve p
  have : IsSeparated (F.obj (curve p)).hom := inferInstanceAs
    (IsSeparated (pullback.snd (curve p).hom genericInclusion))
  have : UniversallyClosed (F.obj (curve p)).hom := inferInstanceAs
    (UniversallyClosed (pullback.snd (curve p).hom genericInclusion))
  have : IsProper (F.obj (curve p)).hom := {}
  have : GeometricallyIntegral (F.obj (curve p)).hom := geometricallyIntegral_generic_model p
  have := openImmersion_inclusion p
  have : IsOpenImmersion (F.map (inclusion p)).left := MorphismProperty.overPullbackMap
    (P := @IsOpenImmersion) genericInclusion (inclusion p) inferInstance
  exact ⟨_, F.map (inclusion p), inferInstance, inferInstance, inferInstance, inferInstance⟩
/-- The rational affine modular chart is smooth of relative dimension one at every prime level. -/
theorem chart_dimension : SmoothOfRelativeDimension 1 (chartQ p).hom := by
  let j := F.map (inclusion p)
  have := dimension_curve p
  have : IsOpenImmersion j.left :=
    MorphismProperty.overPullbackMap (P := @IsOpenImmersion) genericInclusion _ (openImmersion_inclusion p)
  rw [← j.w]
  exact smoothOfRelativeDimension_comp 0 1 j.left _
omit [Fact p.Prime] in
/-- The actual rational prime-level Albanese with its faithful integral Hecke action
exists at every prime level. -/
theorem nonempty_heckeModel (hp : p.Prime) : Nonempty (Model p) := by
  let := Fact.mk hp
  obtain ⟨C, i, _, _, _, _⟩ := exists_compactification p
  exact heckeModel_of_rational_compactification p hp C i
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.RationalChartCurve
