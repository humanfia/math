import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtaleFibers
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.LocalDifferential
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FlatPencil
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace EtaleChart
open AlgebraicGeometry CategoryTheory Limits IsLocalRing Polynomial
open Algebra.TensorProduct PolynomialFibers
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open PencilCoordinates
open scoped TensorProduct Polynomial
universe u
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {C : Scheme.{u}} (f : C ⟶ Spec (.of R))
abbrev lineInclusion (h : R[X]) := Spec.map (CommRingCat.ofHom (algebraMap R[X] (Localization.Away h)))
structure Chart where
  h : R[X]
  reduction_ne : h.map (residue R) ≠ 0
  W : Scheme.{u}
  i : W ⟶ C
  q : W ⟶ Spec (.of (Localization.Away h))
  openImmersion : IsOpenImmersion i
  finite : IsFinite q
  etale : Etale q
  surjective : Surjective q
  comm : i ≫ f = q ≫ lineInclusion h ≫ EtalePencil.polyBase R
variable {M : Type u} [CommRing M] [Algebra R M]
theorem of_parameter [Algebra R[X] M] [IsScalarTower R R[X] M] [Module.Finite R[X] M]
    [Module.IsTorsionFree R M] [IsDomain (reduced (R := R) (M := M))]
    (hN : ¬IsField (reduced (R := R) (M := M)))
    (hu : letI := RingHom.ker_isPrime (reduce (R := R) (M := M))
          Algebra.IsUnramifiedAt R[X] (RingHom.ker (reduce (R := R) (M := M))))
    (l : Spec (.of M) ⟶ C) [IsOpenImmersion l]
    (hl : l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R M))) :
    ∃ H : Chart f, Set.range H.i ⊆ Set.range l := by
  obtain ⟨h,hh,hE⟩ := EtaleFibers.etale_open hN hu
  let α := algebraMap R[X] M
  let L := Localization.Away h
  let B := L ⊗[R[X]] M
  let a := Spec.map (CommRingCat.ofHom α)
  let w := lineInclusion h
  let e := Spec.map (CommRingCat.ofHom (includeRight : M →ₐ[R[X]] B).toRingHom)
  let b := Spec.map (CommRingCat.ofHom (algebraMap L B))
  have sq : IsPullback b e w a := FlatPencil.tensor_square R[X] L M
  have : IsOpenImmersion w := IsOpenImmersion.of_isLocalization h
  have : IsOpenImmersion e := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq inferInstance
  have : IsFinite b := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Etale b := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr hE)
  let v : PrimeSpectrum M := ⟨RingHom.ker (reduce (R := R)),RingHom.ker_isPrime _⟩
  have hv : a v ∈ Set.range w := by
    change _ ∈ Set.range (PrimeSpectrum.comap (algebraMap R[X] L))
    rw [PrimeSpectrum.localization_away_comap_range _ h]
    change h ∉ v.asIdeal.under R[X]
    rw [show v.asIdeal.under R[X] = _ from EtaleFibers.under_vertical hN]
    exact hh
  obtain ⟨y,hy⟩ := hv
  obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback sq y v hy
  have : IsDomain L := Localization.Away.isDomain (fun he ↦ hh (he ▸ Polynomial.map_zero _))
  have hb : Set.range b = Set.univ := IsClopen.eq_univ ⟨b.isClosedMap.isClosed_range,b.isOpenMap.isOpen_range⟩ ⟨_,z,rfl⟩
  have hw : (e ≫ l) ≫ f = b ≫ w ≫ EtalePencil.polyBase R := by
    rw [Category.assoc,hl,← Category.assoc,sq.w]
    have ha : a ≫ EtalePencil.polyBase R = Spec.map (CommRingCat.ofHom (algebraMap R M)) := by
      rw [← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R R[X] M).symm
    rw [Category.assoc,ha]
  let H : Chart f := ⟨h,hh,_,e ≫ l,b,inferInstance,inferInstance,inferInstance,⟨Set.range_eq_univ.mp hb⟩,hw⟩
  refine ⟨H,?_⟩
  change Set.range (l ∘ e) ⊆ Set.range l
  exact Set.range_comp_subset_range e l
theorem improve_parameter [SmoothOfRelativeDimension 1 f]
    [IsDomain (reduced (R := R) (M := M))] (hN : ¬IsField (reduced (R := R) (M := M)))
    (l : Spec (.of M) ⟶ C) [IsOpenImmersion l]
    (hl : l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R M)))
    (t : M) (ht : (aeval (R := R) t).toRingHom.Finite) :
    ∃ H : Chart f, Set.range H.i ⊆ Set.range l := by
  have hsm : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap R M))) :=
    hl ▸ smoothOfRelativeDimension_comp 0 1 l f
  have := SmoothOfRelativeDimension.smooth 1 (Spec.map (CommRingCat.ofHom (algebraMap R M)))
  have hf : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom (algebraMap R M))) := inferInstance
  have : Module.Flat R M := RingHom.flat_algebraMap_iff.mp ((HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Flat)).mp hf)
  let P := RingHom.ker (reduce (R := R) (M := M))
  have : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨u,hfin,hu⟩ := LocalDifferential.exists_finite_unramified P
    ((HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mp hsm) t ht
  let := (aeval (R := R) u).toRingHom.toAlgebra
  have : IsScalarTower R R[X] M := IsScalarTower.of_algebraMap_eq (R := R) (S := R[X]) (A := M)
    fun r ↦ (aeval_C u r).symm
  have : Module.Finite R[X] M := hfin
  exact of_parameter f hN hu l hl
omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem point_off_section [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyIntegral f]
    (c : Spec (.of R) ⟶ C) (hc : c ≫ f = 𝟙 _) (s : Spec (.of R)) :
    ∃ x : C, f x = s ∧ x ∉ Set.range c := by
  let S := Spec (.of R)
  let t := S.fromSpecResidueField s
  let W := f.fiber s
  let p := f.fiberι s
  let π : W ⟶ Spec (S.residueField s) := pullback.snd f t
  have : SmoothOfRelativeDimension 1 π := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd f t))
  have : IsProper π := inferInstanceAs (IsProper (pullback.snd f t))
  have : IsIntegral W := pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := f)) _ _
  let a : Spec (S.residueField s) ⟶ W := pullback.lift (t ≫ c) (𝟙 _) (by rw [Category.assoc,hc,Category.comp_id,Category.id_comp])
  have ha : a ≫ p = t ≫ c := pullback.lift_fst ..
  obtain ⟨y,hy⟩ := FinitePencil.other_point (k := S.residueField s) (Y := W) π a (pullback.lift_snd ..)
  refine ⟨p y,(f.range_fiberι s).le ⟨y,rfl⟩,?_⟩
  rintro ⟨b,hb⟩
  have he : t (π y) = b := (congr($(pullback.condition (f := f) (g := t)) y)).symm.trans
    ((congrArg f hb.symm).trans (congr($(hc) b)))
  exact hy ⟨π y,p.isEmbedding.injective ((congr($(ha) (π y))).trans ((congrArg c he).trans hb))⟩
theorem within_pencil [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyIntegral f]
    (c : Spec (.of R) ⟶ C) (hc : c ≫ f = 𝟙 _)
    (q : C ⟶ Proj (grading R)) [IsFinite q] (hq : q ≫ structureMap R = f)
    (hU : ∀ x, q x ∈ L₁ R ↔ x ∉ Set.range c) :
    ∃ H : Chart f, Set.range H.i ⊆ q ⁻¹' (L₁ R : Set _) := by
  let j := affineChart R
  have : IsOpenImmersion j := openImmersion_affineChart R
  let Z := pullback q j
  let v := pullback.fst q j
  let s := pullback.snd q j
  have : IsAffine Z := isAffine_of_isAffineHom s
  let M := Γ(Z,⊤)
  let l : Spec M ⟶ C := Z.isoSpec.inv ≫ v
  let α := Spec.preimage (Z.isoSpec.inv ≫ s)
  let a := Spec.map α
  have ha : a = Z.isoSpec.inv ≫ s := Spec.map_preimage _
  have : IsFinite a := ha ▸ inferInstanceAs (IsFinite (Z.isoSpec.inv ≫ s))
  have : IsOpenImmersion l := inferInstanceAs (IsOpenImmersion (Z.isoSpec.inv ≫ v))
  have hqa : l ≫ q = a ≫ j := by rw [ha,Category.assoc,Category.assoc,pullback.condition]
  let := (α.hom.comp (algebraMap R R[X])).toAlgebra
  have hl : l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R M)) := by
    rw [← hq,← Category.assoc,hqa,Category.assoc,affineChart_structureMap]
    exact (Spec.map_comp (CommRingCat.ofHom (algebraMap R R[X])) α).symm
  obtain ⟨x,hx,hoff⟩ := point_off_section f c hc (closedPoint R)
  have hxs : x ∈ Set.range v := by rw [Scheme.Pullback.range_fst,range_chart]; exact (hU x).mpr hoff
  obtain ⟨z',hz'⟩ := hxs
  obtain ⟨z,hz⟩ := Z.isoSpec.inv.surjective z'
  have hzC : l z = x := (congrArg v hz).trans hz'
  obtain ⟨hd,hn⟩ := FlatPencil.chart_reduction f c hc l hl z (hzC ▸ hx)
  have he : (aeval (R := R) (α.hom X)).toRingHom = α.hom := by
    apply Polynomial.ringHom_ext
    · intro r
      exact aeval_C _ _
    · exact aeval_X _
  have ht : (aeval (R := R) (α.hom X)).toRingHom.Finite := by
    rw [he]
    exact (IsFinite.SpecMap_iff α).mp ‹IsFinite a›
  obtain ⟨H,hH⟩ := improve_parameter f hn l hl (α.hom X) ht
  refine ⟨H,hH.trans ?_⟩
  rintro _ ⟨z,rfl⟩
  have hm : q (l z) ∈ Set.range j := ⟨a z,(congr($(hqa) z)).symm⟩
  exact (range_chart R) ▸ hm
theorem of_pencil [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyIntegral f]
    (c : Spec (.of R) ⟶ C) (hc : c ≫ f = 𝟙 _)
    (q : C ⟶ Proj (grading R)) [IsFinite q] (hq : q ≫ structureMap R = f)
    (hU : ∀ x, q x ∈ L₁ R ↔ x ∉ Set.range c) : Nonempty (Chart f) := by
  obtain ⟨H,_⟩ := within_pencil f c hc q hq hU
  exact ⟨H⟩
open Submission.Lib.ModularCuspChart in
theorem at_five (C : Over base) [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [GeometricallyIntegral C.hom] (c : Section C) :
    letI := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
    Nonempty (Chart C.hom) := by
  let := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  obtain ⟨q,hq,_,hw,hs⟩ := FlatPencil.at_five C c
  exact of_pencil C.hom c.left c.w q hw hs
end
end EtaleChart
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
