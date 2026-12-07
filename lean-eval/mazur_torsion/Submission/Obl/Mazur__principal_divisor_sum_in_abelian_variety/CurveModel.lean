import Mathlib
import Submission.Lib.SmoothCurveExtension.CurveExtension
import Submission.Lib.SmoothCurveExtension.CurveStalk
namespace Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
open AlgebraicGeometry CategoryTheory Limits
universe u
noncomputable section
/-- The map on affine spectra induced by a ring homomorphism. -/
abbrev specMap {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom f)
@[reassoc]
lemma specMap_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) : specMap g ≫ specMap f = specMap (g.comp f) :=
  (Spec.map_comp _ _).symm
/-- Extend a generic point of a proper target along a smooth integral curve. -/
theorem extend_curve_generic {k : Type u} [Field k] [PerfectField k]
    {Y Z : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 s]
    (r : Z ⟶ Spec (.of k)) [IsProper r]
    (f : Spec (.of Y.functionField) ⟶ Z)
    (hf : f ≫ r = Y.fromSpecStalk (genericPoint Y) ≫ s) :
    ∃ g : Y ⟶ Z, g ≫ r = s ∧ Y.fromSpecStalk (genericPoint Y) ≫ g = f := by
  let p := Scheme.PartialMap.ofFromSpecStalk s r f hf
  have hp := Scheme.PartialMap.mem_domain_ofFromSpecStalk s r f hf
  obtain ⟨g, ⟨hg, hr⟩, -⟩ := Submission.Lib.SmoothCurveExtension.extend_from_open s r
    p.domain p.dense_domain
    (fun x _ => Submission.Lib.SmoothCurveExtension.valuationRing_stalk_of_smooth_curve s x)
    p.hom (Scheme.PartialMap.ofFromSpecStalk_comp s r f hf)
  refine ⟨g, hg, ?_⟩
  rw [← p.domain.fromSpecStalkOfMem_ι (genericPoint Y) hp, Category.assoc, hr]
  exact Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk s r f hf
/-- Scalars at a point, read off from the map of the local scheme to the base. -/
def stalkScalars {k : Type u} [Field k] {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k)) (y : Y) :
    k →+* Y.presheaf.stalk y := (Spec.preimage (Y.fromSpecStalk y ≫ s)).hom
@[simp, reassoc]
lemma specMap_stalkScalars {k : Type u} [Field k] {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k))
    (y : Y) : specMap (stalkScalars s y) = Y.fromSpecStalk y ≫ s := Spec.map_preimage _
theorem stalkScalars_specialize {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (s : Y ⟶ Spec (.of k)) (y : Y) :
    (algebraMap (Y.presheaf.stalk y) Y.functionField).comp (stalkScalars s y) =
      stalkScalars s (genericPoint Y) := by
  apply congrArg CommRingCat.Hom.hom
  apply Spec.map_injective
  change specMap ((algebraMap _ _).comp (stalkScalars s y)) = specMap (stalkScalars s (genericPoint Y))
  rw [← specMap_comp, specMap_stalkScalars, specMap_stalkScalars]
  change Spec.map (Y.presheaf.stalkSpecializes (genericPoint_specializes y)) ≫ _ = _
  rw [Y.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
end
end Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
