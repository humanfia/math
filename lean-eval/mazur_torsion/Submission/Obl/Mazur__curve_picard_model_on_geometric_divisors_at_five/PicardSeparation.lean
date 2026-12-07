import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TraitSection
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TraitPicard
import Submission.Lib.CurvePicard.Relative
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open Submission.Lib.CurvePicard
universe u
noncomputable section
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Over (Spec (.of R))} [SmoothOfRelativeDimension 1 C.hom]
    [GeometricallyIntegral C.hom] [IsProper C.hom] (c : Over.mk (𝟙 _) ⟶ C)
private theorem generic_classes_injective :
    let T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)))
    Function.Injective (RelativePicard.pull c (toUnit T)) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let T := Over.mk i
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian C.hom
  have hi : Function.Injective (Picard.pull (fst C T).left) := TraitPicard.pull_injective (K := K) C.hom
  have he : fst C T ≫ (ρ_ C).inv = (C ◁ toUnit T) := by
    ext1
    · simp
    · exact Subsingleton.elim _ _
  change Function.Injective (RelativePicard.pull c (toUnit T))
  intro a b hab
  have h : Picard.pull (C ◁ toUnit T).left a.val = Picard.pull (C ◁ toUnit T).left b.val :=
    congrArg Subtype.val hab
  rw [← he, Over.comp_left, Picard.pull_comp_apply, Picard.pull_comp_apply] at h
  have h' := congrArg (Picard.pull (ρ_ C).hom.left) (hi h)
  rwa [← Picard.pull_comp_apply, ← Picard.pull_comp_apply, ← Over.comp_left, Iso.hom_inv_id,
    Over.id_left, Picard.pull_id_apply, Picard.pull_id_apply, ← Subtype.ext_iff] at h'
include K in
theorem separated_of_represents (G : Grp (Over (Spec (.of R))))
    (e : yonedaGrp.obj G ≅ RelativePicard.functor c) : IsSeparated G.X.hom := by
  apply TraitSection.separated_of_unit
  apply TraitSection.closedImmersion_of_unique_extension (K := K) G.X.hom _ (by simp)
  intro t htf ht
  let a : 𝟙_ _ ⟶ G.X := Over.homMk t htf
  let T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  let i := toUnit T
  have he : i ≫ a = i ≫ η[G.X] := Over.OverMorphism.ext ht
  suffices h : a = η[G.X] from congrArg Over.Hom.left h
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app (op (𝟙_ _)))).injective
  apply generic_classes_injective K c
  have hn (s : 𝟙_ _ ⟶ G.X) : (RelativePicard.pull c i) ((e.hom.app (op (𝟙_ _))) s) =
      (e.hom.app (op T)) (i ≫ s) := congr($(e.hom.naturality i.op) s).symm
  change (RelativePicard.pull c i) _ = (RelativePicard.pull c i) _
  rw [hn, hn, he]
include K in
theorem separated_of_picard_scheme (P : Over (Spec (.of R)))
    (r : (RelativePicard.functor c ⋙ forget _).RepresentableBy P) : IsSeparated P.hom := by
  let := GrpObj.ofRepresentableBy P (RelativePicard.functor c) r
  exact separated_of_represents K c (⟨P⟩ : Grp (Over _)) (yonedaGrpObjIsoOfRepresentableBy P _ r)
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
