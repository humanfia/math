import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.FieldFunctor
import Submission.Lib.AbelianRigidity
import Submission.Lib.PrimeEisensteinQuotient
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.GenericTranslations
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Mazur__pointed_curve_smooth_abel_sum
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (A : AbelianScheme baseQ)
local notation "G" => A.group.X
attribute [local instance] AbelianScheme.commutative
scoped instance integral : IsIntegral A.group.X.left :=
  letI := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme A
  GeometricallyIntegral.isIntegral_of_subsingleton A.group.X.hom
abbrev parameter := fieldPoint G
abbrev family := G ⊗ parameter A
abbrev first : family A ⟶ G := fst G (parameter A)
abbrev second : family A ⟶ G := snd G (parameter A) ≫ fieldInclusion G
abbrev plus := first A * second A
abbrev minus := first A / second A
private def addIso (T : Over baseQ) (v : T ⟶ G) : G ⊗ T ≅ G ⊗ T where
  hom := lift ((snd G T ≫ v) * fst G T) (snd G T)
  inv := lift (fst G T / (snd G T ≫ v)) (snd G T)
  hom_inv_id := by ext1 <;> simp [comp_mul,GrpObj.comp_div] <;> abel
  inv_hom_id := by ext1 <;> simp [comp_mul,GrpObj.comp_div] <;> abel
private def subIso (T : Over baseQ) (v : T ⟶ G) : G ⊗ T ≅ G ⊗ T where
  hom := lift ((snd G T ≫ v) / fst G T) (snd G T)
  inv := lift ((snd G T ≫ v) / fst G T) (snd G T)
  hom_inv_id := by ext1 <;> simp [GrpObj.comp_div] <;> abel
  inv_hom_id := by ext1 <;> simp [GrpObj.comp_div] <;> abel
private theorem generic_comp {T : Over baseQ} [IsIntegral T.left] (j : T ⟶ G) [IsDominant j.left] :
    (fieldInclusion T ≫ j).left (IsLocalRing.closedPoint T.left.functionField) = genericPoint A.group.X.left := by
  change j.left (T.left.fromSpecStalk _ _) = _
  rw [Scheme.fromSpecStalk_closedPoint,map_generic]
theorem above (x : A.group.X.left) :
    ∃ (L : Type) (_ : Field L) (P : Spec (.of L) ⟶ (family A).left),
      (P ≫ (first A).left) (IsLocalRing.closedPoint L) = x ∧
      (P ≫ (plus A).left) (IsLocalRing.closedPoint L) = genericPoint A.group.X.left ∧
      (P ≫ (minus A).left) (IsLocalRing.closedPoint L) = genericPoint A.group.X.left := by
  let T : Over baseQ := Over.mk (A.group.X.left.fromSpecResidueField x ≫ A.group.X.hom)
  let v : T ⟶ G := Over.homMk (A.group.X.left.fromSpecResidueField x) rfl
  let W := G ⊗ T
  let a := fst G T
  let c := snd G T ≫ v
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme A
  have : Nonempty T.left := inferInstanceAs (Nonempty (Spec (A.group.X.left.residueField x)))
  have : Subsingleton T.left := inferInstanceAs (Subsingleton (Spec (A.group.X.left.residueField x)))
  have : IsIntegral T.left := inferInstanceAs (IsIntegral (Spec (A.group.X.left.residueField x)))
  have : Surjective T.hom := ⟨Function.surjective_to_subsingleton _⟩
  have : Surjective a.left := inferInstanceAs (Surjective (pullback.fst A.group.X.hom T.hom))
  have : IsIntegral W.left := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd A.group.X.hom T.hom)
  let t := fieldInclusion W
  let P := lift (t ≫ c) (fieldPointMap a)
  have h₁ : P ≫ first A = t ≫ c := lift_fst ..
  have h₂ : P ≫ second A = t ≫ a := by
    change P ≫ snd G _ ≫ _ = _
    rw [← Category.assoc,lift_snd,fieldPointMap_inclusion]
  have dom (i : W ≅ W) : IsDominant (i.hom ≫ a).left := by
    have : IsIso i.hom.left := inferInstanceAs (IsIso (((Over.forget baseQ).mapIso i).hom))
    exact inferInstanceAs (IsDominant (i.hom.left ≫ a.left))
  have hp : P ≫ plus A = t ≫ (addIso A T v).hom ≫ a := by
    simp only [plus,comp_mul,h₁,h₂,addIso,a,lift_fst,c]
  have hm : P ≫ minus A = t ≫ (subIso A T v).hom ≫ a := by
    simp only [minus,GrpObj.comp_div,h₁,h₂,subIso,a,lift_fst,c]
  refine ⟨W.left.functionField,inferInstance,P.left,?_,?_,?_⟩
  · change (P ≫ first A).left _ = x
    rw [h₁]
    exact A.group.X.left.fromSpecResidueField_apply x ((snd G T).left (t.left (IsLocalRing.closedPoint W.left.functionField)))
  · change (P ≫ plus A).left _ = _
    rw [hp]
    letI := dom (addIso A T v)
    exact generic_comp A ((addIso A T v).hom ≫ a)
  · change (P ≫ minus A).left _ = _
    rw [hm]
    letI := dom (subIso A T v)
    exact generic_comp A ((subIso A T v).hom ≫ a)
abbrev test (x : Over.mk (𝟙 baseQ) ⟶ G) : parameter A ⟶ family A :=
  lift (toUnit (parameter A) ≫ x) (𝟙 (parameter A))
theorem test_generic (x : Over.mk (𝟙 baseQ) ⟶ G) :
    (test A x ≫ plus A).left (IsLocalRing.closedPoint A.group.X.left.functionField) = genericPoint A.group.X.left ∧
    (test A x ≫ minus A).left (IsLocalRing.closedPoint A.group.X.left.functionField) = genericPoint A.group.X.left := by
  let c := toUnit G ≫ x
  let a : G ≅ G := {
    hom := c * 𝟙 G
    inv := (𝟙 G : G ⟶ G) / c
    hom_inv_id := by simp [c,GrpObj.comp_div,comp_toUnit_assoc,mul_comm]
    inv_hom_id := by simp [c,comp_mul,comp_toUnit_assoc,mul_comm] }
  let b : G ≅ G := {
    hom := c / 𝟙 G
    inv := c / 𝟙 G
    hom_inv_id := by simp [c,GrpObj.comp_div,comp_toUnit_assoc]
    inv_hom_id := by simp [c,GrpObj.comp_div,comp_toUnit_assoc] }
  have hi (i : G ≅ G) : IsDominant i.hom.left := by
    have : IsIso i.hom.left := inferInstanceAs (IsIso (((Over.forget baseQ).mapIso i).hom))
    infer_instance
  have hp : test A x ≫ plus A = fieldInclusion G ≫ a.hom := by
    simp [test,plus,first,second,a,c,comp_mul,comp_toUnit_assoc]
  have hm : test A x ≫ minus A = fieldInclusion G ≫ b.hom := by
    simp [test,minus,first,second,b,c,GrpObj.comp_div,comp_toUnit_assoc]
  rw [hp,hm]
  letI := hi a
  letI := hi b
  exact ⟨generic_comp A _,generic_comp A _⟩
theorem test_plus_injective : Function.Injective
    (fun x : Over.mk (𝟙 baseQ) ⟶ G ↦ (test A x ≫ plus A).left) := by
  let T := parameter A
  let := functionAlgebra G
  have : Module.Free ℚ A.group.X.left.functionField := Module.Free.of_divisionRing ..
  let φ := CommRingCat.ofHom (algebraMap ℚ A.group.X.left.functionField)
  have : Flat (Spec.map φ) := Flat.SpecMap_iff.mpr <| RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_free (R := ℚ) (M := A.group.X.left.functionField))
  have : Surjective (Spec.map φ) := ⟨Function.surjective_to_subsingleton _⟩
  have : Epi (toUnit T).left := Flat.epi_of_flat_of_surjective (Spec.map φ)
  have := Over.epi_of_epi_left (toUnit T)
  intro x y h
  have he : test A x ≫ plus A = test A y ≫ plus A := Over.OverMorphism.ext h
  simp only [test,plus,first,second,comp_mul,lift_fst,lift_snd_assoc,Category.id_comp,mul_left_inj] at he
  exact (cancel_epi (toUnit T)).mp he
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.GenericTranslations
