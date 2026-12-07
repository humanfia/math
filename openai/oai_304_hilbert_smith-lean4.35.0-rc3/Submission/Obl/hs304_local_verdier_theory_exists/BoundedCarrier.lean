import Mathlib
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveFunctor

/-! The canonical bridge from bounded full derived objects to bounded objects
in the required bounded-below ambient carrier. Evaluation is transported through
strict inverse functors, with the identity comparison on underlying objects. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
noncomputable section
universe v u
variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory C]

abbrev BoundedPlusCarrier := (DerivedCategory.Plus.TStructure.t (C := C)).minus.FullSubcategory
abbrev BoundedFullCarrier := (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory

def boundedPlusToFull : BoundedPlusCarrier C ⥤ BoundedFullCarrier C where
  obj A := ⟨A.obj.obj, A.obj.property, by
    obtain ⟨b, hb⟩ := A.property
    exact ⟨b, (DerivedCategory.Plus.isLE_ι_obj_iff A.obj b).mpr hb⟩⟩
  map f := ObjectProperty.homMk f.hom.hom

def boundedFullToPlus : BoundedFullCarrier C ⥤ BoundedPlusCarrier C where
  obj A := by
    let A' : DerivedCategory.Plus C := ⟨A.obj, A.property.1⟩
    exact ⟨A', by
      obtain ⟨b, hb⟩ := A.property.2
      exact ⟨b, (DerivedCategory.Plus.isLE_ι_obj_iff A' b).mp hb⟩⟩
  map f := ObjectProperty.homMk (ObjectProperty.homMk f.hom)

def boundedCarrierEquivalence : BoundedPlusCarrier C ≌ BoundedFullCarrier C where
  functor := boundedPlusToFull C
  inverse := boundedFullToPlus C
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp A := by simp

def boundedPlusToFullFullyFaithful : (boundedPlusToFull C).FullyFaithful where
  preimage f := ObjectProperty.homMk (ObjectProperty.homMk f.hom)
  map_preimage _ := rfl
  preimage_map _ := rfl

local instance boundedPlusToFullAdditive : (boundedPlusToFull C).Additive where
  map_add := by intros; rfl
local instance boundedFullToPlusAdditive : (boundedFullToPlus C).Additive where
  map_add := by intros; rfl

def boundedPlusToFullUnderlying :
    boundedPlusToFull C ⋙ (DerivedCategory.TStructure.t (C := C)).bounded.ι ≅
      (DerivedCategory.Plus.TStructure.t (C := C)).minus.ι ⋙ DerivedCategory.Plus.ι := Iso.refl _

@[instance_reducible] def boundedPlusToFullCommShift : (boundedPlusToFull C).CommShift ℤ :=
  Functor.CommShift.ofComp (boundedPlusToFullUnderlying C) ℤ

theorem boundedPlusToFull_triangulated :
    letI := boundedPlusToFullCommShift C
    (boundedPlusToFull C).IsTriangulated := by
  letI := boundedPlusToFullCommShift C
  letI : NatTrans.CommShift (boundedPlusToFullUnderlying C).hom ℤ :=
    Functor.CommShift.ofComp_compatibility (boundedPlusToFullUnderlying C) ℤ
  apply (Functor.isTriangulated_iff_comp_right (boundedPlusToFullUnderlying C)).mpr
  infer_instance

section Linear
variable [Linear ℝ C]

theorem boundedPlusToFullLinear : (boundedPlusToFull C).Linear ℝ where
  map_smul := by intros; rfl
theorem boundedFullToPlusLinear : (boundedFullToPlus C).Linear ℝ where
  map_smul := by intros; rfl

end Linear

variable (D : Submission.Lib.HS304CategoricalForms.Biduality (BoundedFullCarrier C))

def boundedPlusBiduality : Submission.Lib.HS304CategoricalForms.Biduality (BoundedPlusCarrier C) where
  functor := (boundedPlusToFull C).op ⋙ D.functor ⋙ boundedFullToPlus C
  evaluation :=
    { app A := (boundedFullToPlus C).map (D.evaluation.app ((boundedPlusToFull C).obj A))
      naturality A B f := by
        change (boundedFullToPlus C).map ((boundedPlusToFull C).map f) ≫
            (boundedFullToPlus C).map (D.evaluation.app ((boundedPlusToFull C).obj B)) =
          (boundedFullToPlus C).map (D.evaluation.app ((boundedPlusToFull C).obj A)) ≫
            (boundedFullToPlus C).map ((D.functor.rightOp ⋙ D.functor).map
              ((boundedPlusToFull C).map f))
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (boundedFullToPlus C).map
          (D.evaluation.naturality ((boundedPlusToFull C).map f)) }
  coherence A := by
    change (boundedFullToPlus C).map
          (D.evaluation.app (D.obj ((boundedPlusToFull C).obj A))) ≫
        (boundedFullToPlus C).map
          (D.functor.map (D.evaluation.app ((boundedPlusToFull C).obj A)).op) = 𝟙 _
    rw [← Functor.map_comp, D.coherence]
    exact (boundedFullToPlus C).map_id _

def boundedPlusBidualityComparison :
    (boundedPlusBiduality C D).functor ⋙ boundedPlusToFull C ≅
      (boundedPlusToFull C).op ⋙ D.functor := Iso.refl _

def boundedPlusBidualityFunctor : BidualityFunctor (boundedPlusBiduality C D) D where
  functor := boundedPlusToFull C
  comparison := boundedPlusBidualityComparison C D
  coherent A := by
    change D.evaluation.app ((boundedPlusToFull C).obj A) ≫ 𝟙 _ =
      D.evaluation.app ((boundedPlusToFull C).obj A) ≫ D.functor.map (𝟙 _)
    simp

theorem boundedPlus_reflexive_iff (A : BoundedPlusCarrier C) :
    (boundedPlusBiduality C D).reflexive A ↔ D.reflexive ((boundedPlusToFull C).obj A) := by
  change IsIso ((boundedPlusBiduality C D).evaluation.app A) ↔
    IsIso (D.evaluation.app ((boundedPlusToFull C).obj A))
  exact (ObjectProperty.isIso_hom_iff ((boundedPlusBiduality C D).evaluation.app A)).symm.trans
    ((ObjectProperty.isIso_hom_iff ((boundedPlusBiduality C D).evaluation.app A).hom).symm.trans
      (ObjectProperty.isIso_hom_iff (D.evaluation.app ((boundedPlusToFull C).obj A))))

def boundedPlusForm (A : D.Form) : (boundedPlusBiduality C D).Form where
  obj := (boundedFullToPlus C).obj A.obj
  pairing := (boundedFullToPlus C).mapIso A.pairing
  symmetric := by
    change (boundedFullToPlus C).map A.pairing.hom =
      (boundedFullToPlus C).map (D.evaluation.app A.obj) ≫
        (boundedFullToPlus C).map (D.map A.pairing.hom)
    rw [← Functor.map_comp, ← A.symmetric]


section Scalar
variable [Linear ℝ C]

theorem boundedPlusBiduality_map_smul
    (hD : ∀ (A B : BoundedFullCarrier C) (r : ℝ) (f : A ⟶ B),
      D.map (r • f) = r • D.map f)
    (A B : BoundedPlusCarrier C) (r : ℝ) (f : A ⟶ B) :
    (boundedPlusBiduality C D).map (r • f) = r • (boundedPlusBiduality C D).map f := by
  letI := boundedPlusToFullLinear C
  letI := boundedFullToPlusLinear C
  change (boundedFullToPlus C).map (D.map ((boundedPlusToFull C).map (r • f))) =
    r • (boundedFullToPlus C).map (D.map ((boundedPlusToFull C).map f))
  rw [(boundedPlusToFull C).map_smul, hD, (boundedFullToPlus C).map_smul]

end Scalar

variable [D.functor.Additive] [D.functor.CommShift ℤ]

theorem boundedPlusBidualityAdditive : (boundedPlusBiduality C D).functor.Additive := by
  dsimp [boundedPlusBiduality]
  infer_instance

@[instance_reducible] def boundedPlusBidualityCommShift :
    (boundedPlusBiduality C D).functor.CommShift ℤ := by
  letI := boundedPlusToFullCommShift C
  letI : (boundedPlusToFull C).Full := (boundedPlusToFullFullyFaithful C).full
  letI : (boundedPlusToFull C).Faithful := (boundedPlusToFullFullyFaithful C).faithful
  exact Functor.CommShift.ofComp (boundedPlusBidualityComparison C D) ℤ

theorem boundedPlusBidualityComparison_commShift :
    letI := boundedPlusToFullCommShift C
    letI := boundedPlusBidualityCommShift C D
    NatTrans.CommShift (boundedPlusBidualityComparison C D).hom ℤ := by
  letI := boundedPlusToFullCommShift C
  letI : (boundedPlusToFull C).Full := (boundedPlusToFullFullyFaithful C).full
  letI : (boundedPlusToFull C).Faithful := (boundedPlusToFullFullyFaithful C).faithful
  exact Functor.CommShift.ofComp_compatibility (boundedPlusBidualityComparison C D) ℤ

theorem boundedPlusBiduality_triangulated [D.functor.IsTriangulated] :
    letI := boundedPlusBidualityCommShift C D
    (boundedPlusBiduality C D).functor.IsTriangulated := by
  letI := boundedPlusToFullCommShift C
  letI := boundedPlusBidualityCommShift C D
  letI : (boundedPlusToFull C).Full := (boundedPlusToFullFullyFaithful C).full
  letI : (boundedPlusToFull C).Faithful := (boundedPlusToFullFullyFaithful C).faithful
  letI : (boundedPlusToFull C).IsTriangulated := boundedPlusToFull_triangulated C
  letI : NatTrans.CommShift (boundedPlusBidualityComparison C D).hom ℤ :=
    boundedPlusBidualityComparison_commShift C D
  apply (Functor.isTriangulated_iff_comp_right (boundedPlusBidualityComparison C D)).mpr
  infer_instance

end
end Submission.Obl.hs304_local_verdier_theory_exists
