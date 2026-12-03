-- Reused from LOT o166, session x0614, commit e93eb20, Submission/Lib/HS304VerdierWitt/QuotientDuality.lean;
-- moved from the provisional library namespace into this obligation.
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Localization.Triangulated
import Mathlib.CategoryTheory.Localization.Opposite
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
import Mathlib.CategoryTheory.Triangulated.Opposite.Triangulated
import Submission.Lib.HS304CategoricalForms
import Submission.Obl.hs304_concrete_character_measures.VerdierDualMor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false

/-!
# Verdier quotients of categories with duality

Let `C` be a triangulated category with an exact duality `D` (in the sense of
`Submission.Lib.HS304CategoricalForms`), and let `J` be a triangulated subcategory
stable under `D`. The Verdier quotient `J.trW.Localization` (Mathlib's localization
at the morphisms whose cone lies in `J`) inherits an exact duality `quotDuality`, and
the quotient functor is an exact duality-preserving functor `quotFunctor`. Hence the
quotient functor induces `locMap : WittGroup D →+ WittGroup (quotDuality J D hJ)`.

The instances are scoped: use `open scoped Submission.Obl.hs304_concrete_character_measures.VerdierWitt`.
-/

namespace Submission.Obl.hs304_concrete_character_measures.VerdierWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
open scoped Submission.Lib.HS304CategoricalForms.Duality

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (J : ObjectProperty C) [J.IsTriangulated]
  (D : Duality C) [D.functor.CommShift ℤ] [D.Exact]

/-- `rightOp` of a natural isomorphism (it reverses the direction). -/
def isoRightOp {A B : Type*} [Category* A] [Category* B] {F G : Aᵒᵖ ⥤ B} (α : F ≅ G) :
    G.rightOp ≅ F.rightOp where
  hom := NatTrans.rightOp α.hom
  inv := NatTrans.rightOp α.inv
  hom_inv_id := by rw [← NatTrans.rightOp_comp, α.inv_hom_id]; rfl
  inv_hom_id := by rw [← NatTrans.rightOp_comp, α.hom_inv_id]; rfl

@[local simp]
theorem isoRightOp_hom_app {A B : Type*} [Category* A] [Category* B]
    {F G : Aᵒᵖ ⥤ B} (α : F ≅ G) (X : A) :
    (isoRightOp α).hom.app X = (α.hom.app (op X)).op := rfl

@[local simp]
theorem isoRightOp_inv_app {A B : Type*} [Category* A] [Category* B]
    {F G : Aᵒᵖ ⥤ B} (α : F ≅ G) (X : A) :
    (isoRightOp α).inv.app X = (α.inv.app (op X)).op := rfl

omit [IsTriangulated C] in
/-- The duality sends a morphism with cone in `J` to one with cone in `J`. -/
theorem trW_dual (hJ : ∀ X, J X → J (D.obj X)) {X Y : C} {f : X ⟶ Y} (hf : J.trW f) :
    J.trW (D.map f) := by
  obtain ⟨Z, g, h, hT, hZ⟩ := hf
  exact ObjectProperty.trW.mk' J (D.dualTriangle_distinguished _ hT) (hJ Z hZ)

omit [IsTriangulated C] in
theorem dual_inverts (hJ : ∀ X, J X → J (D.obj X)) :
    J.trW.op.IsInvertedBy (D.functor ⋙ J.trW.Q) := fun _ _ f hf =>
  Localization.inverts J.trW.Q J.trW _ (trW_dual J D hJ (f := f.unop) hf)


variable (hJ : ∀ X, J X → J (D.obj X))

/-- The duality induced on the Verdier quotient. -/
noncomputable def quotDualFunctor : (J.trW.Localization)ᵒᵖ ⥤ J.trW.Localization :=
  Localization.lift (D.functor ⋙ J.trW.Q) (dual_inverts J D hJ) J.trW.Q.op

noncomputable scoped instance quotDualFunctor_lifting :
    Localization.Lifting J.trW.Q.op J.trW.op (D.functor ⋙ J.trW.Q) (quotDualFunctor J D hJ) :=
  Localization.liftingLift _ _ _

/-- The defining comparison of the induced duality. -/
noncomputable def quotDualFac :
    J.trW.Q.op ⋙ quotDualFunctor J D hJ ≅ D.functor ⋙ J.trW.Q :=
  Localization.Lifting.iso J.trW.Q.op J.trW.op _ _

scoped instance quotDualFunctor_additive [D.functor.Additive] : (quotDualFunctor J D hJ).Additive := by
  rw [Localization.functor_additive_iff J.trW.Q.op J.trW.op]
  exact Functor.additive_of_iso (quotDualFac J D hJ).symm

noncomputable scoped instance quotDualFunctor_commShift : (quotDualFunctor J D hJ).CommShift ℤ :=
  Functor.commShiftOfLocalization J.trW.Q.op J.trW.op ℤ (D.functor ⋙ J.trW.Q) _

scoped instance quotDualFac_commShift : NatTrans.CommShift (quotDualFac J D hJ).hom ℤ :=
  NatTrans.commShift_iso_hom_of_localization J.trW.Q.op J.trW.op ℤ (D.functor ⋙ J.trW.Q) _


/-- The bidual comparison before descending to the quotient. -/
noncomputable def quotBidualAux :
    J.trW.Q ≅ J.trW.Q ⋙ ((quotDualFunctor J D hJ).rightOp ⋙ quotDualFunctor J D hJ) :=
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight D.bidual J.trW.Q ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft D.functor.rightOp (quotDualFac J D hJ).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((Functor.rightOpComp D.functor J.trW.Q).symm ≪≫
        isoRightOp (quotDualFac J D hJ) ≪≫
        Functor.rightOpCompOp J.trW.Q (quotDualFunctor J D hJ))
      (quotDualFunctor J D hJ) ≪≫
    Functor.associator _ _ _

/-- The biduality isomorphism of the induced duality. -/
noncomputable def quotBidual :
    𝟭 J.trW.Localization ≅ (quotDualFunctor J D hJ).rightOp ⋙ quotDualFunctor J D hJ :=
  Localization.liftNatIso J.trW.Q J.trW J.trW.Q
    (J.trW.Q ⋙ ((quotDualFunctor J D hJ).rightOp ⋙ quotDualFunctor J D hJ)) _ _
    (quotBidualAux J D hJ)

theorem quotBidual_hom_app (X : C) :
    (quotBidual J D hJ).hom.app (J.trW.Q.obj X) =
      J.trW.Q.map ((D.eta X).hom) ≫ (quotDualFac J D hJ).inv.app (op (D.obj X)) ≫
        (quotDualFunctor J D hJ).map ((quotDualFac J D hJ).hom.app (op X)).op := by
  simp [quotBidual, quotBidualAux, Functor.rightOpComp, Functor.rightOpCompOp]


theorem quotDualFac_naturality {X Y : C} (g : X ⟶ Y) :
    (quotDualFunctor J D hJ).map (J.trW.Q.map g).op ≫ (quotDualFac J D hJ).hom.app (op X) =
      (quotDualFac J D hJ).hom.app (op Y) ≫ J.trW.Q.map (D.map g) :=
  (quotDualFac J D hJ).hom.naturality g.op

theorem quotDualFac_inv_naturality {X Y : C} (g : X ⟶ Y) :
    J.trW.Q.map (D.map g) ≫ (quotDualFac J D hJ).inv.app (op X) =
      (quotDualFac J D hJ).inv.app (op Y) ≫ (quotDualFunctor J D hJ).map (J.trW.Q.map g).op :=
  (quotDualFac J D hJ).inv.naturality g.op

theorem quotBidual_coherence (Xb : J.trW.Localization) :
    (quotBidual J D hJ).hom.app ((quotDualFunctor J D hJ).obj (op Xb)) ≫
      (quotDualFunctor J D hJ).map ((quotBidual J D hJ).hom.app Xb).op = 𝟙 _ := by
  obtain ⟨⟨X⟩⟩ := Xb
  change (quotBidual J D hJ).hom.app ((quotDualFunctor J D hJ).obj (op (J.trW.Q.obj X))) ≫
      (quotDualFunctor J D hJ).map ((quotBidual J D hJ).hom.app (J.trW.Q.obj X)).op = 𝟙 _
  have hφ : (quotBidual J D hJ).hom.app ((quotDualFunctor J D hJ).obj (op (J.trW.Q.obj X))) =
      (quotDualFac J D hJ).hom.app (op X) ≫
        (quotBidual J D hJ).hom.app (J.trW.Q.obj (D.obj X)) ≫
        (quotDualFunctor J D hJ).map
          ((quotDualFunctor J D hJ).map ((quotDualFac J D hJ).inv.app (op X)).op).op := by
    have h := (quotBidual J D hJ).hom.naturality ((quotDualFac J D hJ).inv.app (op X))
    dsimp at h
    calc _ = (quotDualFac J D hJ).hom.app (op X) ≫ (quotDualFac J D hJ).inv.app (op X) ≫
          (quotBidual J D hJ).hom.app
            ((quotDualFunctor J D hJ).obj (op (J.trW.Q.obj X))) := by
            rw [Iso.hom_inv_id_app_assoc]
      _ = _ := by rw [h]
  have L1 : ∀ Y : C, (quotDualFunctor J D hJ).map ((quotDualFac J D hJ).hom.app (op Y)).op ≫
      (quotDualFunctor J D hJ).map ((quotDualFac J D hJ).inv.app (op Y)).op = 𝟙 _ := by
    intro Y
    rw [← Functor.map_comp, ← op_comp, Iso.inv_hom_id_app]
    exact (quotDualFunctor J D hJ).map_id _
  have L2 : (quotDualFunctor J D hJ).map
        ((quotDualFunctor J D hJ).map ((quotDualFac J D hJ).inv.app (op X)).op).op ≫
      (quotDualFunctor J D hJ).map
        ((quotDualFunctor J D hJ).map ((quotDualFac J D hJ).hom.app (op X)).op).op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← op_comp, Iso.inv_hom_id_app]
    simp
  have L3 := quotDualFac_inv_naturality J D hJ (D.eta X).hom
  have L4 : J.trW.Q.map (D.eta (D.obj X)).hom ≫ J.trW.Q.map (D.map (D.eta X).hom) = 𝟙 _ := by
    rw [← Functor.map_comp]
    have := D.coherence X
    simp only [Duality.eta, Duality.map] at this ⊢
    rw [this]
    exact J.trW.Q.map_id _
  rw [hφ, quotBidual_hom_app, quotBidual_hom_app]
  simp only [Category.assoc, op_comp, Functor.map_comp]
  rw [reassoc_of% L2, reassoc_of% (L1 (D.obj X)), ← L3, reassoc_of% L4, Iso.hom_inv_id_app]
  rfl


/-- The duality induced on the Verdier quotient. -/
noncomputable def quotDuality : Duality J.trW.Localization where
  functor := quotDualFunctor J D hJ
  bidual := quotBidual J D hJ
  coherence := quotBidual_coherence J D hJ

scoped instance quotDuality_additive [D.functor.Additive] : (quotDuality J D hJ).functor.Additive :=
  quotDualFunctor_additive J D hJ

noncomputable scoped instance quotDuality_commShift : (quotDuality J D hJ).functor.CommShift ℤ :=
  quotDualFunctor_commShift J D hJ

scoped instance quotDualFunctor_isTriangulated : (quotDualFunctor J D hJ).IsTriangulated := by
  have := Localization.essSurj_mapArrow J.trW.Q.op J.trW.op
  exact Functor.isTriangulated_of_precomp_iso (quotDualFac J D hJ)

/-- The quotient functor preserves the duality. -/
noncomputable def quotFunctor : DualityFunctor D (quotDuality J D hJ) where
  functor := J.trW.Q
  comparison := (quotDualFac J D hJ).symm
  coherent X := by
    change J.trW.Q.map (D.eta X).hom ≫ (quotDualFac J D hJ).inv.app (op (D.obj X)) =
      (quotBidual J D hJ).hom.app (J.trW.Q.obj X) ≫
        (quotDualFunctor J D hJ).map ((quotDualFac J D hJ).inv.app (op X)).op
    rw [quotBidual_hom_app, Category.assoc, Category.assoc, ← Functor.map_comp, ← op_comp,
      Iso.inv_hom_id_app]
    simp


/-- The quotient functor carries dual triangles to dual triangles. -/
noncomputable def quotTriangleComparison (T : Triangle C) :
    J.trW.Q.mapTriangle.obj (D.dualTriangle T) ≅
      (quotDuality J D hJ).dualTriangle (J.trW.Q.mapTriangle.obj T) :=
  (Functor.mapTriangleCompIso D.functor J.trW.Q).symm.app _ ≪≫
    (Functor.mapTriangleIso (quotDualFac J D hJ).symm).app _ ≪≫
    (Functor.mapTriangleCompIso J.trW.Q.op (quotDualFunctor J D hJ)).app _ ≪≫
    (quotDualFunctor J D hJ).mapTriangle.mapIso
      (J.trW.Q.mapTriangleOpCompTriangleOpEquivalenceFunctorApp T).symm

theorem quotTriangleComparison_hom₁ (T : Triangle C) :
    (quotTriangleComparison J D hJ T).hom.hom₁ = (quotDualFac J D hJ).inv.app (op T.obj₃) := by
  change 𝟙 _ ≫ (quotDualFac J D hJ).inv.app (op T.obj₃) ≫ 𝟙 _ ≫
    (quotDualFunctor J D hJ).map (𝟙 _) = _
  simp

theorem quotTriangleComparison_hom₃ (T : Triangle C) :
    (quotTriangleComparison J D hJ T).hom.hom₃ = (quotDualFac J D hJ).inv.app (op T.obj₁) := by
  change 𝟙 _ ≫ (quotDualFac J D hJ).inv.app (op T.obj₁) ≫ 𝟙 _ ≫
    (quotDualFunctor J D hJ).map (𝟙 _) = _
  simp


/-- The connecting compatibility of the quotient functor, for one morphism. -/
theorem quot_dualMor₃ {X Z : C} (f : Z ⟶ X⟦(1 : ℤ)⟧) :
    (J.trW.Q.map (dualMor₃ D f) ≫ (J.trW.Q.commShiftIso (1 : ℤ)).hom.app (D.obj Z)) ≫
      ((quotDualFac J D hJ).inv.app (op Z))⟦(1 : ℤ)⟧' =
      (quotDualFac J D hJ).inv.app (op X) ≫
        dualMor₃ (quotDuality J D hJ)
          (J.trW.Q.map f ≫ (J.trW.Q.commShiftIso (1 : ℤ)).hom.app X) := by
  have h := (quotTriangleComparison J D hJ (Triangle.mk (0 : X ⟶ Z) (𝟙 Z) f)).hom.comm₃
  rw [quotTriangleComparison_hom₁, quotTriangleComparison_hom₃] at h
  exact h

noncomputable scoped instance quotFunctor_commShift : (quotFunctor J D hJ).functor.CommShift ℤ :=
  inferInstanceAs (J.trW.Q.CommShift ℤ)

scoped instance quotFunctor_exact : (quotFunctor J D hJ).Exact where
  triangulated := inferInstanceAs J.trW.Q.IsTriangulated
  connecting T := by
    have h := (quotTriangleComparison J D hJ T).hom.comm₃
    rw [quotTriangleComparison_hom₁, quotTriangleComparison_hom₃] at h
    exact h


/-- The comparison of the induced duality with the original one on objects. -/
noncomputable def facIso (X : C) :
    (quotDuality J D hJ).obj (J.trW.Q.obj X) ≅ J.trW.Q.obj (D.obj X) :=
  (quotDualFac J D hJ).app (op X)

theorem quotDuality_eta_hom (X : C) :
    ((quotDuality J D hJ).eta (J.trW.Q.obj X)).hom =
      J.trW.Q.map (D.eta X).hom ≫ (facIso J D hJ (D.obj X)).inv ≫
        (quotDuality J D hJ).map (facIso J D hJ X).hom :=
  quotBidual_hom_app J D hJ X

theorem quot_dualMor₃' {X Z : C} (f : Z ⟶ X⟦(1 : ℤ)⟧) :
    dualMor₃ (quotDuality J D hJ) (J.trW.Q.map f ≫ (J.trW.Q.commShiftIso (1 : ℤ)).hom.app X) =
      (facIso J D hJ X).hom ≫
        ((J.trW.Q.map (dualMor₃ D f) ≫ (J.trW.Q.commShiftIso (1 : ℤ)).hom.app (D.obj Z)) ≫
          ((facIso J D hJ Z).inv)⟦(1 : ℤ)⟧') :=
  (Iso.inv_comp_eq (facIso J D hJ X)).1 (quot_dualMor₃ J D hJ f).symm

theorem quot_bidualAt_map {X Z : C} (f : Z ⟶ X⟦(1 : ℤ)⟧) :
    BidualAt (quotDuality J D hJ)
      (J.trW.Q.map f ≫ (J.trW.Q.commShiftIso (1 : ℤ)).hom.app X) := by
  have hf : BidualAt D f := Duality.Exact.bidual (Triangle.mk (0 : X ⟶ Z) (𝟙 Z) f)
  unfold BidualAt at hf ⊢
  rw [quot_dualMor₃', dualMor₃_comp, dualMor₃_comp_shift, quot_dualMor₃',
    quotDuality_eta_hom, quotDuality_eta_hom]
  simp only [Category.assoc, Functor.map_comp]
  rw [← Duality.map_comp_assoc, Iso.inv_hom_id, Duality.map_id, Category.id_comp,
    Iso.inv_hom_id_assoc, ← J.trW.Q.map_comp_assoc (D.eta Z).hom, ← hf,
    Functor.map_comp_assoc, Functor.commShiftIso_hom_naturality_assoc]


theorem quot_bidualAt_obj {X Z : C} (h : J.trW.Q.obj Z ⟶ (J.trW.Q.obj X)⟦(1 : ℤ)⟧) :
    BidualAt (quotDuality J D hJ) h := by
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction J.trW.Q J.trW
    (h ≫ (J.trW.Q.commShiftIso (1 : ℤ)).inv.app X)
  apply bidualAt_of_iso_comp (quotDuality J D hJ)
    (Localization.isoOfHom J.trW.Q J.trW φ.s φ.hs)
  have key : J.trW.Q.map φ.s ≫ h =
      J.trW.Q.map φ.f ≫ (J.trW.Q.commShiftIso (1 : ℤ)).hom.app X := by
    rw [← φ.map_s_comp_map J.trW.Q (Localization.inverts J.trW.Q J.trW), ← hφ,
      Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
  rw [Localization.isoOfHom_hom, key]
  exact quot_bidualAt_map J D hJ φ.f

theorem quot_bidualAt {Xb Zb : J.trW.Localization} (h : Zb ⟶ Xb⟦(1 : ℤ)⟧) :
    BidualAt (quotDuality J D hJ) h := by
  obtain ⟨⟨X⟩⟩ := Xb
  obtain ⟨⟨Z⟩⟩ := Zb
  exact quot_bidualAt_obj J D hJ (X := X) (Z := Z) h

scoped instance quotDuality_exact : (quotDuality J D hJ).Exact where
  triangulated := quotDualFunctor_isTriangulated J D hJ
  bidual T := quot_bidualAt J D hJ T.mor₃


scoped instance quot_hasBinaryBiproducts : HasBinaryBiproducts J.trW.Localization :=
  HasBinaryBiproducts.of_hasBinaryProducts

scoped instance quotFunctor_additive : (quotFunctor J D hJ).functor.Additive :=
  inferInstanceAs J.trW.Q.Additive

variable [HasBinaryBiproducts C] [D.functor.Additive]

/-- The localization homomorphism on Witt groups. -/
noncomputable def locMap : WittGroup D →+ WittGroup (quotDuality J D hJ) :=
  (quotFunctor J D hJ).mapWittGroup

@[local simp] theorem locMap_wittClass (A : D.Form) :
    locMap J D hJ (wittClass D A) = wittClass (quotDuality J D hJ) ((quotFunctor J D hJ).mapForm A) :=
  (quotFunctor J D hJ).mapWittGroup_wittClass A

end Submission.Obl.hs304_concrete_character_measures.VerdierWitt
