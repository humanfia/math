-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/FunctorComparisons.lean. Earlier source credits are retained below.
import Submission.Obl.hs304_open_core_image_duality.FunctorDuality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_open_core_image_duality

open CategoryTheory Opposite CategoryTheory.Functor
open Submission.Lib.HS304SheafWitt

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  {A : Type u₃} [Category.{v₃} A] [Preadditive A] [HasShift A ℤ]
  {Z : Type u₄} [Category.{v₄} Z] [Preadditive Z] [HasShift Z ℤ]
  {D : Duality C} {E : Duality B} {H : Duality A} {Q : Duality Z}

noncomputable section

abbrev identityDualityFunctor (D : Duality C) : DualityFunctor D D where
  functor := 𝟭 C
  comparison := Iso.refl _
  coherent X := by simp

def comparisonRefl (F : DualityFunctor D E) : F.CompatibleIso F where
  iso := Iso.refl _
  coherent X := by simp

def comparisonSymm {F G : DualityFunctor D E} (c : F.CompatibleIso G) :
    G.CompatibleIso F where
  iso := c.iso.symm
  coherent X := by
    change (c.iso.app (D.obj X)).inv ≫ (F.compare X).hom ≫
      E.map (c.iso.app X).inv = (G.compare X).hom
    rw [← c.coherent X]
    simp only [Category.assoc, ← E.map_comp, Iso.inv_hom_id,
      E.map_id, Category.comp_id, Iso.inv_hom_id_assoc]

def comparisonTrans {F G K : DualityFunctor D E}
    (c : F.CompatibleIso G) (d : G.CompatibleIso K) : F.CompatibleIso K where
  iso := c.iso ≪≫ d.iso
  coherent X := by
    calc
      _ = (c.iso.app (D.obj X)).hom ≫
          ((d.iso.app (D.obj X)).hom ≫ (K.compare X).hom ≫ E.map (d.iso.app X).hom) ≫
            E.map (c.iso.app X).hom := by
        simp only [Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, E.map_comp, Category.assoc]
      _ = (c.iso.app (D.obj X)).hom ≫ (G.compare X).hom ≫ E.map (c.iso.app X).hom := by
        rw [d.coherent]
      _ = _ := c.coherent X

def comparisonPostcompose {F G : DualityFunctor D E} (c : F.CompatibleIso G)
    (K : DualityFunctor E H) : (F.comp K).CompatibleIso (G.comp K) where
  iso := isoWhiskerRight c.iso K.functor
  coherent X := by
    change K.functor.map (c.iso.app (D.obj X)).hom ≫
        (K.functor.map (G.compare X).hom ≫ (K.compare (G.functor.obj X)).hom) ≫
          H.map (K.functor.map (c.iso.app X).hom) =
      K.functor.map (F.compare X).hom ≫ (K.compare (F.functor.obj X)).hom
    calc
      _ = K.functor.map
          ((c.iso.app (D.obj X)).hom ≫ (G.compare X).hom ≫ E.map (c.iso.app X).hom) ≫
            (K.compare (F.functor.obj X)).hom := by
        simp only [K.functor.map_comp, Category.assoc]
        rw [K.naturality]
      _ = _ := by rw [c.coherent]

def comparisonPrecompose (K : DualityFunctor Q D) {F G : DualityFunctor D E}
    (c : F.CompatibleIso G) : (K.comp F).CompatibleIso (K.comp G) where
  iso := isoWhiskerLeft K.functor c.iso
  coherent X := by
    change (c.iso.app (K.functor.obj (Q.obj X))).hom ≫
        (G.functor.map (K.compare X).hom ≫ (G.compare (K.functor.obj X)).hom) ≫
          E.map (c.iso.app (K.functor.obj X)).hom =
      F.functor.map (K.compare X).hom ≫ (F.compare (K.functor.obj X)).hom
    calc
      _ = F.functor.map (K.compare X).hom ≫
          ((c.iso.app (D.obj (K.functor.obj X))).hom ≫
            (G.compare (K.functor.obj X)).hom ≫ E.map (c.iso.app (K.functor.obj X)).hom) := by
        simp only [Category.assoc, Iso.app_hom, c.iso.hom.naturality_assoc]
      _ = _ := by rw [c.coherent]

def comparisonAssociator (F : DualityFunctor D E) (G : DualityFunctor E H)
    (K : DualityFunctor H Q) : ((F.comp G).comp K).CompatibleIso (F.comp (G.comp K)) where
  iso := Functor.associator _ _ _
  coherent X := by
    simp [DualityFunctor.comp, DualityFunctor.compare]

def comparisonLeftUnitor (F : DualityFunctor D E) :
    ((identityDualityFunctor D).comp F).CompatibleIso F where
  iso := F.functor.leftUnitor
  coherent X := by
    simp [DualityFunctor.comp, DualityFunctor.compare, identityDualityFunctor]

def comparisonRightUnitor (F : DualityFunctor D E) :
    (F.comp (identityDualityFunctor E)).CompatibleIso F where
  iso := F.functor.rightUnitor
  coherent X := by
    simp [DualityFunctor.comp, DualityFunctor.compare, identityDualityFunctor]

def identityComparisonAsIso {F : DualityFunctor D D} (c : F.IdentityComparison) :
    F.CompatibleIso (identityDualityFunctor D) where
  iso := c.iso
  coherent X := by simpa [identityDualityFunctor] using c.coherent X

def identityComparisonOfIso {F : DualityFunctor D D}
    (c : F.CompatibleIso (identityDualityFunctor D)) : F.IdentityComparison where
  iso := c.iso
  coherent X := by simpa [identityDualityFunctor] using c.coherent X

variable (J : DualityFunctor E H) (hJ : J.functor.FullyFaithful)
  {F G : DualityFunctor D E} (c : (F.comp J).CompatibleIso (G.comp J))

/-- A natural comparison reflects through the fully faithful target functor. -/
def cancelledComparisonIso : F.functor ≅ G.functor :=
  NatIso.ofComponents (fun X => hJ.preimageIso (c.iso.app X)) (by
    intro X Y f
    apply hJ.map_injective
    simpa [DualityFunctor.comp] using c.iso.hom.naturality f)

@[simp]
theorem cancelledComparisonIso_map (X : C) :
    J.functor.map ((cancelledComparisonIso J hJ c).app X).hom = (c.iso.app X).hom :=
  hJ.map_preimage _

/-- Pairing compatibility reflects as well as the underlying natural isomorphism. -/
def cancelComparison : F.CompatibleIso G where
  iso := cancelledComparisonIso J hJ c
  coherent X := by
    apply hJ.map_injective
    apply (cancel_mono (J.compare (F.functor.obj X)).hom).mp
    simp only [Functor.map_comp, Category.assoc]
    rw [J.naturality]
    simp only [cancelledComparisonIso_map]
    simpa [DualityFunctor.comp, DualityFunctor.compare, Category.assoc] using c.coherent X

end
end Submission.Obl.hs304_open_core_image_duality
