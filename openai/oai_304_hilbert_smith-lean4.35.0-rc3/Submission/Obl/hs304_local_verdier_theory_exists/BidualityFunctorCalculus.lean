import Submission.Obl.hs304_local_verdier_theory_exists.DescentCoherence

/-! Pairing isomorphism calculus before evaluation becomes invertible. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
noncomputable section
variable {C B A R : Type*} [Category* C] [Category* B] [Category* A] [Category* R]
  {D : Submission.Lib.HS304CategoricalForms.Biduality C}
  {E : Submission.Lib.HS304CategoricalForms.Biduality B}
  {T : Submission.Lib.HS304CategoricalForms.Biduality A}
  {U : Submission.Lib.HS304CategoricalForms.Biduality R}

namespace BidualityFunctor.CompatibleIso

def symm {F G : BidualityFunctor D E} (a : BidualityFunctor.CompatibleIso F G) :
    BidualityFunctor.CompatibleIso G F where
  iso := a.iso.symm
  coherent X := by
    change (a.iso.app (D.obj X)).inv ≫ (F.compare X).hom ≫ E.map (a.iso.app X).inv = _
    rw [← a.coherent X]
    simp [Submission.Lib.HS304CategoricalForms.Biduality.map,
      ← E.functor.map_comp, ← op_comp, Category.assoc]

def trans {F G H : BidualityFunctor D E}
    (a : BidualityFunctor.CompatibleIso F G) (b : BidualityFunctor.CompatibleIso G H) :
    BidualityFunctor.CompatibleIso F H where
  iso := a.iso ≪≫ b.iso
  coherent X := by
    calc
      _ = (a.iso.app (D.obj X)).hom ≫
          ((b.iso.app (D.obj X)).hom ≫ (H.compare X).hom ≫ E.map (b.iso.app X).hom) ≫
          E.map (a.iso.app X).hom := by
        simp [Submission.Lib.HS304CategoricalForms.Biduality.map, Category.assoc]
      _ = _ := by rw [b.coherent, a.coherent]

def whiskerLeft (K : BidualityFunctor D E)
    {F G : BidualityFunctor E T} (a : BidualityFunctor.CompatibleIso F G) :
    BidualityFunctor.CompatibleIso (K.comp F) (K.comp G) where
  iso := Functor.isoWhiskerLeft K.functor a.iso
  coherent X := by
    change (a.iso.app (K.functor.obj (D.obj X))).hom ≫
        (G.functor.map (K.compare X).hom ≫ (G.compare (K.functor.obj X)).hom) ≫
        T.map (a.iso.app (K.functor.obj X)).hom =
      F.functor.map (K.compare X).hom ≫ (F.compare (K.functor.obj X)).hom
    have hn := a.iso.hom.naturality (K.compare X).hom
    calc
      _ = (F.functor.map (K.compare X).hom ≫
            (a.iso.app (E.obj (K.functor.obj X))).hom) ≫
          (G.compare (K.functor.obj X)).hom ≫ T.map (a.iso.app (K.functor.obj X)).hom := by
        simpa only [Iso.app_hom, Category.assoc] using congrArg
          (fun t => t ≫ (G.compare (K.functor.obj X)).hom ≫
            T.map (a.iso.app (K.functor.obj X)).hom) hn.symm
      _ = _ := by
        simpa only [Iso.app_hom, Category.assoc] using congrArg
          (fun t => F.functor.map (K.compare X).hom ≫ t) (a.coherent (K.functor.obj X))

def associator (F : BidualityFunctor D E) (G : BidualityFunctor E T)
    (H : BidualityFunctor T U) :
    BidualityFunctor.CompatibleIso ((F.comp G).comp H) (F.comp (G.comp H)) where
  iso := Functor.associator F.functor G.functor H.functor
  coherent X := by
    simp [BidualityFunctor.comp, BidualityFunctor.compare,
      Submission.Lib.HS304CategoricalForms.Biduality.map,
      CategoryTheory.Functor.map_id, Category.assoc]

def leftUnitor (F : BidualityFunctor D E) :
    BidualityFunctor.CompatibleIso ((BidualityFunctor.id D).comp F) F where
  iso := Functor.leftUnitor F.functor
  coherent X := by
    simp [BidualityFunctor.comp, BidualityFunctor.id, BidualityFunctor.compare,
      Submission.Lib.HS304CategoricalForms.Biduality.map,
      CategoryTheory.Functor.map_id]

def rightUnitor (F : BidualityFunctor D E) :
    BidualityFunctor.CompatibleIso (F.comp (BidualityFunctor.id E)) F where
  iso := Functor.rightUnitor F.functor
  coherent X := by
    simp [BidualityFunctor.comp, BidualityFunctor.id, BidualityFunctor.compare,
      Submission.Lib.HS304CategoricalForms.Biduality.map,
      CategoryTheory.Functor.map_id]

end BidualityFunctor.CompatibleIso

/-- Identity comparison in the equivalent pairing-isomorphism form. -/
def BidualityFunctor.IdentityComparison.compatible
    {F : BidualityFunctor D D} (a : BidualityFunctor.IdentityComparison F) :
    BidualityFunctor.CompatibleIso F (BidualityFunctor.id D) where
  iso := a.iso
  coherent X := by simpa [BidualityFunctor.id, BidualityFunctor.compare] using a.coherent X

end
end Submission.Obl.hs304_local_verdier_theory_exists
