import Submission.Lib.HS304SheafWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_verdier_sphere_line

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  {D : Duality C} {E : Duality B}

/-- Change the object of a form along an actual isomorphism. -/
def formOnIsomorphicObject (A : E.Form) {X : B} (a : X ≅ A.obj) : E.Form where
  obj := X
  pairing := a ≪≫ A.pairing ≪≫ (E.functor.mapIso a.op)
  symmetric := by
    change a.hom ≫ A.pairing.hom ≫ E.map a.hom =
      (E.eta X).hom ≫ E.map (a.hom ≫ A.pairing.hom ≫ E.map a.hom)
    conv_lhs => rw [A.symmetric]
    have hn := E.bidual.hom.naturality a.hom
    change a.hom ≫ (E.eta A.obj).hom = (E.eta X).hom ≫ E.map (E.map a.hom) at hn
    simp only [Duality.map_comp, Category.assoc]
    rw [← Category.assoc a.hom, hn]
    simp only [Category.assoc]

/-- A fully faithful functor preserving duality reflects symmetric forms. -/
def reflectForm (F : DualityFunctor D E) [F.functor.Full] [F.functor.Faithful]
    (X : C) (A : E.Form) (a : F.functor.obj X ≅ A.obj) : D.Form where
  obj := X
  pairing := F.functor.preimageIso
    ((formOnIsomorphicObject A a).pairing ≪≫ (F.compare X).symm)
  symmetric := by
    let q : F.functor.obj X ≅ E.obj (F.functor.obj X) :=
      a ≪≫ A.pairing ≪≫ E.functor.mapIso a.op
    let p := F.functor.preimageIso (q ≪≫ (F.compare X).symm)
    change p.hom = (D.eta X).hom ≫ D.map p.hom
    apply F.functor.map_injective
    apply (cancel_mono (F.compare X).hom).mp
    have hp : F.functor.map p.hom ≫ (F.compare X).hom = q.hom := by
      dsimp only [p, Functor.preimageIso_hom]
      rw [F.functor.map_preimage]
      change (q.hom ≫ (F.compare X).inv) ≫ (F.compare X).hom = q.hom
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hs : q.hom = (E.eta (F.functor.obj X)).hom ≫ E.map q.hom :=
      (formOnIsomorphicObject A a).symmetric
    calc
      F.functor.map p.hom ≫ (F.compare X).hom = q.hom := hp
      _ = (E.eta (F.functor.obj X)).hom ≫ E.map q.hom := hs
      _ = (E.eta (F.functor.obj X)).hom ≫
          E.map (F.compare X).hom ≫ E.map (F.functor.map p.hom) := by
        conv_lhs => rw [← hp]
        rw [E.map_comp]
      _ = F.functor.map (D.eta X).hom ≫ (F.compare (D.obj X)).hom ≫
          E.map (F.functor.map p.hom) := by
        simpa only [Category.assoc] using congrArg
          (fun f => f ≫ E.map (F.functor.map p.hom)) (F.coherent X).symm
      _ = F.functor.map (D.eta X).hom ≫ F.functor.map (D.map p.hom) ≫
          (F.compare X).hom := by
        simpa only [Category.assoc] using congrArg
          (fun f => F.functor.map (D.eta X).hom ≫ f) (F.naturality p.hom).symm
      _ = F.functor.map ((D.eta X).hom ≫ D.map p.hom) ≫ (F.compare X).hom := by
        simp only [F.functor.map_comp, Category.assoc]

end

end Submission.Obl.hs304_verdier_sphere_line
