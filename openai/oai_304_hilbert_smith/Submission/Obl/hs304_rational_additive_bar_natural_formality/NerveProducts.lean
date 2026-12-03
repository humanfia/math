import Mathlib

open CategoryTheory CategoryTheory.MonoidalCategory Opposite
open scoped Simplicial

noncomputable section

namespace Submission.Obl.hs304_rational_additive_bar_natural_formality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Pair two functors to single-object categories. -/
def pairSingleObjFunctors {G H : Type} [Monoid G] [Monoid H] {C : Type*} [Category* C]
    (F : C ⥤ SingleObj G) (K : C ⥤ SingleObj H) : C ⥤ SingleObj (G × H) where
  obj _ := SingleObj.star _
  map f := (F.map f, K.map f)
  map_id X := Prod.ext (F.map_id X) (K.map_id X)
  map_comp f g := Prod.ext (F.map_comp f g) (K.map_comp f g)

/-- The nerve of a direct product is the degreewise product of the nerves. -/
def singleObjNerveProdIso (G H : Type) [Monoid G] [Monoid H] :
    nerve (SingleObj (G × H)) ≅ nerve (SingleObj G) ⊗ nerve (SingleObj H) where
  hom :=
    { app := fun _ => TypeCat.ofHom (fun F =>
        (F ⋙ (MonoidHom.fst G H).toFunctor, F ⋙ (MonoidHom.snd G H).toFunctor))
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => TypeCat.ofHom (fun F => pairSingleObjFunctors F.1 F.2)
      naturality := fun _ _ _ => rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro F
    apply CategoryTheory.Functor.hext (fun _ => Subsingleton.elim _ _)
    intro X Y f
    rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro F
    apply Prod.ext
    · apply CategoryTheory.Functor.hext (fun _ => Subsingleton.elim _ _)
      intro X Y f
      rfl
    · apply CategoryTheory.Functor.hext (fun _ => Subsingleton.elim _ _)
      intro X Y f
      rfl

/-- A monoid isomorphism induces an isomorphism of its single-object nerve. -/
def singleObjNerveIso {G H : Type} [Monoid G] [Monoid H] (e : G ≃* H) :
    nerve (SingleObj G) ≅ nerve (SingleObj H) :=
  nerveFunctor.mapIso (MonCat.toCat.mapIso e.toMonCatIso)

/-- The additive nerve carries direct products to degreewise products. -/
def additiveNerveProdIso (V W : Type) [AddCommGroup V] [AddCommGroup W] :
    nerve (SingleObj (Multiplicative (V × W))) ≅
      nerve (SingleObj (Multiplicative V)) ⊗ nerve (SingleObj (Multiplicative W)) :=
  singleObjNerveIso (MulEquiv.prodMultiplicative V W) ≪≫
    singleObjNerveProdIso (Multiplicative V) (Multiplicative W)

/-- A simplex in the nerve of a trivial monoid is unique. -/
lemma trivialNerveSubsingleton (G : Type) [Monoid G] [Subsingleton G]
    (n : SimplexCategoryᵒᵖ) : Subsingleton ((nerve (SingleObj G)).obj n) := by
  refine ⟨fun F K => CategoryTheory.Functor.hext (fun _ => Subsingleton.elim _ _) ?_⟩
  intro X Y f
  exact heq_of_eq (Subsingleton.elim _ _)

/-- The nerve of a trivial monoid is a terminal simplicial set. -/
def trivialNerveIsTerminal (G : Type) [Monoid G] [Subsingleton G] :
    CategoryTheory.Limits.IsTerminal (nerve (SingleObj G)) :=
  CategoryTheory.Limits.IsTerminal.ofUniqueHom
    (fun X =>
      { app := fun _ => TypeCat.ofHom
          (fun _ => (Functor.const _).obj (SingleObj.star G))
        naturality := fun _ _ _ => rfl })
    (by
      intro X f
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro x
      exact (trivialNerveSubsingleton G n).elim _ _)

/-- The nerve of a trivial monoid identifies with the zero simplex. -/
def trivialNerveIsoSimplex (G : Type) [Monoid G] [Subsingleton G] :
    nerve (SingleObj G) ≅ Δ[0] :=
  (trivialNerveIsTerminal G).uniqueUpToIso SSet.stdSimplex.isTerminalObj₀

end Submission.Obl.hs304_rational_additive_bar_natural_formality
