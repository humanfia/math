import Submission.Obl.hs304_compact_character_class_covariance.AmbientGerm

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory

noncomputable section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Equality of images of parallel arrows is invariant under a natural
isomorphism of functors. -/
theorem natIso_map_eq_iff {F G : C ⥤ D} (e : F ≅ G)
    {A B : C} (f g : A ⟶ B) : F.map f = F.map g ↔ G.map f = G.map g := by
  constructor
  · intro h
    apply (cancel_epi (e.app A).hom).mp
    exact (e.hom.naturality f).symm.trans
      ((congrArg (fun z => z ≫ e.hom.app B) h).trans (e.hom.naturality g))
  · intro h
    apply (cancel_mono (e.app B).hom).mp
    exact (e.hom.naturality f).trans
      ((congrArg (fun z => e.hom.app A ≫ z) h).trans (e.hom.naturality g).symm)

/-- A class which lifts after a natural comparison also lifts before
that comparison. -/
theorem targetClass_lift_of_natIso {F G : C ⥤ D} (e : F ≅ G)
    {M A : C} {P : D} (g : P ⟶ F.obj A) (t : M ⟶ A)
    (w : P ⟶ G.obj M) (hw : w ≫ G.map t = g ≫ e.hom.app A) :
    ∃ u : P ⟶ F.obj M, u ≫ F.map t = g := by
  refine ⟨w ≫ e.inv.app M, ?_⟩
  rw [Category.assoc, ← e.inv.naturality, ← Category.assoc, hw]
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

/-- Two identifications give identical conjugations when their ratio
commutes with the chosen endomorphism. -/
theorem iso_conjugate_eq_of_ratio_commutes {M N : C} (e d : M ≅ N) (u : End M)
    (h : (e.hom ≫ d.inv) ≫ u = u ≫ (e.hom ≫ d.inv)) :
    e.inv ≫ u ≫ e.hom = d.inv ≫ u ≫ d.hom := by
  have hh := congrArg (fun z => e.inv ≫ z ≫ d.hom) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id] using hh.symm

/-- Change both stages of a composite functor using natural comparisons. -/
def doubleFunctorComparison {F G : C ⥤ D} {H K : D ⥤ E}
    (e : F ≅ G) (d : H ≅ K) : F ⋙ H ≅ G ⋙ K :=
  Functor.isoWhiskerLeft F d ≪≫ Functor.isoWhiskerRight e K

/-- Its conjugation on an arbitrary intermediate morphism is the actual
image of the conjugation at the first stage. -/
theorem doubleFunctorComparison_conjugate {F G : C ⥤ D} {H K : D ⥤ E}
    (e : F ≅ G) (d : H ≅ K) {A B : C} (a : F.obj A ⟶ F.obj B) :
    (doubleFunctorComparison e d).inv.app A ≫ H.map a ≫
        (doubleFunctorComparison e d).hom.app B =
      K.map (e.inv.app A ≫ a ≫ e.hom.app B) := by
  dsimp only [doubleFunctorComparison, Iso.trans_inv, Iso.trans_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerRight_hom,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  simp only [Category.assoc]
  rw [reassoc_of% (d.hom.naturality a), Iso.inv_hom_id_app_assoc,
    ← K.map_comp, ← K.map_comp]

end
end Submission.Obl.hs304_compact_character_class_covariance
