import Mathlib

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Submission.Obl.dsol_m_cw_extension_from_finite

open CategoryTheory Limits

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Homology is fully faithful on objects supported in degree zero. -/
theorem homologyZero_map_bijective_heart (X Y : DerivedCategory C)
    [X.IsLE 0] [X.IsGE 0] [Y.IsLE 0] [Y.IsGE 0] :
    Function.Bijective (fun f : X ⟶ Y => (DerivedCategory.homologyFunctor C 0).map f) := by
  let H := DerivedCategory.homologyFunctor C 0
  let S := DerivedCategory.singleFunctor C 0
  have hb (A B : C) : Function.Bijective (fun f : S.obj A ⟶ S.obj B => H.map f) := by
    have he := ((Functor.FullyFaithful.ofFullyFaithful (𝟭 C)).ofIso
      (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).symm).map_bijective A B
    exact (Function.Bijective.of_comp_iff H.map
      ((Functor.FullyFaithful.ofFullyFaithful S).map_bijective A B)).mp he
  obtain ⟨A, ⟨eX⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X 0
  obtain ⟨B, ⟨eY⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y 0
  let e := (Iso.homCongr eX eY).trans
    ((Equiv.ofBijective _ (hb A B)).trans (Iso.homCongr (H.mapIso eX) (H.mapIso eY)).symm)
  have he : (fun f : X ⟶ Y => H.map f) = e := by
    funext f
    change H.map f = (H.mapIso eX).hom ≫
      H.map (eX.inv ≫ f ≫ eY.hom) ≫ (H.mapIso eY).inv
    simp only [Functor.mapIso_hom, Functor.mapIso_inv, ← Functor.map_comp,
      Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [he]
  exact e.bijective

/-- Nonnegative truncation does not change degree-zero homology. -/
theorem isIso_homologyZero_truncGEπ (X : DerivedCategory C) :
    IsIso ((DerivedCategory.homologyFunctor C 0).map
      ((DerivedCategory.TStructure.t.truncGEπ 0).app X)) := by
  let t := DerivedCategory.TStructure.t (C := C)
  let T := (t.triangleLTGE 0).obj X
  have hT := t.triangleLTGE_distinguished 0 X
  haveI : ((t.truncLT 0).obj X).IsLE (-1) := t.isLE_truncLT_obj X 0 (-1) (by norm_num)
  have hz0 := DerivedCategory.isZero_of_isLE ((t.truncLT 0).obj X) (-1) 0 (by norm_num)
  have hz1 := DerivedCategory.isZero_of_isLE ((t.truncLT 0).obj X) (-1) 1 (by norm_num)
  haveI : Mono ((DerivedCategory.homologyFunctor C 0).map T.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT 0).mpr
      (hz0.eq_of_src _ _)
  haveI : Epi ((DerivedCategory.homologyFunctor C 0).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT 0 1).mpr
      (hz1.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor C 0).map T.mor₂)

/-- On maps from nonpositive complexes to heart objects, homology in degree zero is bijective. -/
theorem homologyZero_map_bijective_to_heart (X Y : DerivedCategory C)
    [X.IsLE 0] [Y.IsLE 0] [Y.IsGE 0] :
    Function.Bijective (fun f : X ⟶ Y => (DerivedCategory.homologyFunctor C 0).map f) := by
  let t := DerivedCategory.TStructure.t (C := C)
  let H := DerivedCategory.homologyFunctor C 0
  let p := (t.truncGEπ 0).app X
  haveI : IsIso (H.map p) := isIso_homologyZero_truncGEπ X
  have hb := homologyZero_map_bijective_heart ((t.truncGE 0).obj X) Y
  constructor
  · intro f g hfg
    let f' := t.descTruncGE f 0
    let g' := t.descTruncGE g 0
    have he : H.map f' = H.map g' := by
      apply (cancel_epi (H.map p)).mp
      rw [← H.map_comp, ← H.map_comp]
      dsimp only [p, f', g']
      rw [t.π_descTruncGE, t.π_descTruncGE]
      exact hfg
    have he' : f' = g' := hb.injective he
    rw [← t.π_descTruncGE f 0, ← t.π_descTruncGE g 0]
    exact congrArg (fun k => p ≫ k) he'
  · intro f
    obtain ⟨g, hg⟩ := hb.surjective (inv (H.map p) ≫ f)
    refine ⟨p ≫ g, ?_⟩
    change H.map (p ≫ g) = f
    change H.map g = inv (H.map p) ≫ f at hg
    rw [H.map_comp, hg, IsIso.hom_inv_id_assoc]

/-- Maps from a nonpositive object to a heart object are maps from its zeroth homology. -/
def homologyZeroToSingleEquiv (X : DerivedCategory C) [X.IsLE 0] (N : C) :
    (X ⟶ (DerivedCategory.singleFunctor C 0).obj N) ≃
      ((DerivedCategory.homologyFunctor C 0).obj X ⟶ N) :=
  (Equiv.ofBijective _ (homologyZero_map_bijective_to_heart X
    ((DerivedCategory.singleFunctor C 0).obj N))).trans
      (Iso.homCongr (Iso.refl _)
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app N))

theorem homologyZeroToSingleEquiv_apply (X : DerivedCategory C) [X.IsLE 0] (N : C)
    (f : X ⟶ (DerivedCategory.singleFunctor C 0).obj N) :
    homologyZeroToSingleEquiv X N f = (DerivedCategory.homologyFunctor C 0).map f ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).hom.app N := by
  simp [homologyZeroToSingleEquiv]

@[reassoc]
theorem homologyZeroToSingleEquiv_naturality_left {X Y : DerivedCategory C}
    [X.IsLE 0] [Y.IsLE 0] (f : X ⟶ Y) (N : C)
    (g : Y ⟶ (DerivedCategory.singleFunctor C 0).obj N) :
    homologyZeroToSingleEquiv X N (f ≫ g) =
      (DerivedCategory.homologyFunctor C 0).map f ≫ homologyZeroToSingleEquiv Y N g := by
  simp only [homologyZeroToSingleEquiv_apply, Functor.map_comp, Category.assoc]

@[reassoc]
theorem homologyZeroToSingleEquiv_naturality_right (X : DerivedCategory C) [X.IsLE 0]
    {N N' : C} (f : X ⟶ (DerivedCategory.singleFunctor C 0).obj N) (g : N ⟶ N') :
    homologyZeroToSingleEquiv X N' (f ≫ (DerivedCategory.singleFunctor C 0).map g) =
      homologyZeroToSingleEquiv X N f ≫ g := by
  simp only [homologyZeroToSingleEquiv_apply, Functor.map_comp, Category.assoc]
  exact congrArg (fun k => (DerivedCategory.homologyFunctor C 0).map f ≫ k)
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).hom.naturality g)

end Submission.Obl.dsol_m_cw_extension_from_finite
