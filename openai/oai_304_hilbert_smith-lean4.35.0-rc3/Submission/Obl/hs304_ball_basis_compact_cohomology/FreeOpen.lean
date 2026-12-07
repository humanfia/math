import Submission.Obl.hs304_ball_basis_compact_cohomology.ZeroBall
import Submission.Obl.hs304_semialgebraic_sphere_duality.ExtensionByZero
import Submission.Obl.hs304_semialgebraic_sphere_duality.StalkTools
import Submission.Obl.hs304_semialgebraic_sphere_duality.BallDual

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

theorem freeOpenHomEquiv_apply (X : TopCat.{0}) (U : Opens X) (F : RealSheaf X)
    (f : (freeOpenSheaf X).obj U ⟶ F) :
    freeOpenHomEquiv X U F f =
      (f.hom.app (op U))
        (((toSheafify (Opens.grothendieckTopology X) ((freeOpenPresheaf X).obj U)).app (op U))
          (ModuleCat.freeMk (𝟙 U))) := rfl

/-- The canonical extension map into the constant sheaf on the whole space. -/
def freeOpenAugmentation (X : TopCat.{0}) (U : Opens X) :
    (freeOpenSheaf X).obj U ⟶ realConstant X :=
  (freeOpenSheaf X).map (homOfLE le_top) ≫ (freeOpenTopIso X).hom

theorem freeOpenAugmentation_naturality (X : TopCat.{0}) {U V : Opens X} (f : U ⟶ V) :
    (freeOpenSheaf X).map f ≫ freeOpenAugmentation X V = freeOpenAugmentation X U := by
  dsimp only [freeOpenAugmentation]
  rw [← Category.assoc, ← Functor.map_comp]
  congr 1

/-- The free presheaf has zero stalk outside its representing open set. -/
theorem freeOpenPresheaf_stalk_zero (X : TopCat.{0}) (U : Opens X) (x : X) (hx : x ∉ U) :
    IsZero (TopCat.Presheaf.stalk ((freeOpenPresheaf X).obj U) x) := by
  apply stalk_isZero_of_sections
  intro W hxW
  letI : IsEmpty (W ⟶ U) := ⟨fun f => hx (f.le hxW)⟩
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton ((W ⟶ U) →₀ ℝ)
  infer_instance

/-- Sheafification preserves the zero boundary stalks of the free presheaf. -/
theorem freeOpenSheaf_stalk_zero (X : TopCat.{0}) (U : Opens X) (x : X) (hx : x ∉ U) :
    IsZero (sheafStalk X ((freeOpenSheaf X).obj U) x) := by
  let P := (freeOpenPresheaf X).obj U
  let S := TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x
  haveI : IsIso (S.map (toSheafify (Opens.grothendieckTopology X) P)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℝ) P
  exact (freeOpenPresheaf_stalk_zero X U x hx).of_iso
    (asIso (S.map (toSheafify (Opens.grothendieckTopology X) P))).symm

/-- On the representing open, the augmentation is an isomorphism on stalks. -/
theorem freeOpenAugmentation_stalk_isIso (X : TopCat.{0}) (U : Opens X) (x : X)
    (hx : x ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).map
      (freeOpenAugmentation X U).hom) := by
  let P := (freeOpenPresheaf X).obj U
  let Q := (freeOpenPresheaf X).obj ⊤
  let f : P ⟶ Q := (freeOpenPresheaf X).map (homOfLE le_top)
  let S := TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x
  haveI : IsIso (S.map f) := by
    apply stalk_map_isIso_of_local f x U hx
    intro W hW
    change IsIso ((ModuleCat.free ℝ).map
      ((yoneda.map (homOfLE (le_top : U ≤ ⊤))).app (op W)))
    letI : Unique (W ⟶ U) :=
      { default := homOfLE hW
        uniq := fun _ => Subsingleton.elim _ _ }
    letI : Unique (W ⟶ (⊤ : Opens X)) :=
      { default := homOfLE le_top
        uniq := fun _ => Subsingleton.elim _ _ }
    haveI : IsIso ((yoneda.map (homOfLE (le_top : U ≤ ⊤))).app (op W)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨default, Subsingleton.elim _ _⟩⟩
    infer_instance
  let η := (sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat ℝ)).unit
  let g := (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat ℝ)).map f
  haveI : IsIso (S.map (η.app P)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℝ) P
  haveI : IsIso (S.map (η.app Q)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℝ) Q
  have h : S.map (η.app P) ≫ S.map g.hom = S.map f ≫ S.map (η.app Q) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg S.map (η.naturality f).symm
  haveI : IsIso (S.map (η.app P) ≫ S.map g.hom) := by
    rw [h]
    infer_instance
  haveI : IsIso (S.map g.hom) := IsIso.of_isIso_comp_left (S.map (η.app P)) _
  change IsIso (S.map (g.hom ≫ (freeOpenTopIso X).hom.hom))
  rw [Functor.map_comp]
  infer_instance

/-- The canonical generator sheaf is the real constant sheaf on `U`, extended by zero. -/
def freeOpenIdentification (X : TopCat.{0}) (U : Opens X) :
    InteriorIdentification X U ((freeOpenSheaf X).obj U) where
  iso := by
    let a := freeOpenAugmentation X U ≫ (realConstantLCIso X).hom
    letI (W : Over U) (x : W.left) :
        IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x.val).map a.hom) := by
      haveI := freeOpenAugmentation_stalk_isIso X U x.val (W.hom.le x.property)
      change IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x.val).map
        ((freeOpenAugmentation X U).hom ≫ (realConstantLCIso X).hom.hom))
      rw [Functor.map_comp]
      infer_instance
    exact NatIso.ofComponents (fun W => by
      haveI := TopCat.Presheaf.app_isIso_of_stalkFunctor_map_iso a W.unop.left
      exact asIso (a.hom.app (op W.unop.left))) (by
        intro W V f
        exact a.hom.naturality ((Over.forget U).op.map f))
  boundary := freeOpenSheaf_stalk_zero X U

/-- The actual free-on-open sheaf has the usual relative short exact sequence. -/
theorem freeOpen_shortExact (X : TopCat.{0}) (U : Opens X) :
    (freeOpenIdentification X U).shortComplex.ShortExact :=
  (freeOpenIdentification X U).shortExact

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
