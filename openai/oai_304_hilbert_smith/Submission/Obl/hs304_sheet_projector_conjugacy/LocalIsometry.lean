-- Adapted from this LOT tree, o166, session x0611, commit 84c2d334b42c9a3e88ad4545fcf9270d97a03c2f,
-- Submission/Obl/hs304_concrete_character_measures/LocalMorphisms.lean.
-- Sheaf morphism locality specializes accepted o183 SheafLocal.hom_ext_of_pullbacks.
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Submission.Lib.HS304DerivedSheaves.ExactDerived
import Submission.Lib.HS304SheafWitt.Local
import Submission.Lib.HS304TestTopology.DerivedOpenBaseChange
import Submission.Obl.hs304_sheet_projector_conjugacy.ExactSingleNaturality
import Submission.Lib.HS304CharacterGeometry.Basic
import Submission.Obl.hs304_open_core_image_duality.OpenRestrictionUniqueness
import Submission.Obl.hs304_verdier_sphere_line.SheafLocal
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Submission.Obl.hs304_sheet_projector_conjugacy
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves
noncomputable def plusSingleFullyFaithful
    (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C] (n : ℤ) :
    (DerivedCategory.Plus.singleFunctor C n).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful
    ((Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.singleFunctor C n)).ofIso
      (DerivedCategory.Plus.singleFunctorιIso C n).symm)

noncomputable section

/-- Ordinary module-sheaf morphisms can be checked on open neighborhoods. -/
theorem sheaf_hom_ext_of_open_restrictions {X : TopCat.{0}}
    {F G : X.Sheaf (ModuleCat.{0} ℝ)} (f g : F ⟶ G)
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧
      (coefficientRestriction ℝ V).map f = (coefficientRestriction ℝ V).map g) : f = g := by
  choose V hx hV using h
  exact Submission.Obl.hs304_verdier_sphere_line.hom_ext_of_pullbacks
    (fun x => openInclusion_isOpenEmbedding (V x))
    (fun x => ⟨x, ⟨x, hx x⟩, rfl⟩) hV

local instance localMorphismDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (Submission.Lib.HS304SheafWitt.RealSheaf X) :=
  Submission.Lib.HS304SheafWitt.derivedChoice X
local instance localMorphismRestrictionAdditive {X : TopCat.{0}} (V : Opens X) :
    (topologicalRestriction ℝ V).Additive := ⟨by intros; rfl⟩

/-- Equality between degree-zero derived sheaf maps is local on the target. -/
theorem single_hom_ext_of_open_restrictions {X : TopCat.{0}}
    {F G : X.Sheaf (ModuleCat.{0} ℝ)}
    (f g : (DerivedCategory.Plus.singleFunctor (X.Sheaf (ModuleCat.{0} ℝ)) 0).obj F ⟶
      (DerivedCategory.Plus.singleFunctor (X.Sheaf (ModuleCat.{0} ℝ)) 0).obj G)
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧
      (topologicalRestriction ℝ V).rightDerivedFunctorPlus.map f =
        (topologicalRestriction ℝ V).rightDerivedFunctorPlus.map g) : f = g := by
  let S := DerivedCategory.Plus.singleFunctor (X.Sheaf (ModuleCat.{0} ℝ)) 0
  letI : S.Full := (plusSingleFullyFaithful _ 0).full
  obtain ⟨a, rfl⟩ := S.map_surjective f
  obtain ⟨b, rfl⟩ := S.map_surjective g
  apply congrArg S.map
  apply sheaf_hom_ext_of_open_restrictions a b
  intro x
  obtain ⟨V, hx, hV⟩ := h x
  refine ⟨V, hx, ?_⟩
  let R := topologicalRestriction ℝ V
  letI : R.PreservesHomology := openRestriction_exact ℝ (openInclusion V) (openInclusion_isOpenEmbedding V)
  let SV := DerivedCategory.Plus.singleFunctor ((TopCat.of V).Sheaf (ModuleCat.{0} ℝ)) 0
  letI : SV.Faithful := (plusSingleFullyFaithful _ 0).faithful
  apply SV.map_injective
  apply (cancel_epi (Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso R 0 F).hom).mp
  rw [← exactDerivedSingleIso_naturality R 0 a, ← exactDerivedSingleIso_naturality R 0 b]
  exact congrArg (fun a => a ≫ (Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso R 0 G).hom) hV

open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

/-- Inclusion of the actual open test subspace. -/
def localOpenInclusion (X : TestSpace) (V : Opens X.top) :
    C((openSpace X V).top, X.top) := ⟨Subtype.val, continuous_subtype_val⟩

theorem localOpenInclusion_open (X : TestSpace) (V : Opens X.top) :
    Topology.IsOpenEmbedding (localOpenInclusion X V) :=
  V.isOpen.isOpenEmbedding_subtypeVal

local instance localMorphismLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The actual local category has the same locality property for maps
between objects identified with degree-zero sheaves. -/
theorem local_hom_ext_of_open_restrictions {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    {X : TestSpace} {A B : LocalCategory (L X)}
    {F G : RealSheaf X.top}
    (eA : (localInclusion (L X)).obj A ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).obj F)
    (eB : (localInclusion (L X)).obj B ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).obj G)
    (f g : A ⟶ B)
    (h : ∀ x : X.top, ∃ V : Opens X.top, x ∈ V ∧
      (M.restrict X (openSpace X V) (localOpenInclusion X V)
          (localOpenInclusion_open X V)).functor.map f =
        (M.restrict X (openSpace X V) (localOpenInclusion X V)
          (localOpenInclusion_open X V)).functor.map g) : f = g := by
  let I := localInclusion (L X)
  apply I.map_injective
  apply (cancel_epi eA.inv).mp
  apply (cancel_mono eB.hom).mp
  apply single_hom_ext_of_open_restrictions
  intro x
  obtain ⟨V, hx, hV⟩ := h x
  refine ⟨V, hx, ?_⟩
  let Y := openSpace X V
  let i := localOpenInclusion X V
  let hi := localOpenInclusion_open X V
  let R := M.ambientRestriction X Y i hi
  let eta := M.restrictionUnderlying X Y i hi
  have ha : R.functor.map (I.map f) = R.functor.map (I.map g) := by
    apply (cancel_epi (eta.hom.app A)).mp
    have hf := eta.hom.naturality f
    have hg := eta.hom.naturality g
    change (localInclusion (L Y)).map ((M.restrict X Y i hi).functor.map f) ≫
      eta.hom.app B = eta.hom.app A ≫ R.functor.map (I.map f) at hf
    change (localInclusion (L Y)).map ((M.restrict X Y i hi).functor.map g) ≫
      eta.hom.app B = eta.hom.app A ≫ R.functor.map (I.map g) at hg
    exact hf.symm.trans ((congrArg (fun a => (localInclusion (L Y)).map a ≫ eta.hom.app B) hV).trans hg)
  let delta : R.functor ≅ (topologicalRestriction ℝ V).rightDerivedFunctorPlus :=
    Submission.Obl.hs304_open_core_image_duality.openRestrictionCanonicalIso i hi R
  have hb : (topologicalRestriction ℝ V).rightDerivedFunctorPlus.map (I.map f) =
      (topologicalRestriction ℝ V).rightDerivedFunctorPlus.map (I.map g) := by
    apply (cancel_epi (delta.hom.app (I.obj A))).mp
    exact (delta.hom.naturality (I.map f)).symm.trans
      ((congrArg (fun a => a ≫ delta.hom.app (I.obj B)) ha).trans
        (delta.hom.naturality (I.map g)))
  simp only [Functor.map_comp]
  rw [hb]

/-- A coefficient isomorphism is an isometry when its preservation identity
holds on open neighborhoods and the coefficient object is in degree zero. -/
def localIsometryOfOpenIsometries {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    {X : TestSpace} (A : (M.duality X).Form) {F : RealSheaf X.top}
    (eA : (localInclusion (L X)).obj A.obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).obj F)
    (u : A.obj ≅ A.obj)
    (h : ∀ x : X.top, ∃ V : Opens X.top, x ∈ V ∧
      let Y := openSpace X V
      let R := M.restrict X Y (localOpenInclusion X V) (localOpenInclusion_open X V)
      let B := R.toDualityFunctor.mapForm A
      R.functor.map u.hom ≫ B.pairing.hom ≫ (M.duality Y).map (R.functor.map u.hom) =
        B.pairing.hom) : A.Isometry A where
  iso := u
  preserves := by
    let I := localInclusion (L X)
    apply local_hom_ext_of_open_restrictions M eA ((I.mapIso A.pairing).symm ≪≫ eA)
    intro x
    obtain ⟨V, hx, hV⟩ := h x
    refine ⟨V, hx, ?_⟩
    let Y := openSpace X V
    let R := M.restrict X Y (localOpenInclusion X V) (localOpenInclusion_open X V)
    apply (cancel_mono (R.toDualityFunctor.compare A.obj).hom).mp
    calc
      _ = R.functor.map u.hom ≫
          (R.functor.map A.pairing.hom ≫ (R.toDualityFunctor.compare A.obj).hom) ≫
            (M.duality Y).map (R.functor.map u.hom) := by
        simp only [Functor.map_comp, Category.assoc]
        rw [R.toDualityFunctor.naturality u.hom]
      _ = _ := hV

end

end Submission.Obl.hs304_sheet_projector_conjugacy
