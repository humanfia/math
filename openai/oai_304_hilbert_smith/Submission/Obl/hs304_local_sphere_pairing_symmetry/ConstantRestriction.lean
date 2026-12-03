-- Adapted from LOT tree g-oai-304-v45 (this tree), obligation o183
-- `hs304_verdier_sphere_line`, branch x0662, commit 037b84b, files
-- Submission/Obl/hs304_verdier_sphere_line/{ConstantSheaf,ConstantRestriction,
-- ConstantNonzero}.lean (ConstantSheaf.lean by session x0666, commit 8e9bb2a;
-- the others by session x0662), cut down to what the sphere pairing symmetry
-- uses and renamed into this obligation's namespace.
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison
import Submission.Lib.HS304TestTopology.OpenRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# The constant complex under a pinned derived open restriction

The naive pullback of the locally constant model along an open embedding is
again that model; hence every `OpenRestriction` takes the actual degree-zero
constant complex to the actual constant complex. On a nonempty space the
constant complex is nonzero.
-/

namespace Submission.Obl.hs304_local_sphere_pairing_symmetry

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance constantRestrictionDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance constantRestrictionAdditive {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi

/-- Real locally constant functions, the concrete model of the constant sheaf. -/
abbrev lcSheaf (X : TopCat.{0}) : RealSheaf X :=
  Submission.Lib.HS304SheafCharacters.locallyConstantModuleSheaf ℝ X

/-- The actual constant sheaf is the locally constant model (accepted lib). -/
def realConstantIsoLC (X : TopCat.{0}) : realConstant X ≅ lcSheaf X :=
  Submission.Lib.HS304SheafCharacters.constantSheafLocallyConstantIso ℝ X

section Pullback

variable {X U : TopCat.{0}} {ι : U ⟶ X} (hι : IsOpenEmbedding ι)

/-- Sections of the pulled back model over `W` are functions on `ι '' W`. -/
def pullbackLCSections (W : Opens U) :
    ((hι.sheafPullback (ModuleCat.{0} ℝ)).obj (lcSheaf X)).obj.obj (op W) ≅
      (lcSheaf U).obj.obj (op W) :=
  (Submission.Lib.HS304TestTopology.locallyConstantComapLinearEquiv ℝ ℝ
    (hι.toIsEmbedding.homeomorphImage (W : Set U))).toModuleIso

/-- The naive pullback of the constant model along an open embedding is the
constant model, by composing functions with the embedding. -/
def pullbackLC : (hι.sheafPullback (ModuleCat.{0} ℝ)).obj (lcSheaf X) ≅ lcSheaf U :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology U) (ModuleCat.{0} ℝ)).preimageIso
    (NatIso.ofComponents (fun W => pullbackLCSections hι W.unop)
      (by intro W W' i; ext f; rfl))

end Pullback

/-- Termwise restriction of a one-term complex is the one-term restriction. -/
def restrictionMapSingleIso {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (A : RealSheaf X.top) :
    (openSheafRestriction i hi).mapCochainComplexPlus.obj (singlePlusObject X.top A) ≅
      singlePlusObject U.top ((openSheafRestriction i hi).obj A) :=
  (CochainComplex.Plus.ι (RealSheaf U.top)).preimageIso
    ((HomologicalComplex.singleMapHomologicalComplex
      (openSheafRestriction i hi) (ComplexShape.up ℤ) 0).app A)

/-- Every pinned derived restriction acts on single sheaves by ordinary restriction. -/
def restrictionSingleIso {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (R : OpenRestriction X U i hi) (A : RealSheaf X.top) :
    R.functor.obj ((DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).obj A) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf U.top) 0).obj
        ((openSheafRestriction i hi).obj A) :=
  R.functor.mapIso (singlePlusComparison X.top A).symm ≪≫
    (R.comparison.app (singlePlusObject X.top A)).symm ≪≫
    DerivedCategory.Plus.Q.mapIso (restrictionMapSingleIso i hi A) ≪≫
    singlePlusComparison U.top ((openSheafRestriction i hi).obj A)

/-- The ordinary constant restriction, through the actual locally constant model. -/
def sheafConstantRestrictionIso {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).obj (realConstant X.top) ≅ realConstant U.top :=
  (openSheafRestriction i hi).mapIso (realConstantIsoLC X.top) ≪≫
    pullbackLC (ι := TopCat.ofHom i) hi ≪≫ (realConstantIsoLC U.top).symm

/-- Pinned derived open restriction takes the actual constant complex to the actual constant. -/
def restrictionConstantIso {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (R : OpenRestriction X U i hi) :
    R.functor.obj (realConstantComplex X.top) ≅ realConstantComplex U.top :=
  restrictionSingleIso i hi R (realConstant X.top) ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf U.top) 0).mapIso
      (sheafConstantRestrictionIso i hi)

/-- The actual constant sheaf has a nonzero identity on every nonempty space. -/
theorem realConstant_id_ne_zero (X : TopCat.{0}) (x : X) : 𝟙 (realConstant X) ≠ 0 := by
  intro h
  let a := Submission.Lib.HS304SheafCharacters.constantSheafLocallyConstantIso ℝ X
  have hzero : IsZero (realConstant X) := (IsZero.iff_id_eq_zero _).2 h
  have h' := (hzero.of_iso a.symm).eq_of_src
    (𝟙 (Submission.Lib.HS304SheafCharacters.locallyConstantModuleSheaf ℝ X)) 0
  have h'' := congrArg (fun f => f.hom.app (op (⊤ : Opens X))) h'
  change (𝟙 (ModuleCat.of ℝ (LocallyConstant (⊤ : Opens X) ℝ))) = 0 at h''
  have hz := congrArg (fun f : ModuleCat.of ℝ (LocallyConstant (⊤ : Opens X) ℝ) ⟶ _ =>
    (show LocallyConstant (⊤ : Opens X) ℝ from
      f (LocallyConstant.const (⊤ : Opens X) (1 : ℝ))) (⟨x, trivial⟩ : (⊤ : Opens X))) h''
  exact one_ne_zero (show (1 : ℝ) = 0 from hz)

/-- A degree-zero constant complex is nonzero on every nonempty space. -/
theorem realConstantComplex_id_ne_zero (X : TopCat.{0}) (x : X) :
    𝟙 (realConstantComplex X) ≠ 0 := by
  haveI : (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).Faithful :=
    Functor.Faithful.of_comp_iso (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0)
  intro h
  apply realConstant_id_ne_zero X x
  apply (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map_injective
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact h

end

end Submission.Obl.hs304_local_sphere_pairing_symmetry
