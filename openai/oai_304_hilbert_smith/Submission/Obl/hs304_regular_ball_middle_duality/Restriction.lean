-- From this LOT obligation o199, session x0745, commit 0f19045.
import Submission.Lib.HS304MiddleDuality
import Submission.Lib.HS304RegularLocalWitt
import Submission.Lib.HS304TestTopology.OpenExtension
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PullbackStalks

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_middle_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304MiddleDuality

noncomputable section

local instance restrictionDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance restrictionTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance restrictionLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated
local instance restrictionOpenAdditive {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi
local instance restrictionOpenExact {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).PreservesHomology :=
  Submission.Lib.HS304TestTopology.openRestriction_exact ℝ (TopCat.ofHom i) hi

section Exact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- The ordinary degreewise homology comparison, natural on bounded-below complexes. -/
def complexHomologyIso (r : ℤ) :
    F.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι D ⋙
      HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) r ≅
    CochainComplex.Plus.ι C ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) r ⋙ F :=
  NatIso.ofComponents (fun K => (K.obj.sc r).mapHomologyIso F) (by
    intro K L f
    exact ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) r).map f.hom) F)

/-- The actual localization's homology is the homology of its representing complex. -/
def plusHomologyFactors (r : ℤ) :
    DerivedCategory.Plus.Q (C := C) ⋙ DerivedCategory.Plus.homologyFunctor C r ≅
      CochainComplex.Plus.ι C ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) r :=
  isoWhiskerLeft (CochainComplex.Plus.ι C) (DerivedCategory.homologyFunctorFactors C r)

/-- A functor pinned degreewise on cochain complexes commutes naturally with cohomology. -/
def restrictionHomologyIso (G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (e : F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅ DerivedCategory.Plus.Q ⋙ G)
    (r : ℤ) : G ⋙ DerivedCategory.Plus.homologyFunctor D r ≅
      DerivedCategory.Plus.homologyFunctor C r ⋙ F :=
  (Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Plus.Q (C := C)) (CochainComplex.Plus.quasiIso C) D).preimageIso
    (isoWhiskerRight e.symm (DerivedCategory.Plus.homologyFunctor D r) ≪≫
      isoWhiskerLeft F.mapCochainComplexPlus (plusHomologyFactors (C := D) r) ≪≫
      complexHomologyIso F r ≪≫ isoWhiskerRight (plusHomologyFactors (C := C) r).symm F)

end Exact

/-- The canonical inverse-image stalk comparison, natural in the sheaf. -/
def inverseImageStalkIso {X U : TestSpace} (i : C(U.top, X.top)) (x : U.top) :
    realStalkFunctor X.top (i x) ≅
      TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) (TopCat.ofHom i) ⋙
        realStalkFunctor U.top x :=
  NatIso.ofComponents (fun A => by
    letI := Submission.Obl.hs304_open_core_image_duality.AmbientSupport.sheafPullbackStalkHom_isIso
      (TopCat.ofHom i) A x
    exact asIso (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.sheafPullbackStalkHom
      (TopCat.ofHom i) A x)) (by
    intro A B f
    let S := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) (i x)
    let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ) (TopCat.ofHom i)
    have hn := congrArg (fun k => S.map k.hom) (adj.unit.naturality f)
    change S.map (f.hom ≫ (adj.unit.app B).hom) =
      S.map ((adj.unit.app A).hom ≫
        (TopCat.Presheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.ofHom i)).map
          ((TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) (TopCat.ofHom i)).map f).hom) at hn
    simp only [S.map_comp] at hn
    change S.map f.hom ≫ (S.map (adj.unit.app B).hom ≫
      TopCat.Presheaf.stalkPushforward (ModuleCat.{0} ℝ) (TopCat.ofHom i)
        ((TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) (TopCat.ofHom i)).obj B).obj x) =
      (S.map (adj.unit.app A).hom ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat.{0} ℝ) (TopCat.ofHom i)
          ((TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) (TopCat.ofHom i)).obj A).obj x) ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map
          ((TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) (TopCat.ofHom i)).map f).hom
    rw [← Category.assoc, hn, Category.assoc]
    simpa only [Category.assoc, Functor.id_obj, S, TopCat.hom_ofHom] using congrArg
      (fun k => S.map (adj.unit.app A).hom ≫ k)
      (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.stalkPushforward_naturality
        (K := ℝ) (TopCat.ofHom i)
        ((TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) (TopCat.ofHom i)).map f).hom x))

/-- Naive open restriction has the original stalk at the image point. -/
def openStalkIso {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (x : U.top) :
    openSheafRestriction i hi ⋙ realStalkFunctor U.top x ≅ realStalkFunctor X.top (i x) :=
  (inverseImageStalkIso i x ≪≫
    isoWhiskerRight (hi.sheafPullbackIso (ModuleCat.{0} ℝ)) (realStalkFunctor U.top x)).symm

/-- Cohomology comparison for the supplied actual local restriction. -/
def localRestrictionHomologyIso {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (r : ℤ) :
    (M.restrict X U i hi).functor ⋙ localInclusion (L U) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf U.top) r ≅
    localInclusion (L X) ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) r ⋙
      openSheafRestriction i hi :=
  isoWhiskerRight (M.restrictionUnderlying X U i hi)
      (DerivedCategory.Plus.homologyFunctor (RealSheaf U.top) r) ≪≫
    isoWhiskerLeft (localInclusion (L X))
      (restrictionHomologyIso (openSheafRestriction i hi)
        (M.ambientRestriction X U i hi).functor (M.ambientRestriction X U i hi).comparison r)

/-- The chosen inclusion and restriction compute actual restricted cohomology. -/
def testRestrictionHomologyIso {j : ℕ} (T : Geometry j)
    (U : TestSpace) (i : C(U.top, (TestSpace.sphere (2 * j + 3)).top))
    (hi : Topology.IsOpenEmbedding i) (r : ℤ) :
    (Submission.Lib.HS304RegularLocalWitt.restriction T U i hi).functor ⋙
      localInclusion (T.localData U) ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf U.top) r ≅
    testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (TestSpace.sphere (2 * j + 3)).top) r ⋙
        openSheafRestriction i hi :=
  isoWhiskerLeft (T.inclusionDuality (TestSpace.sphere (2 * j + 3))).functor
      (localRestrictionHomologyIso T.localTheory _ U i hi r) ≪≫
    isoWhiskerRight (T.inclusionUnderlying (TestSpace.sphere (2 * j + 3)))
      (localInclusion (T.localData (TestSpace.sphere (2 * j + 3))) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (TestSpace.sphere (2 * j + 3)).top) r ⋙
          openSheafRestriction i hi)

/-- The precise natural isomorphism used to transport local middle duality. -/
def testRestrictionStalkIso {j : ℕ} (T : Geometry j)
    (U : TestSpace) (i : C(U.top, (TestSpace.sphere (2 * j + 3)).top))
    (hi : Topology.IsOpenEmbedding i) (x : U.top) :
    (Submission.Lib.HS304RegularLocalWitt.restriction T U i hi).functor ⋙
      localMiddleStalkFunctor (T.localData U) x ≅
    (testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (TestSpace.sphere (2 * j + 3)).top) 0) ⋙
        realStalkFunctor (TestSpace.sphere (2 * j + 3)).top (i x) :=
  isoWhiskerRight (testRestrictionHomologyIso T U i hi 0) (realStalkFunctor U.top x) ≪≫
    isoWhiskerLeft (testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (TestSpace.sphere (2 * j + 3)).top) 0)
      (openStalkIso i hi x)

end
end Submission.Obl.hs304_regular_ball_middle_duality
