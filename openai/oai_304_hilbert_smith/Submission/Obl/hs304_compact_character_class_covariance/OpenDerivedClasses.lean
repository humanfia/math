-- Adapted from o166/x0611, commitaf64bc6, Submission/Obl/hs304_concrete_character_measures/OpenDerivedClasses.lean; specialized to the actual real constant line.
import Submission.Obl.hs304_compact_character_class_covariance.DerivedClassPullback
import Submission.Lib.HS304ProperSheaves.CanonicalOpenBaseChange
import Submission.Obl.hs304_compact_source_germ_calculus.Bookkeeping

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory Topology
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304ProperSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable {X Y : TopCat.{0}}
  [HasDerivedCategory (RealSheaf X)] [HasDerivedCategory (RealSheaf Y)]

variable {X' Y' : TopCat.{0}}
  [HasDerivedCategory (RealSheaf X')] [HasDerivedCategory (RealSheaf Y')]
  (f : X ⟶ Y) (f' : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y)
  (hu : IsOpenEmbedding u) (hv : IsOpenEmbedding v)
  (sq : IsPullback u f' f v)

/-- Open base change followed by the actual adjunction identifies target
local classes with maps from the source-preimage constant single. -/
def openConstantDerivedClassEquiv (n : ℤ) (A : DerivedSheaves (R := ℝ) X) :
    (((DerivedCategory.Plus.singleFunctor (RealSheaf Y') n).obj
      (realConstant Y')) ⟶
      (derivedPullback (R := ℝ) v).obj ((derivedPushforward (R := ℝ) f).obj A)) ≃
    (((DerivedCategory.Plus.singleFunctor (RealSheaf X') n).obj
      (realConstant X')) ⟶ (derivedPullback (R := ℝ) u).obj A) :=
  (Iso.homCongr (Iso.refl _)
      ((canonicalOpenBaseChangeIso ℝ f f' u v hu hv sq).app A)).trans
    (constantDerivedClassEquiv f' n ((derivedPullback (R := ℝ) u).obj A))

/-- The recovered target class uses the canonical open base-change mate,
not a freely chosen native comparison. -/
theorem openConstantDerivedClassEquiv_recover (n : ℤ)
    (A : DerivedSheaves (R := ℝ) X)
    (g : (DerivedCategory.Plus.singleFunctor (RealSheaf Y') n).obj
      (realConstant Y') ⟶
        (derivedPullback (R := ℝ) v).obj ((derivedPushforward (R := ℝ) f).obj A)) :
    (derivedPullbackPushforwardAdjunction (R := ℝ) f').unit.app _ ≫
      (derivedPushforward (R := ℝ) f').map
        ((derivedConstantPullbackIso f' n).hom ≫
          openConstantDerivedClassEquiv f f' u v hu hv sq n A g) =
      g ≫ (canonicalOpenBaseChangeIso ℝ f f' u v hu hv sq).hom.app A := by
  change (derivedPullbackPushforwardAdjunction (R := ℝ) f').unit.app _ ≫
    (derivedPushforward (R := ℝ) f').map
      ((derivedConstantPullbackIso f' n).hom ≫
        constantDerivedClassEquiv f' n ((derivedPullback (R := ℝ) u).obj A)
          (𝟙 _ ≫ g ≫ (canonicalOpenBaseChangeIso ℝ f f' u v hu hv sq).hom.app A)) = _
  simpa only [Category.id_comp] using
    constantDerivedClassEquiv_recover f' n
      ((derivedPullback (R := ℝ) u).obj A)
      (g ≫ (canonicalOpenBaseChangeIso ℝ f f' u v hu hv sq).hom.app A)


end

open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance openClassDerivedChoice (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance openClassTestTriangulated (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance openClassLocalTriangulated {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsTriangulated := L.triangulated

/-- A native source germ, compared with actual derived inverse image. -/
def germPullbackObjectIso {j : ℕ} (T : Geometry j) (X N : TestSpace)
    (i : C(N.top, X.top)) (hi : IsOpenEmbedding i) (A : TestCategory X.top) :
    (localInclusion (T.localData N)).obj ((germFunctor T X N i hi).obj A) ≅
      (derivedPullback (R := ℝ) (TopCat.ofHom i)).obj A.obj :=
  (germFunctorIso T X N i hi).app A ≪≫
    (derivedOpenRestrictionPullbackIso ℝ (TopCat.ofHom i) hi).app A.obj

/-- A native constant single restricts to the canonical source constant single. -/
def germConstantSingleIso {j : ℕ} (T : Geometry j) (X N : TestSpace)
    (i : C(N.top, X.top)) (hi : IsOpenEmbedding i) (n : ℤ)
    (B : TestCategory X.top)
    (eB : B.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) n).obj
      (realConstant X.top)) :
    (localInclusion (T.localData N)).obj ((germFunctor T X N i hi).obj B) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf N.top) n).obj
        (realConstant N.top) :=
  germPullbackObjectIso T X N i hi B ≪≫
    (derivedPullback (R := ℝ) (TopCat.ofHom i)).mapIso eB ≪≫
      derivedConstantPullbackIso (TopCat.ofHom i) n

variable {j : ℕ} (T : Geometry j) (X N : TestSpace) {Y V : TopCat.{0}}
    (f : X.top ⟶ Y) (f' : N.top ⟶ V) (i : C(N.top, X.top)) (v : V ⟶ Y)
    (hi : IsOpenEmbedding i) (hv : IsOpenEmbedding v)
    (sq : IsPullback (TopCat.ofHom i) f' f v)
    (n : ℤ) (B : TestCategory X.top)
    (eB : B.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) n).obj
      (realConstant X.top))
    (A : TestCategory X.top)
    (g : (DerivedCategory.Plus.singleFunctor (RealSheaf V) n).obj
      (realConstant V) ⟶
        (derivedPullback (R := ℝ) v).obj ((derivedPushforward (R := ℝ) f).obj A.obj))

/-- A target local class gives an actual morphism in the native source
local category, to which the accepted source germ calculus applies. -/
def nativeSourceClass :
    (germFunctor T X N i hi).obj B ⟶ (germFunctor T X N i hi).obj A :=
  (localInclusion (T.localData N)).preimage
    ((germConstantSingleIso T X N i hi n B eB).hom ≫
      openConstantDerivedClassEquiv
        f f' (TopCat.ofHom i) v hi hv sq n A.obj g ≫
      (germPullbackObjectIso T X N i hi A).inv)

/-- Its actual ambient map is exactly the transposed local class. -/
theorem nativeSourceClass_ambient :
    (germConstantSingleIso T X N i hi n B eB).inv ≫
      (localInclusion (T.localData N)).map
        (nativeSourceClass T X N f f' i v hi hv sq n B eB A g) ≫
      (germPullbackObjectIso T X N i hi A).hom =
    openConstantDerivedClassEquiv
      f f' (TopCat.ofHom i) v hi hv sq n A.obj g := by
  simp only [nativeSourceClass, Functor.map_preimage, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end
end Submission.Obl.hs304_compact_character_class_covariance
