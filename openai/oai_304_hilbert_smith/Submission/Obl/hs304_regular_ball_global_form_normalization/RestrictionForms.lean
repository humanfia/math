import Submission.Lib.HS304RegularLocalWitt
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt
import Submission.Obl.hs304_compactification_image_descent.Calculus
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Basic

/-! Actual form isometries under pairing-compatible restriction comparisons. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304RegularLocalWitt
open Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection
open Submission.Obl.hs304_compactification_image_descent

noncomputable section

universe u v u' v' u'' v''

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  {H : Type u''} [Category.{v''} H] [Preadditive H] [HasShift H ℤ]
  {D : Duality C} {E : Duality B} {K : Duality H}

/-- A pairing-compatible functor comparison gives an actual form isometry. -/
def compatibleMapFormIsometry {F G : DualityFunctor D E}
    (e : F.CompatibleIso G) (A : D.Form) : (F.mapForm A).Isometry (G.mapForm A) := by
  let f := (categoricalFunctor F).isometryOfNatIso (categoricalFunctor G)
    e.iso e.coherent (categoricalForm A)
  exact { iso := f.iso, preserves := f.preserves }

/-- Mapping a form in two stages agrees with the composite duality functor. -/
def mapFormCompositionIsometry (F : DualityFunctor D E) (G : DualityFunctor E K)
    (A : D.Form) : (G.mapForm (F.mapForm A)).Isometry ((F.comp G).mapForm A) := by
  let f := (categoricalFunctor F).compositionFormIsometry (categoricalFunctor G)
    (categoricalForm A)
  exact Form.Isometry.symm { iso := f.iso, preserves := f.preserves }

local instance restrictionFormsTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance restrictionFormsLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The actual restriction of global forms composes through local charts
with its specified pairing comparison. -/
def sphereRestrictionCompositionComparison {j : ℕ} (T : Geometry j)
    (U V : TestSpace)
    (k : C(U.top, (TestSpace.sphere (2 * j + 3)).top))
    (hk : Topology.IsOpenEmbedding k) (i : C(V.top, U.top))
    (hi : Topology.IsOpenEmbedding i) :
    ((restriction T U k hk).comp (T.localTheory.restrict U V i hi).toDualityFunctor).CompatibleIso
      (restriction T V (k.comp i) (hk.comp hi)) :=
  CompatibleIso.trans
    (CompatibleIso.assoc (T.inclusionDuality _).toDualityFunctor
      (T.localTheory.restrict _ U k hk).toDualityFunctor
      (T.localTheory.restrict U V i hi).toDualityFunctor)
    (CompatibleIso.whiskerLeft (T.inclusionDuality _).toDualityFunctor
      (T.localTheory.restrictionComposition _ U V k i hk hi (hk.comp hi)).some)

def sphereRestrictionCompositionIsometry {j : ℕ} (T : Geometry j)
    (U V : TestSpace)
    (k : C(U.top, (TestSpace.sphere (2 * j + 3)).top))
    (hk : Topology.IsOpenEmbedding k) (i : C(V.top, U.top))
    (hi : Topology.IsOpenEmbedding i)
    (A : (T.duality (TestSpace.sphere (2 * j + 3))).Form) :
    ((T.localTheory.restrict U V i hi).mapForm ((restriction T U k hk).mapForm A)).Isometry
      ((restriction T V (k.comp i) (hk.comp hi)).mapForm A) :=
  Form.Isometry.trans (mapFormCompositionIsometry _ _ A)
    (compatibleMapFormIsometry (sphereRestrictionCompositionComparison T U V k hk i hi) A)

/-- An actual local isometry persists on every smaller open chart. -/
def sphereIsometryRefine {j : ℕ} (T : Geometry j) (U V : TestSpace)
    (k : C(U.top, (TestSpace.sphere (2 * j + 3)).top))
    (hk : Topology.IsOpenEmbedding k) (i : C(V.top, U.top))
    (hi : Topology.IsOpenEmbedding i)
    (A B : (T.duality (TestSpace.sphere (2 * j + 3))).Form)
    (e : ((restriction T U k hk).mapForm A).Isometry ((restriction T U k hk).mapForm B)) :
    ((restriction T V (k.comp i) (hk.comp hi)).mapForm A).Isometry
      ((restriction T V (k.comp i) (hk.comp hi)).mapForm B) :=
  Form.Isometry.trans (Form.Isometry.symm (sphereRestrictionCompositionIsometry T U V k hk i hi A))
    (Form.Isometry.trans
      (Submission.Lib.HS304SemialgebraicWitt.nativeMapIsometry
        (T.localTheory.restrict U V i hi).toDualityFunctor e)
      (sphereRestrictionCompositionIsometry T U V k hk i hi B))

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
