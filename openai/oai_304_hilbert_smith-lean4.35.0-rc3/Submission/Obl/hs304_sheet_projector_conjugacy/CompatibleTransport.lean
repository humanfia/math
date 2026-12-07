import Submission.Lib.HS304CharacterGeometry
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt
import Submission.Lib.HS304SheetGeometry.Source
import Submission.Obl.hs304_sheet_projector_conjugacy.SourcePhase
import Mathlib.Topology.LocalAtTarget

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304TestTopology

noncomputable section

section Native

variable {C B H : Type*} [Category* C] [Category* B] [Category* H]
  [Preadditive C] [Preadditive B] [Preadditive H]
  [HasShift C ℤ] [HasShift B ℤ] [HasShift H ℤ]
  [HasZeroObject C] [HasZeroObject B] [HasZeroObject H]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor B n).Additive]
  [∀ n : ℤ, (shiftFunctor H n).Additive]
  [Pretriangulated C] [Pretriangulated B] [Pretriangulated H]
  {D : Duality C} {E : Duality B} {J : Duality H}

/-- The accepted elementary natural-isomorphism theorem on native forms. -/
def nativeCompatibleFormIsometry (F G : DualityFunctor D E)
    (e : F.CompatibleIso G) (A : D.Form) :
    (F.mapForm A).Isometry (G.mapForm A) := by
  let f : Submission.Lib.HS304CategoricalForms.DualityFunctor
      (elementaryDuality D) (elementaryDuality E) := ⟨F.functor, F.comparison, F.coherent⟩
  let g : Submission.Lib.HS304CategoricalForms.DualityFunctor
      (elementaryDuality D) (elementaryDuality E) := ⟨G.functor, G.comparison, G.coherent⟩
  let u := f.isometryOfNatIso g e.iso e.coherent (elementaryForm D A)
  exact ⟨u.iso, u.preserves⟩

/-- Composition of native duality functors has the accepted form comparison. -/
def nativeCompFormIsometry (F : DualityFunctor D E) (G : DualityFunctor E J)
    (A : D.Form) : ((F.comp G).mapForm A).Isometry (G.mapForm (F.mapForm A)) := by
  let f : Submission.Lib.HS304CategoricalForms.DualityFunctor
      (elementaryDuality D) (elementaryDuality E) := ⟨F.functor, F.comparison, F.coherent⟩
  let g : Submission.Lib.HS304CategoricalForms.DualityFunctor
      (elementaryDuality E) (elementaryDuality J) := ⟨G.functor, G.comparison, G.coherent⟩
  let u := f.compositionFormIsometry g (elementaryForm D A)
  exact ⟨u.iso, u.preserves⟩

/-- Native isometry composition retains its actual underlying maps. -/
def nativeIsometryTrans {A A' A'' : D.Form} (e : A.Isometry A') (f : A'.Isometry A'') :
    A.Isometry A'' := by
  let e' : (elementaryForm D A).Isometry (elementaryForm D A') := ⟨e.iso, e.preserves⟩
  let f' : (elementaryForm D A').Isometry (elementaryForm D A'') := ⟨f.iso, f.preserves⟩
  let u := Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _ e' f'
  exact ⟨u.iso, u.preserves⟩

/-- Inversion of an actual native isometry. -/
def nativeIsometrySymm {A A' : D.Form} (e : A.Isometry A') : A'.Isometry A := by
  let e' : (elementaryForm D A).Isometry (elementaryForm D A') := ⟨e.iso, e.preserves⟩
  let u := Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.symm _ _ e'
  exact ⟨u.iso, u.preserves⟩

end Native

local instance compatibleTransportDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance compatibleTransportCoreTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance compatibleTransportLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Inclusion/proper compatibility supplies an actual form isometry. Its
underlying comparison is the one supplied by Geometry. -/
def inclusionProperFormIsometry {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) (A : (T.duality X).Form) :
    ((T.inclusionDuality Y).mapForm ((T.push X Y f).mapForm A)).Isometry
      ((T.localTheory.proper X Y f hf).mapForm ((T.inclusionDuality X).mapForm A)) := by
  let F := T.push X Y f
  let I := (T.inclusionDuality Y).toDualityFunctor
  let J := (T.inclusionDuality X).toDualityFunctor
  let G := (T.localTheory.proper X Y f hf).toDualityFunctor
  let c := Classical.choice (T.inclusionProper X Y f hf)
  exact nativeIsometryTrans (nativeIsometrySymm (nativeCompFormIsometry F I A))
    (nativeIsometryTrans (nativeCompatibleFormIsometry (F.comp I) (J.comp G) c A)
      (nativeCompFormIsometry J G A))

/-- The exact duality base-change data give a form isometry on every
actual proper/open pullback square. -/
def properOpenFormIsometry {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (X Y U V : TestSpace)
    (f : C(X.top, Y.top)) (g : C(U.top, V.top))
    (i : C(U.top, X.top)) (k : C(V.top, Y.top))
    (hf : IsProperMap f) (hg : IsProperMap g)
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (sq : IsPullback (TopCat.ofHom i) (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k))
    (A : (M.duality X).Form) :
    ((M.restrict Y V k hk).mapForm ((M.proper X Y f hf).mapForm A)).Isometry
      ((M.proper U V g hg).mapForm ((M.restrict X U i hi).mapForm A)) := by
  let F := (M.proper X Y f hf).toDualityFunctor
  let R := (M.restrict Y V k hk).toDualityFunctor
  let S := (M.restrict X U i hi).toDualityFunctor
  let G := (M.proper U V g hg).toDualityFunctor
  let c := Classical.choice (M.properOpenBaseChange X Y U V f g i k hf hg hi hk sq)
  exact nativeIsometryTrans (nativeIsometrySymm (nativeCompFormIsometry F R A))
    (nativeIsometryTrans (nativeCompatibleFormIsometry (F.comp R) (S.comp G) c A)
      (nativeCompFormIsometry S G A))

/-- The exact restricted native pushforward of the fixed sphere plane. -/
def restrictedPlanePushForm {j : ℕ} (T : Geometry j) (X V : TestSpace)
    (f : C((TestSpace.sphere (2 * j + 3)).top, X.top))
    (k : C(V.top, X.top)) (hk : Topology.IsOpenEmbedding k) :
    (T.localTheory.duality V).Form :=
  (T.localTheory.restrict X V k hk).mapForm
    ((T.inclusionDuality X).mapForm
      ((T.push (TestSpace.sphere (2 * j + 3)) X f).mapForm (spherePlane T)))

/-- The supplied compatible proper/open comparisons identify the exact
target form isometrically with the native pushforward of its source form. -/
def sourceToRestrictedPushFormIsometry {j : ℕ} (T : Geometry j) (X V : TestSpace)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    (f : C((TestSpace.sphere (2 * j + 3)).top, X.top))
    (g : C((openSpace (TestSpace.sphere (2 * j + 3)) U).top, V.top))
    (k : C(V.top, X.top)) (hf : IsProperMap f) (hg : IsProperMap g)
    (hk : Topology.IsOpenEmbedding k)
    (sq : IsPullback (TopCat.ofHom (Submission.Lib.HS304SheetGeometry.sourceInclusion U))
      (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k)) :
    (restrictedPlanePushForm T X V f k hk).Isometry
      ((T.localTheory.proper (openSpace (TestSpace.sphere (2 * j + 3)) U) V g hg).mapForm
        (Submission.Lib.HS304SheetGeometry.sourceForm T U)) := by
  let S := TestSpace.sphere (2 * j + 3)
  let R := T.localTheory.restrict X V k hk
  exact nativeIsometryTrans
    (nativeMapIsometry R.toDualityFunctor
      (inclusionProperFormIsometry T S X f hf (spherePlane T)))
    (properOpenFormIsometry T.localTheory S X (openSpace S U) V f g
      (Submission.Lib.HS304SheetGeometry.sourceInclusion U) k hf hg
      (Submission.Lib.HS304SheetGeometry.sourceInclusion_open U) hk sq
      ((T.inclusionDuality S).mapForm (spherePlane T)))

/-- Transporting the source circle isometry through the compatible comparison
gives an actual isometry of the exact native target form. -/
def pushedSourceCircleIsometry {j : ℕ} (T : Geometry j) (X V : TestSpace)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    (f : C((TestSpace.sphere (2 * j + 3)).top, X.top))
    (g : C((openSpace (TestSpace.sphere (2 * j + 3)) U).top, V.top))
    (k : C(V.top, X.top)) (hf : IsProperMap f) (hg : IsProperMap g)
    (hk : Topology.IsOpenEmbedding k)
    (sq : IsPullback (TopCat.ofHom (Submission.Lib.HS304SheetGeometry.sourceInclusion U))
      (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k))
    [IsIso (planeCoefficientMap T)] (u : LocallyConstant U Circle) :
    (restrictedPlanePushForm T X V f k hk).Isometry
      (restrictedPlanePushForm T X V f k hk) := by
  let e := sourceToRestrictedPushFormIsometry T X V U f g k hf hg hk sq
  let v : (Submission.Lib.HS304SheetGeometry.sourceForm T U).Isometry
      (Submission.Lib.HS304SheetGeometry.sourceForm T U) :=
    ⟨Submission.Lib.HS304SheetGeometry.sourceCircleIso T U u, sourceCircleIso_preserves T U u⟩
  let w := nativeMapIsometry
    (T.localTheory.proper (openSpace (TestSpace.sphere (2 * j + 3)) U) V g hg).toDualityFunctor v
  exact nativeIsometryTrans e (nativeIsometryTrans w (nativeIsometrySymm e))

end
end Submission.Obl.hs304_sheet_projector_conjugacy
