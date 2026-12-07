-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file GeometryTranslation.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
import Submission.Obl.hs304_translated_region_contraction.Degree.SectionNormalization
import Submission.Obl.hs304_translated_region_contraction.Degree.NativeAssembly
import Submission.Obl.hs304_compact_form_lift.SheafEmbedding

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

local instance geometryTranslationTest (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

variable {j : ℕ} (T : Geometry j)

/-- The exact native push with the original geometric comparison and shifts. -/
def geometryExactPush (X Y : TestSpace) (f : C(X.top, Y.top)) :
    ExactDualityFunctor (T.duality X) (T.duality Y) where
  functor := (T.push X Y f).functor
  comparison := (T.push X Y f).comparison
  coherent := (T.push X Y f).coherent
  additive := T.pushAdditive X Y f
  commShift := T.pushShift X Y f
  distinguished := T.pushDistinguished X Y f
  comparisonShift := T.comparisonShift X Y f

/-- Full faithfulness of the actual geometric embedding push follows
from its given underlying direct-image comparison. -/
def geometryEmbeddingPushFullyFaithful (X Y : TestSpace) (i : C(X.top, Y.top))
    (hi : Topology.IsEmbedding i) : (geometryExactPush T X Y i).functor.FullyFaithful :=
  Submission.Obl.hs304_compact_form_lift.corePushFullyFaithful (TopCat.ofHom i)
    hi.isInducing (T.push X Y i).functor (T.underlyingPush X Y i)

/-- An actual section/retraction identity gives a pairing-compatible
identity before translation, using exactly Geometry's specified comparisons. -/
def geometrySectionIdentity (X Y : TestSpace) (i : C(X.top, Y.top)) (p : C(Y.top, X.top))
    (h : p.comp i = ContinuousMap.id X.top) :
    ((geometryExactPush T X Y i).toDualityFunctor.comp
      (geometryExactPush T Y X p).toDualityFunctor).IdentityComparison := by
  have c := Classical.choice (T.compositionComparison X Y X i p)
  rw [h] at c
  let e : ((T.push X Y i).comp (T.push Y X p)).CompatibleIso
      (T.push X X (ContinuousMap.id X.top)) := ⟨c.iso, c.coherent⟩
  exact identityComparisonOfIso (comparisonTrans e
    (identityComparisonAsIso (Classical.choice (T.identityComparison X))))

def geometryDegreeData (X : TestSpace) : ExactDualityData (TestCategory X.top) :=
  ⟨T.duality X, T.exact X⟩

/-- Every original geometric push has an exact native comparison in each
integer degree with the exact original underlying carrier functor. -/
def geometryDegreePush (X Y : TestSpace) (f : C(X.top, Y.top)) (r : ℤ) :
    ExactDualityFunctor ((geometryDegreeData T X).degree r).duality
      ((geometryDegreeData T Y).degree r).duality :=
  ExactDualityData.degreeFunctor (geometryDegreeData T X) (geometryDegreeData T Y)
    (geometryExactPush T X Y f) r

theorem geometryDegreePush_underlying (X Y : TestSpace) (f : C(X.top, Y.top)) (r : ℤ) :
    (geometryDegreePush T X Y f r).functor = (T.push X Y f).functor :=
  ExactDualityData.degreeFunctor_underlying _ _ _ r

/-- An actual embedding section has projection-normalized native pairings
in EVERY degree, without assuming shifted Geometry composition coherence. -/
def geometryDegreeSection (X Y : TestSpace) (i : C(X.top, Y.top)) (p : C(Y.top, X.top))
    (hi : Topology.IsEmbedding i) (h : p.comp i = ContinuousMap.id X.top) (r : ℤ) :
    ExactSectionNormalization (geometryDegreePush T X Y i r) (geometryDegreePush T Y X p r) :=
  normalizedDegreeSection (geometryDegreeData T X) (geometryDegreeData T Y)
    (geometryExactPush T X Y i) (geometryExactPush T Y X p)
    (geometryEmbeddingPushFullyFaithful T X Y i hi) (geometrySectionIdentity T X Y i p h).iso r

/-- In degree zero, the normalized section preserves the original
geometric form map up to an actual pairing-compatible isomorphism. -/
def geometryDegreeSection_zero (X Y : TestSpace) (i : C(X.top, Y.top)) (p : C(Y.top, X.top))
    (hi : Topology.IsEmbedding i) (h : p.comp i = ContinuousMap.id X.top) :
    (geometryDegreeSection T X Y i p hi h 0).sectionFunctor.toDualityFunctor.CompatibleIso
      (T.push X Y i) :=
  ExactSectionNormalization.compatibleOriginal (geometryExactPush T X Y i)
    (geometryExactPush T Y X p) (geometryEmbeddingPushFullyFaithful T X Y i hi)
    (geometrySectionIdentity T X Y i p h).iso (geometryDegreeSection T X Y i p hi h 0)
    (geometrySectionIdentity T X Y i p h)

/-- The original geometric push of a homeomorphism is an actual carrier
equivalence; its two-sided carrier inverse follows from the specified
composition and identity comparisons. -/
theorem geometryHomeomorphPushEquivalence (X Y : TestSpace) (e : X.top ≃ₜ Y.top) :
    (geometryExactPush T X Y (e : C(X.top, Y.top))).functor.IsEquivalence := by
  let F := geometryExactPush T X Y (e : C(X.top, Y.top))
  let hF := geometryEmbeddingPushFullyFaithful T X Y (e : C(X.top, Y.top)) e.isEmbedding
  letI : F.functor.Full := hF.full
  letI : F.functor.Faithful := hF.faithful
  let c := geometrySectionIdentity T Y X (e.symm : C(Y.top, X.top)) (e : C(X.top, Y.top)) (by
    ext y
    exact e.apply_symm_apply y)
  letI : F.functor.EssSurj := ⟨fun A =>
    ⟨(geometryExactPush T Y X (e.symm : C(Y.top, X.top))).functor.obj A, ⟨c.iso.app A⟩⟩⟩
  exact {}

/-- Every coordinate homeomorphism gives an integral native Witt
equivalence in every degree, with the actual translated push as its map. -/
def geometryDegreeHomeomorphWittEquivalence (X Y : TestSpace)
    (e : X.top ≃ₜ Y.top) (r : ℤ) :
    WittGroup ((geometryDegreeData T X).degree r).duality ≃+
      WittGroup ((geometryDegreeData T Y).degree r).duality := by
  letI : (geometryDegreePush T X Y (e : C(X.top, Y.top)) r).functor.IsEquivalence := by
    rw [geometryDegreePush_underlying]
    exact geometryHomeomorphPushEquivalence T X Y e
  exact nativeWittEquivalence (geometryDegreePush T X Y (e : C(X.top, Y.top)) r)

open Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

theorem geometryExactPush_wittMap (X Y : TestSpace) (f : C(X.top, Y.top)) :
    nativeMapWittGroup (geometryExactPush T X Y f) = T.wittPush X Y f := by
  apply nativeWitt_hom_ext
  intro A
  exact (T.wittPush_class X Y f A).symm

/-- The normalized endpoint map in degree zero is exactly the geometric
Witt push supplied in the frozen hypotheses. -/
theorem geometryDegreeSection_wittMap_zero (X Y : TestSpace) (i : C(X.top, Y.top))
    (p : C(Y.top, X.top)) (hi : Topology.IsEmbedding i)
    (h : p.comp i = ContinuousMap.id X.top) :
    nativeMapWittGroup (geometryDegreeSection T X Y i p hi h 0).sectionFunctor =
      T.wittPush X Y i := by
  rw [← geometryExactPush_wittMap T X Y i,
    nativeMap_eq_sharedMap (T.exact X) (T.exact Y),
    nativeMap_eq_sharedMap (T.exact X) (T.exact Y)]
  exact mapSharedWittGroup_eq_of_compatibleIso (T.exact X) (T.exact Y) _ _
    (geometryDegreeSection_zero T X Y i p hi h)

end

end Submission.Obl.hs304_translated_region_contraction
