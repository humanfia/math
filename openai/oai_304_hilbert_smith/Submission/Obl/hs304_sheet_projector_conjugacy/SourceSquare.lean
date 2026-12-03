import Submission.Obl.hs304_sheet_projector_conjugacy.SourceLabels
import Mathlib.Topology.LocalAtTarget

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology

noncomputable section

/-- The actual projection on a source preimage of a target open. -/
def openPreimageProjection (X Y : TestSpace) (f : C(X.top, Y.top)) (O : Opens Y.top) :
    C((openSpace X ((Opens.map (TopCat.ofHom f)).obj O)).top, (openSpace Y O).top) :=
  (restrictedProjection (TopCat.ofHom f) O).hom

theorem openPreimageProjection_proper (X Y : TestSpace) (f : C(X.top, Y.top))
    (hf : IsProperMap f) (O : Opens Y.top) : IsProperMap (openPreimageProjection X Y f O) :=
  hf.restrictPreimage (O : Set Y.top)

/-- The literal source preimage square is cartesian in topological spaces. -/
theorem openPreimageProjection_pullback (X Y : TestSpace) (f : C(X.top, Y.top))
    (O : Opens Y.top) :
    IsPullback
      (TopCat.ofHom (localOpenInclusion X ((Opens.map (TopCat.ofHom f)).obj O)))
      (TopCat.ofHom (openPreimageProjection X Y f O))
      (TopCat.ofHom f) (TopCat.ofHom (localOpenInclusion Y O)) := by
  refine { w := rfl, isLimit' := ⟨?_⟩ }
  apply PullbackCone.isLimitAux'
  intro s
  let l : s.pt ⟶ (openSpace X ((Opens.map (TopCat.ofHom f)).obj O)).top :=
    TopCat.ofHom ⟨fun x => ⟨s.fst x, by
      have he := ConcreteCategory.congr_hom s.condition x
      change f (s.fst x) = (s.snd x).1 at he
      change f (s.fst x) ∈ O
      rw [he]
      exact (s.snd x).2⟩, by fun_prop⟩
  refine ⟨l, ?_, ?_, ?_⟩
  · ext x
    rfl
  · ext x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom s.condition x
  · intro m hm hn
    ext x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom hm x

/-- Every continuous map from the specified sphere to a test space is proper. -/
theorem sphereSourceMap_proper (d : ℕ) (X : TestSpace)
    (f : C((TestSpace.sphere d).top, X.top)) : IsProperMap f := by
  letI : CompactSpace (TestSpace.sphere d).top := (sphereTest d).compact
  letI : T2Space X.top := testT2 X
  exact f.continuous.isProperMap

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))

/-- The source projection over the punctured chart test. -/
def sheetSourceProjection :
    C((openSpace (TestSpace.sphere (2 * j + 3))
      (Submission.Lib.HS304SheetGeometry.sourceOpen C h)).top,
      (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)).top) :=
  openPreimageProjection (TestSpace.sphere (2 * j + 3)) (TestSpace.sphere (2 * j + 3))
    (C.testMap (TestSpace.sphere (2 * j + 3)) h)
    (puncturedOpen (TestSpace.sphere (2 * j + 3)) (h C.infinity))

theorem sheetSourceProjection_proper : IsProperMap (sheetSourceProjection C h) :=
  openPreimageProjection_proper _ _ _ (sphereSourceMap_proper _ _ _) _

theorem sheetSourceProjection_pullback :
    IsPullback (TopCat.ofHom (Submission.Lib.HS304SheetGeometry.sourceInclusion
        (Submission.Lib.HS304SheetGeometry.sourceOpen C h)))
      (TopCat.ofHom (sheetSourceProjection C h))
      (TopCat.ofHom (C.testMap (TestSpace.sphere (2 * j + 3)) h))
      (TopCat.ofHom (punctureInclusion (TestSpace.sphere (2 * j + 3)) (h C.infinity))) :=
  openPreimageProjection_pullback _ _ _ _

theorem sheetSource_fiber_subset (y : (puncture (TestSpace.sphere (2 * j + 3))
    (h C.infinity)).top) :
    (C.testMap (TestSpace.sphere (2 * j + 3)) h) ⁻¹'
        {punctureInclusion (TestSpace.sphere (2 * j + 3)) (h C.infinity) y} ⊆
      Submission.Lib.HS304SheetGeometry.sourceOpen C h := by
  intro x hx
  change C.testMap (TestSpace.sphere (2 * j + 3)) h x ∈
    puncturedOpen (TestSpace.sphere (2 * j + 3)) (h C.infinity)
  rw [show C.testMap (TestSpace.sphere (2 * j + 3)) h x = y.1 from hx]
  exact y.2

end
end Submission.Obl.hs304_sheet_projector_conjugacy
