-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CompactProbes.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_compact_character_class_covariance.GlobalPushScalar
import Submission.Obl.hs304_compact_character_class_covariance.SeedNonexactCohomology
import Submission.Lib.HS304DerivedSheaves.SheafComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_compact_character_class_covariance

noncomputable section

local instance probeDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance probeSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance probeAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance probeCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance probeHomologyLinear (X : TopCat.{0}) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).Linear ℝ := by
  letI := Submission.Lib.HS304PointWitt.derived_homology_linear (C := RealSheaf X) q
  change (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (RealSheaf X) q).Linear ℝ
  infer_instance

/-- The actual composition comparison on a source probe. The middle
space need not be compact and its outgoing map need not be proper. -/
def probePushIso {j : ℕ} (T : Geometry j) (B W Y : TestSpace)
    (k : C(B.top, W.top)) (f : C(W.top, Y.top)) :
    (T.push B W k).functor ⋙ testInclusion W.top ⋙ derivedPush (TopCat.ofHom f) ≅
      testInclusion B.top ⋙ derivedPush (TopCat.ofHom (f.comp k)) :=
  isoWhiskerRight (T.underlyingPush B W k) (derivedPush (TopCat.ofHom f)) ≪≫
    isoWhiskerLeft (testInclusion B.top)
      (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso ℝ
        (TopCat.ofHom k) (TopCat.ofHom f)).symm

/-- Restrict an arbitrary comparison defect to a source probe, preserving
its exact global component before taking cohomology. -/
def probeNatEnd {j : ℕ} (T : Geometry j) (B W Y : TestSpace)
    (k : C(B.top, W.top)) (f : C(W.top, Y.top))
    (θ : testInclusion W.top ⋙ derivedPush (TopCat.ofHom f) ⟶
      testInclusion W.top ⋙ derivedPush (TopCat.ofHom f)) :
    testInclusion B.top ⋙ derivedPush (TopCat.ofHom (f.comp k)) ⟶
      testInclusion B.top ⋙ derivedPush (TopCat.ofHom (f.comp k)) :=
  (probePushIso T B W Y k f).inv ≫
    whiskerLeft (T.push B W k).functor θ ≫ (probePushIso T B W Y k f).hom

/-- Accepted connected-source rigidity applies on a compact connected
probe even when the whole chart has no compactly supported constant
object. This asserts scalarity on cohomology, retaining all source
objects on the probe. -/
theorem probe_naturalEnd_homology_scalar {j : ℕ} (T : Geometry j)
    (hT : GermLocalization T) (B W Y : TestSpace) [PreconnectedSpace B.top]
    (k : C(B.top, W.top)) (f : C(W.top, Y.top))
    (hfk : IsClosedMap (f.comp k)) (q : ℤ) (B₀ : TestCategory B.top)
    (eB₀ : B₀.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf B.top) q).obj
      (realConstant B.top))
    (θ : testInclusion W.top ⋙ derivedPush (TopCat.ofHom f) ⟶
      testInclusion W.top ⋙ derivedPush (TopCat.ofHom f)) :
    ∃ c : ℝ, ∀ A : TestCategory B.top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map
          (θ.app ((T.push B W k).functor.obj A)) =
        c • 𝟙 ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).obj
          ((derivedPush (TopCat.ofHom f)).obj
            ((T.push B W k).functor.obj A).obj)) := by
  obtain ⟨c, hc⟩ := corePush_naturalEnd_homology_scalar_of_germLocalization
    T hT B Y (f.comp k) hfk q B₀ eB₀ (probeNatEnd T B W Y k f θ)
  refine ⟨c, ?_⟩
  intro A
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q
  let E := (probePushIso T B W Y k f).app A
  have h := hc A
  change H.map (E.inv ≫ θ.app ((T.push B W k).functor.obj A) ≫ E.hom) =
    c • 𝟙 _ at h
  have h' := congrArg (fun z => H.map E.hom ≫ z ≫ H.map E.inv) h
  have hleft : H.map E.hom ≫
      H.map (E.inv ≫ θ.app ((T.push B W k).functor.obj A) ≫ E.hom) ≫
        H.map E.inv = H.map (θ.app ((T.push B W k).functor.obj A)) := by
    simp only [← H.map_comp, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hright : H.map E.hom ≫ (c • 𝟙 _) ≫ H.map E.inv = c • 𝟙 _ := by
    rw [Linear.smul_comp, Linear.comp_smul]
    simp only [Category.id_comp, ← H.map_comp, Iso.hom_inv_id, H.map_id]
  exact hleft.symm.trans (h'.trans hright)

end
end Submission.hs304_concrete_character_measures.Descent
