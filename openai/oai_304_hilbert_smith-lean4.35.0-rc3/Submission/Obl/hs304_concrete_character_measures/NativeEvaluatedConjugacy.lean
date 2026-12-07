import Submission.Obl.hs304_concrete_character_measures.NativeEvaluatedMeasure
import Submission.Obl.hs304_concrete_character_measures.LocalizedNearIsometry
import Mathlib.CategoryTheory.Localization.Linear

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open Evaluated
open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

local instance nativeWeakConjugacyDerived (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance nativeWeakConjugacyRational (Z : TopCat.{0}) : Linear ℚ (RealSheaf Z) :=
  realSheafRationalLinear Z
local instance nativeWeakConjugacyTests (Z : TopCat.{0}) : (testObjects Z).IsTriangulated :=
  testObjects_triangulated Z
local instance nativeWeakConjugacyLocal {Z : TestSpace} (M : LocalCategoryData Z) :
    M.objects.IsTriangulated := M.triangulated

/-- An intertwining coefficient multiplier that preserves the form near the
chosen closed complement identifies the corrected integral measure values. -/
theorem nativeEvaluatedIntegralMeasure_conjugate_of_agreeNear
    {j p : ℕ} [Fact p.Prime] (T : Geometry j) (L : LocalizationSystem T)
    (C : Chart j p) (X : CompactTest) (t : C(C.Orbit, X.space.top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X.space t)]
    (hsa : EvaluatedNativeAdjoints T C X.space t)
    (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    (u : (spectralForm T C X.space t).obj ≅ (spectralForm T C X.space t).obj)
    (hnear : AgreeNear T X.space (neighborhood X (t C.infinity)) (t C.infinity)
      (u.hom ≫ (spectralForm T C X.space t).pairing.hom ≫
        (T.localTheory.duality (puncture X.space (t C.infinity))).map u.hom)
      (spectralForm T C X.space t).pairing.hom)
    (E F : Set (CommGroup.primaryComponent Circle p))
    (hcomm : nativeProjector T C X.space t E ≫ u.hom =
      u.hom ≫ nativeProjector T C X.space t F) :
    nativeEvaluatedIntegralMeasure T L C X t hsa E =
      nativeEvaluatedIntegralMeasure T L C X t hsa F := by
  let b := t C.infinity
  let Q := L.atPoint X b
  letI := Q.supportTriangulated
  let G := L.pointGerms X b
  let A := totalForm T C X.space t
  let M := germProjectorTransport Q G b (mem_neighborhood X b) A
  let φ := nativeAdjointEvaluation T (puncture X.space b) (spectralForm T C X.space t)
  let hn := nativeAdjointEvaluation_nil_kernel T (puncture X.space b) (spectralForm T C X.space t)
  let P := nativeEvaluatedProjectors T C X.space t hsa
  obtain ⟨v, hv⟩ := localizedGermIsometryOfAgreeNear T Q hG G b
    (mem_neighborhood X b) A u hnear
  let v' : (parentForm Q.duality (Q.projection.toDualityFunctor.mapForm A)).Isometry
      (parentForm Q.duality (Q.projection.toDualityFunctor.mapForm A)) := ⟨v.iso, v.preserves⟩
  have hconj : u.inv ≫ P.projector E ≫ u.hom = P.projector F := by
    change u.inv ≫ nativeProjector T C X.space t E ≫ u.hom =
      nativeProjector T C X.space t F
    exact (congrArg (fun z => u.inv ≫ z) hcomm).trans (u.inv_hom_id_assoc _)
  have hc : M.measure φ hn P E = M.measure φ hn P F :=
    M.measure_conjugate_of_image_isometry φ hn P P u v' hv E F (congrArg φ hconj)
  change Q.equivalence.symm (nativeClassMap Q.duality (M.measure φ hn P E)) =
    Q.equivalence.symm (nativeClassMap Q.duality (M.measure φ hn P F))
  exact congrArg (fun z => Q.equivalence.symm (nativeClassMap Q.duality z)) hc

end
end Submission.Obl.hs304_concrete_character_measures
