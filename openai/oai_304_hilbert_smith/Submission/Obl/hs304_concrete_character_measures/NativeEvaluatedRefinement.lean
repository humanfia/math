-- The exact binary-family bridge follows internal LOT o004/x1206,
-- c96456a9, GermMeasureRefinement.lean; here the actual native adjoint-stable
-- evaluation is used, instead of that source's ordinary cohomology evaluation.
import Submission.Obl.hs304_concrete_character_measures.NativeEvaluatedMeasure
import Submission.Obl.hs304_concrete_character_measures.Evaluated.GermBinaryClass
import Submission.Lib.HS304CharacterRefinement.NeighborhoodIndependence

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

local instance nativeMeasureRefinementDerived (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance nativeMeasureRefinementTests (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance nativeMeasureRefinementLocal {Z : TestSpace} (M : LocalCategoryData Z) :
    M.objects.IsTriangulated := M.triangulated
local instance nativeMeasureRefinementElementary {B : Type*} [Category* B] [Preadditive B]
    [HasShift B ℤ] [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
    (D : Submission.Lib.HS304SheafWitt.Duality B) : (elementaryDuality D).functor.Additive := D.additive

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
  (X : TestSpace) (t : C(C.Orbit, X.top))
  [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)]

/-- Each corrected subset projector separately gives an exact binary family. -/
def nativeCorrectedBinaryProjectors (hsa : EvaluatedNativeAdjoints T C X t)
    (E : Set (CommGroup.primaryComponent Circle p)) :
    Submission.Lib.HS304CategoricalForms.SpectralProjectors
      (elementaryForm (T.localTheory.duality (puncture X (t C.infinity)))
        (spectralForm T C X t)) Bool := by
  let P := nativeEvaluatedProjectors T C X t hsa
  let φ := nativeAdjointEvaluation T (puncture X (t C.infinity)) (spectralForm T C X t)
  let hn := nativeAdjointEvaluation_nil_kernel T (puncture X (t C.infinity)) (spectralForm T C X t)
  let A := parentForm (T.localTheory.duality (puncture X (t C.infinity))) (spectralForm T C X t)
  have hq := correctedProjector_spec_of_nilpotent_ker A φ hn
    (P.projector E) (P.idempotent E) (P.evaluatedAdjoint E)
  exact binarySpectralProjectors A (correctedProjector A (P.projector E)) hq.1 hq.2.1

section Compact

variable (L : LocalizationSystem T) (Y : CompactTest) (u : C(C.Orbit, Y.space.top))
  [IsIso (C.kappa T Y.space u)] (hsa : EvaluatedNativeAdjoints T C Y.space u)

/-- The corrected integral measure is the exact binary-projector class at its chosen neighborhood. -/
theorem nativeEvaluatedIntegralMeasure_eq_binary (E : Set (CommGroup.primaryComponent Circle p)) :
    nativeEvaluatedIntegralMeasure T L C Y u hsa E =
      Submission.Lib.HS304CharacterRefinement.neighborhoodProjectorClass T L Y (u C.infinity)
        (totalForm T C Y.space u) (nativeCorrectedBinaryProjectors T C Y.space u hsa E)
        {false} (neighborhood Y (u C.infinity)) (mem_neighborhood Y (u C.infinity))
          (neighborhood_contractible Y (u C.infinity)) := by
  let Q := L.atPoint Y (u C.infinity)
  letI := Q.supportTriangulated
  let G := L.pointGerms Y (u C.infinity)
  change Q.equivalence.symm (nativeEvaluatedQuotientClass T L C Y u hsa E) =
    Q.equivalence.symm (nativeProjectorClass Q.duality
      (Q.projection.toDualityFunctor.mapForm (totalForm T C Y.space u))
      (G.mapProjectors Q (u C.infinity) (mem_neighborhood Y (u C.infinity))
        (totalForm T C Y.space u) (nativeCorrectedBinaryProjectors T C Y.space u hsa E)) {false})
  apply congrArg Q.equivalence.symm
  let P := nativeEvaluatedProjectors T C Y.space u hsa
  let φ := nativeAdjointEvaluation T (puncture Y.space (u C.infinity)) (spectralForm T C Y.space u)
  let hn := nativeAdjointEvaluation_nil_kernel T (puncture Y.space (u C.infinity)) (spectralForm T C Y.space u)
  let A := parentForm (T.localTheory.duality (puncture Y.space (u C.infinity)))
    (spectralForm T C Y.space u)
  have hq := correctedProjector_spec_of_nilpotent_ker A φ hn
    (P.projector E) (P.idempotent E) (P.evaluatedAdjoint E)
  exact germMapClass_eq_binary Q G (u C.infinity) (mem_neighborhood Y (u C.infinity))
    (totalForm T C Y.space u) (correctedProjector A (P.projector E)) hq.1 hq.2.1

/-- Compute the same corrected integral value using any contractible neighborhood. -/
theorem nativeEvaluatedIntegralMeasure_eq_neighborhoodProjectorClass
    (E : Set (CommGroup.primaryComponent Circle p)) (U : Opens Y.space.top)
    (hb : u C.infinity ∈ U) (hc : ContractibleSpace U) :
    nativeEvaluatedIntegralMeasure T L C Y u hsa E =
      Submission.Lib.HS304CharacterRefinement.neighborhoodProjectorClass T L Y (u C.infinity)
        (totalForm T C Y.space u) (nativeCorrectedBinaryProjectors T C Y.space u hsa E)
        {false} U hb hc :=
  (nativeEvaluatedIntegralMeasure_eq_binary T C L Y u hsa E).trans
    (Submission.Lib.HS304CharacterRefinement.neighborhoodProjectorClass_independent
      T L Y (u C.infinity) (totalForm T C Y.space u)
      (nativeCorrectedBinaryProjectors T C Y.space u hsa E) {false}
      (neighborhood Y (u C.infinity)) U (mem_neighborhood Y (u C.infinity))
      (neighborhood_contractible Y (u C.infinity)) hb hc)

end Compact
end
end Submission.Obl.hs304_concrete_character_measures
