-- Native pinned-family and integral-measure assembly by o166/x1193.
-- Generic evaluated-projector algebra is credited in the imported Evaluated helpers.
-- The cohomological cross criterion is the checked o166/x1210 result.
import Submission.Obl.hs304_concrete_character_measures.Evaluated
import Submission.Obl.hs304_concrete_character_measures.PinnedProjectorLaws
import Submission.Obl.hs304_concrete_character_measures.NativeCohomologyOrthogonality
import Submission.Obl.hs304_concrete_character_measures.TotalFormClass

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open Submission.Obl.hs304_concrete_character_measures.Evaluated
open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

local instance evaluatedMeasureDerived (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) :=
  derivedChoice Z
local instance evaluatedMeasureRational (Z : TopCat.{0}) : Linear ℚ (RealSheaf Z) :=
  realSheafRationalLinear Z
local instance evaluatedMeasureTest (Z : TopCat.{0}) : (testObjects Z).IsTriangulated :=
  testObjects_triangulated Z
local instance evaluatedMeasureLocal {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsTriangulated := L.triangulated

section Local

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
  (X : TestSpace) (t : C(C.Orbit, X.top))
  [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)]

/-- The actual pinned projectors need only be self-adjoint in the adjoint-stable nil quotient. -/
def EvaluatedNativeAdjoints : Prop :=
  ∀ E : Set (CommGroup.primaryComponent Circle p),
    nativeAdjointEvaluation T (puncture X (t C.infinity)) (spectralForm T C X t)
      ((parentForm (T.localTheory.duality (puncture X (t C.infinity)))
        (spectralForm T C X t)).adjoint (nativeProjector T C X t E)) =
    nativeAdjointEvaluation T (puncture X (t C.infinity)) (spectralForm T C X t)
      (nativeProjector T C X t E)

/-- One-sided orthogonality is required on every actual cohomology sheaf. -/
def CohomologicalNativeOrthogonality : Prop :=
  ∀ (E : Set (CommGroup.primaryComponent Circle p)) (q : ℤ),
    (DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
      ((localInclusion (T.localData (puncture X (t C.infinity)))).map
        (nativeProjector T C X t E ≫ (spectralForm T C X t).pairing.hom ≫
          (T.localTheory.duality (puncture X (t C.infinity))).map
            (𝟙 _ - nativeProjector T C X t E))) = 0

theorem evaluatedNativeAdjoints_of_cohomology_cross
    (h : CohomologicalNativeOrthogonality T C X t) : EvaluatedNativeAdjoints T C X t := by
  intro E
  exact nativeAdjointEvaluation_selfAdjoint_of_cohomology_cross T
    (puncture X (t C.infinity)) (spectralForm T C X t)
    (End.of (nativeProjector T C X t E)) (h E)

/-- Reuse the literal Boolean identities; no projector is replaced in this family. -/
def nativeEvaluatedProjectors (h : EvaluatedNativeAdjoints T C X t) :
    EvaluatedSpectralProjectors
      (parentForm (T.localTheory.duality (puncture X (t C.infinity))) (spectralForm T C X t))
      (nativeAdjointEvaluation T (puncture X (t C.infinity)) (spectralForm T C X t))
      (CommGroup.primaryComponent Circle p) where
  projector E := End.of (nativeProjector T C X t E)
  idempotent := PinnedProjectorLaws.idempotent T C X t
  evaluatedAdjoint := h
  empty := PinnedProjectorLaws.empty T C X t
  univ := PinnedProjectorLaws.univ T C X t
  union := PinnedProjectorLaws.union T C X t
  orthogonal := PinnedProjectorLaws.orthogonal T C X t

/-- Corrected integral values in the same actual punctured native Witt group. -/
def nativeEvaluatedMeasure (h : EvaluatedNativeAdjoints T C X t)
    (E : Set (CommGroup.primaryComponent Circle p)) :
    WittGroup (T.localTheory.duality (puncture X (t C.infinity))) :=
  evaluatedSharedWittMeasure _ _ _
    (nativeAdjointEvaluation_nil_kernel T (puncture X (t C.infinity)) (spectralForm T C X t))
    (nativeEvaluatedProjectors T C X t h) E

theorem nativeEvaluatedMeasure_empty (h : EvaluatedNativeAdjoints T C X t) :
    nativeEvaluatedMeasure T C X t h ∅ = 0 :=
  evaluatedSharedWittMeasure_empty _ _ _ _ _

theorem nativeEvaluatedMeasure_univ (h : EvaluatedNativeAdjoints T C X t) :
    nativeEvaluatedMeasure T C X t h Set.univ =
      2 • wittClass (T.localTheory.duality (puncture X (t C.infinity))) (spectralForm T C X t) :=
  evaluatedSharedWittMeasure_univ _ _ _ _ _

theorem nativeEvaluatedMeasure_union (h : EvaluatedNativeAdjoints T C X t)
    (E F : Set (CommGroup.primaryComponent Circle p)) (hEF : Disjoint E F) :
    nativeEvaluatedMeasure T C X t h (E ∪ F) =
      nativeEvaluatedMeasure T C X t h E + nativeEvaluatedMeasure T C X t h F :=
  evaluatedSharedWittMeasure_union _ _ _ _ _ E F hEF


end Local

section Compact

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (L : LocalizationSystem T)
  (C : Chart j p) (X : CompactTest) (t : C(C.Orbit, X.space.top))
  [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X.space t)]

variable [(supportIn T X.space (neighborhood X (t C.infinity))).IsTriangulated]

/-- Form corrected projector classes in the actual native Verdier quotient. -/
def nativeEvaluatedQuotientClass (h : EvaluatedNativeAdjoints T C X.space t)
    (E : Set (CommGroup.primaryComponent Circle p)) :
    WittGroup (L.atPoint X (t C.infinity)).duality :=
  nativeClassMap _ ((germProjectorTransport (L.atPoint X (t C.infinity))
    (L.pointGerms X (t C.infinity)) (t C.infinity) (mem_neighborhood X (t C.infinity))
    (totalForm T C X.space t)).measure
      (nativeAdjointEvaluation T (puncture X.space (t C.infinity)) (spectralForm T C X.space t))
      (nativeAdjointEvaluation_nil_kernel T (puncture X.space (t C.infinity))
        (spectralForm T C X.space t)) (nativeEvaluatedProjectors T C X.space t h) E)

/-- Invert the specified integral localization map, with no change of carrier. -/
def nativeEvaluatedLiftedClass (h : EvaluatedNativeAdjoints T C X.space t)
    (E : Set (CommGroup.primaryComponent Circle p)) : WittGroup (T.duality X.space) :=
  (L.atPoint X (t C.infinity)).equivalence.symm
    (nativeEvaluatedQuotientClass T L C X t h E)

theorem nativeEvaluatedQuotientClass_empty (h : EvaluatedNativeAdjoints T C X.space t) :
    nativeEvaluatedQuotientClass T L C X t h ∅ = 0 := by
  unfold nativeEvaluatedQuotientClass
  rw [ProjectorTransport.measure_empty, map_zero]

theorem nativeEvaluatedQuotientClass_univ (h : EvaluatedNativeAdjoints T C X.space t) :
    nativeEvaluatedQuotientClass T L C X t h Set.univ =
      2 • wittClass (L.atPoint X (t C.infinity)).duality
        ((L.atPoint X (t C.infinity)).projection.toDualityFunctor.mapForm (totalForm T C X.space t)) := by
  unfold nativeEvaluatedQuotientClass
  rw [ProjectorTransport.measure_univ, map_nsmul]
  exact congrArg (fun z => 2 • z) (nativeClassMap_formClass _ _)

theorem nativeEvaluatedQuotientClass_union (h : EvaluatedNativeAdjoints T C X.space t)
    (E F : Set (CommGroup.primaryComponent Circle p)) (hEF : Disjoint E F) :
    nativeEvaluatedQuotientClass T L C X t h (E ∪ F) =
      nativeEvaluatedQuotientClass T L C X t h E + nativeEvaluatedQuotientClass T L C X t h F := by
  unfold nativeEvaluatedQuotientClass
  rw [ProjectorTransport.measure_union _ _ _ _ E F hEF, map_add]

theorem nativeEvaluatedLiftedClass_empty (h : EvaluatedNativeAdjoints T C X.space t) :
    nativeEvaluatedLiftedClass T L C X t h ∅ = 0 := by
  rw [nativeEvaluatedLiftedClass, nativeEvaluatedQuotientClass_empty, map_zero]

theorem nativeEvaluatedLiftedClass_univ (h : EvaluatedNativeAdjoints T C X.space t) :
    nativeEvaluatedLiftedClass T L C X t h Set.univ =
      2 • wittClass (T.duality X.space) (totalForm T C X.space t) := by
  rw [nativeEvaluatedLiftedClass, nativeEvaluatedQuotientClass_univ, map_nsmul]
  have hq := (L.atPoint X (t C.infinity)).wittMap_class (totalForm T C X.space t)
  change (L.atPoint X (t C.infinity)).equivalence
    (wittClass (T.duality X.space) (totalForm T C X.space t)) = _ at hq
  rw [← hq, AddEquiv.symm_apply_apply]

theorem nativeEvaluatedLiftedClass_union (h : EvaluatedNativeAdjoints T C X.space t)
    (E F : Set (CommGroup.primaryComponent Circle p)) (hEF : Disjoint E F) :
    nativeEvaluatedLiftedClass T L C X t h (E ∪ F) =
      nativeEvaluatedLiftedClass T L C X t h E + nativeEvaluatedLiftedClass T L C X t h F := by
  unfold nativeEvaluatedLiftedClass
  rw [nativeEvaluatedQuotientClass_union T L C X t h E F hEF, map_add]

theorem nativeEvaluatedLiftedClass_additive (h : EvaluatedNativeAdjoints T C X.space t) :
    Submission.Lib.HS304CharacterLattice.IsFinitelyAdditive
      (nativeEvaluatedLiftedClass T L C X t h) :=
  ⟨nativeEvaluatedLiftedClass_empty T L C X t h,
    nativeEvaluatedLiftedClass_union T L C X t h⟩

end Compact


section Integral

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (L : LocalizationSystem T)
  (C : Chart j p) (X : CompactTest) (t : C(C.Orbit, X.space.top))
  [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X.space t)]

/-- The triangulation is supplied by L itself, so the integral measure needs no extra instance. -/
def nativeEvaluatedIntegralMeasure (h : EvaluatedNativeAdjoints T C X.space t)
    (E : Set (CommGroup.primaryComponent Circle p)) : WittGroup (T.duality X.space) := by
  letI := (L.atPoint X (t C.infinity)).supportTriangulated
  exact nativeEvaluatedLiftedClass T L C X t h E

theorem nativeEvaluatedIntegralMeasure_additive (h : EvaluatedNativeAdjoints T C X.space t) :
    Submission.Lib.HS304CharacterLattice.IsFinitelyAdditive
      (nativeEvaluatedIntegralMeasure T L C X t h) := by
  letI := (L.atPoint X (t C.infinity)).supportTriangulated
  exact nativeEvaluatedLiftedClass_additive T L C X t h

theorem nativeEvaluatedIntegralMeasure_univ (h : EvaluatedNativeAdjoints T C X.space t) :
    nativeEvaluatedIntegralMeasure T L C X t h Set.univ =
      2 • wittClass (T.duality X.space) (totalForm T C X.space t) := by
  letI := (L.atPoint X (t C.infinity)).supportTriangulated
  exact nativeEvaluatedLiftedClass_univ T L C X t h

theorem nativeEvaluatedIntegralMeasure_total_four (h : EvaluatedNativeAdjoints T C X.space t) :
    nativeEvaluatedIntegralMeasure T L C X t h Set.univ =
      4 • T.wittPush (TestSpace.sphere (2 * j + 3)) X.space (C.testMap X.space t)
        (sphereUnit T) := by
  rw [nativeEvaluatedIntegralMeasure_univ, totalForm_class, smul_smul]
  rfl

end Integral

end
end Submission.Obl.hs304_concrete_character_measures
