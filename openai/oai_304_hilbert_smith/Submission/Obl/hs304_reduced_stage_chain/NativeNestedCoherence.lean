import Submission.Obl.hs304_reduced_stage_chain.NativeNeighbor
import Submission.Obl.hs304_reduced_stage_chain.WittMaps

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)
  {s s' : Bool} {W W' : Set (TestSpace.sphere (2 * j + 3)).top}
  (h : nativeProp (2 * j + 3) s W ≤ nativeProp (2 * j + 3) s' W') (m : ℕ)

/-- The nested native inclusion retains the specified ambient pairing map. -/
def nativeNestedComparison : DualityFunctor.CompatibleIso
    ((nativeNested T hT h m).toDualityFunctor.comp
      (nativeInclusion T hT s' W' m).toDualityFunctor)
    (nativeInclusion T hT s W m).toDualityFunctor :=
  reflectDualityFunctorComparison
    (nativeInclusion T hT s' W' m).toDualityFunctor
    (nativeProp (2 * j + 3) s' W').fullyFaithfulι
    ((nativeProp (2 * j + 3) s' W').lift (nativeProp (2 * j + 3) s W).ι
      (fun A => h _ A.property))
    (nativeInclusion T hT s W m).toDualityFunctor
    ((nativeProp (2 * j + 3) s' W').liftCompιIso _ _)

/-- Its ambient square commutes with the selected shift structures. -/
theorem nativeNestedComparison_shift :
    let F := nativeNested T hT h m
    let J := nativeInclusion T hT s' W' m
    let I := nativeInclusion T hT s W m
    letI : (F.toDualityFunctor.comp J.toDualityFunctor).functor.CommShift ℤ :=
      (composeExact F J).commShift
    letI := I.commShift
    NatTrans.CommShift (nativeNestedComparison T hT h m).iso.hom ℤ := by
  let F := nativeNested T hT h m
  let J := nativeInclusion T hT s' W' m
  let I := nativeInclusion T hT s W m
  let a := (nativeProp (2 * j + 3) s' W').liftCompιIso
    (nativeProp (2 * j + 3) s W).ι (fun A => h _ A.property)
  letI := J.commShift
  letI := I.commShift
  letI := F.commShift
  exact Functor.CommShift.ofComp_compatibility a ℤ

/-- Reindexing the neighboring native duality is natural for every actual
nested inclusion, including the semialgebraic comparison. -/
def nativeNeighborNestedNaturality : DualityFunctor.CompatibleIso
    ((neighborFunctor (nativeDuality_exact T hT s W m)
      (nativeDuality_exact T hT s' W' m) (nativeNested T hT h m)).toDualityFunctor.comp
        (nativeNeighborFunctor T hT s' W' m).toDualityFunctor)
    ((nativeNeighborFunctor T hT s W m).toDualityFunctor.comp
      (nativeNested T hT h (m + 1)).toDualityFunctor) := by
  let I := nativeInclusion T hT s W m
  let J := nativeInclusion T hT s' W' m
  let Jn := nativeInclusion T hT s' W' (m + 1)
  let F := nativeNested T hT h m
  let Fn := nativeNested T hT h (m + 1)
  let hD := degreeDuality_exact T m (TestSpace.sphere (2 * j + 3))
  let hP := nativeDuality_exact T hT s W m
  let hQ := nativeDuality_exact T hT s' W' m
  let nf := (neighborFunctor hP hQ F).toDualityFunctor
  let bp := (nativeNeighborFunctor T hT s W m).toDualityFunctor
  let bq := (nativeNeighborFunctor T hT s' W' m).toDualityFunctor
  let c₁ := comparisonAssociator nf bq Jn.toDualityFunctor
  let c₂ := comparisonPrecompose nf (nativeNeighborComparison T hT s' W' m)
  let c₃ := neighborCompositeIso hP hQ hD F J
  let c₄ := neighborCompatibleIso hP hD (composeExact F J) I
    (nativeNestedComparison T hT h m) (nativeNestedComparison_shift T hT h m)
  let c₅ := comparisonSymm (nativeNeighborComparison T hT s W m)
  let c₆ := comparisonPrecompose bp (comparisonSymm (nativeNestedComparison T hT h (m + 1)))
  let c₇ := comparisonSymm (comparisonAssociator bp Fn.toDualityFunctor Jn.toDualityFunctor)
  exact cancelComparison Jn.toDualityFunctor (nativeProp (2 * j + 3) s' W').fullyFaithfulι
    (comparisonTrans c₁ (comparisonTrans c₂ (comparisonTrans c₃
      (comparisonTrans c₄ (comparisonTrans c₅ (comparisonTrans c₆ c₇))))))

end
end Submission.Obl.hs304_reduced_stage_chain
