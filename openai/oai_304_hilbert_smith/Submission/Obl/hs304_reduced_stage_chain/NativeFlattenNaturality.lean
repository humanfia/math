import Submission.Obl.hs304_reduced_stage_chain.NativeFlatten
import Submission.Obl.hs304_reduced_stage_chain.SupportFlattenShift
import Submission.Obl.hs304_reduced_stage_chain.NativeNestedCoherence
import Submission.Obl.hs304_reduced_stage_chain.NativeSquareMaps
import Submission.Obl.hs304_reduced_stage_chain.PointLocalization

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304TranslatedDuality Submission.Lib.HS304CharacterLattice
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

local instance flattenNaturalityT2 (d : ℕ) : T2Space (TestSpace.sphere d).top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 _

local instance flattenNaturalityFurther {j : ℕ} (s : Bool)
    (W U : Set (TestSpace.sphere (2 * j + 3)).top) :
    (furtherNativeSupport (j := j) s W U).IsTriangulated :=
  furtherNativeSupportTriangulated _ _ _

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)
  (W U : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ)

/-- The comparison on the actual further-support categories. -/
def furtherNativeComparisonFunctor :=
  restrictedExactFunctor
    (furtherNativeSupport (j := j) true W U) (furtherNativeSupport (j := j) false W U)
    (nativeDuality T hT true W m) (furtherNativeSupport_dual T hT true W U m)
    (nativeDuality T hT false W m) (furtherNativeSupport_dual T hT false W U m)
    (supportedNativeFunctor T hT W m) (fun _ h => h)

/-- The ambient pairing square for the actual flattening functor. -/
def nativeSupportFlattenComparison (s : Bool) : DualityFunctor.CompatibleIso
    ((nativeSupportFlattenFunctor T hT s W U m).toDualityFunctor.comp
      (nativeInclusion T hT s (W ∩ U) m).toDualityFunctor)
    (composeExact
      (SupportDuality.restrictedExactInclusion (nativeDuality T hT s W m)
        (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m))
      (nativeInclusion T hT s W m)).toDualityFunctor :=
  flattenSupportComparison (degreeDuality T m (TestSpace.sphere (2 * j + 3)))
    (nativeProp (2 * j + 3) s W) (nativeProp (2 * j + 3) s (W ∩ U))
    (nativeProp_dual T hT s W m) (nativeProp_dual T hT s (W ∩ U) m)
    (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m)
    (fun A hA => ⟨A.property.1, compactSupportIn_inter A.property.2 hA⟩)

/-- Flattening the two further-support categories commutes with their
actual semialgebraic comparison. -/
def nativeSupportFlattenNaturality : DualityFunctor.CompatibleIso
    ((furtherNativeComparisonFunctor T hT W U m).toDualityFunctor.comp
      (nativeSupportFlattenFunctor T hT false W U m).toDualityFunctor)
    ((nativeSupportFlattenFunctor T hT true W U m).toDualityFunctor.comp
      (supportedNativeFunctor T hT (W ∩ U) m).toDualityFunctor) := by
  let D₁ := nativeDuality T hT true W m
  let D₂ := nativeDuality T hT false W m
  let P₁ := furtherNativeSupport (j := j) true W U
  let P₂ := furtherNativeSupport (j := j) false W U
  let hP₁ := furtherNativeSupport_dual T hT true W U m
  let hP₂ := furtherNativeSupport_dual T hT false W U m
  let I₁ := SupportDuality.restrictedExactInclusion D₁ P₁ hP₁
  let I₂ := SupportDuality.restrictedExactInclusion D₂ P₂ hP₂
  let K₂ := nativeInclusion T hT false W m
  let J₂ := nativeInclusion T hT false (W ∩ U) m
  let F := supportedNativeFunctor T hT W m
  let Fr := (furtherNativeComparisonFunctor T hT W U m).toDualityFunctor
  let A := (nativeSupportFlattenFunctor T hT true W U m).toDualityFunctor
  let B := (nativeSupportFlattenFunctor T hT false W U m).toDualityFunctor
  let G := (supportedNativeFunctor T hT (W ∩ U) m).toDualityFunctor
  let c₁ := comparisonAssociator Fr B J₂.toDualityFunctor
  let c₂ := comparisonPrecompose Fr (nativeSupportFlattenComparison T hT W U m false)
  let c₃ := comparisonSymm (comparisonAssociator Fr I₂.toDualityFunctor K₂.toDualityFunctor)
  let c₄ := comparisonPostcompose
    (restrictedExactFunctorComparison P₁ P₂ D₁ hP₁ D₂ hP₂ F (fun _ h => h)) K₂.toDualityFunctor
  let c₅ := comparisonAssociator I₁.toDualityFunctor F.toDualityFunctor K₂.toDualityFunctor
  let c₆ := comparisonPrecompose I₁.toDualityFunctor
    (nativeNestedComparison T hT
      (nativeProp_mono (sphereObjects_true_le_false _) (Set.Subset.refl W)) m)
  let c₇ := comparisonSymm (nativeSupportFlattenComparison T hT W U m true)
  let c₈ := comparisonPrecompose A (comparisonSymm
    (nativeNestedComparison T hT
      (nativeProp_mono (sphereObjects_true_le_false _) (Set.Subset.refl (W ∩ U))) m))
  let c₉ := comparisonSymm (comparisonAssociator A G J₂.toDualityFunctor)
  exact cancelComparison J₂.toDualityFunctor (nativeProp (2 * j + 3) false (W ∩ U)).fullyFaithfulι
    (comparisonTrans c₁ (comparisonTrans c₂ (comparisonTrans c₃ (comparisonTrans c₄
      (comparisonTrans c₅ (comparisonTrans c₆ (comparisonTrans c₇ (comparisonTrans c₈ c₉))))))))

/-- The neighboring flattening functor, followed by the prescribed next
native degree, retains its full ambient pairing comparison. -/
def nativeSupportNeighborFlattenFunctor (s : Bool) :=
  composeExact
    (neighborFunctor
      (Verdier.coverRestricted_isExact (nativeDuality T hT s W m)
        (nativeDuality_exact T hT s W m) (furtherNativeSupport (j := j) s W U)
        (furtherNativeSupport_dual T hT s W U m))
      (nativeDuality_exact T hT s (W ∩ U) m) (nativeSupportFlattenFunctor T hT s W U m))
    (nativeNeighborFunctor T hT s (W ∩ U) m)

/-- Its comparison with the original nested ambient inclusion after
neighboring uses the selected shift structures of the flattening square. -/
def nativeSupportNeighborFlattenComparison (s : Bool) : DualityFunctor.CompatibleIso
    ((nativeSupportNeighborFlattenFunctor T hT W U m s).toDualityFunctor.comp
      (nativeInclusion T hT s (W ∩ U) (m + 1)).toDualityFunctor)
    (neighborFunctor
      (Verdier.coverRestricted_isExact (nativeDuality T hT s W m)
        (nativeDuality_exact T hT s W m) (furtherNativeSupport (j := j) s W U)
        (furtherNativeSupport_dual T hT s W U m))
      (degreeDuality_exact T m _)
      (composeExact
        (SupportDuality.restrictedExactInclusion (nativeDuality T hT s W m)
          (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m))
        (nativeInclusion T hT s W m))).toDualityFunctor := by
  let D := degreeDuality T m (TestSpace.sphere (2 * j + 3))
  let hD := degreeDuality_exact T m (TestSpace.sphere (2 * j + 3))
  let hR := nativeDuality_exact T hT s (W ∩ U) m
  let hP := Verdier.coverRestricted_isExact (nativeDuality T hT s W m)
    (nativeDuality_exact T hT s W m) (furtherNativeSupport (j := j) s W U)
    (furtherNativeSupport_dual T hT s W U m)
  let F := nativeSupportFlattenFunctor T hT s W U m
  let J := nativeInclusion T hT s (W ∩ U) m
  let I := SupportDuality.restrictedExactInclusion (nativeDuality T hT s W m)
    (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m)
  let K := nativeInclusion T hT s W m
  let nf := (neighborFunctor hP hR F).toDualityFunctor
  let nb := (nativeNeighborFunctor T hT s (W ∩ U) m).toDualityFunctor
  let Jn := (nativeInclusion T hT s (W ∩ U) (m + 1)).toDualityFunctor
  let c₁ := comparisonAssociator nf nb Jn
  let c₂ := comparisonPrecompose nf (nativeNeighborComparison T hT s (W ∩ U) m)
  let c₃ := neighborCompositeIso hP hR hD F J
  have hc :
      letI : (F.toDualityFunctor.comp J.toDualityFunctor).functor.CommShift ℤ :=
        (composeExact F J).commShift
      letI := (composeExact I K).commShift
      NatTrans.CommShift (nativeSupportFlattenComparison T hT W U m s).iso.hom ℤ :=
    flattenSupportComparison_shift D
      (nativeProp (2 * j + 3) s W) (nativeProp (2 * j + 3) s (W ∩ U))
      (nativeProp_dual T hT s W m) (nativeProp_dual T hT s (W ∩ U) m)
      (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m)
      (fun A hA => ⟨A.property.1, compactSupportIn_inter A.property.2 hA⟩)
  let c₄ := neighborCompatibleIso hP hD (composeExact F J) (composeExact I K)
    (nativeSupportFlattenComparison T hT W U m s) hc
  exact comparisonTrans c₁ (comparisonTrans c₂ (comparisonTrans c₃ c₄))

/-- The full neighboring flattening square retains the actual comparison
functors and their prescribed pairings. -/
def nativeSupportNeighborFlattenNaturality : DualityFunctor.CompatibleIso
    ((neighborFunctor
      (Verdier.coverRestricted_isExact (nativeDuality T hT true W m)
        (nativeDuality_exact T hT true W m) (furtherNativeSupport (j := j) true W U)
        (furtherNativeSupport_dual T hT true W U m))
      (Verdier.coverRestricted_isExact (nativeDuality T hT false W m)
        (nativeDuality_exact T hT false W m) (furtherNativeSupport (j := j) false W U)
        (furtherNativeSupport_dual T hT false W U m))
      (furtherNativeComparisonFunctor T hT W U m)).toDualityFunctor.comp
        (nativeSupportNeighborFlattenFunctor T hT W U m false).toDualityFunctor)
    ((nativeSupportNeighborFlattenFunctor T hT W U m true).toDualityFunctor.comp
      (supportedNativeFunctor T hT (W ∩ U) (m + 1)).toDualityFunctor) := by
  let D₁ := nativeDuality T hT true W m
  let D₂ := nativeDuality T hT false W m
  let hD₁ := nativeDuality_exact T hT true W m
  let hD₂ := nativeDuality_exact T hT false W m
  let hD := degreeDuality_exact T m (TestSpace.sphere (2 * j + 3))
  let P₁ := furtherNativeSupport (j := j) true W U
  let P₂ := furtherNativeSupport (j := j) false W U
  let hP₁ := furtherNativeSupport_dual T hT true W U m
  let hP₂ := furtherNativeSupport_dual T hT false W U m
  let hR₁ := Verdier.coverRestricted_isExact D₁ hD₁ P₁ hP₁
  let hR₂ := Verdier.coverRestricted_isExact D₂ hD₂ P₂ hP₂
  let I₁ := SupportDuality.restrictedExactInclusion D₁ P₁ hP₁
  let I₂ := SupportDuality.restrictedExactInclusion D₂ P₂ hP₂
  let K₁ := nativeInclusion T hT true W m
  let K₂ := nativeInclusion T hT false W m
  let J₂ := nativeInclusion T hT false (W ∩ U) (m + 1)
  let F := supportedNativeFunctor T hT W m
  let Fr := furtherNativeComparisonFunctor T hT W U m
  let nf := (neighborFunctor hR₁ hR₂ Fr).toDualityFunctor
  let ni₁ := (neighborFunctor hR₁ hD₁ I₁).toDualityFunctor
  let ni₂ := (neighborFunctor hR₂ hD₂ I₂).toDualityFunctor
  let nk₂ := (neighborFunctor hD₂ hD K₂).toDualityFunctor
  let nf₀ := (neighborFunctor hD₁ hD₂ F).toDualityFunctor
  let A := (nativeSupportNeighborFlattenFunctor T hT W U m true).toDualityFunctor
  let B := (nativeSupportNeighborFlattenFunctor T hT W U m false).toDualityFunctor
  let G := (supportedNativeFunctor T hT (W ∩ U) (m + 1)).toDualityFunctor
  let cr := neighborCompatibleIso hR₁ hD₂ (composeExact Fr I₂) (composeExact I₁ F)
    (restrictedExactFunctorComparison P₁ P₂ D₁ hP₁ D₂ hP₂ F (fun _ h => h))
    (restrictedExactFunctorComparison_shift P₁ P₂ D₁ hP₁ D₂ hP₂ F (fun _ h => h))
  let cr' := comparisonTrans (neighborCompositeIso hR₁ hR₂ hD₂ Fr I₂)
    (comparisonTrans cr (comparisonSymm (neighborCompositeIso hR₁ hD₁ hD₂ I₁ F)))
  let cf := neighborCompatibleIso hD₁ hD (composeExact F K₂) K₁
    (nativeNestedComparison T hT
      (nativeProp_mono (sphereObjects_true_le_false _) (Set.Subset.refl W)) m)
    (nativeNestedComparison_shift T hT
      (nativeProp_mono (sphereObjects_true_le_false _) (Set.Subset.refl W)) m)
  let cf' := comparisonTrans (neighborCompositeIso hD₁ hD₂ hD F K₂) cf
  let c₁ := comparisonAssociator nf B J₂.toDualityFunctor
  let c₂ := comparisonPrecompose nf (nativeSupportNeighborFlattenComparison T hT W U m false)
  let c₃ := comparisonPrecompose nf (comparisonSymm (neighborCompositeIso hR₂ hD₂ hD I₂ K₂))
  let c₄ := comparisonSymm (comparisonAssociator nf ni₂ nk₂)
  let c₅ := comparisonPostcompose cr' nk₂
  let c₆ := comparisonAssociator ni₁ nf₀ nk₂
  let c₇ := comparisonPrecompose ni₁ cf'
  let c₈ := neighborCompositeIso hR₁ hD₁ hD I₁ K₁
  let c₉ := comparisonSymm (nativeSupportNeighborFlattenComparison T hT W U m true)
  let c₁₀ := comparisonPrecompose A (comparisonSymm
    (nativeNestedComparison T hT
      (nativeProp_mono (sphereObjects_true_le_false _) (Set.Subset.refl (W ∩ U))) (m + 1)))
  let c₁₁ := comparisonSymm (comparisonAssociator A G J₂.toDualityFunctor)
  exact cancelComparison J₂.toDualityFunctor (nativeProp (2 * j + 3) false (W ∩ U)).fullyFaithfulι
    (comparisonTrans c₁ (comparisonTrans c₂ (comparisonTrans c₃ (comparisonTrans c₄
      (comparisonTrans c₅ (comparisonTrans c₆ (comparisonTrans c₇ (comparisonTrans c₈
        (comparisonTrans c₉ (comparisonTrans c₁₀ c₁₁))))))))))

/-- The ordinary flattening equivalences identify the actual comparison
on the nested supports with the direct intersection comparison. -/
def nativeSupportFlattenComparisonEquiv :
    ComparisonEquiv (nativeComparison (furtherNativeComparisonFunctor T hT W U m))
      (supportedNativeComparison T hT (W ∩ U) m) where
  sourceEquiv := nativeSupportFlattenWittEquivalence T hT true W U m
  targetEquiv := nativeSupportFlattenWittEquivalence T hT false W U m
  comm x := (nativeMap_commutingSquare
    (Verdier.coverRestricted_isExact _ (nativeDuality_exact T hT true W m) _
      (furtherNativeSupport_dual T hT true W U m))
    (Verdier.coverRestricted_isExact _ (nativeDuality_exact T hT false W m) _
      (furtherNativeSupport_dual T hT false W U m))
    (nativeDuality_exact T hT true (W ∩ U) m)
    (nativeDuality_exact T hT false (W ∩ U) m)
    (furtherNativeComparisonFunctor T hT W U m)
    (nativeSupportFlattenFunctor T hT false W U m)
    (nativeSupportFlattenFunctor T hT true W U m)
    (supportedNativeFunctor T hT (W ∩ U) m)
    (nativeSupportFlattenNaturality T hT W U m) x).symm

/-- Integral comparison transport for the actual localization-boundary
duality, using the original flattening equivalences in prescribed degree `m+1`. -/
def nativeSupportNeighborFlattenComparisonEquiv :
    ComparisonEquiv
      (nativeComparison (neighborFunctor
        (Verdier.coverRestricted_isExact (nativeDuality T hT true W m)
          (nativeDuality_exact T hT true W m) (furtherNativeSupport (j := j) true W U)
          (furtherNativeSupport_dual T hT true W U m))
        (Verdier.coverRestricted_isExact (nativeDuality T hT false W m)
          (nativeDuality_exact T hT false W m) (furtherNativeSupport (j := j) false W U)
          (furtherNativeSupport_dual T hT false W U m))
        (furtherNativeComparisonFunctor T hT W U m)))
      (supportedNativeComparison T hT (W ∩ U) (m + 1)) where
  sourceEquiv := nativeSupportNeighborFlattenWittEquivalence T hT true W U m
  targetEquiv := nativeSupportNeighborFlattenWittEquivalence T hT false W U m
  comm x := by
    let hR₁ := Verdier.coverRestricted_isExact (nativeDuality T hT true W m)
      (nativeDuality_exact T hT true W m) (furtherNativeSupport (j := j) true W U)
      (furtherNativeSupport_dual T hT true W U m)
    let hR₂ := Verdier.coverRestricted_isExact (nativeDuality T hT false W m)
      (nativeDuality_exact T hT false W m) (furtherNativeSupport (j := j) false W U)
      (furtherNativeSupport_dual T hT false W U m)
    let hA := neighborDuality_exact _ hR₁
    let hB := neighborDuality_exact _ hR₂
    let hC := nativeDuality_exact T hT true (W ∩ U) (m + 1)
    let hE := nativeDuality_exact T hT false (W ∩ U) (m + 1)
    let nf := neighborFunctor hR₁ hR₂ (furtherNativeComparisonFunctor T hT W U m)
    let F₁ := neighborFunctor hR₁ (nativeDuality_exact T hT true (W ∩ U) m)
      (nativeSupportFlattenFunctor T hT true W U m)
    let F₂ := neighborFunctor hR₂ (nativeDuality_exact T hT false (W ∩ U) m)
      (nativeSupportFlattenFunctor T hT false W U m)
    let G₁ := nativeNeighborFunctor T hT true (W ∩ U) m
    let G₂ := nativeNeighborFunctor T hT false (W ∩ U) m
    let A := nativeSupportNeighborFlattenFunctor T hT W U m true
    let B := nativeSupportNeighborFlattenFunctor T hT W U m false
    let G := supportedNativeFunctor T hT (W ∩ U) (m + 1)
    have h₁ := nativeMap_composition hA
      (neighborDuality_exact _ (nativeDuality_exact T hT true (W ∩ U) m)) hC F₁ G₁ A
      { iso := Iso.refl _, coherent := by intro X; simp [A, nativeSupportNeighborFlattenFunctor,
          F₁, G₁, composeExact, DualityFunctor.comp] }
    have h₂ := nativeMap_composition hB
      (neighborDuality_exact _ (nativeDuality_exact T hT false (W ∩ U) m)) hE F₂ G₂ B
      { iso := Iso.refl _, coherent := by intro X; simp [B, nativeSupportNeighborFlattenFunctor,
          F₂, G₂, composeExact, DualityFunctor.comp] }
    have hc := nativeMap_commutingSquare hA hB hC hE nf B A G
      (nativeSupportNeighborFlattenNaturality T hT W U m) x
    change nativeMapWittGroup G (nativeMapWittGroup G₁ (nativeMapWittGroup F₁ x)) =
      nativeMapWittGroup G₂ (nativeMapWittGroup F₂ (nativeMapWittGroup nf x))
    exact (congrArg (nativeMapWittGroup G) (DFunLike.congr_fun h₁ x).symm).trans
      (hc.symm.trans (DFunLike.congr_fun h₂ (nativeMapWittGroup nf x)))

end
end Submission.Obl.hs304_reduced_stage_chain
