import Submission.Obl.hs304_reduced_stage_chain.NativeSupportRows
import Submission.Obl.hs304_reduced_stage_chain.QuotientSquare
import Submission.Obl.hs304_reduced_stage_chain.DirectCofinality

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
open Submission.Lib.HS304CharacterLattice
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)

/-- The two direct native inclusions of an open support commute with the
actual semialgebraic comparison, including the ambient pairing maps. -/
def nativeNestedComparisonSquare {V W : Set (TestSpace.sphere (2 * j + 3)).top}
    (hVW : V ⊆ W) (m : ℕ) : DualityFunctor.CompatibleIso
    ((nativeNested T hT (nativeProp_mono (s := true) le_rfl hVW) m).toDualityFunctor.comp
      (supportedNativeFunctor T hT W m).toDualityFunctor)
    ((supportedNativeFunctor T hT V m).toDualityFunctor.comp
      (nativeNested T hT (nativeProp_mono (s := false) le_rfl hVW) m).toDualityFunctor) := by
  let A := (nativeNested T hT (nativeProp_mono (s := true) le_rfl hVW) m).toDualityFunctor
  let B := (nativeNested T hT (nativeProp_mono (s := false) le_rfl hVW) m).toDualityFunctor
  let F := (supportedNativeFunctor T hT V m).toDualityFunctor
  let G := (supportedNativeFunctor T hT W m).toDualityFunctor
  let J := nativeInclusion T hT false W m
  let c₁ := comparisonAssociator A G J.toDualityFunctor
  let c₂ := comparisonPrecompose A (nativeNestedComparison T hT
    (nativeProp_mono (sphereObjects_true_le_false _) (Set.Subset.refl W)) m)
  let c₃ := nativeNestedComparison T hT (nativeProp_mono (s := true) le_rfl hVW) m
  let c₄ := comparisonSymm (nativeNestedComparison T hT
    (nativeProp_mono (sphereObjects_true_le_false _) (Set.Subset.refl V)) m)
  let c₅ := comparisonPrecompose F (comparisonSymm
    (nativeNestedComparison T hT (nativeProp_mono (s := false) le_rfl hVW) m))
  let c₆ := comparisonSymm (comparisonAssociator F B J.toDualityFunctor)
  exact cancelComparison J.toDualityFunctor (nativeProp (2 * j + 3) false W).fullyFaithfulι
    (comparisonTrans c₁ (comparisonTrans c₂ (comparisonTrans c₃
      (comparisonTrans c₄ (comparisonTrans c₅ c₆)))))

/-- The fixed direct support inclusion used by the cover quotient map. -/
def nativeSupportIntersectionInclusion (s : Bool)
    (W V : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ) :
    ExactDualityFunctor (nativeDuality T hT s (W ∩ V) m) (nativeDuality T hT s W m) :=
  nativeNested T hT
    (nativeProp_mono (s := s) (s' := s) (W := W ∩ V) (W' := W) le_rfl Set.inter_subset_left) m

/-- The actual cover quotient map with the direct intersection support
as source category, rather than a duplicated support wrapper. -/
def directNativeCoverFunctor (W U V : Set (TestSpace.sphere (2 * j + 3)).top)
    (m : ℕ) (s : Bool) :=
  Verdier.nativeQuotientMap
    (furtherNativeSupport (j := j) s (W ∩ V) U) (furtherNativeSupport (j := j) s W U)
    (nativeDuality T hT s (W ∩ V) m) (nativeDuality_exact T hT s (W ∩ V) m)
    (furtherNativeSupport_dual T hT s (W ∩ V) U m)
    (nativeDuality T hT s W m) (nativeDuality_exact T hT s W m)
    (furtherNativeSupport_dual T hT s W U m)
    (nativeSupportIntersectionInclusion T hT s W V m)
    (fun _ h => h)

/-- Frozen cofinality applies to these direct quotient models because
flattening the `V` wrapper is an actual exact equivalence preserving the
support killed by localization. -/
theorem directNativeCoverCofinality (cofinality : NativeOpenCoverCofinality)
    (U V W : TopologicalSpace.Opens (TestSpace.sphere (2 * j + 3)).top)
    (hcover : U ⊔ V = W) (m : ℕ) (s : Bool) :
    let G := directNativeCoverFunctor T hT W U V m s
    G.functor.Full ∧ G.functor.Faithful ∧
      ∀ Y, ∃ X, Nonempty (Retract Y (G.functor.obj X)) := by
  let W₀ : Set (TestSpace.sphere (2 * j + 3)).top := W
  let U₀ : Set (TestSpace.sphere (2 * j + 3)).top := U
  let V₀ : Set (TestSpace.sphere (2 * j + 3)).top := V
  let F := nativeSupportFlattenFunctor T hT s W₀ V₀ m
  haveI : F.functor.IsEquivalence := nativeSupportFlatten_isEquivalence T hT s W₀ V₀ m
  exact coverCofinal_direct_model
    (nativeDuality T hT s W₀ m) (nativeDuality_exact T hT s W₀ m)
    (nativeDuality T hT s (W₀ ∩ V₀) m) (nativeDuality_exact T hT s (W₀ ∩ V₀) m)
    (furtherNativeSupport (j := j) s W₀ U₀) (furtherNativeSupport (j := j) s W₀ V₀)
    (furtherNativeSupport (j := j) s (W₀ ∩ V₀) U₀)
    (furtherNativeSupport_dual T hT s W₀ U₀ m)
    (furtherNativeSupport_dual T hT s W₀ V₀ m)
    (furtherNativeSupport_dual T hT s (W₀ ∩ V₀) U₀ m)
    F (nativeSupportIntersectionInclusion T hT s W₀ V₀ m) (fun _ h => h)
    (sphereCoreCoverCofinal cofinality (2 * j + 3) s U V W hcover) rfl
    (nativeSupportFlattenInclusionComparison T hT s W₀ V₀ m)

/-- The dense square on direct supported quotient presentations. -/
def directNativeCoverDenseSquare (cofinality : NativeOpenCoverCofinality) (doubling : DenseDoubling)
    (U V W : TopologicalSpace.Opens (TestSpace.sphere (2 * j + 3)).top)
    (hcover : U ⊔ V = W) (m : ℕ) :
    DenseSquare
      (nativeComparison (nativeSupportQuotientComparison T hT ((W : Set _) ∩ V) U m))
      (nativeComparison (nativeSupportQuotientComparison T hT W U m)) := by
  let hVW : (W : Set (TestSpace.sphere (2 * j + 3)).top) ∩
      (V : Set (TestSpace.sphere (2 * j + 3)).top) ⊆
      (W : Set (TestSpace.sphere (2 * j + 3)).top) := Set.inter_subset_left
  let W₀ : Set (TestSpace.sphere (2 * j + 3)).top := W
  let V₀ : Set (TestSpace.sphere (2 * j + 3)).top := V
  let U₀ : Set (TestSpace.sphere (2 * j + 3)).top := U
  let A := nativeSupportIntersectionInclusion T hT true W₀ V₀ m
  let B := nativeSupportIntersectionInclusion T hT false W₀ V₀ m
  let F := supportedNativeFunctor T hT (W₀ ∩ V₀) m
  let G := supportedNativeFunctor T hT W₀ m
  let diag := composeExact A G
  let c := comparisonSymm (nativeNestedComparisonSquare T hT hVW m)
  exact nativeQuotientDenseSquare
    (furtherNativeSupport (j := j) true (W₀ ∩ V₀) U₀)
    (furtherNativeSupport (j := j) false (W₀ ∩ V₀) U₀)
    (furtherNativeSupport (j := j) true W₀ U₀)
    (furtherNativeSupport (j := j) false W₀ U₀)
    (nativeDuality T hT true (W₀ ∩ V₀) m) (nativeDuality_exact T hT true (W₀ ∩ V₀) m)
    (furtherNativeSupport_dual T hT true (W₀ ∩ V₀) U₀ m)
    (nativeDuality T hT false (W₀ ∩ V₀) m) (nativeDuality_exact T hT false (W₀ ∩ V₀) m)
    (furtherNativeSupport_dual T hT false (W₀ ∩ V₀) U₀ m)
    (nativeDuality T hT true W₀ m) (nativeDuality_exact T hT true W₀ m)
    (furtherNativeSupport_dual T hT true W₀ U₀ m)
    (nativeDuality T hT false W₀ m) (nativeDuality_exact T hT false W₀ m)
    (furtherNativeSupport_dual T hT false W₀ U₀ m)
    F G A B diag (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    doubling
    { iso := Iso.refl _, coherent := by intro X; simp [diag, composeExact, DualityFunctor.comp] }
    { iso := c.iso, coherent := c.coherent }
    (directNativeCoverCofinality T hT cofinality U V W hcover m true)
    (directNativeCoverCofinality T hT cofinality U V W hcover m false)

/-- For a genuine cover, `V` is already contained in `W`, so the direct
source quotient has literally the `V` support. -/
def directNativeCoverDenseSquare_of_cover
    (cofinality : NativeOpenCoverCofinality) (doubling : DenseDoubling)
    (U V W : TopologicalSpace.Opens (TestSpace.sphere (2 * j + 3)).top)
    (hcover : U ⊔ V = W) (m : ℕ) :
    DenseSquare (nativeComparison (nativeSupportQuotientComparison T hT V U m))
      (nativeComparison (nativeSupportQuotientComparison T hT W U m)) := by
  have hVW : V ≤ W := le_sup_right.trans (le_of_eq hcover)
  have hi : (W : Set (TestSpace.sphere (2 * j + 3)).top) ∩
      (V : Set (TestSpace.sphere (2 * j + 3)).top) = V := Set.inter_eq_right.mpr hVW
  exact Eq.mp (congrArg (fun Z : Set (TestSpace.sphere (2 * j + 3)).top =>
    DenseSquare (nativeComparison (nativeSupportQuotientComparison T hT Z U m))
      (nativeComparison (nativeSupportQuotientComparison T hT W U m))) hi)
    (directNativeCoverDenseSquare T hT cofinality doubling U V W hcover m)

end
end Submission.Obl.hs304_reduced_stage_chain
