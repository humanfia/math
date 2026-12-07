-- Definitions written for the split of o259.
import Submission.Lib.HS304SupportedWittStages

set_option autoImplicit false

/-!
# Interfaces for reduced supported excision

Definitions only. A centered positive region, the actual-neutral supported
range, and the missing boundary kernel position are stated using the fixed
supported presentations. No assertion of contraction, exactness, or excision
is made here.
-/

namespace Submission.Lib.HS304ReducedExcisionInputs

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open Submission.Lib.HS304SupportedWittStages Submission.Lib.HS304CharacterLattice

noncomputable section

local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- A finite union of nonempty positive intersections with a common center. -/
def CenteredPositive (d : ℕ) (U : Set (TestSpace.sphere d).top) : Prop :=
  ∃ (q : ℕ) (l : Fin q → EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)
    (F : Finset (Finset (Fin q))) (c : (TestSpace.sphere d).top),
    (∀ t ∈ F, t.Nonempty) ∧ (∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val) ∧
      U = positiveRegion d l F

/-- Inclusion of literal supported presentations, without changing pairings. -/
def supportInclusion {j : ℕ} (T : Geometry j) (s : Bool) (m : ℕ)
    {I V : Set (TestSpace.sphere (2 * j + 3)).top} (h : I ⊆ V) :
    WittIn (degreeDuality T m (TestSpace.sphere (2 * j + 3)))
        (nativeProperty (2 * j + 3) s I) →+
      WittIn (degreeDuality T m (TestSpace.sphere (2 * j + 3)))
        (nativeProperty (2 * j + 3) s V) :=
  includeWitt _ (fun A hA => ⟨hA.1, by
    obtain ⟨K, hK, hKI, hKA⟩ := hA.2
    exact ⟨K, hK, hKI.trans h, hKA⟩⟩)

/-- Classes of I-supported forms with an actual V-supported lagrangian. -/
def actualNeutralClasses {j : ℕ} (T : Geometry j) (s : Bool) (m : ℕ)
    (I V : Set (TestSpace.sphere (2 * j + 3)).top) :
    Set (WittIn (degreeDuality T m (TestSpace.sphere (2 * j + 3)))
      (nativeProperty (2 * j + 3) s I)) :=
  {x | ∃ A : FormIn (degreeDuality T m (TestSpace.sphere (2 * j + 3)))
        (nativeProperty (2 * j + 3) s I),
      classIn _ _ A = x ∧
        NeutralIn (degreeDuality T m (TestSpace.sphere (2 * j + 3)))
          (nativeProperty (2 * j + 3) s V) A.val}

/-- The missing kernel position, when the boundary has its intrinsic
actual-neutral range and the larger region admits centered contraction. -/
def SupportedBoundaryExactness {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (s : Bool) (m : ℕ) (I V : Set (TestSpace.sphere (2 * j + 3)).top),
    IsOpen I → CenteredPositive (2 * j + 3) V →
    ∀ h : I ⊆ V, I.Nonempty →
    ∀ (G : Type 1) [AddCommGroup G]
      (δ : G →+ WittIn (degreeDuality T m (TestSpace.sphere (2 * j + 3)))
        (nativeProperty (2 * j + 3) s I)),
      Set.range δ = actualNeutralClasses T s m I V →
        Function.Exact δ (supportInclusion T s m h)

/-- The original compatible augmentation kernels on an arbitrary support. -/
def reducedOn {j : ℕ} (T : Geometry j) (m : ℕ)
    (W : Set (TestSpace.sphere (2 * j + 3)).top) : Comparison.{1} :=
  reduce (supportedComparison T (2 * j + 3) m W)
    (augmentation T (2 * j + 3) m W)

end

end Submission.Lib.HS304ReducedExcisionInputs
