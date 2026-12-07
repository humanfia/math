-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/Native.lean; only the namespace is renamed.
import Submission.Lib.HS304PoleRowInputs
import Submission.Lib.HS304SemialgebraicWitt
import Submission.Obl.hs304_open_core_image_duality.SupportDuality
import Submission.Obl.hs304_open_core_image_duality.SupportSubcategory
import Submission.Obl.hs304_open_core_image_duality.ExactFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Native supported categories of the standard sphere

The native objects of the hemisphere-stage chain: the full subcategory of the
compact-source test category of a standard sphere given by the literal
property `sphereObjects n s A.obj ∧ CompactSupportIn W A.obj` (exactly the
property of `RegionContraction`), with the restriction of the lib duality
`degreeDuality T m` in every neighboring degree `m`, and the exact inclusions
between these categories for smaller supports and for `s = true ≤ s = false`.
No duality is chosen here: all of them are restrictions of the Geometry duality.
-/

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_open_core_image_duality
open scoped ZeroObject

noncomputable section

/-- The fixed derived category, shared by every file of this obligation. -/
scoped instance nativeDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
/-- The fixed triangulated test property, shared by every file of this obligation. -/
scoped instance nativeTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance nativeSemiGenerators (n : ℕ) : (semialgebraicGenerators n).Nonempty :=
  ⟨⟨0, Or.inl rfl⟩⟩

/-- The literal native property on the test category of a standard sphere. -/
def nativeProp (n : ℕ) (s : Bool) (W : Set (TestSpace.sphere n).top) :
    ObjectProperty (TestCategory (TestSpace.sphere n).top) :=
  fun A => sphereObjects n s A.obj ∧ CompactSupportIn W A.obj

/-- The literal native object property is triangulated. -/
theorem sphereObjects_triangulated (n : ℕ) (s : Bool) : (sphereObjects n s).IsTriangulated := by
  cases s
  · change (testObjects (TestSpace.sphere n).top).IsTriangulated
    infer_instance
  · change (semialgebraicObjects n).IsTriangulated
    dsimp [semialgebraicObjects]
    infer_instance

/-- The literal native object property is closed under retracts. -/
theorem sphereObjects_retracts (n : ℕ) (s : Bool) : (sphereObjects n s).IsStableUnderRetracts := by
  cases s
  · change (testObjects (TestSpace.sphere n).top).IsStableUnderRetracts
    dsimp [testObjects]
    infer_instance
  · change (semialgebraicObjects n).IsStableUnderRetracts
    dsimp [semialgebraicObjects]
    infer_instance

/-- Every semialgebraic object is a native continuous object. -/
theorem sphereObjects_le (n : ℕ) (s : Bool) :
    sphereObjects n s ≤ testObjects (TestSpace.sphere n).top := by
  cases s
  · exact le_refl _
  · exact semialgebraicObjects_le n

theorem sphereObjects_true_le_false (n : ℕ) : sphereObjects n true ≤ sphereObjects n false :=
  sphereObjects_le n true

/-- The lib compact support property is the accepted one of o177. -/
theorem compactSupportIn_eq {X : TopCat.{0}} (W : Set X) :
    CompactSupportIn W = compactSupportIn X W := by
  funext A
  apply propext
  rw [compactSupportIn_iff_cohomology]
  rfl

theorem compactSupportIn_mono {X : TopCat.{0}} {W W' : Set X} (h : W ⊆ W') (A : Ambient X)
    (hA : CompactSupportIn W A) : CompactSupportIn W' A := by
  obtain ⟨K, hK, hKW, hA⟩ := hA
  exact ⟨K, hK, hKW.trans h, hA⟩

local instance nativeSphereTriangulated (n : ℕ) (s : Bool) : (sphereObjects n s).IsTriangulated :=
  sphereObjects_triangulated n s
local instance nativeSphereRetracts (n : ℕ) (s : Bool) :
    (sphereObjects n s).IsStableUnderRetracts :=
  sphereObjects_retracts n s

scoped instance nativeProp_retracts (n : ℕ) (s : Bool) (W : Set (TestSpace.sphere n).top) :
    (nativeProp n s W).IsStableUnderRetracts where
  of_retract r h :=
    ⟨(sphereObjects n s).prop_of_retract (r.map (testInclusion _)) h.1, by
      have h2 := h.2
      rw [compactSupportIn_eq] at h2 ⊢
      exact (compactSupportIn _ W).prop_of_retract (r.map (testInclusion _)) h2⟩

scoped instance nativeProp_triangulated (n : ℕ) (s : Bool) (W : Set (TestSpace.sphere n).top) :
    (nativeProp n s W).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, by
    refine ⟨(sphereObjects n s).prop_of_isZero ?_, ?_⟩
    · exact (testInclusion _).map_isZero (isZero_zero _)
    · rw [compactSupportIn_eq]
      exact (compactSupportIn _ W).prop_of_isZero
        ((testInclusion _).map_isZero (isZero_zero _))⟩
  isStableUnderShiftBy a := ⟨fun A hA => by
    refine ⟨(sphereObjects n s).prop_of_iso
      (((testInclusion _).commShiftIso a).app A).symm
      ((sphereObjects n s).le_shift a _ hA.1), ?_⟩
    have h2 := hA.2
    rw [compactSupportIn_eq] at h2 ⊢
    exact (compactSupportIn _ W).prop_of_iso
      (((testInclusion _).commShiftIso a).app A).symm
      ((compactSupportIn _ W).le_shift a _ h2)⟩
  ext₂' T hT h₁ h₃ := by
    refine ⟨T.obj₂, ⟨?_, ?_⟩, ⟨Iso.refl _⟩⟩
    · exact (sphereObjects n s).ext_of_isTriangulatedClosed₂ _
        ((testInclusion _).map_distinguished T hT) h₁.1 h₃.1
    · have h₁' := h₁.2
      have h₃' := h₃.2
      rw [compactSupportIn_eq] at h₁' h₃' ⊢
      exact (compactSupportIn _ W).ext_of_isTriangulatedClosed₂ _
        ((testInclusion _).map_distinguished T hT) h₁' h₃'

theorem nativeProp_mono {n : ℕ} {s s' : Bool} {W W' : Set (TestSpace.sphere n).top}
    (hs : sphereObjects n s ≤ sphereObjects n s') (hW : W ⊆ W') :
    nativeProp n s W ≤ nativeProp n s' W' :=
  fun _ hA => ⟨hs _ hA.1, compactSupportIn_mono hW _ hA.2⟩

/-- Every object of the test category of a test space has compact support. -/
theorem testObject_compactSupport {X : TestSpace} (L : LocalCategoryData X)
    (A : TestCategory X.top) : CompactSupportIn (Set.univ : Set X.top) A.obj := by
  obtain ⟨K, hK, hA⟩ := L.testCompactSupport A
  exact ⟨K, hK, Set.subset_univ _, fun x hx r => hA x hx r⟩

section Duality

variable {j : ℕ} (T : Geometry j)

/-- The degree-zero duality of a geometry keeps every compact support. -/
theorem geometry_dual_support (X : TestSpace) (W : Set X.top) (A : TestCategory X.top)
    (hA : CompactSupportIn W A.obj) : CompactSupportIn W ((T.duality X).obj A).obj := by
  rw [compactSupportIn_eq] at hA ⊢
  exact coreSupportIn_dual T.localTheory T.duality T.inclusionDuality T.inclusionUnderlying
    X W A hA

/-- The neighboring translate of a duality has the shifted dual objects. -/
theorem degreeDuality_succ_obj (m : ℕ) (X : TestSpace) (A : TestCategory X.top) :
    (degreeDuality T (m + 1) X).obj A = ((degreeDuality T m X).obj A)⟦(1 : ℤ)⟧ := rfl

/-- A shift-stable property stable under the degree-zero duality is stable in
every neighboring degree. -/
theorem degreeDuality_stable (X : TestSpace) (P : ObjectProperty (TestCategory X.top))
    [P.IsStableUnderShift ℤ] (hP : ∀ A, P A → P ((T.duality X).obj A)) :
    ∀ (m : ℕ) (A : TestCategory X.top), P A → P ((degreeDuality T m X).obj A)
  | 0, A, hA => hP A hA
  | m + 1, A, hA => by
      rw [degreeDuality_succ_obj]
      exact P.le_shift 1 _ (degreeDuality_stable X P hP m A hA)

/-- The native property is stable under the degree-zero duality of the sphere
`S^(2j+3)`, the semialgebraic one by `SemialgebraicDuality`. -/
theorem nativeProp_dual_zero (hT : SemialgebraicDuality T) (s : Bool)
    (W : Set (TestSpace.sphere (2 * j + 3)).top) (A : TestCategory (TestSpace.sphere (2 * j + 3)).top)
    (hA : nativeProp (2 * j + 3) s W A) :
    nativeProp (2 * j + 3) s W ((T.duality (TestSpace.sphere (2 * j + 3))).obj A) := by
  refine ⟨?_, geometry_dual_support T _ W A hA.2⟩
  cases s
  · exact ((T.duality (TestSpace.sphere (2 * j + 3))).obj A).property
  · exact hT.1 A hA.1

/-- The native property is stable under the duality in every neighboring degree. -/
theorem nativeProp_dual (hT : SemialgebraicDuality T) (s : Bool)
    (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ)
    (A : TestCategory (TestSpace.sphere (2 * j + 3)).top) (hA : nativeProp (2 * j + 3) s W A) :
    nativeProp (2 * j + 3) s W ((degreeDuality T m (TestSpace.sphere (2 * j + 3))).obj A) :=
  degreeDuality_stable T _ (nativeProp (2 * j + 3) s W) (nativeProp_dual_zero T hT s W) m A hA

/-- The exactness of the degree-`m` duality. -/
theorem degreeDuality_exact (m : ℕ) (X : TestSpace) : (degreeDuality T m X).IsExact :=
  (neighborIterate (T.duality X) (T.exact X) m).2

/-- The native supported category of `S^(2j+3)`. -/
abbrev NativeCat (j : ℕ) (s : Bool) (W : Set (TestSpace.sphere (2 * j + 3)).top) :=
  (nativeProp (2 * j + 3) s W).FullSubcategory

/-- The restricted degree-`m` duality on a native supported category. -/
def nativeDuality (hT : SemialgebraicDuality T) (s : Bool)
    (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ) : Duality (NativeCat j s W) :=
  SupportDuality.restrictedDuality (degreeDuality T m (TestSpace.sphere (2 * j + 3)))
    (nativeProp (2 * j + 3) s W) (nativeProp_dual T hT s W m)

/-- The native supported Witt group in degree `m`. -/
abbrev nativeWitt (hT : SemialgebraicDuality T) (s : Bool)
    (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ) :=
  WittGroup (nativeDuality T hT s W m)

/-- The literal exact inclusion of a native category into the test category. -/
def nativeInclusion (hT : SemialgebraicDuality T) (s : Bool)
    (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ) :
    ExactDualityFunctor (nativeDuality T hT s W m)
      (degreeDuality T m (TestSpace.sphere (2 * j + 3))) :=
  SupportDuality.restrictedExactInclusion _ _ (nativeProp_dual T hT s W m)

/-- The exact inclusion of a smaller native category into a larger one, with
the literal duality comparison of the two restrictions. -/
def nativeNested (hT : SemialgebraicDuality T) {s s' : Bool}
    {W W' : Set (TestSpace.sphere (2 * j + 3)).top}
    (h : nativeProp (2 * j + 3) s W ≤ nativeProp (2 * j + 3) s' W') (m : ℕ) :
    ExactDualityFunctor (nativeDuality T hT s W m) (nativeDuality T hT s' W' m) :=
  reflectExact (nativeInclusion T hT s' W' m) (nativeProp (2 * j + 3) s' W').fullyFaithfulι
    ((nativeProp (2 * j + 3) s' W').lift (nativeProp (2 * j + 3) s W).ι
      (fun A => h _ A.property))
    (nativeInclusion T hT s W m)
    ((nativeProp (2 * j + 3) s' W').liftCompιIso _ _)

scoped instance nativeInclusion_full (hT : SemialgebraicDuality T) (s : Bool)
    (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ) :
    (nativeInclusion T hT s W m).functor.Full :=
  inferInstanceAs (nativeProp (2 * j + 3) s W).ι.Full

scoped instance nativeInclusion_faithful (hT : SemialgebraicDuality T) (s : Bool)
    (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ) :
    (nativeInclusion T hT s W m).functor.Faithful :=
  inferInstanceAs (nativeProp (2 * j + 3) s W).ι.Faithful

scoped instance nativeNested_full (hT : SemialgebraicDuality T) {s s' : Bool}
    {W W' : Set (TestSpace.sphere (2 * j + 3)).top}
    (h : nativeProp (2 * j + 3) s W ≤ nativeProp (2 * j + 3) s' W') (m : ℕ) :
    (nativeNested T hT h m).functor.Full :=
  inferInstanceAs ((nativeProp (2 * j + 3) s' W').lift (nativeProp (2 * j + 3) s W).ι
    (fun A => h _ A.property)).Full

scoped instance nativeNested_faithful (hT : SemialgebraicDuality T) {s s' : Bool}
    {W W' : Set (TestSpace.sphere (2 * j + 3)).top}
    (h : nativeProp (2 * j + 3) s W ≤ nativeProp (2 * j + 3) s' W') (m : ℕ) :
    (nativeNested T hT h m).functor.Faithful :=
  inferInstanceAs ((nativeProp (2 * j + 3) s' W').lift (nativeProp (2 * j + 3) s W).ι
    (fun A => h _ A.property)).Faithful

theorem nativeNested_obj (hT : SemialgebraicDuality T) {s s' : Bool}
    {W W' : Set (TestSpace.sphere (2 * j + 3)).top}
    (h : nativeProp (2 * j + 3) s W ≤ nativeProp (2 * j + 3) s' W') (m : ℕ)
    (A : NativeCat j s W) : ((nativeNested T hT h m).functor.obj A).obj = A.obj := rfl

end Duality

end
end Submission.Obl.hs304_hemisphere_two_region_base
