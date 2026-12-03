import Submission.Obl.hs304_translated_region_contraction.Bridge
import Submission.Obl.hs304_translated_region_contraction.Concrete
import Submission.Obl.hs304_translated_region_contraction.EndpointPreservation
import Submission.Obl.hs304_translated_region_contraction.GlobalHomotopy
import Submission.Obl.hs304_open_core_image_duality.SupportSubcategory

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# Region contraction from a global two-stage homotopy

For a positive region `Y` with common center `c` and a point `p ∈ Y`, suppose there
is a homotopy `H` of the whole sphere starting at the identity, which on `Y` is the
two-stage formula (contract to `c`, then move along `scale · c p` to `p`) and keeps
`Y` invariant. Then in every frozen neighboring degree every native form compactly
supported in `Y` differs from a pushed point form at `p` by a form neutral among the
native objects supported in `Y`. Both clauses of `RegionContraction` follow: the
first because neutral forms are stably neutral, the second with the identity as
the exact self-functor.
-/

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_compact_cylinder_neutral
open Submission.Obl.hs304_shift_dense_double_relation_reflection
open scoped ZeroObject

noncomputable section

local instance finalDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance finalTest (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance finalTestRetracts (X : TopCat.{0}) : (testObjects X).IsStableUnderRetracts := by
  dsimp [testObjects]; infer_instance
local instance finalSemiNonempty (n : ℕ) : (semialgebraicGenerators n).Nonempty :=
  ⟨0, Or.inl rfl⟩
local instance finalSemiTriangulated (n : ℕ) : (semialgebraicObjects n).IsTriangulated := by
  dsimp [semialgebraicObjects]; infer_instance
local instance finalSemiRetracts (n : ℕ) : (semialgebraicObjects n).IsStableUnderRetracts := by
  dsimp [semialgebraicObjects]; infer_instance

namespace RegionFinal

/-- The global homotopy used for a positive region, a center and a target point. -/
def GlobalTwoStage (n : ℕ) (W : TopologicalSpace.Opens (TestSpace.sphere n).top)
    (c p : (TestSpace.sphere n).top) : Prop :=
  ∃ H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top),
    (∀ x, H (0, x) = x) ∧ TwoStageOn W c p H ∧
      ∀ (t : unitInterval) (x : (TestSpace.sphere n).top), x ∈ W → H (t, x) ∈ W

/-- The literal compact support condition is the accepted one of o177. -/
theorem compactSupportIn_eq {X : TopCat.{0}} (W : Set X) :
    CompactSupportIn W = Submission.Obl.hs304_open_core_image_duality.compactSupportIn X W := by
  funext A
  exact propext (Submission.Obl.hs304_open_core_image_duality.compactSupportIn_iff_cohomology
    X W A).symm

open scoped Submission.Obl.hs304_open_core_image_duality in
local instance compactSupportIn_triangulated {X : TopCat.{0}} (W : Set X) :
    (CompactSupportIn W).IsTriangulated := by
  rw [compactSupportIn_eq]
  infer_instance

open scoped Submission.Obl.hs304_open_core_image_duality in
local instance compactSupportIn_retracts {X : TopCat.{0}} (W : Set X) :
    (CompactSupportIn W).IsStableUnderRetracts := by
  rw [compactSupportIn_eq]
  infer_instance

local instance compactSupportIn_isoClosed {X : TopCat.{0}} (W : Set X) :
    (CompactSupportIn W).IsClosedUnderIsomorphisms :=
  ⟨fun e h => (CompactSupportIn W).prop_of_retract
    { i := e.inv, r := e.hom, retract := e.inv_hom_id } h⟩

local instance sphereObjects_triangulated (n : ℕ) (s : Bool) : (sphereObjects n s).IsTriangulated := by
  cases s <;> dsimp [sphereObjects] <;> infer_instance

local instance sphereObjects_retracts (n : ℕ) (s : Bool) :
    (sphereObjects n s).IsStableUnderRetracts := by
  cases s <;> dsimp [sphereObjects] <;> infer_instance

local instance sphereObjects_isoClosed (n : ℕ) (s : Bool) :
    (sphereObjects n s).IsClosedUnderIsomorphisms :=
  ⟨fun e h => (sphereObjects n s).prop_of_retract
    { i := e.inv, r := e.hom, retract := e.inv_hom_id } h⟩

/-- The native objects compactly supported in a region. -/
def nativeSupported (n : ℕ) (s : Bool) (W : Set (TestSpace.sphere n).top) :
    ObjectProperty (Ambient (TestSpace.sphere n).top) :=
  fun A => sphereObjects n s A ∧ CompactSupportIn W A

local instance nativeSupported_triangulated (n : ℕ) (s : Bool) (W : Set (TestSpace.sphere n).top) :
    (nativeSupported n s W).IsTriangulated :=
  inferInstanceAs (sphereObjects n s ⊓ CompactSupportIn W).IsTriangulated

local instance nativeSupported_isoClosed (n : ℕ) (s : Bool) (W : Set (TestSpace.sphere n).top) :
    (nativeSupported n s W).IsClosedUnderIsomorphisms :=
  ⟨fun e h => ⟨(sphereObjects n s).prop_of_iso e h.1, (CompactSupportIn W).prop_of_iso e h.2⟩⟩

/-- The per-degree conclusion for a family of dualities and pushes. -/
def RegionNeutralDiff (P : PushFamily) : Prop :=
  ∀ (s : Bool) (n k : ℕ) (l : Fin k → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (F : Finset (Finset (Fin k))) (c p : (TestSpace.sphere n).top),
    (∀ t ∈ F, t.Nonempty) → (∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val) → p ∈ positiveRegion n l F →
    ∀ A : (P.1 (TestSpace.sphere n)).1.Form,
      sphereObjects n s A.obj.obj → CompactSupportIn (positiveRegion n l F) A.obj.obj →
      ∃ B : (P.1 TestSpace.point).1.Form,
        NeutralDiffIn (P.1 (TestSpace.sphere n)).1
          (fun C => sphereObjects n s C.obj ∧ CompactSupportIn (positiveRegion n l F) C.obj) A
          ((P.2 TestSpace.point (TestSpace.sphere n)
            (ContinuousMap.const TestSpace.point.top p)).toDualityFunctor.mapForm B)

/-- Existence of the global two-stage homotopy for every admissible datum. -/
def GlobalTwoStages : Prop :=
  ∀ (n k : ℕ) (l : Fin k → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (F : Finset (Finset (Fin k))) (c p : (TestSpace.sphere n).top),
    (∀ t ∈ F, t.Nonempty) → (∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val) → p ∈ positiveRegion n l F →
    GlobalTwoStage n (positiveRegionOpen l F) c p

variable {j : ℕ} (T : Geometry j)

theorem integer_regionNeutralDiff (hG : GlobalTwoStages) (m : ℕ) :
    RegionNeutralDiff (integerFamily T m) := by
  intro s n k l F c p hF hc hp A hAs hAsupp
  let W := positiveRegionOpen l F
  have hW : (W : Set (TestSpace.sphere n).top) ⊆ centerChart n c :=
    positiveRegion_subset_centerChart l F c hF hc
  have hpc : p ∈ centerChart n c := hW hp
  obtain ⟨H, h₀, hTwo, hStays⟩ := hG n k l F c p hF hc hp
  have h₁ : ∀ x ∈ (W : Set (TestSpace.sphere n).top),
      (H.comp (cylinderSlice (RegionCylinder.sphereCylinderModel n) 1)) x = p := by
    intro x hx
    apply Subtype.ext
    change (H (1, x)).val = p.val
    rw [hTwo 1 x hx]
    simp only [twoStageScale]
    split_ifs with h
    · norm_num at h
    · convert CenteredPole.scale_one c.val p.val using 2
      norm_num
  exact RegionCylinder.degree_neutralDiff_of_globalCylinder T (-(m : ℤ)) n
    (nativeSupported n s W) p H
    (ContinuousMap.ext fun x => h₀ x)
    (fun A₀ hA₀ => ⟨(native_globalCylinder_preserves s W c p hW hpc H hTwo hStays A₀.obj hA₀.1 hA₀.2).1,
      (native_globalCylinder_preserves s W c p hW hpc H hTwo hStays A₀.obj hA₀.1 hA₀.2).2⟩)
    (fun A₀ hA₀ => native_endpoint_point_image T s _ W p h₁ A₀.obj hA₀.1 hA₀.2)
    (fun V => ⟨(native_point_push s W p hp V).1, (native_point_push s W p hp V).2⟩)
    A ⟨hAs, hAsupp⟩

theorem frozen_regionNeutralDiff (hG : GlobalTwoStages) (m : ℕ) :
    RegionNeutralDiff (frozenFamily T m) :=
  frozenFamily_eq_integer T m ▸ integer_regionNeutralDiff T hG m

section Clauses

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasBinaryBiproducts C]
  {D : Duality C} (S : ObjectProperty C)

/-- A form neutral in `S` is stably neutral in `S`, when `S` contains the
biproduct of two of its objects. -/
theorem stablyNeutralIn_of_neutralIn (hSum : ∀ X Y : C, S X → S Y → S (X ⊞ Y))
    {E : D.Form} (h : NeutralIn D S E) : StablyNeutralIn D S E := by
  obtain ⟨hE, L, hL⟩ := h
  exact ⟨E, Form.orthSum E E, ⟨hE, L, hL⟩, Form.isOrthogonalSum_orthSum E E,
    hSum _ _ hE hE, Form.Lagrangian.sum L L, hSum _ _ hL hL⟩

/-- A neutral difference gives Witt equality. -/
theorem wittEqIn_of_neutralDiffIn (hSum : ∀ X Y : C, S X → S Y → S (X ⊞ Y))
    {A B : D.Form} (h : NeutralDiffIn D S A B) : WittEqIn D S A B := by
  obtain ⟨B', E, hopp, hsum, hE⟩ := h
  exact ⟨B', E, hopp, hsum, stablyNeutralIn_of_neutralIn S hSum hE⟩

/-- The identity exact functor maps every form isometrically to itself. -/
def identityExactIsometry (A : D.Form) :
    ((identityNativeExact D).toDualityFunctor.mapForm A).Isometry A :=
  RegionAlgebra.identityIsometry
    { iso := Iso.refl _
      coherent := fun X => by
        change 𝟙 _ ≫ D.map (𝟙 _) = 𝟙 _
        simp } A

end Clauses

/-- x1221's global homotopy supplies every two-stage datum. -/
theorem globalTwoStages : GlobalTwoStages := by
  intro n k l F c p hF hc hp
  exact ⟨globalHomotopy l F c p hc (positiveRegion_subset_centerChart l F c hF hc hp),
    globalHomotopy_zero l F c p hc _, globalHomotopy_twoStage l F c p hF hc _,
    fun t x hx => globalHomotopy_stays l F c p hF hc hp t x hx⟩

/-- **Region contraction from global two-stage homotopies.** -/
theorem regionContraction_of_globalTwoStages (hG : GlobalTwoStages) : RegionContraction T := by
  intro s n m k l F c p hF hc hp A hAs hAsupp
  obtain ⟨B, hB⟩ := frozen_regionNeutralDiff T hG m s n k l F c p hF hc hp A hAs hAsupp
  let S : ObjectProperty (TestCategory (TestSpace.sphere n).top) :=
    (nativeSupported n s (positiveRegion n l F)).inverseImage
      (testInclusion (TestSpace.sphere n).top)
  have : S.IsTriangulated := by dsimp [S]; infer_instance
  have : S.IsClosedUnderIsomorphisms :=
    ⟨fun e h => (nativeSupported n s (positiveRegion n l F)).prop_of_iso
      ((testInclusion (TestSpace.sphere n).top).mapIso e) h⟩
  have hSum : ∀ X Y, S X → S Y → S (X ⊞ Y) := fun X Y hX hY =>
    RegionCylinder.prop_biprod S hX hY
  refine ⟨⟨B, wittEqIn_of_neutralDiffIn S hSum hB⟩,
    identityNativeExact _, B, ⟨Iso.refl _⟩, ?_⟩
  obtain ⟨B', E, hopp, hsum, hE⟩ := hB
  exact ⟨B', E, hopp,
    RegionAlgebra.isOrthogonalSum_of_isometry_left (identityExactIsometry A) hsum, hE⟩

/-- **Centered contraction of positive regions**, in every neighboring degree. -/
theorem regionContraction : RegionContraction T :=
  regionContraction_of_globalTwoStages T globalTwoStages

end RegionFinal

end

end Submission.Obl.hs304_translated_region_contraction
