-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/NativeSphereCofinality.lean.
-- Earlier source attribution is preserved below.
import Submission.Obl.hs304_native_cover_cofinality.ActualSemialgebraicCofinality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_native_cover_cofinality

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance nativeSphereDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The two actual native sphere categories, chosen before choosing duality. -/
def nativeSphereObjects (d : ℕ) (s : Bool) :
    ObjectProperty (Ambient (TestSpace.sphere d).top) :=
  if s then semialgebraicObjects d else testObjects (TestSpace.sphere d).top

/-- The literal compact cohomology-stalk support predicate used in the
expanded geometric cofinality statement. -/
def nativeSphereCohomSupport (d : ℕ) (s : Bool)
    (U : Set (TestSpace.sphere d).top) :
    ObjectProperty (nativeSphereObjects d s).FullSubcategory := fun A =>
  ∃ K : Set (TestSpace.sphere d).top, IsCompact K ∧ K ⊆ U ∧
    ∀ x : (TestSpace.sphere d).top, x ∉ K → ∀ r : ℤ,
      IsZero (sheafStalk (TestSpace.sphere d).top
        (cohomologySheaf (TestSpace.sphere d).top A.obj r) x)

theorem nativeSphereCohomSupport_eq (d : ℕ) (s : Bool)
    (U : Set (TestSpace.sphere d).top) :
    nativeSphereCohomSupport d s U = nativeSupport (nativeSphereObjects d s) U := by
  funext A
  exact propext (Submission.Obl.hs304_open_core_image_duality.compactSupportIn_iff_cohomology
    (TestSpace.sphere d).top U A.obj).symm

local instance nativeSphereTriangulated (d : ℕ) (s : Bool) :
    (nativeSphereObjects d s).IsTriangulated := by
  cases s
  · exact testObjects_triangulated _
  · exact semiCoverTriangulated d

local instance nativeSphereIso (d : ℕ) (s : Bool) :
    (nativeSphereObjects d s).IsClosedUnderIsomorphisms := by
  cases s
  · dsimp [nativeSphereObjects, testObjects]
    infer_instance
  · exact semiCoverIso d

local instance nativeSphereSupportTriangulated (d : ℕ) (s : Bool)
    (U : Set (TestSpace.sphere d).top) :
    (nativeSupport (nativeSphereObjects d s) U).IsTriangulated :=
  nativeSupportTriangulated _ _

local instance nativeSphereCohomTriangulated (d : ℕ) (s : Bool)
    (U : Set (TestSpace.sphere d).top) :
    (nativeSphereCohomSupport d s U).IsTriangulated := by
  rw [nativeSphereCohomSupport_eq]
  infer_instance

local instance nativeSphereCompact (d : ℕ) : CompactSpace (TestSpace.sphere d).top :=
  semiCoverCompact d

theorem nativeSphere_stabilized_cutoffs (d : ℕ) (s : Bool) :
    StabilizedNativeCutoffs (nativeSphereObjects d s) := by
  cases s
  · intro A hA Z O hZ hO hZO
    obtain ⟨c⟩ := testObject_sum_shift_hasCutoffs (TestSpace.sphere d) ⟨A, hA⟩
      Z O hZ hO hZO
    exact ⟨c, c.mem⟩
  · exact semialgebraic_stabilized_cutoffs_of_generators d (semialgebraic_generator_cutoffs d)

/-- Both actual native sphere cover quotients are fully faithful and
retract-dense, independently of a Geometry or of chosen quotient triangles. -/
theorem native_sphere_cover_cofinal (d : ℕ) (s : Bool)
    (U V : Opens (TestSpace.sphere d).top) (hcover : U ⊔ V = ⊤)
    {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (L₁ : (nativeSupport (nativeSphereObjects d s) V).FullSubcategory ⥤ D₁)
    (L₂ : (nativeSphereObjects d s).FullSubcategory ⥤ D₂)
    [L₁.IsLocalization ((nativeSupport (nativeSphereObjects d s) U).inverseImage
      (nativeSupport (nativeSphereObjects d s) V).ι).trW]
    [L₂.IsLocalization (nativeSupport (nativeSphereObjects d s) U).trW]
    (F : D₁ ⥤ D₂)
    (e : L₁ ⋙ F ≅ (nativeSupport (nativeSphereObjects d s) V).ι ⋙ L₂) :
    F.Full ∧ F.Faithful ∧ ∀ Y : D₂, ∃ A : D₁, Nonempty (Retract Y (F.obj A)) := by
  exact native_cover_cofinal (TestSpace.sphere d) (nativeSphereObjects d s)
    (nativeSphere_stabilized_cutoffs d s) U V hcover L₁ L₂ F e

private theorem native_sphere_cover_cofinal_of_eq (d : ℕ) (s : Bool)
    (U V : Opens (TestSpace.sphere d).top) (hcover : U ⊔ V = ⊤)
    (P Q : ObjectProperty (nativeSphereObjects d s).FullSubcategory)
    [P.IsTriangulated] [Q.IsTriangulated]
    (hP : P = nativeSupport (nativeSphereObjects d s) U)
    (hQ : Q = nativeSupport (nativeSphereObjects d s) V)
    {D₁ D₂ : Type*} [Category* D₁] [Category* D₂] :
    ∀ (L₁ : Q.FullSubcategory ⥤ D₁)
      (L₂ : (nativeSphereObjects d s).FullSubcategory ⥤ D₂)
      [L₁.IsLocalization (P.inverseImage Q.ι).trW]
      [L₂.IsLocalization P.trW]
      (F : D₁ ⥤ D₂) (e : L₁ ⋙ F ≅ Q.ι ⋙ L₂),
      F.Full ∧ F.Faithful ∧ ∀ Y : D₂, ∃ A : D₁, Nonempty (Retract Y (F.obj A)) := by
  subst P
  subst Q
  exact native_sphere_cover_cofinal d s U V hcover

/-- The same cofinality theorem with the literal cohomological support
predicate, so no replacement support convention is needed by the row glue. -/
theorem native_sphere_cover_cofinal_cohom (d : ℕ) (s : Bool)
    (U V : Opens (TestSpace.sphere d).top) (hcover : U ⊔ V = ⊤)
    {D₁ D₂ : Type*} [Category* D₁] [Category* D₂] :
    ∀ (L₁ : (nativeSphereCohomSupport d s V).FullSubcategory ⥤ D₁)
      (L₂ : (nativeSphereObjects d s).FullSubcategory ⥤ D₂)
      [L₁.IsLocalization ((nativeSphereCohomSupport d s U).inverseImage
        (nativeSphereCohomSupport d s V).ι).trW]
      [L₂.IsLocalization (nativeSphereCohomSupport d s U).trW]
      (F : D₁ ⥤ D₂)
      (e : L₁ ⋙ F ≅ (nativeSphereCohomSupport d s V).ι ⋙ L₂),
      F.Full ∧ F.Faithful ∧ ∀ Y : D₂, ∃ A : D₁, Nonempty (Retract Y (F.obj A)) := by
  exact native_sphere_cover_cofinal_of_eq d s U V hcover
    (nativeSphereCohomSupport d s U) (nativeSphereCohomSupport d s V)
    (nativeSphereCohomSupport_eq d s U) (nativeSphereCohomSupport_eq d s V)

end
end Submission.Obl.hs304_native_cover_cofinality
