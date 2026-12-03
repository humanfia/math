-- Adapted from session x0704, o182, commit 49d8a5d, BallSpan.lean.
-- The closed-union premise is explicit here; the polyhedral topology is proved locally.
import Submission.Obl.hs304_verdier_core_stability.BallReduction
import Submission.Obl.hs304_verdier_core_stability.PolyhedronTopology

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_verdier_core_stability

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
open scoped Submission.Lib.HS304DerivedSheaves
open scoped ZeroObject

noncomputable section

local instance spanDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance spanBallNonempty (X : TopCat.{0}) : (ballImages X).Nonempty := ⟨0, Or.inl rfl⟩
local instance spanPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (derivedPush f).Additive := by
  dsimp [derivedPush]
  infer_instance
local instance spanPushShift {X Y : TopCat.{0}} (f : X ⟶ Y) : (derivedPush f).CommShift ℤ := by
  dsimp [derivedPush]
  infer_instance
local instance spanPushTriangulated {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).IsTriangulated := by
  dsimp [derivedPush]
  infer_instance

/-- The actual constant complex on a subset, directly imaged to the ambient space. -/
def subsetConstantImage (X : TopCat.{0}) (A : Set X) : Ambient X :=
  (derivedPush (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
    C(TopCat.of A, X)))).obj (realConstantComplex (TopCat.of A))

/-- The constant sheaf on the empty subset has zero direct image. -/
theorem subsetConstantImage_empty_isZero (X : TopCat.{0}) :
    IsZero (subsetConstantImage X ∅) := by
  apply (derivedPush _).map_isZero
  apply (DerivedCategory.Plus.singleFunctor _ 0).map_isZero
  apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr
  intro x
  exact x.2.elim

/-- A subset homeomorphic to a closed ball contributes a literal ball image. -/
theorem subsetConstantImage_ball {X : TopCat.{0}} (A : Set X) (n : ℕ)
    (e : A ≃ₜ (TestSpace.closedBall n).top) :
    (ballImages X).triangEnvelope (subsetConstantImage X A) := by
  let h : (TestSpace.closedBall n).top ≅ TopCat.of A := TopCat.isoOfHomeo e.symm
  let i : TopCat.of A ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  haveI : IsIso (canonicalConstantPush h.hom) := canonicalConstantPush_isIso_of_iso h
  apply (ballImages X).le_triangEnvelope
  refine Or.inr ⟨n, (h.hom ≫ i).hom, ⟨?_⟩⟩
  exact (derivedPush i).mapIso (asIso (canonicalConstantPush h.hom)) ≪≫
    (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso
      (R := ℝ) h.hom i).symm.app _

/-- The ordinary sheaf descent premise, independent of any duality. -/
def ClosedUnionCondition : Prop :=
  ∀ (X : TopCat.{0}) [T2Space X] (P : ObjectProperty (Ambient X))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms],
    P (subsetConstantImage X ∅) ∧
    ∀ (A B : Set X), IsClosed A → IsClosed B →
      P (subsetConstantImage X A) → P (subsetConstantImage X B) →
      P (subsetConstantImage X (A ∩ B)) → P (subsetConstantImage X (A ∪ B))

variable (hMV : ClosedUnionCondition)

include hMV in
/-- Closed-union descent builds a polyhedral constant from ball images. -/
theorem polyhedron_constant_ball_envelope (N : ℕ)
    (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite) :
    (ballImages (TopCat.of K.space)).triangEnvelope
      (realConstantComplex (TopCat.of K.space)) := by
  let X : TopCat.{0} := TopCat.of K.space
  let Q := (ballImages X).triangEnvelope
  let P : Set K.space → Prop := fun A => Q (subsetConstantImage X A)
  letI : T2Space X := by dsimp [X]; infer_instance
  letI : Q.IsTriangulated := by dsimp [Q]; infer_instance
  letI : Q.IsClosedUnderIsomorphisms := by dsimp [Q]; infer_instance
  obtain ⟨hzero, hunion⟩ := hMV X Q
  have hwhole : P Set.univ := by
    apply polyhedron_ball_induction K hK P hzero
    · intro A B hA hB hPA hPB hPAB
      exact hunion A B hA.isClosed hB.isClosed hPA hPB hPAB
    · intro A hA hball
      obtain ⟨n, ⟨e⟩⟩ := hball
      change (ballImages X).triangEnvelope (subsetConstantImage X A)
      exact subsetConstantImage_ball (X := X) A n e
  let h : TopCat.of (Set.univ : Set X) ≅ X := TopCat.isoOfHomeo (Homeomorph.Set.univ X)
  haveI : IsIso (canonicalConstantPush h.hom) := canonicalConstantPush_isIso_of_iso h
  exact Q.prop_of_iso (asIso (canonicalConstantPush h.hom)).symm hwhole

/-- Actual derived direct images carry the ball envelope into the ball envelope. -/
theorem derivedPush_ball_envelope {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (ballImages X).triangEnvelope ≤
      ((ballImages Y).triangEnvelope).inverseImage (derivedPush f) := by
  let P := (ballImages Y).triangEnvelope
  let Q := P.inverseImage (derivedPush f)
  letI : Q.IsStableUnderRetracts :=
    ⟨fun r h => P.prop_of_retract (r.map (derivedPush f)) h⟩
  have hgen : ballImages X ≤ Q := by
    intro A hA
    change P ((derivedPush f).obj A)
    rcases hA with rfl | ⟨n, g, ⟨e⟩⟩
    · exact P.prop_of_isZero ((derivedPush f).map_isZero (isZero_zero _))
    · apply (ballImages Y).le_triangEnvelope
      refine Or.inr ⟨n, f.hom.comp g, ⟨?_⟩⟩
      exact (derivedPush f).mapIso e ≪≫
        (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso
          (R := ℝ) (TopCat.ofHom g) f).symm.app _
  exact (ObjectProperty.triangEnvelope_le_iff (ballImages X)).mpr hgen

include hMV in
/-- The literal compact-polyhedral generators lie in the closed-ball envelope. -/
theorem generators_ball_envelope (X : TestSpace) :
    generators X.top ≤ (ballImages X.top).triangEnvelope := by
  intro A hA
  rcases hA with rfl | ⟨N, K, hK, f, ⟨e⟩⟩
  · exact (ballImages X.top).le_triangEnvelope _ (Or.inl rfl)
  · exact ((ballImages X.top).triangEnvelope).prop_of_iso e.symm
      (derivedPush_ball_envelope (TopCat.ofHom f) _
        (polyhedron_constant_ball_envelope hMV N K hK))

end

end Submission.Obl.hs304_verdier_core_stability
