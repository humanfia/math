import Submission.Lib.HS304SphereWittInputs
import Mathlib.CategoryTheory.Triangulated.Opposite.Subcategory

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_semialgebraic_sphere_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open scoped ZeroObject
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

section General

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- A thick property on a full thick subcategory has a thick essential image
in the ambient category. This lets us use the ambient envelope without
changing the fixed objects in its presentation. -/
lemma subcategory_map_retracts (Q : ObjectProperty C) [Q.IsStableUnderRetracts]
    (R : ObjectProperty Q.FullSubcategory) [R.IsStableUnderRetracts] :
    (R.map Q.ι).IsStableUnderRetracts where
  of_retract := by
    rintro X Y r ⟨Y', hY', ⟨e⟩⟩
    have hY : Q Y := Q.prop_of_iso e Y'.property
    let X' : Q.FullSubcategory := ⟨X, Q.prop_of_retract r hY⟩
    let r' : Retract X' Y' :=
      { i := ObjectProperty.homMk (r.i ≫ e.inv)
        r := ObjectProperty.homMk (e.hom ≫ r.r)
        retract := by ext; simp }
    exact ⟨X', R.prop_of_retract r' hY', ⟨Iso.refl _⟩⟩

/-- Induction on an ambient thick envelope can be performed in a larger full
thick subcategory. -/
lemma envelope_lift_le (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsStableUnderRetracts]
    (P : ObjectProperty C) (hPQ : P ≤ Q)
    (R : ObjectProperty Q.FullSubcategory) [R.IsTriangulated] [R.IsStableUnderRetracts]
    (hR : ∀ X (hX : P X), R ⟨X, hPQ X hX⟩)
    (X : Q.FullSubcategory) (hX : P.triangEnvelope X.obj) : R X := by
  letI := subcategory_map_retracts Q R
  have h : P.triangEnvelope ≤ R.map Q.ι :=
    (ObjectProperty.triangEnvelope_le_iff _).mpr (fun Y hY =>
      ⟨⟨Y, hPQ Y hY⟩, hR Y hY, ⟨Iso.refl _⟩⟩)
  obtain ⟨Y, hY, ⟨e⟩⟩ := h X.obj hX
  exact R.prop_of_iso (Q.ι.preimageIso e) hY

/-- The specified exactness of a sheaf-Witt duality gives the usual
triangulated-functor exactness on the opposite category. -/
lemma exact_duality_functor (D : Duality C) (hD : D.IsExact) :
    letI := D.commShift
    D.functor.IsTriangulated := by
  letI := D.commShift
  constructor
  intro T hT
  obtain ⟨T', hT', ⟨e⟩⟩ := (mem_distTriang_op_iff' T).mp hT
  exact isomorphic_distinguished _ (hD.1 T' hT') _ (D.functor.mapTriangle.mapIso e)

end General

local instance thickDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance thickTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance thickRetracts (X : TopCat.{0}) : (testObjects X).IsStableUnderRetracts := by
  dsimp [testObjects]
  infer_instance
local instance semialgebraicGeneratorsNonempty (d : ℕ) : (semialgebraicGenerators d).Nonempty := ⟨0, Or.inl rfl⟩
local instance semialgebraicTriangulated (d : ℕ) : (semialgebraicObjects d).IsTriangulated := by
  dsimp [semialgebraicObjects]
  infer_instance
local instance semialgebraicRetracts (d : ℕ) : (semialgebraicObjects d).IsStableUnderRetracts := by
  dsimp [semialgebraicObjects]
  infer_instance

lemma semialgebraicGenerators_le (d : ℕ) :
    semialgebraicGenerators d ≤ generators (TestSpace.sphere d).top := by
  intro A hA
  rcases hA with hA | ⟨N, K, hK, f, hf, hA⟩
  · exact Or.inl hA
  · exact Or.inr ⟨N, K, hK, f, hA⟩

lemma semialgebraicObjects_le (d : ℕ) :
    semialgebraicObjects d ≤ testObjects (TestSpace.sphere d).top :=
  ObjectProperty.monotone_triangEnvelope (semialgebraicGenerators_le d)

/-- It suffices to compute the duals of the literal compact-source generators.
All shift, triangle, isomorphism and retract steps are handled here. -/
lemma duality_stable_of_generators {j : ℕ} (T : Geometry j)
    (h : ∀ A : TestCategory (TestSpace.sphere (2 * j + 3)).top,
      semialgebraicGenerators (2 * j + 3) A.obj →
        IsSemialgebraicObject T ((T.duality (TestSpace.sphere (2 * j + 3))).obj A)) :
    ∀ A : TestCategory (TestSpace.sphere (2 * j + 3)).top,
      IsSemialgebraicObject T A →
        IsSemialgebraicObject T ((T.duality (TestSpace.sphere (2 * j + 3))).obj A) := by
  let X := (TestSpace.sphere (2 * j + 3)).top
  let D := T.duality (TestSpace.sphere (2 * j + 3))
  letI := D.commShift
  letI := D.additive
  letI : D.functor.IsTriangulated := exact_duality_functor D (T.exact _)
  let F := D.functor ⋙ testInclusion X
  let R := ((semialgebraicObjects (2 * j + 3)).inverseImage F).unop
  letI : R.IsStableUnderRetracts :=
    ⟨fun r hY => (semialgebraicObjects (2 * j + 3)).prop_of_retract (r.op.map F) hY⟩
  letI : R.IsTriangulated := by
    dsimp [R]
    infer_instance
  intro A hA
  exact envelope_lift_le (testObjects X) (semialgebraicGenerators (2 * j + 3))
    (fun Y hY => (generators X).le_triangEnvelope Y
      (semialgebraicGenerators_le _ Y hY)) R
    (fun Y hY => h ⟨Y, _⟩ hY) A hA

end
end Submission.Obl.hs304_semialgebraic_sphere_duality
