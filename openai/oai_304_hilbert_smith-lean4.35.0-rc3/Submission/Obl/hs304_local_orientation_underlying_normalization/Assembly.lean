import Submission.Obl.hs304_local_orientation_underlying_normalization.Rescale

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_orientation_underlying_normalization

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304FiniteConstantForms

noncomputable section

local instance assemblyDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance assemblyAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance assemblyLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- The scalar equation needed to normalize square homeomorphisms. -/
def SquareScalarCondition
    (c : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f), ℝ) : Prop :=
  ∀ (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (_hU : _root_.IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (r : U ≃ₜ U) (hr : IsProperMap ((r.trans r) : C(U, U))),
    (c (TestSpace.euclideanOpen (2 * j + 3) U)
      (TestSpace.euclideanOpen (2 * j + 3) U) ((r.trans r) : C(U, U)) hr) ^ 2 •
      ((canonicalHomeoIso M U U (r.trans r) hr).hom ≫ (localPositiveLine M U).pairing.hom ≫
        (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map
          (canonicalHomeoIso M U U (r.trans r) hr).hom) =
      ((M.proper (TestSpace.euclideanOpen (2 * j + 3) U)
        (TestSpace.euclideanOpen (2 * j + 3) U) ((r.trans r) : C(U, U)) hr).toDualityFunctor.mapForm
          (localPositiveLine M U).toForm).pairing.hom

/-- A family satisfying the square scalar equation gives orientation transport
for the literal update of the proper underlying comparisons. -/
theorem orientationTransport_of_scalar_family
    (c : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f), ℝ)
    (hc : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f), c X Y f hf ≠ 0)
    (hs : SquareScalarCondition M c) :
    Nonempty (OrientationTransport j L (rescaledTheory M c hc)) := by
  refine ⟨{ line := localPositiveLine (rescaledTheory M c hc), square := ?_ }⟩
  intro U hU r hr
  rw [canonicalHomeoIso_rescaled M c hc U U (r.trans r) hr]
  change (c (TestSpace.euclideanOpen (2 * j + 3) U)
      (TestSpace.euclideanOpen (2 * j + 3) U) ((r.trans r) : C(U, U)) hr • (canonicalHomeoIso M U U (r.trans r) hr).hom) ≫
      (localPositiveLine M U).pairing.hom ≫
        (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map
          (c (TestSpace.euclideanOpen (2 * j + 3) U)
      (TestSpace.euclideanOpen (2 * j + 3) U) ((r.trans r) : C(U, U)) hr • (canonicalHomeoIso M U U (r.trans r) hr).hom) =
    ((M.proper (TestSpace.euclideanOpen (2 * j + 3) U)
      (TestSpace.euclideanOpen (2 * j + 3) U) ((r.trans r) : C(U, U)) hr).toDualityFunctor.mapForm
        (localPositiveLine M U).toForm).pairing.hom
  rw [M.linear]
  simpa only [Linear.smul_comp, Linear.comp_smul, smul_smul, pow_two] using hs U hU r hr

end
end Submission.Obl.hs304_local_orientation_underlying_normalization
