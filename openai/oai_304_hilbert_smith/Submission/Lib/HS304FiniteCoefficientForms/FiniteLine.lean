-- Adapted from: here:o200
-- Finite coefficient and reflection helpers developed by x0769.
import Submission.Lib.HS304FiniteConstantForms
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304FiniteCoefficientForms

open CategoryTheory Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304FiniteConstantForms

noncomputable section

/-- The coefficient of an actual pairing on the real line. -/
def finiteLineScalar (b : realLine ≅ finiteVectorDual.obj (op realLine)) : ℝ :=
  b.hom.hom.hom 1 1

theorem finiteLine_pairing_apply (b : realLine ≅ finiteVectorDual.obj (op realLine))
    (x y : ℝ) : b.hom.hom.hom x y = finiteLineScalar b * x * y := by
  have hx := (b.hom.hom.hom).map_smul x (1 : ℝ)
  have hy := (b.hom.hom.hom 1).map_smul y (1 : ℝ)
  have hx' := congrArg (fun f : Module.Dual ℝ ℝ => f y) hx
  simp only [smul_eq_mul, mul_one, LinearMap.smul_apply] at hx' hy
  rw [hx', hy]
  dsimp [finiteLineScalar]
  ring

theorem finiteLineScalar_ne_zero (b : realLine ≅ finiteVectorDual.obj (op realLine)) :
    finiteLineScalar b ≠ 0 := by
  intro h
  have hb : b.hom.hom.hom 1 = 0 := by
    apply LinearMap.ext
    intro y
    rw [finiteLine_pairing_apply, h]
    simp
  have hi := congrArg (fun f : realLine ⟶ realLine => f.hom.hom 1) b.hom_inv_id
  change b.inv.hom.hom (b.hom.hom.hom 1) = 1 at hi
  rw [hb, map_zero] at hi
  exact zero_ne_one hi

/-- Every nonsingular real line pairing is positive or negative after an
actual linear change of coordinates. -/
theorem finiteLine_pairing_signed (b : realLine ≅ finiteVectorDual.obj (op realLine)) :
    (∃ e : realLine ≅ realLine,
      e.hom ≫ positiveLineIso.hom ≫ finiteVectorDual.map e.hom.op = b.hom) ∨
    (∃ e : realLine ≅ realLine,
      e.hom ≫ positiveLineIso.hom ≫ finiteVectorDual.map e.hom.op = -b.hom) := by
  rcases lt_or_gt_of_ne (finiteLineScalar_ne_zero b) with hn | hp
  · right
    let r := Real.sqrt (-finiteLineScalar b)
    have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hn))
    let e : realLine ≅ realLine := (LinearEquiv.smulOfNeZero ℝ ℝ r hr).toFGModuleCatIso
    refine ⟨e, ?_⟩
    apply FGModuleCat.hom_ext
    apply LinearMap.ext₂
    intro x y
    change (r * x) * (r * y) = -(b.hom.hom.hom x y)
    rw [finiteLine_pairing_apply]
    have hs : r ^ 2 = -finiteLineScalar b := Real.sq_sqrt (le_of_lt (neg_pos.mpr hn))
    calc
      _ = r ^ 2 * (x * y) := by ring
      _ = _ := by rw [hs]; ring
  · left
    let r := Real.sqrt (finiteLineScalar b)
    have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
    let e : realLine ≅ realLine := (LinearEquiv.smulOfNeZero ℝ ℝ r hr).toFGModuleCatIso
    refine ⟨e, ?_⟩
    apply FGModuleCat.hom_ext
    apply LinearMap.ext₂
    intro x y
    change (r * x) * (r * y) = b.hom.hom.hom x y
    rw [finiteLine_pairing_apply]
    have hs : r ^ 2 = finiteLineScalar b := Real.sq_sqrt (le_of_lt hp)
    calc
      _ = r ^ 2 * (x * y) := by ring
      _ = _ := by rw [hs]; ring

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

local instance finiteLineDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance finiteLineTriangulated {X : TestSpace} (A : LocalCategoryData X) :
    A.objects.IsTriangulated := A.triangulated

/-- The signed classification transports through the specified finite
constant functor, with its pinned positive evaluation pairing. -/
theorem finiteConstantLine_signed
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (b : realLine ≅ finiteVectorDual.obj (op realLine))
    (hb : b.hom = (finiteVectorBidual.app realLine).hom ≫ finiteVectorDual.map b.hom.op) :
    Nonempty ((finiteConstantForm M U realLine b hb).Isometry (localPositiveLine M U).toForm) ∨
      (finiteConstantForm M U realLine b hb).IsOpposite (localPositiveLine M U).toForm := by
  rcases finiteLine_pairing_signed b with ⟨e, he⟩ | ⟨e, he⟩
  · exact Or.inl ⟨finiteConstantForm_isometry M U realLine realLine b positiveLineIso
      hb positiveLine_symmetric e he⟩
  · exact Or.inr (finiteConstantForm_opposite M U realLine realLine b positiveLineIso
      hb positiveLine_symmetric e he)

/-- A finite local line has integral coefficient +1 or -1 relative to the
pinned positive line in the actual local Witt quotient. -/
theorem finiteConstantLine_class_signed
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (b : realLine ≅ finiteVectorDual.obj (op realLine))
    (hb : b.hom = (finiteVectorBidual.app realLine).hom ≫ finiteVectorDual.map b.hom.op) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      wittClass (M.duality (TestSpace.euclideanOpen (2 * j + 3) U))
        (finiteConstantForm M U realLine b hb) =
      s • wittClass (M.duality (TestSpace.euclideanOpen (2 * j + 3) U))
        (localPositiveLine M U).toForm := by
  rcases finiteConstantLine_signed M U b hb with h | he
  · obtain ⟨e⟩ := h
    refine ⟨1, Or.inl rfl, ?_⟩
    simpa only [one_zsmul] using
      Submission.Lib.HS304SemialgebraicWitt.nativeWittClass_isometry _ e
  · refine ⟨-1, Or.inr rfl, ?_⟩
    simpa only [neg_one_zsmul] using
      eq_neg_of_add_eq_zero_left
        (Submission.Lib.HS304SemialgebraicWitt.nativeWittClass_opposite _ he)

end
end Submission.Lib.HS304FiniteCoefficientForms
