import Submission.Lib.CliffordProfile.Operator

/-! # Signed profiles for the Clifford return

The variables are the five fixed coordinates and the scaled squared radius
of the extra block. Only nonnegative squared radii are used. Smooth extensions
to negative values near the cap are included for taking ordinary derivatives.
-/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology ENNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordProfile

/-- The reduced PDE, including the degenerate face. -/
def Solves (l : ℝ) (H : Profile) : Prop :=
  ∀ p : X × ℝ, 0 ≤ p.2 → p ≠ 0 → H p = 0 → equation l H p = 0

/-- Basic profile conditions independent of the dimension parameter. -/
structure Admissible (H : Profile) : Prop where
  smooth : ContDiffOn ℝ ∞ H {0}ᶜ
  homog : Weighted H
  blocks : ∀ x y s, 0 ≤ s → sameBlocks x y → H (x,s) = H (y,s)
  odd : ∀ x s, 0 ≤ s → H (swap x,s) = -H (x,s)
  nonflat : ∃ x, slice H x = 0 ∧ x 4 ≠ 0
  regular : ∀ p : X × ℝ, 0 ≤ p.2 → p ≠ 0 → H p = 0 → 0 < dot (gx H p) (gx H p)

abbrev Y := E (Fin 4)
abbrev Param := Y × ℝ → X

/-- A simultaneous parametrization of all slices, including the limiting cone.
At s=0 the vertex belongs to the range, but smoothness and rank are only
required away from the vertex. -/
structure Parametrizes (H : Profile) (J : Param) : Prop where
  smooth : ContDiffOn ℝ ∞ J {0}ᶜ
  homog : ∀ v s, 0 ≤ s → ∀ a : ℝ, 0 < a → J (a • v, a^2 * s) = a • J (v,s)
  radius : ∀ v s, 0 ≤ s → dot (J (v,s)) (J (v,s)) = dot v v
  inj : ∀ s, 0 ≤ s → Function.Injective (fun v => J (v,s))
  rank : ∀ v s, 0 ≤ s → (v,s) ≠ (0 : Y × ℝ) →
    Function.Injective (fderiv ℝ (fun w => J (w,s)) v)
  image : ∀ s, 0 ≤ s → range (fun v => J (v,s)) = {x | H (x,s) = 0}

end Submission.Lib.CliffordProfile
