import Submission.Lib.CliffordChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Signed graphs for continuation of a transverse profile

Adapted from: here:o002
The residual and the moving zero test come from x0007's CliffordContinuation
draft (7016b46). The graph convention fixes the extension away from the
original zeros on the nonnegative half-space.
-/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGauge
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn

abbrev Point := X × ℝ

/-- Section of the rays of weighted dilation through the nonnegative region. -/
def unitSection : Set Point := {p | 0 ≤ p.2 ∧ dot p.1 p.1 + p.2 = 1}

/-- Starting at a zero on the section, move in a transverse direction.
For s ≤ 1/2 this motion preserves both |x| and s. -/
def tube (H : Profile) (p : Point) (r : ℝ) : Point :=
  let g := gx H p
  let b := (dot p.1 p.1 + Real.smoothTransition (2 * p.2 - 1))⁻¹
  let v := g - (b * dot p.1 g) • p.1
  ((Real.sqrt (1 + b * r^2 * dot v v))⁻¹ • (p.1 + r • v), p.2)

/-- Signed graph directions on the whole dilation cone, cut off inside
the tube of width δ and bounded through order three on the section. -/
def InBall (H : Profile) (δ : ℝ) (V : Profile) : Prop :=
  Variation V ∧
  (∀ q ∈ unitSection, H q = 0 → ∀ r : ℝ, |r| < δ →
    V (tube H q r) = (1 - Real.smoothTransition (4 * (r / δ)^2 - 1)) * V q) ∧
  (∀ p : Point, 0 ≤ p.2 → V p ≠ 0 →
    ∃ q ∈ unitSection, H q = 0 ∧ ∃ r : ℝ, |r| < δ ∧ ∃ a : ℝ, 0 < a ∧
      p = (a • (tube H q r).1, a^2 * (tube H q r).2)) ∧
  ∀ j : ℕ, j ≤ 3 → ∀ p ∈ unitSection, ‖iteratedFDeriv ℝ j V p‖ ≤ 1

def StrictBall (V : Profile) : Prop :=
  ∀ j : ℕ, j ≤ 3 → ∀ p ∈ unitSection, ‖iteratedFDeriv ℝ j V p‖ < 1

/-- Interpolate the defect at H to zero on the moving level set. -/
def residual (H : Profile) (l t : ℝ) (U : Profile) (p : Point) : ℝ :=
  equation l U p - t * (equation l H p - equation 0 H p)

def OnPath (H : Profile) (l t : ℝ) (U : Profile) : Prop :=
  ∀ p : Point, 0 ≤ p.2 → p ≠ 0 → U p = 0 → residual H l t U p = 0

/-- A first order test on the moving zero set. The quadratic change of
parameter has derivative zero and also allows the test at l = 0. -/
def Detected (H : Profile) (l t : ℝ) (U V : Profile) : Prop :=
  ∃ q : ℝ → Point, ContDiffAt ℝ 1 q 0 ∧
    (∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ (q s).2 ∧ q s ≠ 0 ∧ (U + s • V) (q s) = 0) ∧
    deriv (fun s => residual H (l + s^2) t (U + s • V) (q s)) 0 ≠ 0

/-- Only the normalized solutions and edge directions invisible to the
linearization at those solutions need uniform derivative estimates. -/
def samples (H : Profile) (δ : ℝ) (N : ℕ) : Set Profile :=
  {V | InBall H δ V ∧ ∃ k ≥ N, ∃ t ∈ Icc (0:ℝ) 1,
    let e := Real.sqrt (scale k)
    OnPath H (e^2) t (H + e • V) ∨
      ¬ StrictBall V ∧ ∃ U : Profile, InBall H δ U ∧ OnPath H (e^2) t (H + e • U) ∧
        ¬ Detected H (e^2) t (H + e • U) V}

/-- Bounds on the indicated part of the section, uniform in V. -/
def JetBounds (S : Set Profile) (a : ℝ) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, ∀ V ∈ S, ∀ p ∈ unitSection, a ≤ p.2 →
    ‖iteratedFDeriv ℝ j V p‖ ≤ C

end Submission.Lib.CliffordGauge
