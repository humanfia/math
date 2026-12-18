-- Adapted from: here:o002
import Submission.Lib.CliffordGraph
import Submission.Lib.CliffordRim

/-! # Continuation with a prescribed curvature term

The path and moving test extend CliffordGauge (o002). The force and its
Gaussian equation follow x0117's Ambient.lean on o044. The graph amplitude
e can remain fixed while the scale of the differential operator tends to zero.
-/
open Filter Set Submission.Lib
open Submission.Lib.CliffordGraph Submission.Lib.CliffordProfile
open Submission.Lib.CliffordGauge (Point InBall StrictBall unitSection)
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordPrescribedPath

def force (f : Scalar) (U : Profile) (p : Point) : ℝ :=
  f (coord p) / rad p * (Real.sqrt (CliffordJacobi.Q U p)) ^ 3

def Forced (f : Scalar) (t : ℝ) (U : Profile) : Prop :=
  ∀ p : Point, 0 ≤ p.2 → p ≠ 0 → U p = 0 → equation 0 U p = t * force f U p

/-- The shift u lowers the prescribed parameter. The coefficient b
interpolates the regularization error of the reference profile H. -/
def residual (f : Scalar) (t : ℝ) (H : Profile) (l u b : ℝ) (U : Profile) (p : Point) : ℝ :=
  CliffordGauge.residual H l b U p - (t - u) * force f U p

def OnPath (f : Scalar) (t : ℝ) (H : Profile) (l u b : ℝ) (U : Profile) : Prop :=
  ∀ p : Point, 0 ≤ p.2 → p ≠ 0 → U p = 0 → residual f t H l u b U p = 0

/-- A nonzero derivative along some curve of zeros. -/
def Detected (f : Scalar) (t : ℝ) (H : Profile) (l u b : ℝ) (U W : Profile) : Prop :=
  ∃ q : ℝ → Point, ContDiffAt ℝ 1 q 0 ∧
    (∀ᶠ a in 𝓝 (0:ℝ), 0 ≤ (q a).2 ∧ q a ≠ 0 ∧ (U + a • W) (q a) = 0) ∧
    deriv (fun a => residual f t H (l + a^2) u b (U + a • W) (q a)) 0 ≠ 0

/-- At a zero with positive height the derivative along any moving
representative detects the given nonzero trace. See x0117, o044, Detect.lean. -/
def DetectsAtZero (f : Scalar) (t : ℝ) (H : Profile) : Prop :=
  ∀ V : Profile, CliffordReturn.Variation V →
    (∃ p : Point, 0 ≤ p.2 ∧ p ≠ 0 ∧ H p = 0 ∧ V p ≠ 0) →
    ∃ p : Point, 0 < p.2 ∧ p ≠ 0 ∧ H p = 0 ∧
      ∀ q : ℝ → Point, q 0 = p → DifferentiableAt ℝ q 0 →
        (∀ᶠ a : ℝ in 𝓝 0, (H + a • V) (q a) = 0) →
          deriv (fun a : ℝ => equation 0 (H + a • V) (q a) -
            t * force f (H + a • V) (q a)) 0 ≠ 0

/-- Positive regularization at most quadratic in the graph amplitude. -/
def Allowed (N k : ℕ) (e : ℝ) : Prop :=
  N ≤ k ∧ 2 ≤ k ∧ 0 < e ∧ e ≤ Real.sqrt (scale N) ∧ scale k ≤ e^2

/-- Include both solutions and undetected edge fields at solutions. -/
def samples (f : Scalar) (t : ℝ) (H : Profile) (δ : ℝ) (N : ℕ) : Set Profile :=
  {V | InBall H δ V ∧ ∃ (k : ℕ) (e : ℝ), Allowed N k e ∧
    ∃ u ∈ Icc 0 e, ∃ b ∈ Icc (0:ℝ) 1,
      OnPath f t H (scale k) u b (H + e • V) ∨
        ¬ StrictBall V ∧ ∃ U : Profile, InBall H δ U ∧
          OnPath f t H (scale k) u b (H + e • U) ∧
          ¬ Detected f t H (scale k) u b (H + e • U) V}

/-- The two conditions needed to continue a solution at fixed scale. -/
def Clear (f : Scalar) (t : ℝ) (H : Profile) (δ l e u b : ℝ) (V : Profile) : Prop :=
  StrictBall V ∧ ∀ W : Profile, InBall H δ W → ¬ StrictBall W →
    Detected f t H l u b (H + e • V) W

/-- Solvability at parameter θ of a path with total decrement s. -/
def Reach (f : Scalar) (t : ℝ) (H : Profile) (δ l e s θ : ℝ) : Prop :=
  ∃ V : Profile, InBall H δ V ∧ OnPath f t H l (θ*s) (1-θ) (H + e • V)

/-- The shift contributes only to the lower term of the equation at the rim. -/
def eval (P : CliffordRim.Law) (G : CliffordRim.Args → ℝ)
    (l u b : ℝ) (w : Profile) (p : Point) : ℝ :=
  P.eval l b w p + u * G (p,l,b,w p,fderiv ℝ w p)

/-- A common law on a neighborhood of each rim zero. The baseline
prescription is already incorporated in the regular law P. -/
def RimLaws (f : Scalar) (t : ℝ) (H : Profile) (δ : ℝ) : Prop :=
  ∀ o ∈ unitSection, o.2 = 0 → H o = 0 →
    ∃ (P : CliffordRim.Law) (G : CliffordRim.Args → ℝ), CliffordRim.Regular P o ∧
      (∀ b ∈ Icc (0:ℝ) 1, ∀ᶠ z in 𝓝 ((o,0,b,0) : CliffordRim.Args), ContDiffAt ℝ ∞ G z) ∧
      ∀ᶠ z in 𝓝 (o,(0:ℝ)), 0 ≤ z.1.2 → 0 < z.2 →
        ∀ l ∈ Icc 0 (z.2^2), ∀ u ∈ Icc 0 z.2, ∀ b ∈ Icc (0:ℝ) 1,
        ∀ V : Profile, InBall H δ V → OnPath f t H l u b (H + z.2 • V) →
          eval P G l u b (z.2 • V) z.1 = 0 ∧
          ∀ W : Profile, InBall H δ W → ¬ Detected f t H l u b (H + z.2 • V) W →
            deriv (fun a : ℝ => eval P G (l + a^2) u b (z.2 • V + a • W) z.1) 0 = 0

end Submission.Lib.CliffordPrescribedPath
