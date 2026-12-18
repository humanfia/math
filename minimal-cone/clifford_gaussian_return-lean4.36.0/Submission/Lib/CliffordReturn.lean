import Submission.Lib.CliffordProfile
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Transverse profiles and the area comparison

The same compact section of the weighted dilation is used for the two-jet
bounds, the parametrization estimates and the limiting Jacobian. The last
column of the Gram matrix represents the axial direction parallel to Z.
All the other axial directions contribute an identity block.
-/

open CliffordGaussianReturn Submission.Lib.CliffordProfile
open scoped ContDiff ENNReal

set_option autoImplicit false
namespace Submission.Lib.CliffordReturn
noncomputable section

/-- Regular intersection with the spheres at fixed s, away from the center. -/
def Transverse (H : Profile) : Prop :=
  ∀ (x : X) (s : ℝ), 0 ≤ s → x ≠ 0 → H (x,s) = 0 →
    ∃ v : X, dot x v = 0 ∧ fderiv ℝ H (x,s) (v,0) ≠ 0

/-- Test deformations have the same homogeneity and sign character as H. -/
def Variation (V : Profile) : Prop :=
  ContDiffOn ℝ ∞ V {0}ᶜ ∧
  Weighted V ∧
  (∀ x y s, 0 ≤ s → sameBlocks x y → V (x,s) = V (y,s)) ∧
  (∀ x s, 0 ≤ s → V (swap x,s) = -V (x,s))

/-- Vanishing of the Gaussian linearization evaluated along moving zeros
forces the signed variation to have zero normal displacement there. -/
def Nondegenerate (H : Profile) : Prop :=
  ∀ V : Profile, Variation V →
    (∀ p : X × ℝ, 0 ≤ p.2 → p ≠ 0 → H p = 0 →
      dot (gx H p) (gx H p) * deriv (fun t : ℝ => equation 0 (H + t • V) p) 0 =
        V p * fderiv ℝ (equation 0 H) p (gx H p, 0)) →
    ∀ p : X × ℝ, 0 ≤ p.2 → p ≠ 0 → H p = 0 → V p = 0

/-- Control of two derivatives on the compact section and of all orders
on compact subsets of the affine chart. -/
def Converges (P : ℕ → Profile) (H : Profile) : Prop :=
  (∀ j : ℕ, j ≤ 2 → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
    ∀ p : X × ℝ, 0 ≤ p.2 → dot p.1 p.1 + p.2 = 1 →
      ‖iteratedFDeriv ℝ j (P k) p - iteratedFDeriv ℝ j H p‖ < ε) ∧
  ∀ C : Set X, IsCompact C → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
    ∀ x ∈ C, ‖iteratedFDeriv ℝ j (slice (P k)) x - iteratedFDeriv ℝ j (slice H) x‖ < ε

/-- Uniform first derivative convergence is the only convergence of the
parametrizations needed in the area comparison. -/
def DerivativesConverge (A : ℕ → Param) (J : Param) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
    ∀ p : Y × ℝ, 0 ≤ p.2 → dot p.1 p.1 + p.2 = 1 →
      ‖fderiv ℝ (A k) p - fderiv ℝ J p‖ < ε

/-- One column for each of the four disk coordinates and one for the
direction of the axial vector. Only the X component is recorded. -/
def column (J : Param) (l : ℝ) (v : Y) (s : ℝ) : Option (Fin 4) → X
  | some i => fderiv ℝ J (v,s) (axis i, 0)
  | none => (2 * Real.sqrt (l * s)) • fderiv ℝ J (v,s) (0,1)

/-- Gram Jacobian including the radial axial column. It specializes to
the four-dimensional slice Jacobian at l=0 and s=1. -/
def jac (J : Param) (l : ℝ) (v : Y) (s : ℝ) : ℝ≥0∞ :=
  let c := column J l v s
  let G : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ :=
    Matrix.of fun i j => dot (c i) (c j) + if i = none ∧ j = none then 1 else 0
  ENNReal.ofReal (Real.sqrt G.det)

def standard (n : ℕ) : MeasureTheory.Measure (E (Fin n)) :=
  MeasureTheory.Measure.pi (fun _ => ProbabilityTheory.gaussianReal 0 1)

def diskMean (J : Param) : ℝ≥0∞ :=
  ∫⁻ v, jac J 0 v 1 ∂standard 4

def linkMean (k : ℕ) (J : Param) : ℝ≥0∞ :=
  ∫⁻ v, ∫⁻ z, jac J (scale k) v (scale k * dot z z) ∂standard k ∂standard 4

end
end Submission.Lib.CliffordReturn
