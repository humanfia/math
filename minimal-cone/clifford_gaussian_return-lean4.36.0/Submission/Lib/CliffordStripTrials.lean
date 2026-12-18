import Submission.Lib.CliffordWindow
import Submission.Lib.CliffordPolynomial

/-! # Finite trials on a single fixed strip

The trial arrays are evaluated away from the tip. The limits use bounds
on the closed triangle, independent of how a solution is extended.
-/
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordPolynomial (error)
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordStripTrials

def domain : Set (ℝ × ℝ) := {p | |p.2| ≤ p.1 ∧ p.1 ≤ 1}

structure Margins (c : ℝ) (A : Function2) : Prop where
  even : ∀ r q : ℝ, A (r,-q) = A (r,q)
  lower : ∀ p ∈ domain, c ≤ A p
  slope : ∀ p ∈ domain, c ≤ dt (time A) p
  upper : ∀ p ∈ domain, |p.2| * A p ^ 2 ≤ 1 - c
  window : Window A

/-- A classical solution with bounds through order three on the triangle. -/
structure Low (c M l : ℝ) (A : Function2) : Prop where
  regular : ContDiff ℝ 3 A
  margins : Margins c A
  bounds : ∀ j : ℕ, j ≤ 3 → ∀ p ∈ domain, ‖iteratedFDeriv ℝ j A p‖ ≤ M
  equation : Equation l A

abbrev Row (n : ℕ) := Fin (n+1) × Fin (2*n+3)

def radius {n : ℕ} (i : Row n) : ℝ := ((i.1.val : ℝ) + 1) * error n

def angle {n : ℕ} (i : Row n) : ℝ := (i.2.val : ℝ) * error n - 1

def residual (l : ℝ) (n : ℕ) (A : Function2) (i : Row n) : ℝ :=
  op l (radius i) (angle i) (jet (shape A) (radius i,angle i))

abbrev Weights (m : ℕ) := Fin (m+1) → ℝ

def simplex (m : ℕ) : Set (Weights m) := {θ | (∀ j, 0 ≤ θ j) ∧ ∑ j, θ j = 1}

def mix {m : ℕ} (P : Fin (m+1) → Function2) (θ : Weights m) : Function2 :=
  ∑ j, θ j • P j

/-- A support inequality for finite residuals, with squared Euclidean tolerance. -/
def Descent {m n : ℕ} (F : Weights m → Row n → ℝ) (D : Fin (m+1) → Row n → ℝ) : Prop :=
  ∀ θ ∈ simplex m, ∃ j, 2 * (∑ i, F θ i * ((∑ a, θ a * D a i) - D j i)) ≥
    (∑ i, (F θ i)^2) - (error n)^2

/-- The simplex and labels may depend on both the scale and the refinement. -/
def Stage (c M l : ℝ) (n : ℕ) : Prop :=
  ∃ (m : ℕ) (P : Fin (m+1) → Function2) (D : Fin (m+1) → Row n → ℝ),
    (∀ θ ∈ simplex m, ContDiff ℝ 4 (mix P θ) ∧ Margins c (mix P θ) ∧
      ∀ j : ℕ, j ≤ 4 → ∀ p, ‖iteratedFDeriv ℝ j (mix P θ) p‖ ≤ M) ∧
    ContinuousOn (residual l n ∘ mix P) (simplex m) ∧
    Descent (residual l n ∘ mix P) D

end Submission.Lib.CliffordStripTrials
