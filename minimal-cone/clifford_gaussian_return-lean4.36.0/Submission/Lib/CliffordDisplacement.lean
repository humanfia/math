import Submission.Lib.CliffordGraph
import Submission.Lib.CliffordCollarForm

/-! # Displacement along a spatial coordinate of a lifted graph

Use all five spatial variables as inputs. The displacement has derivative
−1 along the chosen axis, so the graph equation admits a positive definite
spatial principal matrix in these redundant coordinates. Time runs toward
smaller values of the last coordinate.
-/

open CliffordGaussianReturn Set
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordGraph
open Submission.Lib.CliffordCollarForm (Form words op)
open Submission.Lib.CliffordSamples (Word partials)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordDisplacement

def cylinder (o : Point) (R : ℝ) : Set Point :=
  {p | ‖p.1 - o.1‖ ≤ R ∧ p.2 ∈ Icc o.2 (o.2 + R)}

def shift (i : Idx) (U : Profile) (p : Point) : Point :=
  (p.1 + U p • axis i, p.2)

/-- Low derivative bounds and separation from the vertex. -/
structure Control (o : Point) (R M : ℝ) (i : Idx) (U : Profile) : Prop where
  time : 0 ≤ o.2
  smooth : ContDiff ℝ ∞ U
  center : U o = 0
  annulus : ∀ p ∈ cylinder o R, rad (shift i U p) ∈ Icc (1/2 : ℝ) 2
  low : ∀ p ∈ cylinder o R, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j U p‖ ≤ M

/-- A local implicit solution at a unit-section representative. -/
structure Chart (g : Scalar) (z : Base) (R M : ℝ) (i : Idx) (U : Profile) : Prop where
  control : Control (chart g z) R M i U
  zero : ∀ p ∈ cylinder (chart g z) R, profile g (shift i U p) = 0
  transverse : ∀ p ∈ cylinder (chart g z) R, gx (profile g) (shift i U p) i ≠ 0

def slope (i : Idx) (U : Profile) (p : Point) : X := gx U p + axis i

/-- Time rows vanish. The spatial part is the inverse graphical metric. -/
def symbol (v : X) : Form := Matrix.of fun a b =>
  match a, b with
  | some j, some k => (if j = k then 1 else 0) - v j * v k / (1 + dot v v)
  | _, _ => 0

def operator (i : Idx) (U F : Profile) (p : Point) : ℝ :=
  op (symbol (slope i U p)) 2 F p

def Flow (f : Scalar) (o : Point) (R c : ℝ) (i : Idx) (U : Profile) : Prop :=
  ∀ p ∈ cylinder o R,
    let v := slope i U p
    let P := shift i U p
    operator i U U p = c * f (coord P) * Real.sqrt (1 + dot v v) / rad P

/-- The time letter has weight two, each spatial letter has weight one. -/
def weightedWords (m : ℕ) : Finset Word :=
  (words m).filter fun w => w.length + w.count none ≤ m

def energy (m : ℕ) (U : Profile) (p : Point) : ℝ :=
  1 + ∑ w ∈ weightedWords m, partials U w p ^ 2

def dissipation (m : ℕ) (U : Profile) (p : Point) : ℝ :=
  ∑ w ∈ weightedWords m, dot (gx (partials U w) p) (gx (partials U w) p)

/-- Squared residuals of the differentiated rows, at one point. -/
def Rows (m : ℕ) (C : ℝ) (i : Idx) (U : Profile) (p : Point) : Prop :=
  (∑ w ∈ weightedWords m, operator i U (partials U w) p ^ 2) ≤
    C * (energy m U p + dissipation m U p)

/-- The two successive row estimates and recovery of the pure time derivative. -/
def RowEstimates (f : Scalar) (R M : ℝ) : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ K : ℝ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (o : Point) (i : Idx) (U : Profile), Control o R M i U →
    ∀ c : ℝ, |c| ≤ 1 → Flow f o R c i U →
    ∀ p ∈ cylinder o R, energy (m-1) U p ≤ K →
      Rows m C i U p ∧ Rows (m-1) C i U p ∧
      energy m U p ≤ C * (1 + dissipation (m-1) U p)

end Submission.Lib.CliffordDisplacement
