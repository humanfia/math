import Submission.Lib.CliffordGraph.Motion

/-! # A prescribed Gaussian mean curvature on a moving graph

The parameter t multiplies a fixed smooth prescription on the whole
coordinate plane. The tests only concern traces on the current graph.
The two linear equations use parameter velocities zero and one. -/
open Submission.Lib.CliffordJacobi
open Set
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGraph

def SmoothOdd (g : Scalar) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ z, g (turn z) = -g z

/-- Bound the extension on a fixed square containing all the graph domains. -/
def Bound (k : Scalar) (r : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 3 → ∀ z : Base, ‖z‖ ≤ 2 → ‖iteratedFDeriv ℝ j k z‖ ≤ r

def Near (a : Scalar) (η : ℝ) (g : Scalar) : Prop :=
  SmoothOdd g ∧ Bound (g - a) η

structure Margins (g : Scalar) (δ : ℝ) : Prop where
  center : δ ≤ |fderiv ℝ g (0,0) (0,1)|
  pole : ∀ y : ℝ, y^2 ≤ 1 → δ * |y| ≤ |g (0,y)|
  side : ∀ z ∈ domain g, |g z| = z.1 →
    δ * z.1 ≤ |2*z.2*g z + fderiv ℝ g z (-2*z.2*z.1,z.1)|

/-- The factor |∇H|³ prescribes weighted mean curvature independently of
the choice of positive multiplier of the defining function. -/
def defect (f : Scalar) (t : ℝ) (g : Scalar) (z : Base) : ℝ :=
  residual g z - t * f z * (Real.sqrt (Q (profile g) (chart g z)))^3

def Prescribed (f : Scalar) (t : ℝ) (g : Scalar) : Prop :=
  ∀ z ∈ domain g, defect f t g z = 0

/-- All geometric inequalities are required throughout the closed ball. -/
structure Seed (a f : Scalar) (η δ : ℝ) : Prop where
  radius : 0 < η
  margin : 0 < δ
  anchor : SmoothOdd a
  forcing : SmoothOdd f
  initial : Prescribed f 1 a
  stable : ∀ g, Near a η g → Margins g δ

def Linearized (f : Scalar) (t : ℝ) (g k : Scalar) (b : ℝ) : Prop :=
  ∀ z ∈ core g, deriv (fun τ : ℝ => defect f (t + τ*b) (g + τ • k) z) 0 = 0

/-- Only a priori bounds. Neither equation is assumed solvable. -/
def Estimate (a f : Scalar) (η t : ℝ) : Prop :=
  ∀ g, Near a η g → Prescribed f t g →
    ∀ k, Trace g k →
      (Linearized f t g k 0 → ∀ z ∈ domain g, k z = 0) ∧
      (0 < t → Linearized f t g k 1 →
        ∃ e : Scalar, SmoothOdd e ∧ EqOn e k (domain g) ∧ Bound e (η/2))

variable {a f g : Scalar} {η δ : ℝ}

theorem near_self (ha : SmoothOdd a) (hη : 0 ≤ η) : Near a η a := by
  refine ⟨ha,?_⟩
  rw [sub_self]
  intro j _ z _
  simpa only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero] using hη

theorem Margins.shape (hm : Margins g δ) (hd : 0 < δ) (hg : SmoothOdd g) : Shape g :=
  ⟨hg.1,hg.2,abs_pos.mp (hd.trans_le hm.center),
    fun y hy hy' => abs_pos.mp ((mul_pos hd (abs_pos.mpr hy')).trans_le (hm.pole y hy)),
    fun z hz hq he => abs_pos.mp ((mul_pos hd hq).trans_le (hm.side z hz he))⟩

theorem prescribed_zero (f : Scalar) (hg : ContDiff ℝ ∞ g) :
    Prescribed f 0 g ↔ Equation g := by
  rw [equation_iff_residual hg]
  delta Prescribed defect
  simp only [zero_mul,sub_zero]

theorem linearized_zero (f g k : Scalar) :
    Linearized f 0 g k 0 ↔
      ∀ z ∈ core g, deriv (fun τ : ℝ => residual (g + τ • k) z) 0 = 0 := by
  delta Linearized defect
  simp only [mul_zero,zero_add,zero_mul,sub_zero]

end Submission.Lib.CliffordGraph
