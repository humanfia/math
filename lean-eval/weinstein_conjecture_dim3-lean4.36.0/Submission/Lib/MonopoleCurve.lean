import Submission.Lib.FramedMonopole

/-! # Local coordinates and critical values for a family of contact monopoles -/

noncomputable section

namespace Submission.Lib.MonopoleCurve

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Irreducibility for a solution means its spinor is nonzero as a section. -/
def IrreducibleAt (h : OneForm I (M := M)) (r : ℝ) (u : Configuration I M) : Prop :=
  Solves g h r u ∧ u.spinor ≠ 0

/-- Triviality of the extended Hessian cokernel after adjoining the real coupling column. -/
def ParameterRegular (r : ℝ) (u : Configuration I M) : Prop :=
  ∀ v : M → Variation, Eigen g r u 1 0 v →
    (∫ x, ∑ j, g.frame.components a x j * (v x).1 j ∂g.vol) = 0 → v = 0

/-- A uniform neighborhood in the coefficients of the potential and spinor of two representatives. -/
def InTube (f : Frame I M) (u w : Configuration I M) (δ : ℝ) : Prop :=
  ∀ x, ‖f.components w.potential x - f.components u.potential x‖ < δ ∧
    ‖w.spinor x - u.spinor x‖ < δ

/-- The unshifted critical value in the physical normalization. -/
def criticalValue (h : OneForm I (M := M)) (r : ℝ) (u : Configuration I M) : ℝ :=
  (charge g h u - r * energy g 0 u) / 2

/-- A solution at this coupling realizes both the critical value and its energy derivative. -/
def Realized (h : OneForm I (M := M)) (d : ℤ) (s : ℝ) (v : C(ℝ, ℝ)) : Prop :=
  ∃ u : Configuration I M, Solves g h s u ∧ HasGrading g s u d ∧
    v s = criticalValue g h s u ∧ HasDerivAt (⇑v) (-(energy g 0 u) / 2) s

/-- One-sided approach to a real coupling, with orientation σ = 1 or σ = -1. -/
def side (r σ : ℝ) : Filter ℝ := 𝓝[{s | 0 < σ * (s-r)}] r

/-- A real function on one side of r is analytic in some positive integral root
of the oriented displacement. The analytic extension is defined across zero. -/
def RootGerm (r σ : ℝ) (v : C(ℝ, ℝ)) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧
    ∀ᶠ s in side r σ, v s = f ((σ * (s-r)) ^ (1 / (n : ℝ)))

end Submission.Lib.MonopoleCurve
