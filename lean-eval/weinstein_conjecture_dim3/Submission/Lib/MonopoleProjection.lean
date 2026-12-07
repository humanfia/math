import Submission.Lib.MonopoleCurve

/-! # Perturbing forms and the two projections of the irreducible solution space -/

noncomputable section
namespace Submission.Lib.MonopoleProjection

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open MeasureTheory
open scoped Manifold ContDiff

/-- The coefficient space for a sequence of smooth test forms. -/
abbrev Parameters := Lp ℝ 2 (Measure.count : Measure ℕ)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] [CompactSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}

/-- A bounded linear family of magnetic forcings with smooth, norm-controlled primitives.
Its tests detect the same continuous annihilators as all smooth curls. -/
structure CurlFamily (g : Background a c) where
  form : Parameters → OneForm I (M := M)
  force : Parameters →L[ℝ] C(M, Fin 3 → ℝ)
  force_eq (p : Parameters) (x : M) : force p x = g.frame.curl (g.frame.components (form p)) x
  small (p : Parameters) : g.frame.Small (form p) ‖p‖
  total (b : C(M, Fin 3 → ℝ)) :
    (∀ p : Parameters, (∫ x, ∑ j, b x j * force p x j ∂g.vol) = 0) →
    ∀ k : OneForm I (M := M), (∫ x, ∑ j, b x j * g.frame.curl (g.frame.components k) x j ∂g.vol) = 0

/-- In a stabilized implicit-function chart, the free variables are one perturbation
parameter and finitely many real coordinates. Both physical projections use this chart. -/
structure Chart where
  dim : ℕ
  source : Set (Parameters × (Fin dim → ℝ))
  isOpen_source : IsOpen source
  parameter : Parameters × (Fin dim → ℝ) → Parameters
  coupling : Parameters × (Fin dim → ℝ) → ℝ
  analytic_parameter : ∀ x ∈ source, ContDiffAt ℝ ω parameter x
  analytic_coupling : ∀ x ∈ source, ContDiffAt ℝ ω coupling x
  fredholm : ∀ x ∈ source, (fderiv ℝ parameter x).IsFredholm

end Submission.Lib.MonopoleProjection
