import Submission.Obl.SphereFlow__PIC2__curvature_compact.Parameters

open Bundle Set
open scoped Manifold ContDiff Topology Classical

namespace Submission.Obl.SphereFlow__PIC2__curvature_compact

open Submission.Obl.SphereFlow__quarter_pinched_pic2

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The strict PIC2 condition expressed on bundled smooth fields. -/
def FieldPIC2 : Prop :=
  ∀ X : Fin 4 → Fields I M, ∀ x : M, IsFrame X x →
    ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 →
      0 < frameTensor cov X x 0 2 0 2 + a ^ 2 * frameTensor cov X x 0 3 0 3 +
        b ^ 2 * frameTensor cov X x 1 2 1 2 +
        a ^ 2 * b ^ 2 * frameTensor cov X x 1 3 1 3 -
        2 * a * b * frameTensor cov X x 0 1 2 3

lemma frameTensor_strict {ι : Type*} [Fintype ι]
    (hpic : FieldPIC2 cov) (X : ι → Fields I M) (x : M) (hX : IsFrame X x) :
    StrictPIC2 (frameTensor cov X x) := by
  intro e he a b ha hb
  have hY : IsFrame (fun j ↦ combination X (e j)) x := by
    intro i j
    rw [bilinear_combination_orthonormal (metricForm x) X hX]
    by_cases hij : i = j <;> simpa [hij] using he i j
  have h := hpic (fun j ↦ combination X (e j)) x hY a b ha hb
  simp only [frameTensor, quadrilinear_combination] at h
  convert h using 1
  rfl

end Submission.Obl.SphereFlow__PIC2__curvature_compact
