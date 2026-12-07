import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.InitialPinching
import Submission.Obl.SphereFlow__PIC2__curvature_compact.Geometry
import Submission.Obl.SphereFlow__PIC2__curvature_compact.Algebra

open Bundle
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step (Alg)
open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder (dot form)
open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__PIC2__curvature_compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [Nontrivial E]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

theorem form_frameTensor (htor : cov.torsion = 0)
    (X : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (u v : Fin (Module.finrank ℝ E) → ℝ) :
    form (frameTensor cov X x) u v u v =
      inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov
        (combination X u : Fields I M) (combination X v : Fields I M)
        (combination X v : Fields I M) x) ((combination X u : Fields I M) x) := by
  have h := quadrilinear_combination (curvatureForm cov x) X u v u v
  rw [curvatureForm_apply, curvature_eq cov htor] at h
  rw [h]
  simp only [Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.form_apply,
    frameTensor, contract]

/-- The algebraic tolerance applies uniformly to every orthonormal frame of
a smooth metric with the stated sectional-curvature bound. -/
theorem initial_frame_mem_powerPinching {η ε : ℝ}
    (hcapture : ∀ R : CurvatureArray (Module.finrank ℝ E), Alg R →
      (∀ u v : Fin (Module.finrank ℝ E) → ℝ, dot u u = 1 → dot v v = 1 → dot u v = 0 →
        |form R u v u v - 1| ≤ η) → R ∈ powerPinchingSet (Module.finrank ℝ E) ε)
    (htor : cov.torsion = 0) (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (hsec : ∀ X Y : Fields I M, ∀ x : M,
      inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 → inner ℝ (X x) (Y x) = 0 →
      |inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) - 1| ≤ η)
    (X : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (hX : ∀ i j, inner ℝ (X i x) (X j x) = if i = j then 1 else 0) :
    frameTensor cov X x ∈ powerPinchingSet (Module.finrank ℝ E) ε := by
  classical
  have hframe : ∀ i j, metricForm x (X i) (X j) =
      @ite ℝ (i = j) (Classical.propDecidable _) 1 0 := by
    intro i j
    by_cases hij : i = j <;> simpa [metricForm_apply, hij] using hX i j
  apply hcapture _ (frameTensor_algebraic cov htor hmet X x)
  intro u v hu hv huv
  rw [form_frameTensor cov htor]
  apply hsec
  · change metricForm x (combination X u) (combination X u) = 1
    rw [bilinear_combination_orthonormal (metricForm x) X hframe]
    exact hu
  · change metricForm x (combination X v) (combination X v) = 1
    rw [bilinear_combination_orthonormal (metricForm x) X hframe]
    exact hv
  · change metricForm x (combination X u) (combination X v) = 0
    rw [bilinear_combination_orthonormal (metricForm x) X hframe]
    exact huv

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
