import Mathlib
import ChallengeDeps
import Submission.Obl.constant_curvature_sphere.CurvatureTensor
import Submission.Obl.constant_curvature_sphere.ConstructAtlas
set_option linter.unusedVariables false

/-!
# `Submission.constant_curvature_sphere`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.constant_curvature_sphere`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/constant_curvature_sphere/`
belong to this obligation.
-/

open Bundle in
open scoped ContDiff in
theorem Submission.constant_curvature_sphere : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), 2 ≤ Module.finrank ℝ E → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => g.inner x (X x) (Y x))) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g) cov → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g.inner x (X x) (X x) = (1 : ℝ) → g.inner x (Y x) (Y x) = (1 : ℝ) → g.inner x (X x) (Y x) = (0 : ℝ) → g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) = (1 : ℝ)) → Nonempty (Diffeomorph I (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) M (Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) ((⊤ : ℕ∞) : WithTop ℕ∞)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g hn hg cov hcov htor hmet hK
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    Submission.Obl.constant_curvature_sphere.smooth_tangentMetric_of_weak g hg
  let : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := hcov
  obtain ⟨A⟩ := Submission.Obl.constant_curvature_sphere.exists_sphericalAtlas htor hmet
    (fun X Y Z hX hY hZ x ↦
      Submission.Obl.constant_curvature_sphere.curv_eq_of_sectional_curvature_one
        g hg cov hcov htor hmet hK X Y Z hX hY hZ x)
  exact Submission.Obl.constant_curvature_sphere.nonempty_diffeomorph_sphere_of_sphericalAtlas
    hmet hn A
