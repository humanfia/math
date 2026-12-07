import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__metric_regularity
import Submission.Obl.SphereFlow__connection_regularity
import Submission.Obl.SphereFlow__low_dimensional_rounding
import Submission.Obl.SphereFlow__quarter_pinched_pic2
import Submission.Obl.SphereFlow__pic2_rounding
import Submission.Obl.SphereFlow__normalize_curvature

theorem Submission.ricci_flow_constant_curvature : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), 2 ≤ Module.finrank ℝ E → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => g₀.inner x (X x) (Y x))) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → @LeanEval.Geometry.SphereTheorem.QuarterPinched E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → ∃ (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)), (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => g.inner x (X x) (Y x))) ∧ CovariantDerivative.ContMDiffCovariantDerivative cov' ((⊤ : ℕ∞) : WithTop ℕ∞) ∧ cov'.torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g) cov' ∧ (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g.inner x (X x) (X x) = (1 : ℝ) → g.inner x (Y x) (Y x) = (1 : ℝ) → g.inner x (X x) (Y x) = (0 : ℝ) → g.inner x (LeanEval.Geometry.SphereTheorem.curv cov' X Y Y x) (X x) = (1 : ℝ)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ g₀ hdim hweak cov hcov htor hmet hpinch
  have hreg := Submission.SphereFlow.metric_regularity g₀ hweak
  have hround : ∃ (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) (κ : M → ℝ), (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => g.inner x (X x) (Y x))) ∧ cov'.torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g) cov' ∧ IsLocallyConstant κ ∧ (∀ x : M, 0 < κ x) ∧ (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g.inner x (LeanEval.Geometry.SphereTheorem.curv cov' X Y Y x) (X x) = κ x * (g.inner x (X x) (X x) * g.inner x (Y x) (Y x) - (g.inner x (X x) (Y x)) ^ 2)) := by
    by_cases hlow : Module.finrank ℝ E ≤ 3
    · apply Submission.SphereFlow.low_dimensional_rounding g₀ hdim hlow hreg cov hcov htor hmet
      intro X Y hX hY x hXX hYY hXY
      exact lt_trans zero_lt_one (hpinch X Y hX hY x hXX hYY hXY).1
    · have hhigh : 4 ≤ Module.finrank ℝ E := by omega
      exact Submission.SphereFlow.pic2_rounding g₀ hhigh hreg cov hcov htor hmet
        (Submission.SphereFlow.quarter_pinched_pic2 g₀ hreg cov hcov htor hmet hpinch)
  obtain ⟨g, cov', κ, hg, htor', hmet', hκ, hκpos, hcurv⟩ := hround
  have hcov' := Submission.SphereFlow.connection_regularity g
    (Submission.SphereFlow.metric_regularity g hg) cov' htor' hmet'
  obtain ⟨g', hg', hmet'', hcurv'⟩ :=
    Submission.SphereFlow.normalize_curvature g hg cov' κ hmet' hκ hκpos hcurv
  exact ⟨g', cov', hg', hcov', htor', hmet'', hcurv'⟩
