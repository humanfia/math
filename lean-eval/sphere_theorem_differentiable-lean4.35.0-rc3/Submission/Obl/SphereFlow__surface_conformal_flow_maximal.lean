import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap
import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
import Submission.Obl.SphereFlow__SurfaceParabolic__maximal_lifetime

set_option linter.unusedVariables false

/-! The four analytic and gluing components are frozen separately. -/

theorem Submission.SphereFlow.surface_conformal_flow_maximal : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → ∀ k : ℝ, ∃ (T : WithTop ℝ) (w : ℝ → M → ℝ), 0 < T ∧ ContinuousOn (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 ≤ p.1 ∧ (p.1 : WithTop ℝ) < T} ∧ ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 < p.1 ∧ (p.1 : WithTop ℝ) < T} ∧ (∀ x : M, w 0 x = 0) ∧ (∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → HasDerivAt (fun s : ℝ => w s x) (k + Real.exp (-2 * w t x) * (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x) - mvfderiv I (w t) x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x) - mvfderiv I (w t) x (cov Y x (Y x)))) - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t) ∧ (T ≠ ⊤ → ∀ C : ℝ, ∃ (t : ℝ) (x : M), 0 ≤ t ∧ (t : WithTop ℝ) < T ∧ C < |w t x|) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hdim hg cov hcov htor hmet k
  classical
  let P : WithTop ℝ → (ℝ → M → ℝ) → Prop := fun T w => ContinuousOn (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 ≤ p.1 ∧ (p.1 : WithTop ℝ) < T} ∧ ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 < p.1 ∧ (p.1 : WithTop ℝ) < T} ∧ (∀ x : M, w 0 x = 0) ∧ (∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → HasDerivAt (fun s : ℝ => w s x) (k + Real.exp (-2 * w t x) * (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x) - mvfderiv I (w t) x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x) - mvfderiv I (w t) x (cov Y x (Y x)))) - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t)
  have hzero : ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : M => (0 : ℝ)) := contMDiff_const
  obtain ⟨tau, u, htau, hu, _⟩ :=
    Submission.SphereFlow.SurfaceParabolic.short_time g₀ hdim hg cov hcov htor hmet k (fun _ => 0) hzero
  have hlocal : ∃ (T : WithTop ℝ) (w : ℝ → M → ℝ), 0 < T ∧ P T w := by
    refine ⟨(tau : WithTop ℝ), u, ?_, hu⟩
    exact_mod_cast htau
  have hunique : ∀ (T₁ T₂ : WithTop ℝ) (w₁ w₂ : ℝ → M → ℝ), 0 < T₁ → 0 < T₂ → P T₁ w₁ → P T₂ w₂ → ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₁ → (t : WithTop ℝ) < T₂ → ∀ x : M, w₁ t x = w₂ t x :=
    Submission.SphereFlow.SurfaceParabolic.unique_on_overlap g₀ hdim hg cov hcov htor hmet k (fun _ => 0)
  obtain ⟨T, w, hT, hw, hmax⟩ :=
    Submission.SphereFlow.SurfaceParabolic.maximal_lifetime g₀ cov k (fun _ => 0) hlocal hunique
  refine ⟨T, w, hT, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, ?_⟩
  intro hfinite C
  by_contra hbounded
  push Not at hbounded
  have hbound : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → ∀ x : M, |w t x| ≤ C := by
    refine ⟨C, ?_⟩
    intro t ht htT x
    exact hbounded t x ht htT
  obtain ⟨S, v, hTS, hv, _⟩ :=
    Submission.SphereFlow.SurfaceParabolic.bounded_continuation g₀ hdim hg cov hcov htor hmet k (fun _ => 0) hzero T w hT hfinite hw hbound
  exact hmax S v hTS hv
