import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.GlobalDecay
set_option linter.unusedVariables false

/-!
# Lower curvature decay from the one-sided curvature estimate

The lower derivative bound controls `w` from below. A weighted maximum principle
bounds the background gradient of `exp (-w)`, and the critical inverse-square
integral in dimension two then bounds `w` from above using preserved area.
Accepted parabolic chart estimates give uniform spatial control of the time
derivative. Its weighted mean is zero, so the one-sided exponential bound and
cubic interpolation give exponential decay. Overlap uniqueness and maximal
gluing make the constants uniform over all trajectories and their lifetimes.
-/

open Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay in
theorem Submission.SphereFlow.ConformalDecay.curvature_lower_decay : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) → ∀ (v : M → ℝ) (k : ℝ), ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) v → 0 < k → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → ((mvfderiv I (fun y : M => mvfderiv I v y (X y)) x (X x) - mvfderiv I v x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I v y (Y y)) x (Y x) - mvfderiv I v x (cov Y x (Y x)))) = g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) - k) → ∀ A r : ℝ, 0 < r → ∃ B q : ℝ, 0 < q ∧ ∀ T : WithTop ℝ, 0 < T → ∀ w : ℝ → M → ℝ, ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 ≤ p.1 ∧ (p.1 : WithTop ℝ) < T} → (∀ x : M, w 0 x = 0) → (∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → HasDerivAt (fun s : ℝ => w s x) (k + Real.exp (-2 * w t x) * (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x) - mvfderiv I (w t) x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x) - mvfderiv I (w t) x (cov Y x (Y x)))) - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t) → (∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ (x : M) (d : ℝ), HasDerivAt (fun s : ℝ => w s x) d t → -(A * Real.exp (-(r * t))) ≤ d) → ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ (x : M) (d : ℝ), HasDerivAt (fun s : ℝ => w s x) d t → d ≤ B * Real.exp (-(q * t)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hdim hg cov hcov htor hmet hK v k hv hk hnorm A r hr
  obtain ⟨B, q, hq, hB⟩ := uniform_decay_of_global_decay g₀ hdim hg cov hcov htor hmet k A r hk.le hK
    (fun w hw => hw.1.global_upper_decay hdim hg hcov htor hmet hk hK hv hnorm hr hw.2)
  refine ⟨B, q, hq, ?_⟩
  intro T hT w hw hw0 hRF hneg
  exact hB T hT w ⟨⟨hw, hw0, hRF⟩, hneg⟩
