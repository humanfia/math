import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Geodesic__gradient_bound_along_curve.PathGradient
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.Geodesic.gradient_bound_along_curve`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__Geodesic__gradient_bound_along_curve`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__Geodesic__gradient_bound_along_curve/`
belong to this obligation.
-/

theorem Submission.SphereFlow.Geodesic.gradient_bound_along_curve : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M], ∀ (h : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (q : M → ℝ) (δ : ℝ), (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun x : M => h.inner x (X x) (Y x))) → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) q → 0 ≤ δ → (∀ (x : M) (v : TangentSpace I x), h.inner x v v = 1 → |mvfderiv I q x v| ≤ δ) → ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b → ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 σ → |q (σ b) - q (σ a)| ≤ δ * ∫ u in a..b, Real.sqrt (h.inner (σ u) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ h q δ hh hq _ hgrad σ a b hab hσ
  exact Submission.Obl.SphereFlow__Geodesic__gradient_bound_along_curve.gradient_bound_along_curve
    h hh hq hab hgrad hσ
