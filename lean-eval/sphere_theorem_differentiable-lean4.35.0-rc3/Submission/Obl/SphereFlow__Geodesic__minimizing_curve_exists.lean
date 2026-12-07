import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.RegularizationBridge
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.Geodesic.minimizing_curve_exists`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__Geodesic__minimizing_curve_exists/`
belong to this obligation.
-/

theorem Submission.SphereFlow.Geodesic.minimizing_curve_exists : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M], ∀ (h : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun x : M => h.inner x (X x) (Y x))) → ∀ x y : M, x ≠ y → ∃ (L : ℝ) (γ : ℝ → M), 0 < L ∧ ContMDiff (modelWithCornersSelf ℝ ℝ) I (⊤ : ℕ∞) γ ∧ γ 0 = x ∧ γ L = y ∧ (∀ t ∈ Set.Icc (0 : ℝ) L, h.inner (γ t) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1) = 1) ∧ ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b → ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 σ (Set.Icc a b) → σ a = x → σ b = γ t → t ≤ ∫ u in a..b, Real.sqrt (h.inner (σ u) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ h hh x y hxy
  refine Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.minimizing_curve_exists_of_regularization
    h hh ?_ x y hxy
  intro L γ hL hγ hd
  exact Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.regularize_metric_segment
    h hh hL hγ hd
