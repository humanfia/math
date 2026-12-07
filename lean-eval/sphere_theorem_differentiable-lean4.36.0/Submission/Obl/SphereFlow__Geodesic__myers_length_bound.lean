import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Geodesic__myers_length_bound.Myers
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.Geodesic.myers_length_bound`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__Geodesic__myers_length_bound`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__Geodesic__myers_length_bound/`
belong to this obligation.
-/

theorem Submission.SphereFlow.Geodesic.myers_length_bound : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M], 2 ≤ Module.finrank ℝ E → ∀ (h : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (A : CovariantDerivative I E (TangentSpace I : M → Type _)), (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun x : M => h.inner x (X x) (Y x))) → A.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk h) A → ∀ (k L : ℝ) (γ : ℝ → M), 0 < k → 0 ≤ L → ContMDiff (modelWithCornersSelf ℝ ℝ) I (⊤ : ℕ∞) γ → (∀ t ∈ Set.Icc (0 : ℝ) L, h.inner (γ t) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1) = 1) → (∀ (σ : ℝ → M) (a b : ℝ), a ≤ b → ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 σ (Set.Icc a b) → σ a = γ 0 → σ b = γ L → L ≤ ∫ u in a..b, Real.sqrt (h.inner (σ u) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1))) → (∀ t ∈ Set.Icc (0 : ℝ) L, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → h.inner (γ t) (X (γ t)) (X (γ t)) = 1 → h.inner (γ t) (Y (γ t)) (Y (γ t)) = 1 → h.inner (γ t) (X (γ t)) (Y (γ t)) = 0 → k ≤ h.inner (γ t) (LeanEval.Geometry.SphereTheorem.curv A X Y Y (γ t)) (X (γ t))) → k * L ^ 2 ≤ Real.pi ^ 2 := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ hdim h A hW htor hmet k L γ hk hL hγ hunit hmin hK
  exact Submission.Obl.SphereFlow__Geodesic__myers_length_bound.myers_length_bound_aux hdim h A
    hW htor hmet k L γ hL hγ hunit hmin hK
