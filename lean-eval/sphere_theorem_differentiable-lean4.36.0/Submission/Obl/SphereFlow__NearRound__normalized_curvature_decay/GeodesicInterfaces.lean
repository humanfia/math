import Mathlib
import ChallengeDeps

/-!
# The frozen statements of o121, o122, o123 at our manifold

o121 `SphereFlow.Geodesic.minimizing_curve_exists`, o122 `SphereFlow.Geodesic.myers_length_bound`
and o123 `SphereFlow.Geodesic.gradient_bound_along_curve` (children of o102) are the geodesic
facts the static closing lemma needs. Their frozen types (from their `.lot/ISSUE.md`) are
universally quantified over `E, H, I, M`; here they are stated, verbatim after that prefix, at
our `I` and `M`, as propositions the closing argument can assume. Once an obligation is accepted,
its theorem instantiated at `I, M` proves the corresponding proposition (`fun ... => thm ...`).
-/

/-! Relocated from the same-tree o083/x0300 development. -/

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

namespace GeodesicInterfaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]

variable (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- o121 `SphereFlow.Geodesic.minimizing_curve_exists` at `I, M` (frozen type after the
`∀ {E} ... [ConnectedSpace M],` prefix). -/
def MinimizingCurveExists : Prop :=
  ∀ (h : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun x : M => h.inner x (X x) (Y x))) → ∀ x y : M, x ≠ y → ∃ (L : ℝ) (γ : ℝ → M), 0 < L ∧ ContMDiff (modelWithCornersSelf ℝ ℝ) I (⊤ : ℕ∞) γ ∧ γ 0 = x ∧ γ L = y ∧ (∀ t ∈ Set.Icc (0 : ℝ) L, h.inner (γ t) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1) = 1) ∧ ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b → ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 σ (Set.Icc a b) → σ a = x → σ b = γ t → t ≤ ∫ u in a..b, Real.sqrt (h.inner (σ u) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1))

/-- o122 `SphereFlow.Geodesic.myers_length_bound` at `I, M` (frozen type after the
`∀ {E} ... [ConnectedSpace M],` prefix). -/
def MyersLengthBound : Prop :=
  2 ≤ Module.finrank ℝ E → ∀ (h : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (A : CovariantDerivative I E (TangentSpace I : M → Type _)), (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun x : M => h.inner x (X x) (Y x))) → A.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk h) A → ∀ (k L : ℝ) (γ : ℝ → M), 0 < k → 0 ≤ L → ContMDiff (modelWithCornersSelf ℝ ℝ) I (⊤ : ℕ∞) γ → (∀ t ∈ Set.Icc (0 : ℝ) L, h.inner (γ t) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1) = 1) → (∀ (σ : ℝ → M) (a b : ℝ), a ≤ b → ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 σ (Set.Icc a b) → σ a = γ 0 → σ b = γ L → L ≤ ∫ u in a..b, Real.sqrt (h.inner (σ u) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1))) → (∀ t ∈ Set.Icc (0 : ℝ) L, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → h.inner (γ t) (X (γ t)) (X (γ t)) = 1 → h.inner (γ t) (Y (γ t)) (Y (γ t)) = 1 → h.inner (γ t) (X (γ t)) (Y (γ t)) = 0 → k ≤ h.inner (γ t) (LeanEval.Geometry.SphereTheorem.curv A X Y Y (γ t)) (X (γ t))) → k * L ^ 2 ≤ Real.pi ^ 2

/-- o123 `SphereFlow.Geodesic.gradient_bound_along_curve` at `I, M` (frozen type after the
`∀ {E} ... [ConnectedSpace M],` prefix). -/
def GradientBoundAlongCurve : Prop :=
  ∀ (h : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (q : M → ℝ) (δ : ℝ), (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun x : M => h.inner x (X x) (Y x))) → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) q → 0 ≤ δ → (∀ (x : M) (v : TangentSpace I x), h.inner x v v = 1 → |mvfderiv I q x v| ≤ δ) → ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b → ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 σ → |q (σ b) - q (σ a)| ≤ δ * ∫ u in a..b, Real.sqrt (h.inner (σ u) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1))

end GeodesicInterfaces

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
