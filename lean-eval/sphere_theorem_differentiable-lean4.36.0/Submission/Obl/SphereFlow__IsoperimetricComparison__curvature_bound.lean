import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.ConformalComparison
open Bundle
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.IsoperimetricComparison.curvature_bound`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__IsoperimetricComparison__curvature_bound/`
belong to this obligation.
-/

theorem Submission.SphereFlow.IsoperimetricComparison.curvature_bound : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → ∀ (k : ℝ), (fun (Gram : (ℝ × ℝ → M) → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ) => (fun (PC : (M → ℝ) → ℝ → Prop) => 0 < k → ∀ (u : M → ℝ) (z : ℝ), ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) u → 0 < z → PC u z → ∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → Real.exp (-2 * u x) * (g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) - ((mvfderiv I (fun y : M => mvfderiv I u y (X y)) x (X x) - mvfderiv I u x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I u y (Y y)) x (Y x) - mvfderiv I u x (cov Y x (Y x))))) ≤ k * (z * Real.cosh z / Real.sinh z)) (fun (u : M → ℝ) (z : ℝ) => ∀ F : ℝ × ℝ → M, ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ)) I ((⊤ : ℕ∞) : WithTop ℕ∞) F {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} → Set.InjOn F {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} → (∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 → Function.Injective (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p)) → 16 * Real.pi ^ 2 / k * ((Real.cosh z - Real.cosh ((1 - 2 * (k * (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, Real.exp (2 * u (F p)) * Real.sqrt (Gram F p ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) * Gram F p ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ)) - Gram F p ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ^ 2)) / (4 * Real.pi))) * z)) / (2 * z * Real.sinh z)) ≤ (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (u (F (Real.cos θ, Real.sin θ))) * Real.sqrt (Gram F (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ))) ^ 2)) (fun (F : ℝ × ℝ → M) (p a b : ℝ × ℝ) => g₀.inner (F p) (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p a) (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p b)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hdim hg₀ cov hcov htor hmet
    k hk u z hu hz hPC X Y hX hY x hXX hYY hXY
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  let : IsContMDiffRiemannianBundle I ((⊤ : ℕ∞) : WithTop ℕ∞) E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg₀, fun _ _ _ => rfl⟩
  have := hcov
  have hcomp : Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.WeightedDiskComparison
      g₀ u k z := hPC
  exact Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.conformal_curvature_le_of_comparison
    hdim cov htor hmet hu hk hz hcomp hX hY x hXX hYY hXY
