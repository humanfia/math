import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.FinalGeometry
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.IsoperimetricComparison.initial_bound`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__IsoperimetricComparison__initial_bound/`
belong to this obligation.
-/

theorem Submission.SphereFlow.IsoperimetricComparison.initial_bound : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → ∀ (v : M → ℝ) (k : ℝ), (fun (Gram : (ℝ × ℝ → M) → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ) => (fun (PC : (M → ℝ) → ℝ → Prop) => ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) v → 0 < k → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → ((mvfderiv I (fun y : M => mvfderiv I v y (X y)) x (X x) - mvfderiv I v x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I v y (Y y)) x (Y x) - mvfderiv I v x (cov Y x (Y x)))) = g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) - k) → ∃ z₀ : ℝ, 0 < z₀ ∧ PC (fun _ : M => (0 : ℝ)) z₀) (fun (u : M → ℝ) (z : ℝ) => ∀ F : ℝ × ℝ → M, ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ)) I ((⊤ : ℕ∞) : WithTop ℕ∞) F {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} → Set.InjOn F {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} → (∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 → Function.Injective (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p)) → 16 * Real.pi ^ 2 / k * ((Real.cosh z - Real.cosh ((1 - 2 * (k * (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, Real.exp (2 * u (F p)) * Real.sqrt (Gram F p ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) * Gram F p ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ)) - Gram F p ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ^ 2)) / (4 * Real.pi))) * z)) / (2 * z * Real.sinh z)) ≤ (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (u (F (Real.cos θ, Real.sin θ))) * Real.sqrt (Gram F (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ))) ^ 2)) (fun (F : ℝ × ℝ → M) (p a b : ℝ × ℝ) => g₀.inner (F p) (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p a) (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p b)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ _ g₀ hdim hg cov hcov htor hmet v k
  dsimp only
  intro hv hk hpoisson
  suffices hs : Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ShortBoundaryEstimate g₀ k by
    obtain ⟨z, hz, hcomparison⟩ :=
      Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.initialComparison_of_short_boundary
        g₀ hk hs
    refine ⟨z, hz, ?_⟩
    intro F hF hinj hderiv
    have h := hcomparison F ⟨hF, hinj, hderiv⟩
    simpa only [Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.rosenauProfile,
      Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.diskArea,
      Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.diskLength,
      Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.diskGram,
      Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.parameterDisk,
      mul_zero, Real.exp_zero, one_mul] using h
  exact Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.shortBoundaryEstimate_explicit
    g₀ hdim hg cov hcov htor hmet hv hk hpoisson
