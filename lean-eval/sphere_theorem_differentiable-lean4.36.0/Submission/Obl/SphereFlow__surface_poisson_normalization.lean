import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__surface_poisson_normalization.Source
import Submission.Obl.SphereFlow__surface_poisson_normalization.Mean
import Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume
import Submission.Obl.SphereFlow__PoissonSurface__green_identity
import Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality
import Submission.Obl.SphereFlow__PoissonSurface__weak_solution
import Submission.Obl.SphereFlow__PoissonSurface__local_regularity
import Submission.Obl.SphereFlow__PoissonSurface__classical_solution
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.surface_poisson_normalization`

Glue of the split of o053 (see `.lot/notes` and the split's PROOF.md): the
Riemannian volume `μ` (`riemannian_volume`), Green's identity (`green_identity`)
and the Poincaré inequality (`poincare_inequality`) give a weak solution of
`Δu = K - k` for the average `k` of the Gaussian curvature `K`
(`weak_solution`); elliptic regularity in every chart (`local_regularity`) and
patching (`classical_solution`) make it a smooth classical solution.

The Gaussian curvature `K` and the normalization `k > 0` come from the proved
helpers `positive_curvature_function` and `positive_average_and_centered_integral`.
-/

open Bundle MeasureTheory
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__surface_poisson_normalization

theorem _root_.Submission.SphereFlow.surface_poisson_normalization : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) → ∃ (v : M → ℝ) (k : ℝ), ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) v ∧ 0 < k ∧ (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → ((mvfderiv I (fun y : M => mvfderiv I v y (X y)) x (X x) - mvfderiv I v x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I v y (Y y)) x (Y x) - mvfderiv I v x (cov Y x (Y x)))) = g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) - k) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g hdim hg cov hc htor hmet hpos
  obtain ⟨K, hK, hKpos, hKform⟩ :=
    positive_curvature_function g hdim hg cov hc htor hmet hpos
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨μ, hfin, hne, hVN⟩ :=
    Submission.SphereFlow.PoissonSurface.riemannian_volume g hdim hg
  have _ : IsFiniteMeasure μ := hfin
  have _ : NeZero μ := ⟨hne⟩
  -- Green's identity needs the Riemannian normalization of the chart densities.
  have hG := Submission.SphereFlow.PoissonSurface.green_identity g hdim hg cov hc htor hmet μ hfin
    hVN
  -- The other children use the chart description without that normalization.
  obtain ⟨C, hC, hP⟩ := Submission.SphereFlow.PoissonSurface.poincare_inequality g hdim hg μ hfin
    (by
      intro x₀
      obtain ⟨ρ, Q, h1, h2, h3, -, h5, h6, h7, h8⟩ := hVN x₀
      exact ⟨ρ, Q, h1, h2, h3, h5, h6, h7, h8⟩)
  -- Normalization: `k` is the average of `K`, and `K - k` has integral zero.
  have hKi : Integrable K μ :=
    hK.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace K)
  let k := (∫ x, K x ∂μ) / μ.real Set.univ
  obtain ⟨hk, -, hmean⟩ := positive_average_and_centered_integral μ K hKi hKpos
  have hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => K x - k) := hK.sub contMDiff_const
  -- A weak solution of `Δu = K - k`, with its data in every chart.
  obtain ⟨u, -, hweak, hchart⟩ :=
    Submission.SphereFlow.PoissonSurface.weak_solution g hdim hg cov hc htor hmet μ hfin
      (by
        intro x₀
        obtain ⟨ρ, Q, h1, h2, h3, -, h5, h6, h7, h8⟩ := hVN x₀
        exact ⟨ρ, Q, h1, h2, h3, h5, h6, h7, h8⟩)
      hG ⟨C, hC, hP⟩ (fun x => K x - k) hf hmean
  -- Elliptic regularity in every chart, then patching into a classical solution.
  obtain ⟨w, hw, hΔ⟩ :=
    Submission.SphereFlow.PoissonSurface.classical_solution g hdim hg cov hc htor hmet μ hfin
      (by
        intro x₀
        obtain ⟨ρ, Q, h1, h2, h3, -, h5, h6, h7, h8⟩ := hVN x₀
        exact ⟨ρ, Q, h1, h2, h3, h5, h6, h7, h8⟩)
      hG (fun x => K x - k) u hf hweak
      (by
        intro x₀
        obtain ⟨A, F, G, h1, h2, h3, h4, h5, h6⟩ := hchart x₀
        exact Submission.SphereFlow.PoissonSurface.local_regularity hdim _
          (isOpen_extChartAt_target x₀) A F G _ h1 h2 h3 h4 h5 h6)
  refine ⟨w, k, hw, hk, ?_⟩
  intro X Y hX hY x hXX hYY hXY
  rw [hKform X Y hX hY x hXX hYY hXY]
  exact hΔ X Y hX hY x hXX hYY hXY

end Submission.Obl.SphereFlow__surface_poisson_normalization
