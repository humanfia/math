import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PoissonSurface__green_identity.Global
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PoissonSurface.green_identity`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PoissonSurface__green_identity`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PoissonSurface__green_identity/`
belong to this obligation.

The proof (`Submission.Obl.SphereFlow__PoissonSurface__green_identity.global_green`) cuts `u`
with a smooth partition of unity subordinate to chart sources. In a chart `φ` with data `ρ, Q`
the frame Laplacian satisfies `ρ (L ∘ φ⁻¹) = div (ρ Q D(w ∘ φ⁻¹))` (Christoffel symbols of the
torsion free compatible `cov`, Jacobi's formula for `ρ² ∝ det g̃`, `Q = g̃⁻¹`), and an
integration by parts on `E` gives the identity for each piece.
-/

namespace Submission.Obl.SphereFlow__PoissonSurface__green_identity

/-- The chart description of the frozen statement gives `ChartDatum`. -/
theorem chartDatum_of_frozen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [ModelWithCorners.Boundaryless I] [T2Space M]
    (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) [MeasurableSpace M]
    [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure M) (x₀ : M)
    (h : (fun φ : PartialEquiv M E => ∃ (ρ : E → ℝ) (Q : E → (E →L[ℝ] ℝ) →L[ℝ] E), ContDiffOn ℝ (⊤ : ℕ∞) ρ φ.target ∧ (∀ y ∈ φ.target, 0 < ρ y) ∧ MeasureTheory.Measure.map φ (μ.restrict φ.source) = ((MeasureTheory.Measure.addHaar : MeasureTheory.Measure E).restrict φ.target).withDensity (fun y => ENNReal.ofReal (ρ y)) ∧ (∀ y ∈ φ.target, ∀ v w : E, g₀.inner (φ.symm y) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y v) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y v) = (1 : ℝ) → g₀.inner (φ.symm y) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y w) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y w) = (1 : ℝ) → g₀.inner (φ.symm y) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y v) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y w) = (0 : ℝ) → ENNReal.ofReal (ρ y) * (MeasureTheory.Measure.addHaar : MeasureTheory.Measure E) (parallelepiped ![v, w]) = 1) ∧ ContDiffOn ℝ (⊤ : ℕ∞) Q φ.target ∧ (∀ y ∈ φ.target, ∀ ℓ ℓ' : E →L[ℝ] ℝ, ℓ' (Q y ℓ) = ℓ (Q y ℓ')) ∧ (∀ y ∈ φ.target, ∀ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 → 0 < ℓ (Q y ℓ)) ∧ ∀ a b P : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) a → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) b → PairPred I g₀ a b P → ∀ x ∈ φ.source, P x = fderiv ℝ (fun y => b (φ.symm y)) (φ x) (Q (φ x) (fderiv ℝ (fun y => a (φ.symm y)) (φ x)))) (extChartAt I x₀)) :
    ∃ (ρ : E → ℝ) (Q : E → (E →L[ℝ] ℝ) →L[ℝ] E), ChartDatum I g₀ x₀ ρ Q ∧
      MeasureTheory.Measure.map (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source) =
        ((MeasureTheory.Measure.addHaar : MeasureTheory.Measure E).restrict
          (extChartAt I x₀).target).withDensity (fun y => ENNReal.ofReal (ρ y)) := by
  obtain ⟨ρ, Q, h1, h2, h3, h4, h5, h6, -, h8⟩ := h
  exact ⟨ρ, Q, ⟨h1, h2, h4, h5, h6, h8⟩, h3⟩

end Submission.Obl.SphereFlow__PoissonSurface__green_identity

theorem Submission.SphereFlow.PoissonSurface.green_identity : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → ∀ [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E], (fun (Sm : (M → ℝ) → Prop) (Pair : (M → ℝ) → (M → ℝ) → (M → ℝ) → Prop) (Lap : (M → ℝ) → (M → ℝ) → Prop) (ν : MeasureTheory.Measure E) => ∀ μ : MeasureTheory.Measure M, MeasureTheory.IsFiniteMeasure μ → (∀ x₀ : M, (fun φ : PartialEquiv M E => ∃ (ρ : E → ℝ) (Q : E → (E →L[ℝ] ℝ) →L[ℝ] E), ContDiffOn ℝ (⊤ : ℕ∞) ρ φ.target ∧ (∀ y ∈ φ.target, 0 < ρ y) ∧ MeasureTheory.Measure.map φ (μ.restrict φ.source) = (ν.restrict φ.target).withDensity (fun y => ENNReal.ofReal (ρ y)) ∧ (∀ y ∈ φ.target, ∀ v w : E, g₀.inner (φ.symm y) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y v) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y v) = (1 : ℝ) → g₀.inner (φ.symm y) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y w) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y w) = (1 : ℝ) → g₀.inner (φ.symm y) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y v) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y w) = (0 : ℝ) → ENNReal.ofReal (ρ y) * ν (parallelepiped ![v, w]) = 1) ∧ ContDiffOn ℝ (⊤ : ℕ∞) Q φ.target ∧ (∀ y ∈ φ.target, ∀ ℓ ℓ' : E →L[ℝ] ℝ, ℓ' (Q y ℓ) = ℓ (Q y ℓ')) ∧ (∀ y ∈ φ.target, ∀ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 → 0 < ℓ (Q y ℓ)) ∧ ∀ a b P : M → ℝ, Sm a → Sm b → Pair a b P → ∀ x ∈ φ.source, P x = fderiv ℝ (fun y => b (φ.symm y)) (φ x) (Q (φ x) (fderiv ℝ (fun y => a (φ.symm y)) (φ x)))) (extChartAt I x₀)) → (∀ u w L P : M → ℝ, Sm u → Sm w → Lap w L → Pair u w P → ∫ x, u x * L x ∂μ = -∫ x, P x ∂μ)) (fun u => ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) u) (fun u w P => ∀ (x : M) (e₁ e₂ : TangentSpace I x), g₀.inner x e₁ e₁ = (1 : ℝ) → g₀.inner x e₂ e₂ = (1 : ℝ) → g₀.inner x e₁ e₂ = (0 : ℝ) → P x = mvfderiv I u x e₁ * mvfderiv I w x e₁ + mvfderiv I u x e₂ * mvfderiv I w x e₂) (fun w L => ∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → ((mvfderiv I (fun y : M => mvfderiv I w y (X y)) x (X x) - mvfderiv I w x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I w y (Y y)) x (Y x) - mvfderiv I w x (cov Y x (Y x)))) = L x) MeasureTheory.Measure.addHaar := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hE hg cov hcov htor hmet _ _ _ _ μ hμ hchart u w L P
    hu hw hL hP
  haveI := hcov
  exact Submission.Obl.SphereFlow__PoissonSurface__green_identity.global_green hE g₀ hg cov htor
    hmet (μ := μ) (fun x₀ =>
      Submission.Obl.SphereFlow__PoissonSurface__green_identity.chartDatum_of_frozen g₀ μ x₀
        (hchart x₀)) hu hw hL hP
