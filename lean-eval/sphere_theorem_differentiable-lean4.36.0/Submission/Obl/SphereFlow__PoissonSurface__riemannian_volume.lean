import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume.Global
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PoissonSurface.riemannian_volume`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PoissonSurface__riemannian_volume/`
belong to this obligation.
-/

open Bundle Module MeasureTheory
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume

theorem _root_.Submission.SphereFlow.PoissonSurface.riemannian_volume : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E], (fun (Sm : (M → ℝ) → Prop) (Pair : (M → ℝ) → (M → ℝ) → (M → ℝ) → Prop) (ν : MeasureTheory.Measure E) => ∃ μ : MeasureTheory.Measure M, MeasureTheory.IsFiniteMeasure μ ∧ μ ≠ 0 ∧ (∀ x₀ : M, (fun φ : PartialEquiv M E => ∃ (ρ : E → ℝ) (Q : E → (E →L[ℝ] ℝ) →L[ℝ] E), ContDiffOn ℝ (⊤ : ℕ∞) ρ φ.target ∧ (∀ y ∈ φ.target, 0 < ρ y) ∧ MeasureTheory.Measure.map φ (μ.restrict φ.source) = (ν.restrict φ.target).withDensity (fun y => ENNReal.ofReal (ρ y)) ∧ (∀ y ∈ φ.target, ∀ v w : E, g₀.inner (φ.symm y) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y v) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y v) = (1 : ℝ) → g₀.inner (φ.symm y) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y w) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y w) = (1 : ℝ) → g₀.inner (φ.symm y) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y v) (mfderiv (modelWithCornersSelf ℝ E) I φ.symm y w) = (0 : ℝ) → ENNReal.ofReal (ρ y) * ν (parallelepiped ![v, w]) = 1) ∧ ContDiffOn ℝ (⊤ : ℕ∞) Q φ.target ∧ (∀ y ∈ φ.target, ∀ ℓ ℓ' : E →L[ℝ] ℝ, ℓ' (Q y ℓ) = ℓ (Q y ℓ')) ∧ (∀ y ∈ φ.target, ∀ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 → 0 < ℓ (Q y ℓ)) ∧ ∀ a b P : M → ℝ, Sm a → Sm b → Pair a b P → ∀ x ∈ φ.source, P x = fderiv ℝ (fun y => b (φ.symm y)) (φ x) (Q (φ x) (fderiv ℝ (fun y => a (φ.symm y)) (φ x)))) (extChartAt I x₀))) (fun u => ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) u) (fun u w P => ∀ (x : M) (e₁ e₂ : TangentSpace I x), g₀.inner x e₁ e₁ = (1 : ℝ) → g₀.inner x e₂ e₂ = (1 : ℝ) → g₀.inner x e₁ e₂ = (0 : ℝ) → P x = mvfderiv I u x e₁ * mvfderiv I w x e₁ + mvfderiv I u x e₂ * mvfderiv I w x e₂) MeasureTheory.Measure.addHaar := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hdim hg _ _ _ _
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ => rfl⟩
  let b := finBasisOfFinrankEq ℝ E hdim
  obtain ⟨μ, hfinite, hnonzero, hμ⟩ :=
    exists_finite_measure_charts (I := I) (M := M) b (Measure.addHaar : Measure E)
  refine ⟨μ, hfinite, hnonzero, fun x₀ => ?_⟩
  refine ⟨chartDensity (I := I) b Measure.addHaar x₀, chartInverse (I := I) x₀,
    contDiffOn_chartDensity b Measure.addHaar x₀,
    fun y hy => chartDensity_pos b Measure.addHaar x₀ hy, hμ x₀, ?_,
    contDiffOn_chartInverse x₀, fun y hy => chartInverse_symm x₀ hy,
    fun y hy => chartInverse_pos x₀ hy, ?_⟩
  · intro y hy v w hv hw hvw
    exact metricDensity_normalization b Measure.addHaar (chartMetric_positive x₀ hy)
      v w hv hw hvw
  · intro a c P ha hc hP x hx
    exact chartInverse_pair hdim x₀ ha hc hP hx

end Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume
