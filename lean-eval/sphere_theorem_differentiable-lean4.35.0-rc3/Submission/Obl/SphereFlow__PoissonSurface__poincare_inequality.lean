import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality.Manifold
set_option linter.unusedVariables false

/-!
# Poincare inequality on a compact connected surface

Positive chart densities and inverse-metric quadratic forms give local energy
estimates. Overlapping neighborhoods, connectedness, and compactness yield one
global constant. The zero-mean condition removes the remaining additive center.
-/

open scoped ContDiff Manifold

namespace Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality

theorem _root_.Submission.SphereFlow.PoissonSurface.poincare_inequality : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E], (fun (Sm : (M → ℝ) → Prop) (Pair : (M → ℝ) → (M → ℝ) → (M → ℝ) → Prop) (ν : MeasureTheory.Measure E) => ∀ μ : MeasureTheory.Measure M, MeasureTheory.IsFiniteMeasure μ → (∀ x₀ : M, (fun φ : PartialEquiv M E => ∃ (ρ : E → ℝ) (Q : E → (E →L[ℝ] ℝ) →L[ℝ] E), ContDiffOn ℝ (⊤ : ℕ∞) ρ φ.target ∧ (∀ y ∈ φ.target, 0 < ρ y) ∧ MeasureTheory.Measure.map φ (μ.restrict φ.source) = (ν.restrict φ.target).withDensity (fun y => ENNReal.ofReal (ρ y)) ∧ ContDiffOn ℝ (⊤ : ℕ∞) Q φ.target ∧ (∀ y ∈ φ.target, ∀ ℓ ℓ' : E →L[ℝ] ℝ, ℓ' (Q y ℓ) = ℓ (Q y ℓ')) ∧ (∀ y ∈ φ.target, ∀ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 → 0 < ℓ (Q y ℓ)) ∧ ∀ a b P : M → ℝ, Sm a → Sm b → Pair a b P → ∀ x ∈ φ.source, P x = fderiv ℝ (fun y => b (φ.symm y)) (φ x) (Q (φ x) (fderiv ℝ (fun y => a (φ.symm y)) (φ x)))) (extChartAt I x₀)) → (∃ C : ℝ, 0 < C ∧ ∀ u P : M → ℝ, Sm u → Pair u u P → ∫ x, u x ∂μ = 0 → ∫ x, u x ^ 2 ∂μ ≤ C * ∫ x, P x ∂μ)) (fun u => ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) u) (fun u w P => ∀ (x : M) (e₁ e₂ : TangentSpace I x), g₀.inner x e₁ e₁ = (1 : ℝ) → g₀.inner x e₂ e₂ = (1 : ℝ) → g₀.inner x e₁ e₂ = (0 : ℝ) → P x = mvfderiv I u x e₁ * mvfderiv I w x e₁ + mvfderiv I u x e₂ * mvfderiv I w x e₂) MeasureTheory.Measure.addHaar := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hdim hg _ _ _ _ μ hμ hcharts
  let : MeasureTheory.IsFiniteMeasure μ := hμ
  let e : E ≃L[ℝ] (Fin 2 → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  let J := {p : (M → ℝ) × (M → ℝ) //
    ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) p.1 ∧
    ∀ (x : M) (e₁ e₂ : TangentSpace I x),
      g₀.inner x e₁ e₁ = (1 : ℝ) → g₀.inner x e₂ e₂ = (1 : ℝ) →
      g₀.inner x e₁ e₂ = (0 : ℝ) →
      p.2 x = mvfderiv I p.1 x e₁ * mvfderiv I p.1 x e₁ +
        mvfderiv I p.1 x e₂ * mvfderiv I p.1 x e₂}
  obtain ⟨C, hC, hineq⟩ := manifold_poincare (I := I) (μ := μ) e
    (u := fun j : J => j.val.1) (P := fun j : J => j.val.2)
    (fun j => j.property.1) (by
      intro x₀
      obtain ⟨ρ, Q, hρ, hρpos, hmap, hQ, hQsymm, hQpos, hformula⟩ := hcharts x₀
      refine ⟨ρ, Q, hρ.continuousOn, hρpos, hmap, hQ.continuousOn, hQpos, ?_⟩
      intro j x hx
      exact hformula j.val.1 j.val.1 j.val.2 j.property.1 j.property.1 j.property.2 x hx)
  refine ⟨C, hC, fun u P hu hP hzero => ?_⟩
  exact hineq ⟨(u, P), hu, hP⟩ hzero

end Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality
