import Submission.Obl.SphereFlow__quarter_pinched_pic2.Geometry
import Submission.Obl.SphereFlow__quarter_pinched_pic2.Algebra

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__quarter_pinched_pic2

-- Keep the metric and connection instances inside the helper namespace.

theorem finish : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → @LeanEval.Geometry.SphereTheorem.QuarterPinched E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ (X : Fin 4 → (x : M) → TangentSpace I x), (∀ i : Fin 4, ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ (x : M), (∀ i j : Fin 4, g₀.inner x (X i x) (X j x) = if i = j then (1 : ℝ) else (0 : ℝ)) → ∀ (a b : ℝ), a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 2) (X 2) x) (X 0 x) + a ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 3) (X 3) x) (X 0 x) + b ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 2) (X 2) x) (X 1 x) + a ^ 2 * b ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 3) (X 3) x) (X 1 x) - 2 * a * b * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 1) (X 3) x) (X 2 x)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ g₀ hg cov hc htor hmet hpinch X hX x hframe a b _ha _hb
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ ↦ rfl⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := hc
  let Y : Fin 4 → Fields I M := fun i ↦ ⟨X i, hX i⟩
  let R := curvatureForm cov x
  have hf : ∀ i j, metricForm x (Y i) (Y j) = if i = j then 1 else 0 := hframe
  have hnonzero : Y 0 x ≠ 0 := by
    intro hz
    have hh : inner ℝ (Y 0 x) (Y 0 x) = 1 := by
      change metricForm x (Y 0) (Y 0) = 1
      exact (hf 0 0).trans (by simp)
    simp [hz] at hh
  have hp (U V : Fields I M) (hu : metricForm x U U = 1)
      (hv : metricForm x V V = 1) (huv : metricForm x U V = 0) :
      1 < R U V V U ∧ R U V V U ≤ 4 := by
    have h := hpinch U V U.contMDiff V.contMDiff x hu hv huv
    simpa only [R, curvatureForm_apply, curvature_eq cov htor] using h
  have hr := berger_bound R (curvatureForm_first cov x)
    (curvatureForm_last cov htor hmet (Y 0) x hnonzero)
    (curvatureForm_cyclic cov htor x) (metricForm x) hp Y hf
  have hk (i j : Fin 4) (hij : i ≠ j) : 1 < R (Y i) (Y j) (Y j) (Y i) := by
    exact (hp (Y i) (Y j) (by simp [hf]) (by simp [hf]) (by simp [hf, hij])).1
  have h := pic2_polynomial _ _ _ _ _ a b (hk 0 2 (by decide)) (hk 0 3 (by decide))
    (hk 1 2 (by decide)) (hk 1 3 (by decide)) hr
  have heq (i j k l : Fin 4) : R (Y i) (Y j) (Y k) (Y l) =
      g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X i) (X j) (X k) x) (X l x) := by
    rw [curvatureForm_apply, curvature_eq cov htor]
    rfl
  simpa only [heq] using h

end Submission.Obl.SphereFlow__quarter_pinched_pic2

theorem Submission.SphereFlow.quarter_pinched_pic2 : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → @LeanEval.Geometry.SphereTheorem.QuarterPinched E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ (X : Fin 4 → (x : M) → TangentSpace I x), (∀ i : Fin 4, ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ (x : M), (∀ i j : Fin 4, g₀.inner x (X i x) (X j x) = if i = j then (1 : ℝ) else (0 : ℝ)) → ∀ (a b : ℝ), a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 2) (X 2) x) (X 0 x) + a ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 3) (X 3) x) (X 0 x) + b ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 2) (X 2) x) (X 1 x) + a ^ 2 * b ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 3) (X 3) x) (X 1 x) - 2 * a * b * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 1) (X 3) x) (X 2 x)) := by
  exact Submission.Obl.SphereFlow__quarter_pinched_pic2.finish
