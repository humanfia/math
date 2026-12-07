import Submission.Obl.SphereFlow__ThreeD__finite_maximal_ricci_flow
import Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit
import Submission.Obl.SphereFlow__connection_regularity
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.connected_three_dimensional_rounding`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__connected_three_dimensional_rounding`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__connected_three_dimensional_rounding/`
belong to this obligation.
-/

theorem Submission.SphereFlow.connected_three_dimensional_rounding : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 3 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov (⊤ : ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 → g₀.inner x (X x) (Y x) = 0 → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) → ∃ (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) (k : ℝ), ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) ∧ CovariantDerivative.ContMDiffCovariantDerivative cov' (⊤ : ℕ∞) ∧ cov'.torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g) cov' ∧ 0 < k ∧ (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 → g.inner x (X x) (Y x) = 0 → g.inner x (LeanEval.Geometry.SphereTheorem.curv cov' X Y Y x) (X x) = k) := by
  intro E instE instS instFD instC H instH I M instM instCh instMf instB instT2
    instCmp instCn g₀ hdim hg₀ cov hcov htor hmet hpos
  obtain ⟨T, g, c, R, hT, _hinitial, hRic, hSmooth, hFlow, hBlow⟩ :=
    Submission.SphereFlow.ThreeD.finite_maximal_ricci_flow
      g₀ hdim hg₀ cov hcov htor hmet hpos
  obtain ⟨gLimit, cLimit, hgLimit, htorLimit, hmetLimit, hsecLimit, _hlimit⟩ :=
    Submission.SphereFlow.ThreeD.maximal_ricci_flow_round_limit
      T g c R hdim hT hRic hSmooth hFlow hBlow
  exact ⟨gLimit, cLimit, 1, hgLimit,
    Submission.SphereFlow.connection_regularity gLimit hgLimit cLimit htorLimit hmetLimit,
    htorLimit, hmetLimit, by norm_num, hsecLimit⟩
