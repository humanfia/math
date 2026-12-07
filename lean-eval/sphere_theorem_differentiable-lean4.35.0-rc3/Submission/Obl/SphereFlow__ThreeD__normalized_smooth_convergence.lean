import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ChartConnectionBounds
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.GlobalHigherDecay
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ConvergenceFromConnection
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.ThreeD.normalized_smooth_convergence`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__ThreeD__normalized_smooth_convergence/`
belong to this obligation.
-/

open Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence in
theorem Submission.SphereFlow.ThreeD.normalized_smooth_convergence : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), Module.finrank ℝ E = 3 → 0 < T → ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ) → (∀ t ∈ Set.Ico 0 T, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Set.Ico 0 T) t)) → (∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ t ∈ Set.Ico 0 T, ∀ x (v w : TangentSpace I x), (v ≠ 0 → 0 < LinearMap.trace ℝ E (((R t x).flip v).flip v)) ∧ ((g t).inner x v v = 1 → (g t).inner x w w = 1 → ε * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤ LinearMap.trace ℝ E (((R t x).flip v).flip v) ∧ |LinearMap.trace ℝ E (((R t x).flip v).flip v) - LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤ C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ))) → (∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico t₀ T, ∀ x (u v : TangentSpace I x), |4 * (T - t) * (g t).inner x (R t x u v v) u - ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤ ε * ((g t).inner x u u * (g t).inner x v v)) → (∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Set.Ico 0 T, ∀ x (v : TangentSpace I x), κ * (g 0).inner x v v ≤ (4 * (T - t))⁻¹ * (g t).inner x v v) ∧ ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x₀ : M, ∃ U ∈ nhds (extChartAt I x₀ x₀), ∀ k : ℕ, ∃ F : E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ, TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ k (fun y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y) (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y))) z) F (nhdsWithin T (Set.Iio T)) U := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ T g c R hdim hT hsm hflow hpinch hsec
  let b : Module.Basis (Fin 3) ℝ E := Module.finBasisOfFinrankEq ℝ E hdim
  apply convergence_from_connection_bounds b T g c R hdim hT hsm hflow hsec hpinch
  have hcs := fun t ht => (hflow t ht).1
  have htor := fun t ht => (hflow t ht).2.1
  have hmet := fun t ht => (hflow t ht).2.2.1
  have hR := fun t ht => (hflow t ht).2.2.2.1
  have hev := fun t ht => (hflow t ht).2.2.2.2
  have hrate := ricci_rate_from_pinching_roundness b T g c R hdim hT hsm hflow hsec hpinch
  obtain ⟨κ,hκ,hlower⟩ := normalized_metric_lower_bound_of_ricci_defect T g R hT hev hrate
  obtain ⟨D,hD,hupper⟩ := normalized_metric_upper_bound_of_ricci_defect T g R hT hev hrate
  obtain ⟨ε,δ,C,hε,hδ,hpin⟩ := hpinch
  obtain ⟨β,hβ,hβ2,hdecay⟩ := all_iterated_tracefree_norm_power_decay
    b T g c R hsm hcs htor hmet hR hev hδ
    (fun t ht x v w hv hw => ((hpin t ht x v w).2 hv hw).2) hsec hdim
  intro x K hK hKU
  exact bounded_chart_connection_jets_of_intrinsic_decay b T g c R hsm hcs htor hmet hR hev
    hdim hT hκ hlower x hK hKU
    (bounded_normalized_chartMetricForm T g hsm hT hD.le hupper x hK hKU) hβ hdecay
