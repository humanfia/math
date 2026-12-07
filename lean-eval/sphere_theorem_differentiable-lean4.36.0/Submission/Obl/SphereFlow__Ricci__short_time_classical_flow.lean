import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.LowDimension
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Einstein
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Parabolicity
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.ParabolicSystems
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SmoothGauge
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.GaugeAssembly
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.EuclideanGauge
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.GaugeRemoval
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorMetric
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorPositivity
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.AtlasRegularity
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.ExistenceFinal
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.Ricci.short_time_classical_flow`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__Ricci__short_time_classical_flow/`
belong to this obligation.
-/

open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

theorem Submission.SphereFlow.Ricci.short_time_classical_flow : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M], (fun (flow : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → Prop) => ∀ g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _), ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∃ (T : ℝ) (g : (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))) (c : (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))) (R : (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)), 0 < T ∧ g 0 = g₀ ∧ flow T g c R) (fun L g c R => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t))) := by
  exact closed_gauge_assembly RDF.gaugedExistenceStatement gauge_removal_statement
