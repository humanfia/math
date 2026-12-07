import Mathlib
import Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension.Reduction
import Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension.Assembly
import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
import ChallengeDeps
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.ThreeD.bounded_ricci_flow_extension`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__ThreeD__bounded_ricci_flow_extension/`
belong to this obligation.
-/

theorem Submission.SphereFlow.ThreeD.bounded_ricci_flow_extension : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M], (fun (flow : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → Prop) => ∀ (T : ℝ) (g : (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))) (c : (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))) (R : (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)), Module.finrank ℝ E = 3 → 0 < T → flow T g c R → (∃ B : ℝ, ∀ t ∈ Set.Ico 0 T, ∀ x (v : TangentSpace I x), |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v) → ∃ (T' : ℝ) (g' : (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))) (c' : (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))) (R' : (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)), T < T' ∧ flow T' g' c' R' ∧ (∀ t ∈ Set.Ico 0 T, g' t = g t)) (fun L g c R => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t))) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ T g c R hdim hT hF hb
  obtain ⟨B, hB⟩ := hb
  refine Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension.extension_of_jets
    ?_ hT hF (C := 12 * |B|) (by positivity)
    (fun t ht x a b d e =>
      Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension.flow_full_curvature_bound
        hF hdim (abs_nonneg B)
        (Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension.ricci_bound_abs hB)
        ht x a b d e)
  exact fun T hT g c R hF C hC hb A hA hc =>
    Submission.SphereFlow.Ricci.bounded_curvature_coordinate_jets T hT g c R hF C hC hb A hA hc
