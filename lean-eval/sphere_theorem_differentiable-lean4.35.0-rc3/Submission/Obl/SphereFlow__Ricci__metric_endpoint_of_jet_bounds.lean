import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds.Endpoint
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.Ricci.metric_endpoint_of_jet_bounds`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__Ricci__metric_endpoint_of_jet_bounds/`
belong to this obligation.
-/

theorem Submission.SphereFlow.Ricci.metric_endpoint_of_jet_bounds : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M], (fun (sm : (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → Set ℝ → Prop) => ∀ T : ℝ, 0 < T → ∀ g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _), sm g (Set.Ico 0 T) → ∀ A : ℝ, 1 ≤ A → (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x, A⁻¹ * (g 0).inner x v v ≤ (g t).inner x v v ∧ (g t).inner x v v ≤ A * (g 0).inner x v v) → (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x : M, ∀ s : Set E, IsCompact s → s ⊆ (extChartAt I x).target → ∀ k : ℕ, ∃ B : ℝ, ∀ t ∈ Set.Ico (T / 2) T, ∀ y ∈ s, ‖iteratedFDeriv ℝ k (fun p : ℝ × E => (g p.1).inner ((extChartAt I x).symm p.2) (X ((extChartAt I x).symm p.2)) (Y ((extChartAt I x).symm p.2))) (t, y)‖ ≤ B) → ∃ h : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _), (∀ t ∈ Set.Ico (0 : ℝ) T, h t = g t) ∧ sm h (Set.Icc 0 T) ∧ ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((h T).inner x))) (fun (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ) => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod S Set.univ)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ T hT g hg A hA hcomp hjet
  exact Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds.exists_endpoint_of_local_extensions
    hT hg A hA (fun t ht x v => (hcomp t ht x v).1)
    (Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds.exists_local_extension
      hT hg hjet)
