import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
set_option linter.unusedVariables false

/-!
# `Submission.Obl.SphereFlow__pic2_rounding.B.SphereFlow.Rounding.near_round_metric`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__pic2_rounding.B.SphereFlow__Rounding__near_round_metric`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__Rounding__near_round_metric/`
belong to this obligation.
-/

theorem Submission.Obl.SphereFlow__pic2_rounding.B.SphereFlow.Rounding.near_round_metric : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M], 3 ≤ Module.finrank ℝ E → ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (h : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (A : CovariantDerivative I E (TangentSpace I : M → Type _)), (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun x : M => h.inner x (X x) (Y x))) → A.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk h) A → (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x : M, h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 → h.inner x (X x) (Y x) = 0 → |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - 1| ≤ η) → ∃ (g' : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) (κ : ℝ), 0 < κ ∧ (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun x : M => g'.inner x (X x) (Y x))) ∧ cov'.torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g') cov' ∧ ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x : M, g'.inner x (X x) (X x) = 1 → g'.inner x (Y x) (Y x) = 1 → g'.inner x (X x) (Y x) = 0 → g'.inner x (LeanEval.Geometry.SphereTheorem.curv cov' X Y Y x) (X x) = κ := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ hn
  obtain ⟨η, hη, hη1, hflow⟩ :=
    Submission.SphereFlow.NearRound.normalized_curvature_decay
      (E := E) (I := I) (M := M) hn
  refine ⟨η, hη, hη1, ?_⟩
  intro h A hs ht hm hp
  obtain ⟨g, D, ρ, κ, C, μ, _hg0, hκ, hC, hμ, hρsmooth, hg, hD, hRF, hρ, hK⟩ :=
    hflow h A hs ht hm hp
  obtain ⟨hequiv, hjets⟩ :=
    Submission.SphereFlow.NearRound.uniform_metric_jet_bounds
      hn g D ρ κ C μ hκ hC hμ hρsmooth hg hD hRF hρ hK
  obtain ⟨g', cov', hs', ht', hm', hK'⟩ :=
    Submission.SphereFlow.NearRound.round_metric_of_precompact_family
      g D κ C μ hκ hC hμ hg hD hequiv hjets hK
  exact ⟨g', cov', κ, hκ, hs', ht', hm', hK'⟩
