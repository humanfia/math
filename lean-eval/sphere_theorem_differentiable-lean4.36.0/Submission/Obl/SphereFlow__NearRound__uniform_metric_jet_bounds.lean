import Mathlib
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.Scalar
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.Equivalence
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.CurvatureEstimates
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.MetricPairingJets
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.NearRound.uniform_metric_jet_bounds`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__NearRound__uniform_metric_jet_bounds/`
belong to this obligation.
-/

theorem Submission.SphereFlow.NearRound.uniform_metric_jet_bounds : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M], 3 ≤ Module.finrank ℝ E → ∀ (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (ρ : ℝ → ℝ) (κ C μ : ℝ), 0 < κ → 0 < C → 0 < μ → ContDiffOn ℝ (⊤ : ℕ∞) ρ (Set.Ici (0 : ℝ)) → (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ici (0 : ℝ) ×ˢ Set.univ)) → (∀ t ∈ Set.Ici (0 : ℝ), CovariantDerivative.ContMDiffCovariantDerivative (D t) (⊤ : ℕ∞) ∧ (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t)) → (∀ t ∈ Set.Ici (0 : ℝ), ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) → HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x)) (-2 * (∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) + 2 * ρ t * (g t).inner x (X x) (Y x)) (Set.Ici (0 : ℝ)) t) → (∀ t ∈ Set.Ici (0 : ℝ), |ρ t - ((Module.finrank ℝ E : ℝ) - 1) * κ| ≤ C * Real.exp (-μ * t)) → (∀ t ∈ Set.Ici (0 : ℝ), ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x : M, (g t).inner x (X x) (X x) = 1 → (g t).inner x (Y x) (Y x) = 1 → (g t).inner x (X x) (Y x) = 0 → |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x) - κ| ≤ C * Real.exp (-μ * t)) → (∃ L : ℝ, 1 ≤ L ∧ ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : M, ∀ v : TangentSpace I x, L⁻¹ * (g 0).inner x v v ≤ (g t).inner x v v ∧ (g t).inner x v v ≤ L * (g 0).inner x v v) ∧ (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x₀ : M, ∃ U ∈ nhds x₀, ∀ k : ℕ, ∃ B : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∀ y ∈ U, ‖iteratedFDeriv ℝ k (fun z : E => (g t).inner ((extChartAt I x₀).symm z) (X ((extChartAt I x₀).symm z)) (Y ((extChartAt I x₀).symm z))) (extChartAt I x₀ y)‖ ≤ B) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ hn g D ρ κ C μ hκ hC hμ hρ hjoint hD hflow hρdec hsec
  classical
  obtain ⟨L,hL,hcomp⟩ := Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.uniform_equivalence_of_normalized_flow
    g D ρ κ C μ hC hμ hjoint hD hflow hρdec hsec
  refine ⟨⟨L,hL,hcomp⟩,?_⟩
  obtain ⟨R,hF⟩ := Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.normalized_flow_of_test_fields
    g D ρ hjoint hD hflow
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  have hρ' : ContDiffOn ℝ (⊤ : ℕ∞) ρ (Set.Ioi 0) := hρ.mono Set.Ioi_subset_Ici_self
  have hE := (Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.curvature_estimates_of_exponential_rounding
    b hF hρ' hC.le hμ hρdec hsec).2
  intro X Y hX hY x
  exact Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.local_metric_jets_bounded
    b hF hρ' X Y hX hY (by omega) hL hcomp hE x
