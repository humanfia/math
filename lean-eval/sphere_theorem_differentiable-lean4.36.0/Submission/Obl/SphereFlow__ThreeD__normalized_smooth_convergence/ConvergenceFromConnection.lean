import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MetricPowerRate
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ChartConvergenceAssembly

/-! Final convergence reduction using the proved power rate and all-order chart connection bounds. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [T2Space M]


variable [CompactSpace M] [ConnectedSpace M]

theorem convergence_from_connection_bounds (b : Module.Basis (Fin 3) ℝ E) (T : ℝ)
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hdim : Module.finrank ℝ E = 3) (hT : 0 < T)
    (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ))
    (hflow : ∀ t ∈ Set.Ico 0 T,
      CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (Bundle.RiemannianBundle.mk (g t)) (c t) ∧
      (∀ X Y Z : (x : M) → TangentSpace I x,
        ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
          (fun x => Bundle.TotalSpace.mk' E x (X x)) →
        ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
          (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
        ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
          (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
        ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧
      (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Set.Ico 0 T) t))
    (hsec : ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico t₀ T, ∀ x (u v : TangentSpace I x),
      |4 * (T - t) * (g t).inner x (R t x u v v) u -
          ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
        ε * ((g t).inner x u u * (g t).inner x v v))
    (hpinch : ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧
      ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
        (v ≠ 0 → 0 < LinearMap.trace ℝ E (((R t x).flip v).flip v)) ∧
        ((g t).inner x v v = 1 → (g t).inner x w w = 1 →
          ε * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
            LinearMap.trace ℝ E (((R t x).flip v).flip v) ∧
          |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
              LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
            C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ)))
    (hΓ : ∀ x : M, ∀ K : Set E, IsCompact K → K ⊆ (extChartAt I x).target →
      ∀ k : ℕ, EndpointJet.Bounded T K
        (fun t z => iteratedFDeriv ℝ k (chartGammaArray b T g x t) z)) :
    (∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Set.Ico 0 T, ∀ x (v : TangentSpace I x),
        κ * (g 0).inner x v v ≤ (4 * (T - t))⁻¹ * (g t).inner x v v) ∧
      ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
          (fun x => Bundle.TotalSpace.mk' E x (X x)) →
        ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
          (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
        ∀ x₀ : M, ∃ U ∈ nhds (extChartAt I x₀ x₀), ∀ k : ℕ,
          ∃ F : E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ,
            TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ k
              (fun y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y)
                (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y))) z)
              F (nhdsWithin T (Set.Iio T)) U := by
  have hrate := ricci_rate_from_pinching_roundness b T g c R hdim hT hsm hflow hsec hpinch
  have hev := fun t ht x v => (hflow t ht).2.2.2.2 x v
  obtain ⟨C,hC,hupper⟩ := normalized_metric_upper_bound_of_ricci_defect T g R hT hev hrate
  exact normalized_smooth_convergence_of_rate_and_eventual_jets T g R hT hsm hev hrate
    (normalized_pairing_jets_of_connection_bounds b T g hsm hT hC.le hupper hΓ)

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
