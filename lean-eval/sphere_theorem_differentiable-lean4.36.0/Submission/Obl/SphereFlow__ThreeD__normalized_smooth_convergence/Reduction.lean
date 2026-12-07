import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.JetReduction
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RateFromOscillation

/-!
# The frozen conclusion from two analytic inputs

Under the hypotheses of the frozen statement, the conclusion follows from

* (OSC) the spatial oscillation bound `|Q_t(x,v) - Q_t(y,w)| ≤ C (T - t)^(α - 1)` for `g_t`-unit
  `v` at `x` and `w` at `y` (Hamilton's gradient estimate with a rate), which gives the power
  rate of the normalized Ricci defect (`rate_of_oscillation`), and
* (JETS) uniform bounds on the chart jets of every order of the normalized pairings of smooth
  fields, which may assume that power rate (`chartwise_convergence_of_rate_and_jets`).
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **The frozen conclusion from the oscillation bound and uniform chart jets.** -/
theorem normalized_smooth_convergence_of_oscillation_and_jets (T : ℝ)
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
    (hsec : ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico t₀ T,
      ∀ x (u v : TangentSpace I x),
      |4 * (T - t) * (g t).inner x (R t x u v v) u -
          ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
        ε * ((g t).inner x u u * (g t).inner x v v))
    (hosc : ∃ C α : ℝ, 0 < α ∧ ∀ t ∈ Set.Ico 0 T, ∀ x y (v : TangentSpace I x)
      (w : TangentSpace I y), (g t).inner x v v = 1 → (g t).inner y w w = 1 →
      |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
          LinearMap.trace ℝ E (((R t y).flip w).flip w)| ≤ C * (T - t) ^ (α - 1))
    (hjets : (∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ t ∈ Set.Ico 0 T, ∀ x (v : TangentSpace I x),
        |2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) - (g t).inner x v v| ≤
          C * (T - t) ^ α * (g t).inner x v v) →
      ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
          (fun x => Bundle.TotalSpace.mk' E x (X x)) →
        ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
          (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
        ∀ x₀ : M, ∃ U ∈ nhds (extChartAt I x₀ x₀), ∀ k : ℕ, ∃ B : ℝ, ∀ t ∈ Set.Ico 0 T,
          ∀ z ∈ U, ‖iteratedFDeriv ℝ k (fun y => (4 * (T - t))⁻¹ *
            (g t).inner ((extChartAt I x₀).symm y) (X ((extChartAt I x₀).symm y))
              (Y ((extChartAt I x₀).symm y))) z‖ ≤ B) :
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
  have hrate := rate_of_oscillation T g c R hdim hT hsm hflow hsec hosc
  exact normalized_smooth_convergence_of_rate_and_jets T g R hT hsm
    (fun t ht x v => (hflow t ht).2.2.2.2 x v) hrate (hjets hrate)

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
