import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.GlobalGradientDecay
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ScalarGradientReduction

/-! The normalized metric power rate and uniform lower bound from the supplied hypotheses. -/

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

theorem ricci_rate_from_pinching_roundness (b : Module.Basis (Fin 3) ℝ E) (T : ℝ)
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
 :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) - (g t).inner x v v| ≤
        C * (T - t) ^ α * (g t).inner x v v := by
  apply ricci_rate_of_intrinsic_gradient b T g c R hdim hT hsm hflow hsec hpinch
  obtain ⟨ε,δ,C,hε,hδ,hpin⟩ := hpinch
  exact scalar_gradient_power_decay b T g c R hsm
    (fun t ht => (hflow t ht).1) (fun t ht => (hflow t ht).2.1)
    (fun t ht => (hflow t ht).2.2.1) (fun t ht => (hflow t ht).2.2.2.1)
    (fun t ht => (hflow t ht).2.2.2.2) hδ
    (fun t ht x v w hv hw => ((hpin t ht x v w).2 hv hw).2) hsec hdim

theorem normalized_metric_lower_bound_from_pinching_roundness (b : Module.Basis (Fin 3) ℝ E) (T : ℝ)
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
 :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      κ * (g 0).inner x v v ≤ (4 * (T - t))⁻¹ * (g t).inner x v v :=
  normalized_metric_lower_bound_of_ricci_defect T g R hT
    (fun t ht x v => (hflow t ht).2.2.2.2 x v)
    (ricci_rate_from_pinching_roundness b T g c R hdim hT hsm hflow hsec hpinch)


end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
