import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.ClassicalPinching
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.FiniteFlow

open Set Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A dimension-dependent initial sectional tolerance produces a finite
maximal classical flow with a subquadratic power bound for its curvature defect.
This estimate is relative to the scalar curvature at each point. -/
theorem near_round_finite_power_pinching (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ}
    (hε : 0 < ε) (hsmall : 10 * (Module.finrank ℝ E : ℝ) ^ 6 * ε < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ (h : RiemannianMetric (TangentSpace I : M → Type _))
      (A : CovariantDerivative I E (TangentSpace I : M → Type _)),
      (∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => h.inner x (X x) (Y x))) →
      A.torsion = 0 →
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk h) A →
      (∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ∀ x : M, h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
        h.inner x (X x) (Y x) = 0 →
        |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - 1| ≤ η) →
      ∃ (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
        (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
        0 < T ∧ g 0 = h ∧ Flow I M (T : WithTop ℝ) g D R ∧
        (∀ (L' : WithTop ℝ) (g' : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
          (D' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
          (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
          (T : WithTop ℝ) < L' → Flow I M L' g' D' R' →
          (∀ t ∈ Dom (T : WithTop ℝ), g' t = g t) → False) ∧
        (∀ t ∈ Ico 0 T, ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
          (∀ i, ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X i x))) →
          ∀ x : M, (∀ i j, (g t).inner x (X i x) (X j x) = if i = j then 1 else 0) →
          frameCurvatureArray (g t) (D t) X x ∈ powerPinchingSet (Module.finrank ℝ E) ε) := by
  obtain ⟨η, hη, hη₁, hcapture⟩ := exists_initial_powerPinching_tolerance hn hε
  refine ⟨η, hη, hη₁, fun h A hsm htor hmet hsec => ?_⟩
  have hpos : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
      h.inner x (X x) (Y x) = 0 →
      0 < h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) := by
    intro X Y hX hY x hXX hYY hXY
    have hl := (abs_le.mp (hsec X Y hX hY x hXX hYY hXY)).1
    linarith
  obtain ⟨T, g, D, R, hT, hg₀, hF, hmax⟩ :=
    finite_maximal_flow_of_positive_sectional (by omega) h A hsm htor hmet hpos
  refine ⟨T, g, D, R, hT, hg₀, hF, hmax, ?_⟩
  apply classical_flow_powerPinching hn hT hε hsmall hcapture g D R hF
  intro X Y hX hY x hXX hYY hXY
  have hstrong := Submission.SphereFlow.metric_regularity h hsm
  have hA := Submission.SphereFlow.connection_regularity h hstrong A htor hmet
  have hmet₀ : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk (g 0)) A := hg₀.symm ▸ hmet
  rw [classical_initial_curvature_eq hT g D R hF A hA htor hmet₀ X Y Y hX hY hY x, hg₀]
  rw [hg₀] at hXX hYY hXY
  exact hsec X Y hX hY x hXX hYY hXY

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
