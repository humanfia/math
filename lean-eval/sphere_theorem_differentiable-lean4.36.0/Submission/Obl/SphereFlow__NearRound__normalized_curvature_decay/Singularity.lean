import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.FiniteFlow
import Submission.Obl.SphereFlow__Ricci__sectional_curvature_extension

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A finite maximal classical Ricci flow has unbounded sectional curvature. -/
theorem maximal_flow_sectional_unbounded (T : ℝ) (hT : 0 < T)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hF : Flow I M (T : WithTop ℝ) g D R)
    (hmax : ∀ (L' : WithTop ℝ) (g' : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (D' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      (T : WithTop ℝ) < L' → Flow I M L' g' D' R' →
      (∀ t ∈ Dom (T : WithTop ℝ), g' t = g t) → False) :
    ¬ ∃ K : ℝ, ∀ t ∈ Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, (g t).inner x (X x) (X x) = 1 → (g t).inner x (Y x) (Y x) = 1 →
      (g t).inner x (X x) (Y x) = 0 →
      |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x)| ≤ K := by
  rintro ⟨K, hK⟩
  obtain ⟨U, hTU, g', D', R', hF', heq⟩ :=
    Submission.SphereFlow.Ricci.sectional_curvature_extension T hT g D R hF K
      (fun t ht x X Y hX hY => hK t ht X Y hX hY x)
  apply hmax (U : WithTop ℝ) g' D' R' (by exact_mod_cast hTU) hF'
  intro t ht
  exact heq t ⟨ht.1, WithTop.coe_lt_coe.mp ht.2⟩

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
