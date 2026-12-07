-- Adapted from session x0233's o103 helper `SphereFlow__Rounding__near_round_metric/Defs.lean`
-- (o103 branch x0233, commit ae0dd02; shared in its 2026-10-12T00:32Z post), namespace renamed.
import Mathlib
import ChallengeDeps

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev SmoothField (X : (x : M) → TangentSpace I x) : Prop :=
  ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x))

abbrev SmoothMetric (g : RiemannianMetric (TangentSpace I : M → Type _)) : Prop :=
  ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => g.inner x (X x) (Y x))


abbrev Compatible (g : RiemannianMetric (TangentSpace I : M → Type _))
    (c : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
    (RiemannianBundle.mk g) c

abbrev SectionalCloseTo (g : RiemannianMetric (TangentSpace I : M → Type _))
    (c : CovariantDerivative I E (TangentSpace I : M → Type _)) (κ η : ℝ) : Prop :=
  ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
    ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
      g.inner x (X x) (Y x) = 0 →
        |g.inner x (LeanEval.Geometry.SphereTheorem.curv c X Y Y x) (X x) - κ| ≤ η

abbrev SectionalClose (g : RiemannianMetric (TangentSpace I : M → Type _))
    (c : CovariantDerivative I E (TangentSpace I : M → Type _)) (η : ℝ) : Prop :=
  SectionalCloseTo g c 1 η

end Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family
