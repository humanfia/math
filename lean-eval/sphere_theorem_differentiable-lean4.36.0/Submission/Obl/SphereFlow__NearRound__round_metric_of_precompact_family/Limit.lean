-- Adapted from session x0233's o103 helper `SphereFlow__Rounding__near_round_metric/Limit.lean`
-- (o103 branch x0233, commit ae0dd02; shared in its 2026-10-12T00:32Z post), namespace renamed.
import Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family.Geometry
import Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence.Curvature

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- Limits of curvature and metric pairings identify an asymptotically round metric. -/
theorem round_of_pairing_limit {A : Type*} {L : Filter A} [NeBot L]
    (g : A → RiemannianMetric (TangentSpace I : M → Type _))
    (c : A → CovariantDerivative I E (TangentSpace I : M → Type _))
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (c₀ : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hg : ∀ a, SmoothMetric (g a))
    (htor : ∀ a, (c a).torsion = 0) (hmet : ∀ a, Compatible (g a) (c a))
    (κ : ℝ) (η : A → ℝ) (hη : ∀ a, 0 ≤ η a) (hηlim : Tendsto η L (𝓝 0))
    (hsec : ∀ a, SectionalCloseTo (g a) (c a) κ (η a))
    (hp : ∀ x (u v : TangentSpace I x), Tendsto (fun a => (g a).inner x u v) L
      (𝓝 (g₀.inner x u v)))
    (hc : ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
      ∀ x, Tendsto (fun a => (g a).inner x
        (LeanEval.Geometry.SphereTheorem.curv (c a) X Y Y x) (X x)) L
        (𝓝 (g₀.inner x (LeanEval.Geometry.SphereTheorem.curv c₀ X Y Y x) (X x)))) :
    ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
      ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
        g₀.inner x (X x) (Y x) = 0 →
          g₀.inner x (LeanEval.Geometry.SphereTheorem.curv c₀ X Y Y x) (X x) = κ := by
  intro X Y hX hY x hXX hYY hXY
  have hGram : Tendsto (fun a =>
      (g a).inner x (X x) (X x) * (g a).inner x (Y x) (Y x) -
        (g a).inner x (X x) (Y x) ^ 2) L (𝓝 1) := by
    simpa only [hXX, hYY, hXY, one_mul, zero_pow (by decide : 2 ≠ 0), sub_zero] using
      ((hp x (X x) (X x)).mul (hp x (Y x) (Y x))).sub ((hp x (X x) (Y x)).pow 2)
  have hRhs : Tendsto (fun a => η a * (g a).inner x (X x) (X x) *
      (g a).inner x (Y x) (Y x)) L (𝓝 0) := by
    simpa only [zero_mul] using (hηlim.mul (hp x (X x) (X x))).mul (hp x (Y x) (Y x))
  have hbound := le_of_tendsto_of_tendsto ((hc X Y hX hY x).sub (hGram.const_mul κ)).abs hRhs
    (Eventually.of_forall fun a =>
      field_sectional_defect (g a) (hg a) (c a) (htor a) (hmet a)
        κ (η a) (hη a) (hsec a) X Y hX hY x)
  simp only [mul_one] at hbound
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _)))

/-- Smooth convergence of positive metrics and vanishing sectional errors produces
an actual metric of constant sectional curvature `κ`. -/
theorem round_of_smooth_limit {A : Type*} {L : Filter A} [NeBot L]
    (g : A → RiemannianMetric (TangentSpace I : M → Type _))
    (c : A → CovariantDerivative I E (TangentSpace I : M → Type _))
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ∀ a, SmoothMetric (g a)) (hg₀ : SmoothMetric g₀)
    (htor : ∀ a, (c a).torsion = 0) (hmet : ∀ a, Compatible (g a) (c a))
    (κ : ℝ) (η : A → ℝ) (hη : ∀ a, 0 ≤ η a) (hηlim : Tendsto η L (𝓝 0))
    (hsec : ∀ a, SectionalCloseTo (g a) (c a) κ (η a))
    (hjets : ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
      ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∀ k : ℕ, ∃ F,
        TendstoUniformlyOn (fun a => iteratedFDeriv ℝ k (fun z =>
          (g a).inner ((extChartAt I x).symm z) (X ((extChartAt I x).symm z))
            (Y ((extChartAt I x).symm z)))) F L U)
    (hp : ∀ x (u v : TangentSpace I x), Tendsto (fun a => (g a).inner x u v) L
      (𝓝 (g₀.inner x u v))) :
    ∃ c₀ : CovariantDerivative I E (TangentSpace I : M → Type _),
      c₀.torsion = 0 ∧ Compatible g₀ c₀ ∧
      ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
        ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
          g₀.inner x (X x) (Y x) = 0 →
            g₀.inner x (LeanEval.Geometry.SphereTheorem.curv c₀ X Y Y x) (X x) = κ := by
  obtain ⟨c₀, hcs₀, ht₀, hm₀⟩ := exists_smooth_connection g₀ hg₀
  have hgs := fun a => Submission.SphereFlow.metric_regularity (g a) (hg a)
  have hgs₀ := Submission.SphereFlow.metric_regularity g₀ hg₀
  have hconn (a : A) : CovariantDerivative.ContMDiffCovariantDerivative (c a) ∞ ∧
      (c a).torsion = 0 ∧ Compatible (g a) (c a) :=
    ⟨Submission.SphereFlow.connection_regularity (g a) (hgs a) (c a) (htor a) (hmet a),
      htor a, hmet a⟩
  refine ⟨c₀, ht₀, hm₀, round_of_pairing_limit g c g₀ c₀ hg htor hmet κ η hη hηlim hsec hp ?_⟩
  intro X Y hX hY x
  exact Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence.curvature_limit
    g c g₀ c₀ hgs hgs₀ hconn ⟨hcs₀, ht₀, hm₀⟩ hjets hp X Y Y X hX hY hY hX x

end Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family
