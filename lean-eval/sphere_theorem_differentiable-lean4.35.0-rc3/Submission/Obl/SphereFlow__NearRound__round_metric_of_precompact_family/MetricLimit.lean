-- Adapted from session x0233's o103 helper `SphereFlow__Rounding__near_round_metric/MetricLimit.lean`
-- (o103 branch x0233, commit ae0dd02; shared in its 2026-10-12T00:32Z post), namespace renamed.
import Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family.Regularity

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A common positive lower bound ensures that limits of metric coefficients
still define a positive definite metric. -/
noncomputable def metricOfLimit {J : Type*} {L : Filter J} [NeBot L]
    (gref : RiemannianMetric (TangentSpace I : M → Type _))
    (g : J → RiemannianMetric (TangentSpace I : M → Type _))
    (A : ℝ) (hA : 1 ≤ A)
    (hlow : ∀ j x (v : TangentSpace I x), A⁻¹ * gref.inner x v v ≤ (g j).inner x v v)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ x (u v : TangentSpace I x), Tendsto (fun j => (g j).inner x u v) L
      (𝓝 (B x u v))) : RiemannianMetric (TangentSpace I : M → Type _) where
  inner x := B x
  symm x u v := tendsto_nhds_unique (hB x u v)
    ((hB x v u).congr fun j => (g j).symm x v u)
  pos x v hv := by
    have hpos : 0 < A := by linarith
    have hle : A⁻¹ * gref.inner x v v ≤ B x v v :=
      ge_of_tendsto (hB x v v) (Eventually.of_forall fun j => hlow j x v)
    exact (mul_pos (inv_pos.mpr hpos) (gref.pos x v hv)).trans_le hle
  continuousAt x := by
    exact ((B x).continuous.clm_apply continuous_id).continuousAt
  isVonNBounded x := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨gref⟩
    apply (NormedSpace.isVonNBounded_iff ℝ).mpr
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨A, fun v hv => ?_⟩
    change B x v v < 1 at hv
    have hpos : 0 < A := by linarith
    have hle : A⁻¹ * gref.inner x v v ≤ B x v v :=
      ge_of_tendsto (hB x v v) (Eventually.of_forall fun j => hlow j x v)
    have hn : gref.inner x v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    have hlt : A⁻¹ * ‖v‖ ^ 2 < 1 := by rw [← hn]; exact hle.trans_lt hv
    have hsq : ‖v‖ ^ 2 < A := by
      have := mul_lt_mul_of_pos_left hlt hpos
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at this
    nlinarith [norm_nonneg v]

variable [FiniteDimensional ℝ E] [CompleteSpace E]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- A uniformly positive family with convergent metric jets and vanishing sectional
defect has a weakly smooth round limit, including its Levi-Civita connection. -/
theorem round_metric_of_limits
    (gref : RiemannianMetric (TangentSpace I : M → Type _))
    (g : ℕ → RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℕ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : ℝ) (hA : 1 ≤ A)
    (hlow : ∀ j x (v : TangentSpace I x), A⁻¹ * gref.inner x v v ≤ (g j).inner x v v)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ x (u v : TangentSpace I x), Tendsto (fun j => (g j).inner x u v) atTop
      (𝓝 (B x u v)))
    (hg : ∀ j, SmoothMetric (g j))
    (htor : ∀ j, (c j).torsion = 0) (hmet : ∀ j, Compatible (g j) (c j))
    (κ : ℝ) (η : ℕ → ℝ) (hη : ∀ j, 0 ≤ η j) (hηlim : Tendsto η atTop (𝓝 0))
    (hsec : ∀ j, SectionalCloseTo (g j) (c j) κ (η j))
    (hjets : ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
      ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∀ k : ℕ, ∃ F,
        TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (fun z =>
          (g j).inner ((extChartAt I x).symm z) (X ((extChartAt I x).symm z))
            (Y ((extChartAt I x).symm z)))) F atTop U) :
    ∃ (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
      (c₀ : CovariantDerivative I E (TangentSpace I : M → Type _)),
      SmoothMetric g₀ ∧ c₀.torsion = 0 ∧ Compatible g₀ c₀ ∧
      ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
        ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
          g₀.inner x (X x) (Y x) = 0 →
            g₀.inner x (LeanEval.Geometry.SphereTheorem.curv c₀ X Y Y x) (X x) = κ := by
  let g₀ := metricOfLimit gref g A hA hlow B hB
  have hp : ∀ x (u v : TangentSpace I x), Tendsto (fun j => (g j).inner x u v) atTop
      (𝓝 (g₀.inner x u v)) := hB
  obtain ⟨hs, c₀, ht, hm, hc⟩ :=
    round_of_jet_limit g c g₀ hg htor hmet κ η hη hηlim hsec hjets hp
  exact ⟨g₀, c₀, hs, ht, hm, hc⟩

end Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family
