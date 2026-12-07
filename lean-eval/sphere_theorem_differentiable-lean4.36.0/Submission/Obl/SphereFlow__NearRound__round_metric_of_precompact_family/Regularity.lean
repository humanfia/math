-- Adapted from session x0233's o103 helper `SphereFlow__Rounding__near_round_metric/Regularity.lean`
-- (o103 branch x0233, commit ae0dd02; shared in its 2026-10-12T00:32Z post), namespace renamed.
import Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family.Limit
import Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence.JetLimits

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M] in
/-- A pointwise metric limit is weakly smooth if all local test-field jets converge uniformly. -/
theorem smoothMetric_of_jet_limit
    (g : ℕ → RiemannianMetric (TangentSpace I : M → Type _))
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ∀ a, SmoothMetric (g a))
    (hjets : ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
      ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∀ k : ℕ, ∃ F,
        TendstoUniformlyOn (fun a => iteratedFDeriv ℝ k (fun z =>
          (g a).inner ((extChartAt I x).symm z) (X ((extChartAt I x).symm z))
            (Y ((extChartAt I x).symm z)))) F atTop U)
    (hp : ∀ x (u v : TangentSpace I x), Tendsto (fun a => (g a).inner x u v) atTop
      (𝓝 (g₀.inner x u v))) : SmoothMetric g₀ := by
  classical
  intro X Y hX hY x
  obtain ⟨U, hU, hC⟩ := hjets X Y hX hY x
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp
    (inter_mem hU (extChartAt_target_mem_nhds (I := I) x))
  choose G hG using hC
  let f : ℕ → E → ℝ := fun j z => (g j).inner ((extChartAt I x).symm z)
    (X ((extChartAt I x).symm z)) (Y ((extChartAt I x).symm z))
  let p : E → FormalMultilinearSeries ℝ E ℝ := fun z k => G k z
  have hf (j : ℕ) (z : E) (hz : z ∈ V) : ContDiffAt ℝ ∞ (f j) z := by
    have hψ := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x z (hVU hz).2).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (hVU hz).2)
    exact (((hg j X Y hX hY) _).comp z hψ).contDiffAt
  have hjet (k : ℕ) : TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f j))
      (fun z => p z k) atTop V := (hG k).mono (fun z hz => (hVU hz).1)
  have hs := Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence.smooth_of_uniform_jet_limits
    hVopen f hf p hjet
  have heq (z : E) (hz : z ∈ V) :
      g₀.inner ((extChartAt I x).symm z) (X ((extChartAt I x).symm z))
        (Y ((extChartAt I x).symm z)) = (p z 0).curry0 := by
    have ht := (continuousMultilinearCurryFin0 ℝ E ℝ).continuous.continuousAt.tendsto.comp
      ((hjet 0).tendsto_at hz)
    have ht' : Tendsto (fun j => f j z) atTop (𝓝 ((p z 0).curry0)) := by
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply, continuousMultilinearCurryFin0_apply, ContinuousMultilinearMap.curry0_apply] using ht
    exact tendsto_nhds_unique (hp _ _ _) ht'
  have hc : ContDiffAt ℝ ∞ (fun z => g₀.inner ((extChartAt I x).symm z)
      (X ((extChartAt I x).symm z)) (Y ((extChartAt I x).symm z))) (extChartAt I x x) := by
    apply (hs.1.contDiffAt (hVopen.mem_nhds hxV)).congr_of_eventuallyEq
    filter_upwards [hVopen.mem_nhds hxV] with z hz
    exact heq z hz
  have hm := hc.contMDiffAt.comp x (contMDiffAt_extChartAt (I := I) (n := ∞) (x := x))
  apply hm.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := I) x).mem_nhds (mem_extChartAt_source x)] with y hy
  exact congrArg (fun z => g₀.inner z (X z) (Y z)) ((extChartAt I x).left_inv hy).symm

/-- Smoothness of the limiting metric is a consequence of the jet hypotheses. -/
theorem round_of_jet_limit
    (g : ℕ → RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℕ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ∀ a, SmoothMetric (g a))
    (htor : ∀ a, (c a).torsion = 0) (hmet : ∀ a, Compatible (g a) (c a))
    (κ : ℝ) (η : ℕ → ℝ) (hη : ∀ a, 0 ≤ η a) (hηlim : Tendsto η atTop (𝓝 0))
    (hsec : ∀ a, SectionalCloseTo (g a) (c a) κ (η a))
    (hjets : ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
      ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∀ k : ℕ, ∃ F,
        TendstoUniformlyOn (fun a => iteratedFDeriv ℝ k (fun z =>
          (g a).inner ((extChartAt I x).symm z) (X ((extChartAt I x).symm z))
            (Y ((extChartAt I x).symm z)))) F atTop U)
    (hp : ∀ x (u v : TangentSpace I x), Tendsto (fun a => (g a).inner x u v) atTop
      (𝓝 (g₀.inner x u v))) :
    SmoothMetric g₀ ∧ ∃ c₀ : CovariantDerivative I E (TangentSpace I : M → Type _),
      c₀.torsion = 0 ∧ Compatible g₀ c₀ ∧
      ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
        ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
          g₀.inner x (X x) (Y x) = 0 →
            g₀.inner x (LeanEval.Geometry.SphereTheorem.curv c₀ X Y Y x) (X x) = κ := by
  have hg₀ := smoothMetric_of_jet_limit g g₀ hg hjets hp
  exact ⟨hg₀, round_of_smooth_limit g c g₀ hg hg₀ htor hmet κ η hη hηlim hsec hjets hp⟩

end Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family
