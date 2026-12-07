import Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence.Euclidean
import Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence.ChartCover
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Chart

open Set Filter Topology Metric
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

namespace Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [CompactSpace M]

lemma manifold_jet_subsequence (f : ℕ → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f j))
    (hb : ∀ a : M, ∃ U ∈ 𝓝 a, ∀ m : ℕ, ∃ B : ℝ, ∀ j y, y ∈ U →
      ‖iteratedFDeriv ℝ m (fun z : E => f j ((extChartAt I a).symm z))
        (extChartAt I a y)‖ ≤ B) :
    ∃ (σ : ℕ → ℕ) (u : M → ℝ), StrictMono σ ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧
      ∀ x, Tendsto (fun j => f (σ j) x) atTop (𝓝 (u x)) ∧
        ∃ a : M, x ∈ (extChartAt I a).source ∧ ∀ m,
          Tendsto (fun j => iteratedFDeriv ℝ m (f (σ j) ∘ (extChartAt I a).symm)
            (extChartAt I a x)) atTop
            (𝓝 (iteratedFDeriv ℝ m (u ∘ (extChartAt I a).symm) (extChartAt I a x))) := by
  classical
  obtain ⟨r, hr⟩ := exists_chart_radii f hb
  obtain ⟨s, hs⟩ := finite_chartBall_cover (I := I) r (fun a => (hr a).1)
  let F : s → ℕ → E → ℝ := fun a j => f j ∘ (extChartAt I a.val).symm
  have hF : ∀ a : s, ∀ j z, z ∈ closedBall (extChartAt I a.val a.val) (r a.val) →
      ContDiffAt ℝ ∞ (F a j) z := by
    intro a j z hz
    exact (contDiffOn_comp_extChartAt_symm a.val (hf j)).contDiffAt
      ((isOpen_extChartAt_target a.val).mem_nhds ((hr a.val).2.1 hz))
  obtain ⟨σ, v, hσ, hv⟩ := euclidean_subsequence F
    (fun a => extChartAt I a.val a.val) (fun a => r a.val) hF
    (fun a => (hr a.val).2.2)
  have hval : ∀ a : s, ∀ x ∈ chartBall I a.val (r a.val),
      Tendsto (fun j => f (σ j) x) atTop (𝓝 (v a (extChartAt I a.val x))) := by
    intro a x hx
    have ht := (hv a).2 0 |>.tendsto_at hx.2
    have ht' := (continuousMultilinearCurryFin0 ℝ E ℝ).continuous.continuousAt.tendsto.comp ht
    simpa only [F, Function.comp_def, iteratedFDeriv_zero_apply,
      continuousMultilinearCurryFin0_apply, (extChartAt I a.val).left_inv hx.1] using ht'
  have hlimit : ∀ x : M, ∃ b : ℝ, Tendsto (fun j => f (σ j) x) atTop (𝓝 b) := by
    intro x
    obtain ⟨a, ha, hx⟩ := hs x
    exact ⟨_, hval ⟨a,ha⟩ x hx⟩
  choose u hu using hlimit
  have hueq : ∀ a : s, ∀ x ∈ chartBall I a.val (r a.val),
      u x = v a (extChartAt I a.val x) := fun a x hx =>
    tendsto_nhds_unique (hu x) (hval a x hx)
  have hchart : ∀ a : s, EqOn (u ∘ (extChartAt I a.val).symm) (v a)
      (ball (extChartAt I a.val a.val) (r a.val)) := by
    intro a z hz
    have hzt := (hr a.val).2.1 (ball_subset_closedBall hz)
    have hx : (extChartAt I a.val).symm z ∈ chartBall I a.val (r a.val) :=
      ⟨(extChartAt I a.val).map_target hzt, by
        show extChartAt I a.val ((extChartAt I a.val).symm z) ∈
          ball (extChartAt I a.val a.val) (r a.val)
        rwa [(extChartAt I a.val).right_inv hzt]⟩
    simpa only [Function.comp_def, (extChartAt I a.val).right_inv hzt] using
      hueq a ((extChartAt I a.val).symm z) hx
  refine ⟨σ, u, hσ, ?_, fun x => ⟨hu x, ?_⟩⟩
  · intro x
    obtain ⟨a, ha, hx⟩ := hs x
    have hc : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (v ⟨a,ha⟩ ∘ extChartAt I a) x :=
      (((hv ⟨a,ha⟩).1.contDiffAt (isOpen_ball.mem_nhds hx.2)).contMDiffAt).comp x
        (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hx.1))
    apply hc.congr_of_eventuallyEq
    filter_upwards [chartBall_mem_nhds_of_mem hx] with y hy
    exact hueq ⟨a,ha⟩ y hy
  · obtain ⟨a, ha, hx⟩ := hs x
    refine ⟨a, hx.1, fun m => ?_⟩
    have heq : (u ∘ (extChartAt I a).symm) =ᶠ[𝓝 (extChartAt I a x)] v ⟨a,ha⟩ := by
      filter_upwards [isOpen_ball.mem_nhds hx.2] with z hz
      exact hchart ⟨a,ha⟩ hz
    rw [(heq.iteratedFDeriv ℝ m).eq_of_nhds]
    exact (hv ⟨a,ha⟩).2 m |>.tendsto_at hx.2

end Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence
