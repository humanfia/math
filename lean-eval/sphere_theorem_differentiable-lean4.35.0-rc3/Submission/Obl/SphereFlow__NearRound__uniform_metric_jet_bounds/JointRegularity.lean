import Submission.Obl.SphereFlow__metric_regularity
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Smooth

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Finite-dimensional linear-map valued smoothness within a set can be tested
by evaluation on each constant vector. -/
lemma contMDiffWithinAt_clm_iff
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ F]
    {n : WithTop ℕ∞} {f : M → F →L[ℝ] G} {s : Set M} {x : M} :
    ContMDiffWithinAt I 𝓘(ℝ, F →L[ℝ] G) n f s x ↔
      ∀ v, ContMDiffWithinAt I 𝓘(ℝ, G) n (fun y => f y v) s x := by
  simp only [contMDiffWithinAt_iff, continuousWithinAt_clm_apply, contDiffWithinAt_clm_apply,
    forall_and, extChartAt_model_space_eq_id, Function.comp_def, PartialEquiv.refl_coe, id]

variable [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Joint smoothness of all fixed test-field pairings implies joint smoothness
of the metric as a bundle-valued map, including a time-domain boundary. -/
theorem joint_metric_regularity
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (s : Set ℝ)
    (hg : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
        (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (s ×ˢ univ)) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (s ×ˢ univ) := by
  intro p hp
  rw [contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  simp only [hom_trivializationAt_apply]
  apply contMDiffWithinAt_clm_iff.mpr
  intro v
  apply contMDiffWithinAt_clm_iff.mpr
  intro w
  obtain ⟨X, hX, hXe⟩ :=
    Submission.Obl.SphereFlow__metric_regularity.exists_smooth_symm (I := I) p.2 v
  obtain ⟨Y, hY, hYe⟩ :=
    Submission.Obl.SphereFlow__metric_regularity.exists_smooth_symm (I := I) p.2 w
  apply (hg X Y hX hY p hp).congr_of_eventuallyEq
  · have hsnd : Filter.Tendsto (fun p : ℝ × M => p.2) (𝓝[s ×ˢ univ] p) (𝓝 p.2) :=
      continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have he := (trivializationAt E (TangentSpace I) p.2).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) p.2)
    filter_upwards [hsnd.eventually hXe, hsnd.eventually hYe, hsnd.eventually he] with q hXq hYq hq
    rw [inCoordinates_apply_eq₂ hq hq (by simp)]
    simp [hXq, hYq]
  · rw [inCoordinates_apply_eq₂
      (mem_baseSet_trivializationAt E (TangentSpace I) p.2)
      (mem_baseSet_trivializationAt E (TangentSpace I) p.2) (by simp)]
    simp [hXe.self_of_nhds, hYe.self_of_nhds]

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
