import Submission.Obl.SphereFlow__metric_regularity
import Submission.Obl.SphereFlow__connection_regularity

open Bundle Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Smoothness within a set of a finite-dimensional operator-valued map can be
checked on constant vectors. -/
theorem contMDiffWithinAt_clm_iff
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ F]
    {n : WithTop ℕ∞} {f : M → F →L[ℝ] G} {s : Set M} {x : M} :
    ContMDiffWithinAt I 𝓘(ℝ, F →L[ℝ] G) n f s x ↔
      ∀ v, ContMDiffWithinAt I 𝓘(ℝ, G) n (fun y => f y v) s x := by
  simp only [contMDiffWithinAt_iff, continuousWithinAt_clm_apply,
    contDiffWithinAt_clm_apply, forall_and, extChartAt_model_space_eq_id,
    Function.comp_def, PartialEquiv.refl_coe, id]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- The test-field hypothesis gives joint regularity of the metric as a bundle
section, including at the initial time. -/
theorem metric_contMDiffOn_of_tests
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hg : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (S ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M =>
        @TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (S ×ˢ univ) := by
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
  have hbase := (trivializationAt E (TangentSpace I : M → Type _) p.2).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) p.2)
  have he : ∀ᶠ q : ℝ × M in 𝓝 p,
      (g q.1).inner q.2 (X q.2) (Y q.2) =
        (inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] ℝ) p.2 q.2 p.2 q.2 ((g q.1).inner q.2)) v w := by
    filter_upwards [continuousAt_snd.tendsto.eventually hXe,
      continuousAt_snd.tendsto.eventually hYe,
      continuousAt_snd.tendsto.eventually hbase] with q hXq hYq hq
    rw [inCoordinates_apply_eq₂ hq hq (by simp)]
    simp [hXq, hYq]
  apply (hg X Y hX hY p hp).congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with q hq using hq.symm

/-- Every time slice of the test metric is a smooth metric. -/
theorem metric_slice_of_tests
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hg : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (S ×ˢ univ))
    {t : ℝ} (ht : t ∈ S) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((g t).inner x)) := by
  have h := metric_contMDiffOn_of_tests g S hg
  intro x
  have htx : ContMDiffAt I (𝓘(ℝ, ℝ).prod I) ∞ (fun y : M => (t, y)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact contMDiffWithinAt_univ.mp ((h (t, x) ⟨ht, trivial⟩).comp x
    htx.contMDiffWithinAt (fun y _ => ⟨ht, trivial⟩))

variable [CompleteSpace E] [I.Boundaryless] [CompactSpace M]

/-- The weak flow hypotheses force regularity of the connection in each slice. -/
theorem connection_slice_of_tests
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hg : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (S ×ˢ univ))
    (hD : ∀ t ∈ S, (D t).torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk (g t)) (D t))
    {t : ℝ} (ht : t ∈ S) : (D t).ContMDiffCovariantDerivative ∞ :=
  Submission.SphereFlow.connection_regularity (g t)
    (metric_slice_of_tests g S hg ht) (D t) (hD t ht).1 (hD t ht).2

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
