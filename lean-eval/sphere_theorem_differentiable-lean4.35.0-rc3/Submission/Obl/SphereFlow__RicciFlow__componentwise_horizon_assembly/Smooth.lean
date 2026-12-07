import Submission.Obl.SphereFlow__connected_rounding_assembly

open Bundle Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__RicciFlow__componentwise_horizon_assembly

open Submission.Obl.SphereFlow__connected_rounding_assembly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [LocallyConnectedSpace M]

omit [LocallyConnectedSpace M] in
lemma metric_ext {g₁ g₂ : RiemannianMetric (TangentSpace I : M → Type _)}
    (h : g₁.inner = g₂.inner) : g₁ = g₂ := by
  cases g₁
  cases g₂
  cases h
  rfl

/-- Smoothness on a time interval can be checked on each open component. -/
lemma contMDiffOn_of_components (s : Set ℝ) (f : ℝ × M → ℝ)
    (hf : ∀ c : ConnectedComponents M,
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
        (fun p : ℝ × componentOpen c ↦ f (p.1, p.2.val)) (s ×ˢ univ)) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
      f (s ×ˢ univ) := by
  classical
  intro p hp
  let U := componentOpen (ConnectedComponents.mk p.2)
  let u : U := componentPoint p.2
  let r : M → U := fun y ↦ if h : y ∈ U then ⟨y, h⟩ else u
  have hrval (y : M) (hy : y ∈ U) : (r y).val = y := by simp [r, hy]
  have hr : ContMDiffAt I I ∞ r p.2 := by
    apply (ContMDiffAt.subtypeVal_comp_iff U r p.2).mp
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [U.isOpen.mem_nhds u.property] with y hy
    exact hrval y hy
  have hq : ContMDiffAt ((modelWithCornersSelf ℝ ℝ).prod I)
      ((modelWithCornersSelf ℝ ℝ).prod I) ∞
      (fun q : ℝ × M ↦ (q.1, r q.2)) p :=
    contMDiffAt_fst.prodMk (hr.comp p contMDiffAt_snd)
  have hh : ContMDiffWithinAt ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞ (fun q : ℝ × M ↦ f (q.1, (r q.2).val))
      (s ×ˢ univ) p := by
    apply (hf (ConnectedComponents.mk p.2) (p.1, r p.2) ⟨hp.1, mem_univ _⟩).comp
      (f := fun q : ℝ × M ↦ (q.1, r q.2)) p hq.contMDiffWithinAt
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  apply hh.congr_of_eventuallyEq
  · apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [(continuous_snd.tendsto p).eventually
      (U.isOpen.mem_nhds u.property)] with q hq
    simp only [hrval q.2 hq]
  · simp only [hrval p.2 u.property]

end Submission.Obl.SphereFlow__RicciFlow__componentwise_horizon_assembly
