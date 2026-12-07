import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.CoordinateTransport

open Set Filter
open scoped Topology ContDiff Manifold
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M]

variable (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S)
    (b : ℝ) (hb : 0 ≤ b) (hsubset : Icc 0 b ⊆ S)

/-- Time transport as a map on the entire tangent bundle. -/
noncomputable def bundleTransport (p : ℝ × Bundle.TotalSpace E (TangentSpace I : M → Type _)) :
    Bundle.TotalSpace E (TangentSpace I : M → Type _) :=
  Bundle.TotalSpace.mk' E p.2.proj (timeTransport g S hS hg b hb hsubset p.1 p.2.proj p.2.2)

theorem timeTransport_in_coordinates (x₀ : M) {q : M}
    (hq : q ∈ (chartAt H x₀).source) {t : ℝ} (ht : t ∈ Icc 0 b) (v : E) :
    ((trivializationAt E (TangentSpace I : M → Type _) x₀)
      (Bundle.TotalSpace.mk' E q (timeTransport g S hS hg b hb hsubset t q v))).2 =
    linearTransport hb (coordinateCoefficient g S b x₀ (extChartAt I x₀ q)) t
      (((trivializationAt E (TangentSpace I : M → Type _) x₀) (Bundle.TotalSpace.mk' E q v)).2) := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hq' : q ∈ e.baseSet := mem_baseSet_of_mem_chart (I := I) hq
  have hpre : frameMap I x₀ q ((e (Bundle.TotalSpace.mk' E q v)).2) = v := by
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hq' v]
    exact e.symmL_continuousLinearMapAt hq' v
  have h := coordinateTransport_conjugate g S hS hg b hb hsubset x₀ hq ht
    ((e (Bundle.TotalSpace.mk' E q v)).2)
  rw [hpre] at h
  change (e (Bundle.TotalSpace.mk' E q _)).2 = _
  rw [← h, ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hq']
  exact e.continuousLinearMapAt_symmL hq' _

/-- Joint continuity includes variation of the base point in the nontrivial tangent bundle. -/
theorem bundleTransport_continuous :
    ContinuousOn (bundleTransport g S hS hg b hb hsubset) (Icc 0 b ×ˢ univ) := by
  intro p hp
  let x₀ := p.2.proj
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hin := (FiberBundle.continuousAt_totalSpace E
    (fun r : ℝ × Bundle.TotalSpace E (TangentSpace I : M → Type _) => r.2)).mp (continuousAt_snd (p := p))
  have hbase : ContinuousAt (fun r : ℝ × Bundle.TotalSpace E (TangentSpace I : M → Type _) =>
      r.2.proj) p := hin.1
  have hvec : ContinuousAt (fun r : ℝ × Bundle.TotalSpace E (TangentSpace I : M → Type _) =>
      (e r.2).2) p := hin.2
  have hchart := (continuousAt_extChartAt (I := I) x₀).comp
    (f := fun r : ℝ × Bundle.TotalSpace E (TangentSpace I : M → Type _) => r.2.proj) hbase
  let F := fun r : ℝ × Bundle.TotalSpace E (TangentSpace I : M → Type _) =>
    (r.1, (extChartAt I x₀ r.2.proj, (e r.2).2))
  have hF : ContinuousAt F p := continuousAt_fst.prodMk (hchart.prodMk hvec)
  have hFmem : F p ∈ univ ×ˢ ((extChartAt I x₀).target ×ˢ univ) :=
    ⟨trivial, mem_extChartAt_target x₀, trivial⟩
  have hlocal := (coordinateTransport_continuous g S hS hg b hb hsubset x₀).continuousAt
    ((isOpen_univ.prod ((isOpen_extChartAt_target x₀).prod isOpen_univ)).mem_nhds hFmem)
  have hc := (hlocal.comp hF).continuousWithinAt (s := Icc 0 b ×ˢ univ)
  rw [FiberBundle.continuousWithinAt_totalSpace]
  refine ⟨hbase.continuousWithinAt, ?_⟩
  apply hc.congr_of_eventuallyEq_of_mem _ hp
  have hnear : ∀ᶠ r : ℝ × Bundle.TotalSpace E (TangentSpace I : M → Type _) in 𝓝 p,
      r.2.proj ∈ (extChartAt I x₀).source :=
    hbase.eventually ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hrt
  exact timeTransport_in_coordinates g S hS hg b hb hsubset x₀ (by simpa using hr) hrt.1 r.2.2

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
