import Mathlib

namespace Submission.Obl.hs304_newman_no_small_finite

open Set Filter Topology

/-- Joint continuity makes displacement in a chart uniformly small on any
compact subset of the chart target. -/
theorem eventually_chart_control
    {G M E : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M]
    [PseudoMetricSpace E] [MulAction G M] [ContinuousSMul G M]
    (e : OpenPartialHomeomorph M E) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ e.target) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 (1 : G), ∀ y ∈ K,
      a • e.symm y ∈ e.source ∧ dist (e (a • e.symm y)) y < ε := by
  apply hK.eventually_forall_of_forall_eventually
  intro y hy
  have hyT := hKT hy
  have hA : ContinuousAt (fun z : G × E => z.1 • e.symm z.2) (1, y) :=
    continuousAt_fst.smul ((e.continuousAt_symm hyT).comp continuousAt_snd)
  have hmem : ∀ᶠ z : G × E in 𝓝 (1, y), z.1 • e.symm z.2 ∈ e.source :=
    hA.preimage_mem_nhds (e.open_source.mem_nhds (by simpa using e.map_target hyT))
  have hc : ContinuousAt (fun z : G × E => dist (e (z.1 • e.symm z.2)) z.2) (1, y) :=
    ((e.continuousAt (by simpa using e.map_target hyT)).comp hA).dist continuousAt_snd
  exact hmem.and (hc.eventually_lt continuousAt_const (by simpa [e.right_inv hyT] using hε))

/-- The part of a chart on which every element of a finite subgroup stays in
the chart is an invariant open domain. -/
def invariantChartDomain
    {G M E : Type*} [Group G] [TopologicalSpace M] [TopologicalSpace E]
    [MulAction G M] (e : OpenPartialHomeomorph M E) (H : Subgroup G) : Set M :=
  {x | ∀ a : H, (a : G) • x ∈ e.source}

theorem invariantChartDomain_isOpen
    {G M E : Type*} [Group G] [TopologicalSpace M] [TopologicalSpace E]
    [MulAction G M] [ContinuousConstSMul G M]
    (e : OpenPartialHomeomorph M E) (H : Subgroup G) [Finite H] :
    IsOpen (invariantChartDomain e H) := by
  simp only [invariantChartDomain, ofPred_forall]
  exact isOpen_iInter_of_finite fun a => e.open_source.preimage (continuous_const_smul (a : G))

theorem invariantChartDomain_subset_source
    {G M E : Type*} [Group G] [TopologicalSpace M] [TopologicalSpace E]
    [MulAction G M] (e : OpenPartialHomeomorph M E) (H : Subgroup G) :
    invariantChartDomain e H ⊆ e.source := by
  intro x hx
  simpa using hx 1

theorem invariantChartDomain_smul_mem_iff
    {G M E : Type*} [Group G] [TopologicalSpace M] [TopologicalSpace E]
    [MulAction G M] (e : OpenPartialHomeomorph M E) (H : Subgroup G) (a : H) (x : M) :
    (a : G) • x ∈ invariantChartDomain e H ↔ x ∈ invariantChartDomain e H := by
  constructor
  · intro hx b
    simpa [mul_smul] using hx (b * a⁻¹)
  · intro hx b
    simpa [mul_smul] using hx (b * a)

/-- Restrict the action to the invariant part of a chart. -/
def chartDomainHomeomorph
    {G M E : Type*} [Group G] [TopologicalSpace M] [TopologicalSpace E]
    [MulAction G M] [ContinuousConstSMul G M]
    (e : OpenPartialHomeomorph M E) (H : Subgroup G) (a : H) :
    invariantChartDomain e H ≃ₜ invariantChartDomain e H :=
  (Homeomorph.smul (a : G)).subtype fun x =>
    (invariantChartDomain_smul_mem_iff e H a x).symm

end Submission.Obl.hs304_newman_no_small_finite
