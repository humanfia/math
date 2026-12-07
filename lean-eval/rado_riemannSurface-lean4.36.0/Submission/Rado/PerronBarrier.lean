import Submission.Rado.PerronLocalMax

namespace Submission.Rado

open Complex Filter InnerProductSpace Metric Set Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

def annulusRaw (inner outer : ℝ) (center z : ℂ) : ℝ :=
  (Real.log outer - Real.log (dist z center)) /
    (Real.log outer - Real.log inner)

def radialBarrier (inner outer : ℝ) (center z : ℂ) : ℝ :=
  max 0 ((Real.log outer - Real.log (max inner (dist z center))) /
    (Real.log outer - Real.log inner))

theorem continuous_radialBarrier {inner outer : ℝ} (hinner : 0 < inner)
    (center : ℂ) : Continuous (radialBarrier inner outer center) := by
  have hmax : Continuous fun z : ℂ => max inner (dist z center) := by fun_prop
  have hlog : Continuous fun z : ℂ => Real.log (max inner (dist z center)) := by
    rw [continuous_iff_continuousAt]
    intro z
    apply (Real.continuousAt_log ?_).comp (hmax.continuousAt)
    exact ne_of_gt (hinner.trans_le (le_max_left _ _))
  unfold radialBarrier
  fun_prop

theorem radialBarrier_eq_one_of_dist_le {inner outer : ℝ}
    (hinner : 0 < inner) (hinnerOuter : inner < outer) {center z : ℂ}
    (hz : dist z center ≤ inner) : radialBarrier inner outer center z = 1 := by
  have hden : 0 < Real.log outer - Real.log inner := by
    rw [sub_pos, Real.log_lt_log_iff hinner (hinner.trans hinnerOuter)]
    exact hinnerOuter
  rw [radialBarrier, max_eq_left hz, div_self hden.ne']
  norm_num

theorem radialBarrier_eq_zero_of_outer_le_dist {inner outer : ℝ}
    (hinner : 0 < inner) (hinnerOuter : inner < outer) {center z : ℂ}
    (hz : outer ≤ dist z center) : radialBarrier inner outer center z = 0 := by
  have houter : 0 < outer := hinner.trans hinnerOuter
  have hden : 0 < Real.log outer - Real.log inner := by
    rw [sub_pos, Real.log_lt_log_iff hinner houter]
    exact hinnerOuter
  have hmax : max inner (dist z center) = dist z center :=
    max_eq_right (hinnerOuter.le.trans hz)
  have hnum : Real.log outer - Real.log (max inner (dist z center)) ≤ 0 := by
    rw [hmax, sub_nonpos]
    exact Real.log_le_log houter hz
  rw [radialBarrier, max_eq_left]
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

theorem radialBarrier_nonneg (inner outer : ℝ) (center z : ℂ) :
    0 ≤ radialBarrier inner outer center z :=
  le_max_left _ _

theorem radialBarrier_le_one {inner outer : ℝ}
    (hinner : 0 < inner) (hinnerOuter : inner < outer) (center z : ℂ) :
    radialBarrier inner outer center z ≤ 1 := by
  have houter : 0 < outer := hinner.trans hinnerOuter
  have hden : 0 < Real.log outer - Real.log inner := by
    rw [sub_pos, Real.log_lt_log_iff hinner houter]
    exact hinnerOuter
  rw [radialBarrier, max_le_iff]
  constructor
  · norm_num
  · apply (div_le_one hden).mpr
    gcongr
    exact le_max_left _ _

namespace TwoDisksData

variable (data : TwoDisksData X)

def innerRadius : ℝ := data.radius / 2

def outerRadius : ℝ := 3 * data.radius / 4

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem innerRadius_pos : 0 < data.innerRadius := by
  unfold innerRadius
  linarith [data.radius_pos]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem innerRadius_lt_outerRadius : data.innerRadius < data.outerRadius := by
  unfold innerRadius outerRadius
  linarith [data.radius_pos]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem dist_center₁_center₀ : dist data.center₁ data.center₀ = 2 * data.radius := by
  rw [dist_comm]
  calc
    dist data.center₀ data.center₁ = ‖((2 * data.radius : ℝ) : ℂ)‖ := by
      simp [center₁]
    _ = 2 * data.radius := by
      rw [Complex.norm_real, Real.norm_of_nonneg]
      exact mul_nonneg (by norm_num) data.radius_pos.le

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem closedBall_center₁_outerRadius_subset_target :
    closedBall data.center₁ data.outerRadius ⊆ data.chart.target := by
  apply Subset.trans (closedBall_subset_closedBall' (x := data.center₁) (y := data.center₀) ?_)
  · exact data.closedBall_subset_target
  · rw [data.dist_center₁_center₀]
    unfold outerRadius
    linarith [data.radius_pos]

def barrier₁Support : Set X :=
  data.chart.symm '' closedBall data.center₁ data.outerRadius

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem isCompact_barrier₁Support : IsCompact data.barrier₁Support := by
  exact (isCompact_closedBall data.center₁ data.outerRadius).image_of_continuousOn
    (data.chart.continuousOn_symm.mono data.closedBall_center₁_outerRadius_subset_target)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem barrier₁Support_subset_V : data.barrier₁Support ⊆ data.V := by
  rintro _ ⟨z, hz, rfl⟩
  exact data.chart.map_target (data.closedBall_center₁_outerRadius_subset_target hz)

def barrier₁Coordinate : ℂ → ℝ :=
  radialBarrier data.innerRadius data.outerRadius data.center₁

def barrier₁Raw (x : X) : ℝ :=
  annulusRaw data.innerRadius data.outerRadius data.center₁ (data.chart x)

noncomputable def barrier₁ (x : X) : ℝ := by
  classical
  exact if x ∈ data.V then data.barrier₁Coordinate (data.chart x) else 0

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem continuous_barrier₁Coordinate : Continuous data.barrier₁Coordinate :=
  continuous_radialBarrier data.innerRadius_pos data.center₁

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem barrier₁_eq_zero_of_notMem_support {x : X}
    (hx : x ∉ data.barrier₁Support) : data.barrier₁ x = 0 := by
  rw [barrier₁]
  split_ifs with hxV
  · apply radialBarrier_eq_zero_of_outer_le_dist data.innerRadius_pos
      data.innerRadius_lt_outerRadius
    by_contra hdist
    apply hx
    refine ⟨data.chart x, mem_closedBall.mpr (le_of_not_ge hdist), ?_⟩
    exact data.chart.left_inv hxV
  · rfl

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem continuous_barrier₁ : Continuous data.barrier₁ := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hxV : x ∈ data.V
  · have heq : data.barrier₁ =ᶠ[𝓝 x]
        data.barrier₁Coordinate ∘ data.chart := by
      filter_upwards [data.isOpen_V.eventually_mem hxV] with y hy
      simp only [barrier₁, hy, if_true, Function.comp_apply]
    exact (data.continuous_barrier₁Coordinate.continuousAt.comp
      (data.chart.continuousAt hxV)).congr_of_eventuallyEq heq
  · have hxSupport : x ∉ data.barrier₁Support := fun hx =>
      hxV (data.barrier₁Support_subset_V hx)
    have heq : data.barrier₁ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [data.isCompact_barrier₁Support.isClosed.isOpen_compl.eventually_mem
        (mem_compl hxSupport)] with y hy
      exact data.barrier₁_eq_zero_of_notMem_support hy
    exact continuousAt_const.congr_of_eventuallyEq heq

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem barrier₁_nonneg (x : X) : 0 ≤ data.barrier₁ x := by
  rw [barrier₁]
  split_ifs
  · exact radialBarrier_nonneg _ _ _ _
  · rfl

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem barrier₁_le_one (x : X) : data.barrier₁ x ≤ 1 := by
  rw [barrier₁]
  split_ifs
  · exact radialBarrier_le_one data.innerRadius_pos data.innerRadius_lt_outerRadius _ _
  · norm_num

theorem harmonicAt_barrier₁Raw {x : X} (hxV : x ∈ data.V) (hxY : x ∈ data.Y) :
    HarmonicAt (inChart data.barrier₁Raw x) (chartAt ℂ x x) := by
  have hxNotK₁ : x ∉ data.K₁ := fun hxK₁ => hxY (Or.inr hxK₁)
  have hdist : data.innerRadius < dist (data.chart x) data.center₁ := by
    by_contra h
    apply hxNotK₁
    refine ⟨data.chart x, mem_closedBall.mpr (le_of_not_gt h), ?_⟩
    exact data.chart.left_inv hxV
  have hne : data.chart x - data.center₁ ≠ 0 := by
    intro heq
    have : data.chart x = data.center₁ := sub_eq_zero.mp heq
    rw [this, dist_self] at hdist
    linarith [data.innerRadius_pos]
  have hlog : HarmonicAt (fun z : ℂ => Real.log ‖z - data.center₁‖) (data.chart x) :=
    (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z - data.center₁) (data.chart x))
      |>.harmonicAt_log_norm hne
  have hnum : HarmonicAt
      ((fun _ : ℂ => Real.log data.outerRadius) -
        (fun z : ℂ => Real.log ‖z - data.center₁‖)) (data.chart x) :=
    (harmonicAt_const (Real.log data.outerRadius)).sub hlog
  have hraw : HarmonicAt
      (annulusRaw data.innerRadius data.outerRadius data.center₁) (data.chart x) := by
    have hscaled : HarmonicAt
        ((Real.log data.outerRadius - Real.log data.innerRadius)⁻¹ •
          ((fun _ : ℂ => Real.log data.outerRadius) -
            (fun z : ℂ => Real.log ‖z - data.center₁‖))) (data.chart x) :=
      hnum.const_smul
    convert hscaled using 1
    ext z
    simp only [annulusRaw, dist_eq, smul_eq_mul, Pi.smul_apply, Pi.sub_apply]
    rw [div_eq_mul_inv, mul_comm]
  have htransition := analyticAt_chartTransition data.base x hxV
  have htransitionValue :
      ((chartAt ℂ data.base) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = data.chart x := by
    simp only [Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x), chart]
  rw [← htransitionValue] at hraw
  have hcomp := harmonicAt_comp_analyticAt hraw htransition
  have hmem := mem_chartTransitionDomain_of_mem (mem_chart_source ℂ x) hxV
  have heq :
      ((annulusRaw data.innerRadius data.outerRadius data.center₁) ∘
          ((chartAt ℂ data.base) ∘ (chartAt ℂ x).symm)) =ᶠ[𝓝 (chartAt ℂ x x)]
        inChart data.barrier₁Raw x := by
    filter_upwards [(isOpen_chartTransitionDomain data.base x).eventually_mem hmem] with z hz
    change annulusRaw data.innerRadius data.outerRadius data.center₁
      (chartAt ℂ data.base ((chartAt ℂ x).symm z)) =
      annulusRaw data.innerRadius data.outerRadius data.center₁
        (data.chart ((chartAt ℂ x).symm z))
    rfl
  exact (harmonicAt_congr_nhds heq).mp hcomp

theorem subharmonicOn_barrier₁ :
    CoordinateDiskData.ChartwiseSubharmonicOn data.barrier₁ data.Y := by
  apply CoordinateDiskData.ChartwiseSubharmonicOn.of_locally_max_harmonic
    data.continuous_barrier₁
  intro x hxY
  by_cases hxV : x ∈ data.V
  · refine ⟨fun _ => 0, data.barrier₁Raw, harmonicAt_const 0,
      data.harmonicAt_barrier₁Raw hxV hxY, ?_⟩
    filter_upwards [data.isOpen_V.eventually_mem hxV, data.isOpen_Y.eventually_mem hxY]
      with y hyV hyY
    have hyNotK₁ : y ∉ data.K₁ := fun hyK₁ => hyY (Or.inr hyK₁)
    have hdist : data.innerRadius < dist (data.chart y) data.center₁ := by
      by_contra h
      apply hyNotK₁
      refine ⟨data.chart y, mem_closedBall.mpr (le_of_not_gt h), ?_⟩
      exact data.chart.left_inv hyV
    simp only [barrier₁, hyV, if_true, barrier₁Coordinate, radialBarrier,
      barrier₁Raw, annulusRaw, max_eq_right hdist.le]
  · have hxSupport : x ∉ data.barrier₁Support := fun hx =>
      hxV (data.barrier₁Support_subset_V hx)
    refine ⟨fun _ => 0, fun _ => 0, harmonicAt_const 0, harmonicAt_const 0, ?_⟩
    filter_upwards [data.isCompact_barrier₁Support.isClosed.isOpen_compl.eventually_mem
      (mem_compl hxSupport)] with y hy
    rw [data.barrier₁_eq_zero_of_notMem_support hy]
    norm_num

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem closedBall_center₀_innerRadius_subset_target :
    closedBall data.center₀ data.innerRadius ⊆ data.chart.target := by
  apply Subset.trans (closedBall_subset_closedBall ?_)
  · simpa only [center₀, chart] using data.closedBall_subset_target
  · unfold innerRadius
    linarith [data.radius_pos]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem barrier₁_eq_zero_on_K₀ : EqOn data.barrier₁ (fun _ => 0) data.K₀ := by
  rintro _ ⟨z, hz, rfl⟩
  have hzTarget := data.closedBall_center₀_innerRadius_subset_target (by
    simpa only [innerRadius] using hz)
  have hxV : data.chart.symm z ∈ data.V := data.chart.map_target hzTarget
  rw [barrier₁, if_pos hxV, barrier₁Coordinate,
    data.chart.right_inv hzTarget]
  apply radialBarrier_eq_zero_of_outer_le_dist data.innerRadius_pos
    data.innerRadius_lt_outerRadius
  have htriangle := dist_triangle data.center₁ z data.center₀
  rw [data.dist_center₁_center₀] at htriangle
  have hzdist : dist z data.center₀ ≤ data.innerRadius := by
    simpa only [innerRadius] using mem_closedBall.mp hz
  rw [dist_comm data.center₁ z] at htriangle
  unfold outerRadius
  unfold innerRadius at hzdist
  linarith [data.radius_pos]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem barrier₁_eq_one_on_K₁ : EqOn data.barrier₁ (fun _ => 1) data.K₁ := by
  rintro _ ⟨z, hz, rfl⟩
  have hzTarget := data.closedBall_center₁_outerRadius_subset_target
    (closedBall_subset_closedBall data.innerRadius_lt_outerRadius.le (by
      simpa only [innerRadius] using hz))
  have hxV : data.chart.symm z ∈ data.V := data.chart.map_target hzTarget
  rw [barrier₁, if_pos hxV, barrier₁Coordinate,
    data.chart.right_inv hzTarget]
  apply radialBarrier_eq_one_of_dist_le data.innerRadius_pos
    data.innerRadius_lt_outerRadius
  simpa only [innerRadius] using mem_closedBall.mp hz

theorem perronFamily_barrier₁ : PerronFamily data data.barrier₁ where
  subharmonicOn := data.subharmonicOn_barrier₁
  le_one := data.barrier₁_le_one
  le_zero_on_frontier_K₀ := by
    intro x hx
    rw [data.barrier₁_eq_zero_on_K₀
      (by rw [← data.isCompact_K₀.isClosed.closure_eq]; exact frontier_subset_closure hx)]
  le_one_on_frontier_K₁ := fun x _ => data.barrier₁_le_one x

theorem perronEnvelope_eq_one_on_frontier_K₁ :
    EqOn (perronEnvelope data) (fun _ => 1) (frontier data.K₁) := by
  intro x hx
  have hxK₁ : x ∈ data.K₁ := by
    rw [← data.isCompact_K₁.isClosed.closure_eq]
    exact frontier_subset_closure hx
  apply le_antisymm (PerronFamily.envelope_le_one x)
  calc
    1 = data.barrier₁ x := (data.barrier₁_eq_one_on_K₁ hxK₁).symm
    _ ≤ perronEnvelope data x := data.perronFamily_barrier₁.le_envelope x

theorem perronEnvelope_eq_zero_on_frontier_K₀ :
    EqOn (perronEnvelope data) (fun _ => 0) (frontier data.K₀) := by
  intro x hx
  apply le_antisymm
  · apply csSup_le (PerronFamily.values_nonempty x)
    rintro _ ⟨v, hv, rfl⟩
    exact hv.le_zero_on_frontier_K₀ x hx
  · exact PerronFamily.envelope_nonneg x

end TwoDisksData

end
end Submission.Rado
