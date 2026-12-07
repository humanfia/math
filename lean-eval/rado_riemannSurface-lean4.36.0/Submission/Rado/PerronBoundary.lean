import Submission.Rado.PerronMaximum

namespace Submission.Rado

open Complex Filter InnerProductSpace Metric Real Set Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

namespace TwoDisksData

variable (data : TwoDisksData X)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem closedBall_center₀_outerRadius_subset_target :
    closedBall data.center₀ data.outerRadius ⊆ data.chart.target := by
  apply Subset.trans (closedBall_subset_closedBall ?_)
  · simpa only [center₀, chart] using data.closedBall_subset_target
  · unfold outerRadius
    linarith [data.radius_pos]

def barrier₀Support : Set X :=
  data.chart.symm '' closedBall data.center₀ data.outerRadius

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem isCompact_barrier₀Support : IsCompact data.barrier₀Support := by
  exact (isCompact_closedBall data.center₀ data.outerRadius).image_of_continuousOn
    (data.chart.continuousOn_symm.mono data.closedBall_center₀_outerRadius_subset_target)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem barrier₀Support_subset_V : data.barrier₀Support ⊆ data.V := by
  rintro _ ⟨z, hz, rfl⟩
  exact data.chart.map_target (data.closedBall_center₀_outerRadius_subset_target hz)

def barrier₀Coordinate : ℂ → ℝ :=
  radialBarrier data.innerRadius data.outerRadius data.center₀

def barrier₀Raw (x : X) : ℝ :=
  annulusRaw data.innerRadius data.outerRadius data.center₀ (data.chart x)

noncomputable def barrier₀ (x : X) : ℝ := by
  classical
  exact if x ∈ data.V then data.barrier₀Coordinate (data.chart x) else 0

noncomputable def upperBarrier₀ (x : X) : ℝ := 1 - data.barrier₀ x

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem continuous_barrier₀Coordinate : Continuous data.barrier₀Coordinate :=
  continuous_radialBarrier data.innerRadius_pos data.center₀

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem barrier₀_eq_zero_of_notMem_support {x : X}
    (hx : x ∉ data.barrier₀Support) : data.barrier₀ x = 0 := by
  rw [barrier₀]
  split_ifs with hxV
  · apply radialBarrier_eq_zero_of_outer_le_dist data.innerRadius_pos
      data.innerRadius_lt_outerRadius
    by_contra hdist
    apply hx
    refine ⟨data.chart x, mem_closedBall.mpr (le_of_not_ge hdist), ?_⟩
    exact data.chart.left_inv hxV
  · rfl

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem continuous_barrier₀ : Continuous data.barrier₀ := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hxV : x ∈ data.V
  · have heq : data.barrier₀ =ᶠ[𝓝 x]
        data.barrier₀Coordinate ∘ data.chart := by
      filter_upwards [data.isOpen_V.eventually_mem hxV] with y hy
      simp only [barrier₀, hy, if_true, Function.comp_apply]
    exact (data.continuous_barrier₀Coordinate.continuousAt.comp
      (data.chart.continuousAt hxV)).congr_of_eventuallyEq heq
  · have hxSupport : x ∉ data.barrier₀Support := fun hx =>
      hxV (data.barrier₀Support_subset_V hx)
    have heq : data.barrier₀ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [data.isCompact_barrier₀Support.isClosed.isOpen_compl.eventually_mem
        (mem_compl hxSupport)] with y hy
      exact data.barrier₀_eq_zero_of_notMem_support hy
    exact continuousAt_const.congr_of_eventuallyEq heq

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem continuous_upperBarrier₀ : Continuous data.upperBarrier₀ :=
  continuous_const.sub data.continuous_barrier₀

theorem harmonicAt_barrier₀Raw {x : X} (hxV : x ∈ data.V) (hxY : x ∈ data.Y) :
    HarmonicAt (inChart data.barrier₀Raw x) (chartAt ℂ x x) := by
  have hxNotK₀ : x ∉ data.K₀ := fun hxK₀ => hxY (Or.inl hxK₀)
  have hdist : data.innerRadius < dist (data.chart x) data.center₀ := by
    by_contra h
    apply hxNotK₀
    refine ⟨data.chart x, mem_closedBall.mpr (le_of_not_gt h), ?_⟩
    exact data.chart.left_inv hxV
  have hne : data.chart x - data.center₀ ≠ 0 := by
    intro heq
    have : data.chart x = data.center₀ := sub_eq_zero.mp heq
    rw [this, dist_self] at hdist
    linarith [data.innerRadius_pos]
  have hlog : HarmonicAt (fun z : ℂ => Real.log ‖z - data.center₀‖) (data.chart x) :=
    (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z - data.center₀) (data.chart x))
      |>.harmonicAt_log_norm hne
  have hnum : HarmonicAt
      ((fun _ : ℂ => Real.log data.outerRadius) -
        (fun z : ℂ => Real.log ‖z - data.center₀‖)) (data.chart x) :=
    (harmonicAt_const (Real.log data.outerRadius)).sub hlog
  have hraw : HarmonicAt
      (annulusRaw data.innerRadius data.outerRadius data.center₀) (data.chart x) := by
    have hscaled : HarmonicAt
        ((Real.log data.outerRadius - Real.log data.innerRadius)⁻¹ •
          ((fun _ : ℂ => Real.log data.outerRadius) -
            (fun z : ℂ => Real.log ‖z - data.center₀‖))) (data.chart x) :=
      hnum.const_smul
    convert hscaled using 1
    ext z
    simp only [annulusRaw, Complex.dist_eq, smul_eq_mul, Pi.smul_apply, Pi.sub_apply]
    rw [div_eq_mul_inv, mul_comm]
  have htransition := analyticAt_chartTransition data.base x hxV
  have htransitionValue :
      ((chartAt ℂ data.base) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = data.chart x := by
    simp only [Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x), chart]
  rw [← htransitionValue] at hraw
  have hcomp := harmonicAt_comp_analyticAt hraw htransition
  have hmem := mem_chartTransitionDomain_of_mem (mem_chart_source ℂ x) hxV
  have heq :
      ((annulusRaw data.innerRadius data.outerRadius data.center₀) ∘
          ((chartAt ℂ data.base) ∘ (chartAt ℂ x).symm)) =ᶠ[𝓝 (chartAt ℂ x x)]
        inChart data.barrier₀Raw x := by
    filter_upwards [(isOpen_chartTransitionDomain data.base x).eventually_mem hmem] with z hz
    rfl
  exact (harmonicAt_congr_nhds heq).mp hcomp

def openAnnulus₀ : Set X := data.O₀ \ data.K₀

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem isOpen_openAnnulus₀ : IsOpen data.openAnnulus₀ :=
  data.isOpen_O₀.sdiff data.isCompact_K₀.isClosed

theorem upperBarrier₀_harmonicOn_openAnnulus₀ :
    ChartwiseHarmonicOn data.upperBarrier₀ data.openAnnulus₀ := by
  intro x hx
  have hxY : x ∈ data.Y := by
    intro hxUnion
    rcases hxUnion with hxK₀ | hxK₁
    · exact hx.2 hxK₀
    · exact data.disjoint_O₀_O₁.le_bot ⟨hx.1, data.K₁_subset_O₁ hxK₁⟩
  obtain ⟨z, hzOuter, rfl⟩ := hx.1
  have hzTarget := data.closedBall_center₀_outerRadius_subset_target
    (ball_subset_closedBall (by simpa only [outerRadius] using hzOuter))
  have hxV : data.chart.symm z ∈ data.V := data.chart.map_target hzTarget
  have hdistInner : data.innerRadius < dist z data.center₀ := by
    by_contra h
    apply hx.2
    refine ⟨z, ?_, rfl⟩
    simpa only [innerRadius] using mem_closedBall.mpr (le_of_not_gt h)
  have hdistOuter : dist z data.center₀ < data.outerRadius := by
    simpa only [outerRadius] using mem_ball.mp hzOuter
  have hrawPos : 0 < annulusRaw data.innerRadius data.outerRadius data.center₀ z := by
    have hden : 0 < Real.log data.outerRadius - Real.log data.innerRadius := by
      rw [sub_pos, Real.log_lt_log_iff data.innerRadius_pos
        (data.innerRadius_pos.trans data.innerRadius_lt_outerRadius)]
      exact data.innerRadius_lt_outerRadius
    apply div_pos
    · rw [sub_pos, Real.log_lt_log_iff (data.innerRadius_pos.trans hdistInner)
        (data.innerRadius_pos.trans data.innerRadius_lt_outerRadius)]
      exact hdistOuter
    · exact hden
  have heq : data.upperBarrier₀ =ᶠ[𝓝 (data.chart.symm z)]
      (fun y => 1 - data.barrier₀Raw y) := by
    filter_upwards [data.isOpen_openAnnulus₀.eventually_mem hx] with y hy
    obtain ⟨w, hwOuter, hwy⟩ := hy.1
    have hwTarget := data.closedBall_center₀_outerRadius_subset_target
      (ball_subset_closedBall (by simpa only [outerRadius] using hwOuter))
    have hyV : y ∈ data.V := by rw [← hwy]; exact data.chart.map_target hwTarget
    have hwRound : data.chart y = w := by rw [← hwy, data.chart.right_inv hwTarget]
    have hwInner : data.innerRadius < dist w data.center₀ := by
      by_contra h
      apply hy.2
      refine ⟨w, ?_, hwy⟩
      simpa only [innerRadius] using mem_closedBall.mpr (le_of_not_gt h)
    have hwRawPos : 0 ≤ annulusRaw data.innerRadius data.outerRadius data.center₀ w := by
      have hden : 0 < Real.log data.outerRadius - Real.log data.innerRadius := by
        rw [sub_pos, Real.log_lt_log_iff data.innerRadius_pos
          (data.innerRadius_pos.trans data.innerRadius_lt_outerRadius)]
        exact data.innerRadius_lt_outerRadius
      apply div_nonneg
      · rw [sub_nonneg]
        exact Real.log_le_log (data.innerRadius_pos.trans hwInner)
          (by simpa only [outerRadius] using (mem_ball.mp hwOuter).le)
      · exact hden.le
    have hwQuot : 0 ≤ (Real.log data.outerRadius - Real.log (dist w data.center₀)) /
        (Real.log data.outerRadius - Real.log data.innerRadius) := by
      simpa only [annulusRaw] using hwRawPos
    simp only [upperBarrier₀, barrier₀, hyV, if_true, barrier₀Coordinate,
      radialBarrier, barrier₀Raw, annulusRaw, hwRound, max_eq_right hwInner.le,
      max_eq_right hwQuot]
  have hrawHarmonic := data.harmonicAt_barrier₀Raw hxV hxY
  have hupperRaw : HarmonicAt (inChart (fun y => 1 - data.barrier₀Raw y)
      (data.chart.symm z)) (chartAt ℂ (data.chart.symm z) (data.chart.symm z)) := by
    change HarmonicAt ((fun _ => 1) - inChart data.barrier₀Raw (data.chart.symm z)) _
    exact (harmonicAt_const 1).sub hrawHarmonic
  have hchartTendsto : Tendsto (chartAt ℂ (data.chart.symm z)).symm
      (𝓝 (chartAt ℂ (data.chart.symm z) (data.chart.symm z)))
      (𝓝 (data.chart.symm z)) := by
    have hs := mem_chart_source ℂ (data.chart.symm z)
    have hc := (chartAt ℂ (data.chart.symm z)).continuousAt_symm
      ((chartAt ℂ (data.chart.symm z)).map_source hs)
    simpa only [ContinuousAt, (chartAt ℂ (data.chart.symm z)).left_inv hs] using hc
  exact (harmonicAt_congr_nhds (heq.comp_tendsto hchartTendsto)).mpr hupperRaw

def closedAnnulus₀ : Set X :=
  data.chart.symm '' (closedBall data.center₀ data.outerRadius \
    ball data.center₀ data.innerRadius)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem isCompact_closedAnnulus₀ : IsCompact data.closedAnnulus₀ := by
  apply (isCompact_closedBall data.center₀ data.outerRadius).diff isOpen_ball |>.image_of_continuousOn
  exact data.chart.continuousOn_symm.mono
    (sdiff_subset.trans data.closedBall_center₀_outerRadius_subset_target)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem openAnnulus₀_subset_closedAnnulus₀ : data.openAnnulus₀ ⊆ data.closedAnnulus₀ := by
  intro x hx
  obtain ⟨z, hzOuter, rfl⟩ := hx.1
  refine ⟨z, ⟨ball_subset_closedBall (by simpa only [outerRadius] using hzOuter), ?_⟩, rfl⟩
  intro hzInner
  apply hx.2
  refine ⟨z, ?_, rfl⟩
  simpa only [innerRadius] using ball_subset_closedBall hzInner

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem closedAnnulus₀_ne_univ : data.closedAnnulus₀ ≠ Set.univ := by
  intro hall
  have hbase : data.base ∈ data.closedAnnulus₀ := by rw [hall]; trivial
  obtain ⟨z, hz, hzbase⟩ := hbase
  have hzTarget := data.closedBall_center₀_outerRadius_subset_target hz.1
  have hzeq : z = data.center₀ := by
    rw [← data.chart.right_inv hzTarget, hzbase]
    rfl
  apply hz.2
  rw [hzeq]
  exact mem_ball_self data.innerRadius_pos

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem K₀_eq_source_inter_preimage :
    data.K₀ = data.chart.source ∩ data.chart ⁻¹'
      closedBall data.center₀ data.innerRadius := by
  simpa only [K₀, innerRadius] using
    (data.chart.symm_image_eq_source_inter_preimage
      data.closedBall_center₀_innerRadius_subset_target)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem symm_mem_frontier_K₀ {z : ℂ} (hz : z ∈ sphere data.center₀ data.innerRadius) :
    data.chart.symm z ∈ frontier data.K₀ := by
  have hzClosed : z ∈ closedBall data.center₀ data.innerRadius := sphere_subset_closedBall hz
  have hzTarget := data.closedBall_center₀_innerRadius_subset_target hzClosed
  have hxSource : data.chart.symm z ∈ data.chart.source := data.chart.map_target hzTarget
  have hzFrontier : z ∈ frontier (closedBall data.center₀ data.innerRadius) := by
    rw [frontier_closedBall data.center₀ data.innerRadius_pos.ne']
    exact hz
  have hxLeft : data.chart.symm z ∈ data.chart.source ∩
      data.chart ⁻¹' frontier (closedBall data.center₀ data.innerRadius) := by
    constructor
    · exact hxSource
    · change data.chart (data.chart.symm z) ∈
        frontier (closedBall data.center₀ data.innerRadius)
      simpa only [data.chart.right_inv hzTarget] using hzFrontier
  have hxFrontierPreimage : data.chart.symm z ∈
      frontier (data.chart ⁻¹' closedBall data.center₀ data.innerRadius) := by
    have hpre := congrArg (fun s => data.chart.symm z ∈ s)
      (data.chart.preimage_frontier (closedBall data.center₀ data.innerRadius))
    exact (hpre.mp hxLeft).2
  rw [data.K₀_eq_source_inter_preimage]
  have hfront := frontier_inter_open_inter
    (s := data.chart ⁻¹' closedBall data.center₀ data.innerRadius) data.chart.open_source
  have hx : data.chart.symm z ∈ frontier
      ((data.chart ⁻¹' closedBall data.center₀ data.innerRadius) ∩ data.chart.source) := by
    have hm : data.chart.symm z ∈
        frontier (data.chart ⁻¹' closedBall data.center₀ data.innerRadius) ∩
          data.chart.source := ⟨hxFrontierPreimage, hxSource⟩
    exact ((congrArg (fun t => data.chart.symm z ∈ t) hfront).mpr hm).1
  simpa only [inter_comm] using hx

theorem perronFamily_le_upperBarrier₀ {v : X → ℝ} (hv : PerronFamily data v) :
    ∀ x ∈ data.closedAnnulus₀, v x ≤ data.upperBarrier₀ x := by
  let q : X → ℝ := fun x => v x - data.upperBarrier₀ x
  have hAnnulusY : data.openAnnulus₀ ⊆ data.Y := by
    intro x hx hxUnion
    rcases hxUnion with hxK₀ | hxK₁
    · exact hx.2 hxK₀
    · exact data.disjoint_O₀_O₁.le_bot ⟨hx.1, data.K₁_subset_O₁ hxK₁⟩
  have hvAnnulus : CoordinateDiskData.ChartwiseSubharmonicOn v data.openAnnulus₀ := by
    refine ⟨hv.continuous, ?_⟩
    intro disk hdisk
    exact hv.subharmonicOn.2 disk (hdisk.trans hAnnulusY)
  have hqSubharmonic : CoordinateDiskData.ChartwiseSubharmonicOn q data.openAnnulus₀ :=
    hvAnnulus.sub_harmonic data.continuous_upperBarrier₀
      data.upperBarrier₀_harmonicOn_openAnnulus₀
  have hqNonpos := chartwiseSubharmonic_nonpos_on_compact hqSubharmonic
    data.isCompact_closedAnnulus₀ data.isOpen_openAnnulus₀
    data.openAnnulus₀_subset_closedAnnulus₀ data.closedAnnulus₀_ne_univ
    (by
      intro x hx
      obtain ⟨z, hz, hzx⟩ := hx.1
      have hzTarget := data.closedBall_center₀_outerRadius_subset_target hz.1
      have hxV : x ∈ data.V := by rw [← hzx]; exact data.chart.map_target hzTarget
      have hchart : data.chart x = z := by rw [← hzx, data.chart.right_inv hzTarget]
      by_cases hzOuter : z ∈ ball data.center₀ data.outerRadius
      · have hxO₀ : x ∈ data.O₀ := ⟨z, by simpa only [outerRadius] using hzOuter, hzx⟩
        have hxK₀ : x ∈ data.K₀ := by
          by_contra h
          exact hx.2 ⟨hxO₀, h⟩
        obtain ⟨w, hwInner, hwx⟩ := hxK₀
        have hwTarget := data.closedBall_center₀_innerRadius_subset_target (by
          simpa only [innerRadius] using hwInner)
        have hwz : w = z := by
          apply data.chart.symm.injOn hwTarget hzTarget
          exact hwx.trans hzx.symm
        have hzSphere : z ∈ sphere data.center₀ data.innerRadius := by
          rw [mem_sphere]
          have hle : dist z data.center₀ ≤ data.innerRadius := by
            rw [← hwz]
            simpa only [innerRadius] using mem_closedBall.mp hwInner
          exact le_antisymm hle (le_of_not_gt hz.2)
        have hxFrontier : x ∈ frontier data.K₀ := by
          rw [← hzx]
          exact data.symm_mem_frontier_K₀ hzSphere
        have hvle := hv.le_zero_on_frontier_K₀ x hxFrontier
        have hbarrier : data.upperBarrier₀ x = 0 := by
          rw [upperBarrier₀, barrier₀, if_pos hxV, barrier₀Coordinate, hchart,
            radialBarrier_eq_one_of_dist_le data.innerRadius_pos
              data.innerRadius_lt_outerRadius (mem_sphere.mp hzSphere).le]
          norm_num
        dsimp [q]
        linarith
      · have hzOuterEq : data.outerRadius ≤ dist z data.center₀ :=
          le_of_not_gt (by simpa only [mem_ball] using hzOuter)
        have hbarrier : data.upperBarrier₀ x = 1 := by
          rw [upperBarrier₀, barrier₀, if_pos hxV, barrier₀Coordinate, hchart,
            radialBarrier_eq_zero_of_outer_le_dist data.innerRadius_pos
              data.innerRadius_lt_outerRadius hzOuterEq]
          norm_num
        dsimp [q]
        linarith [hv.le_one x])
  intro x hx
  have := hqNonpos x hx
  dsimp [q] at this
  linarith

end TwoDisksData

end
end Submission.Rado
