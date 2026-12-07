import Submission.Rado.PerronBarrier

namespace Submission.Rado

open Complex Filter InnerProductSpace Metric Real Set Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

theorem circleAverage_lt_const {f : ℂ → ℝ} {c z : ℂ} {R M : ℝ}
    (hR : 0 < R) (hf : ContinuousOn f (sphere c R))
    (hle : ∀ w ∈ sphere c R, f w ≤ M) (hz : z ∈ sphere c R) (hlt : f z < M) :
    circleAverage f c R < M := by
  have hz' : z ∈ sphere c |R| := by simpa [abs_of_pos hR] using hz
  rw [← image_circleMap_Ioc] at hz'
  obtain ⟨θ, hθ, rfl⟩ := hz'
  rw [← circleAverage_const M c R, circleAverage_def, circleAverage_def]
  simp only [smul_eq_mul]
  gcongr
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.two_pi_pos ?_ continuousOn_const (fun t _ => ?_) ⟨θ, Ioc_subset_Icc_self hθ, ?_⟩
  · exact hf.comp (continuous_circleMap c R).continuousOn
      (fun t _ => circleMap_mem_sphere c hR.le t)
  · exact hle _ (circleMap_mem_sphere c hR.le t)
  · exact hlt

namespace CoordinateDiskData.ChartwiseSubharmonicOn

variable {u : X → ℝ} {s : Set X}

omit [ConnectedSpace X] in
theorem value_at_center_le_circleAverage (hu : ChartwiseSubharmonicOn u s)
    (disk : CoordinateDiskData X) (hdisk : disk.closedDisk ⊆ s) :
    u ((chartAt ℂ disk.base).symm disk.center) ≤
      circleAverage (u ∘ (chartAt ℂ disk.base).symm) disk.center disk.radius := by
  let replacement : disk.HarmonicReplacement u :=
    Classical.choice (disk.exists_harmonicReplacement u hu.continuous)
  have hcenterClosed : disk.center ∈ closedBall disk.center disk.radius :=
    mem_closedBall_self disk.radius.coe_nonneg
  have hpDisk := disk.symm_mem_closedDisk hcenterClosed
  have horiginal := replacement.original_le hu hdisk ((chartAt ℂ disk.base).symm disk.center)
  rw [replacement.eq_localSolution_on_closedDisk hpDisk] at horiginal
  let coordinateSolution : ℂ → ℝ :=
    replacement.localSolution.u ∘ (chartAt ℂ disk.base).symm
  have hcont : HarmonicContOnCl coordinateSolution (ball disk.center disk.radius) :=
    HarmonicContOnCl.mk_ball replacement.localSolution.harmonicOn_ball_inCoordinates
      (replacement.localSolution.continuousOn_closedDisk.comp
        ((chartAt ℂ disk.base).symm.continuousOn.mono disk.closedBall_subset_target)
        (fun _ hz => disk.symm_mem_closedDisk hz))
  have hmean : circleAverage coordinateSolution disk.center disk.radius =
      coordinateSolution disk.center := by
    apply HarmonicContOnCl.circleAverage_eq
    simpa only [abs_of_nonneg disk.radius.coe_nonneg] using hcont
  have havg : circleAverage coordinateSolution disk.center disk.radius =
      circleAverage (u ∘ (chartAt ℂ disk.base).symm) disk.center disk.radius := by
    apply circleAverage_congr_sphere
    intro z hz
    have hz' : z ∈ sphere disk.center disk.radius := by
      simpa only [abs_of_nonneg disk.radius.coe_nonneg] using hz
    exact replacement.localSolution.eqOn_boundaryCircle
      ⟨disk.symm_mem_closedDisk (sphere_subset_closedBall hz') |>.1, by
        have htarget := disk.closedBall_subset_target (sphere_subset_closedBall hz')
        change chartAt ℂ disk.base ((chartAt ℂ disk.base).symm z) ∈
          sphere disk.center disk.radius
        simpa only [(chartAt ℂ disk.base).right_inv htarget] using hz'⟩
  calc
    u ((chartAt ℂ disk.base).symm disk.center) ≤
        replacement.localSolution.u ((chartAt ℂ disk.base).symm disk.center) := horiginal
    _ = coordinateSolution disk.center := rfl
    _ = circleAverage coordinateSolution disk.center disk.radius := hmean.symm
    _ = circleAverage (u ∘ (chartAt ℂ disk.base).symm) disk.center disk.radius := havg

omit [ConnectedSpace X] in
theorem eventuallyEq_const_of_isLocalMax (hu : ChartwiseSubharmonicOn u s)
    (hs : IsOpen s) {p : X} (hp : p ∈ s) (hmax : IsLocalMax u p) :
    u =ᶠ[𝓝 p] fun _ => u p := by
  let chart := chartAt ℂ p
  let center := chart p
  have hpSource : p ∈ chart.source := mem_chart_source ℂ p
  have hcenterTarget : center ∈ chart.target := chart.map_source hpSource
  have hsymmTendsto : Tendsto chart.symm (𝓝 center) (𝓝 p) := by
    have hcont := chart.continuousAt_symm hcenterTarget
    simpa only [ContinuousAt, center, chart.left_inv hpSource] using hcont
  have hgood : ∀ᶠ z in 𝓝 center,
      z ∈ chart.target ∧ chart.symm z ∈ s ∧ u (chart.symm z) ≤ u p := by
    filter_upwards [chart.open_target.eventually_mem hcenterTarget,
      hsymmTendsto.eventually (hs.eventually_mem hp), hsymmTendsto.eventually hmax]
      with z hzTarget hzS hzMax
    exact ⟨hzTarget, hzS, by simpa only [chart.left_inv hpSource] using hzMax⟩
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp hgood
  have hhalf : 0 < R / 2 := half_pos hR
  have hpBall : p ∈ chart.source ∩ chart ⁻¹' ball center (R / 2) := by
    exact ⟨hpSource, show chart p ∈ ball center (R / 2) from mem_ball_self hhalf⟩
  filter_upwards [(chart.isOpen_inter_preimage isOpen_ball).eventually_mem hpBall] with y hy
  by_cases hyp : y = p
  · simp [hyp]
  · let r : ℝ := dist (chart y) center
    have hr : 0 < r := by
      have hne : chart y ≠ center := by
        intro heq
        apply hyp
        apply chart.injOn hy.1 hpSource
        simpa only [center] using heq
      exact dist_pos.mpr hne
    have hrR : r < R := by
      dsimp [r]
      linarith [mem_ball.mp (show chart y ∈ ball center (R / 2) from hy.2)]
    let radius : NNReal := ⟨r, hr.le⟩
    have hradius : 0 < radius := hr
    have hclosedGood : ∀ z ∈ closedBall center radius,
        z ∈ chart.target ∧ chart.symm z ∈ s ∧ u (chart.symm z) ≤ u p := by
      intro z hz
      exact hball z (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hrR))
    let disk : CoordinateDiskData X := {
      base := p
      center := center
      radius := radius
      radius_pos := hradius
      closedBall_subset_target := fun z hz => (hclosedGood z hz).1
    }
    have hdisk : disk.closedDisk ⊆ s := by
      intro z hz
      have h := (hclosedGood (chart z) hz.2).2.1
      change chart.symm (chart z) ∈ s at h
      simpa only [chart.left_inv hz.1] using h
    have hmean := hu.value_at_center_le_circleAverage disk hdisk
    have hcenterRound : chart.symm center = p := chart.left_inv hpSource
    have hmean' : u p ≤ circleAverage (u ∘ chart.symm) center radius := by
      change u (chart.symm center) ≤ circleAverage (u ∘ chart.symm) center radius at hmean
      simpa only [hcenterRound] using hmean
    have hfContinuous : ContinuousOn (u ∘ chart.symm) (sphere center radius) :=
      hu.continuous.comp_continuousOn
        (chart.symm.continuousOn.mono fun z hz =>
          disk.closedBall_subset_target (sphere_subset_closedBall hz))
    have havgLe : circleAverage (u ∘ chart.symm) center radius ≤ u p := by
      have hle := circleAverage_mono
        (hfContinuous.circleIntegrable radius.coe_nonneg)
        (circleIntegrable_const (u p) center radius) (fun z hz => by
          have hz' : z ∈ sphere center radius := by
            simpa only [abs_of_nonneg radius.coe_nonneg] using hz
          exact (hclosedGood z (sphere_subset_closedBall hz')).2.2)
      simpa only [circleAverage_const] using hle
    have hySphere : chart y ∈ sphere center radius := by
      rw [mem_sphere]
      rfl
    have hyValue : (u ∘ chart.symm) (chart y) = u y := by
      simp only [Function.comp_apply, chart.left_inv hy.1]
    have hyLe : u y ≤ u p := by
      have h := (hball (chart y) (mem_ball.mpr ((mem_ball.mp hy.2).trans
        (half_lt_self hR)))).2.2
      simpa only [chart.left_inv hy.1] using h
    apply le_antisymm
    · exact hyLe
    · by_contra hylt
      have hstrict := circleAverage_lt_const hr hfContinuous
        (fun z hz => (hclosedGood z (sphere_subset_closedBall hz)).2.2)
        hySphere (by rw [hyValue]; exact lt_of_not_ge hylt)
      change circleAverage (u ∘ chart.symm) center radius < u p at hstrict
      exact (not_lt_of_ge hmean') hstrict

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem sub_harmonic {h : X → ℝ} (hu : ChartwiseSubharmonicOn u s)
    (hhContinuous : Continuous h) (hhHarmonic : ChartwiseHarmonicOn h s) :
    ChartwiseSubharmonicOn (fun x => u x - h x) s := by
  refine ⟨hu.continuous.sub hhContinuous, ?_⟩
  intro disk hdisk k hkContinuous hkHarmonic hboundary x hx
  have hsumHarmonic : ChartwiseHarmonicOn (fun y => k y + h y) disk.openDisk := by
    intro y hy
    have hh := hhHarmonic y (hdisk ⟨hy.1, ball_subset_closedBall hy.2⟩)
    change HarmonicAt (inChart k y + inChart h y) (chartAt ℂ y y)
    exact (hkHarmonic y hy).add hh
  have hsumContinuous : Continuous fun y => k y + h y := hkContinuous.add hhContinuous
  have hboundary' : ∀ y ∈ disk.boundaryCircle, u y ≤ k y + h y := by
    intro y hy
    linarith [hboundary y hy]
  linarith [hu.leOn_coordinateDisk disk hdisk hsumContinuous hsumHarmonic hboundary' x hx]

end CoordinateDiskData.ChartwiseSubharmonicOn

theorem chartwiseSubharmonic_nonpos_on_compact {q : X → ℝ} {K O : Set X}
    (hq : CoordinateDiskData.ChartwiseSubharmonicOn q O)
    (hKCompact : IsCompact K) (hOOpen : IsOpen O) (hO_subset_K : O ⊆ K)
    (hK_ne_univ : K ≠ Set.univ) (hboundary : ∀ x ∈ K \ O, q x ≤ 0) :
    ∀ x ∈ K, q x ≤ 0 := by
  intro x hx
  by_contra hxpos
  have hxpos' : 0 < q x := lt_of_not_ge hxpos
  obtain ⟨p, hpK, hpmax⟩ :=
    hKCompact.exists_isMaxOn ⟨x, hx⟩ hq.continuous.continuousOn
  let A : Set X := K ∩ {y | q y = q p}
  have hpA : p ∈ A := ⟨hpK, rfl⟩
  have hqp_pos : 0 < q p := hxpos'.trans_le (hpmax hx)
  have hA_subset_O : A ⊆ O := by
    intro y hy
    by_contra hyO
    have hy_nonpos := hboundary y ⟨hy.1, hyO⟩
    rw [hy.2] at hy_nonpos
    linarith
  have hAClosed : IsClosed A :=
    hKCompact.isClosed.inter (isClosed_eq hq.continuous continuous_const)
  have hAOpen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hyO := hA_subset_O hy
    have hlocalMax : IsLocalMax q y := by
      filter_upwards [hOOpen.eventually_mem hyO] with z hzO
      rw [hy.2]
      exact hpmax (hO_subset_K hzO)
    have heq := hq.eventuallyEq_const_of_isLocalMax hOOpen hyO hlocalMax
    filter_upwards [hOOpen.eventually_mem hyO, heq] with z hzO hzEq
    exact ⟨hO_subset_K hzO, hzEq.trans hy.2⟩
  have hAClopen : IsClopen A := ⟨hAClosed, hAOpen⟩
  have hA_univ : A = Set.univ := hAClopen.eq_univ ⟨p, hpA⟩
  apply hK_ne_univ
  apply Set.Subset.antisymm (subset_univ K)
  rw [← hA_univ]
  exact inter_subset_left

end
end Submission.Rado
