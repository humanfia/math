import Submission.Rado.Dirichlet

namespace Submission.Rado

open Complex Filter InnerProductSpace Metric Real Set Topology

noncomputable section

theorem poissonKernel_le_harnack {c y z : ℂ} {R : NNReal} {r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hy : y ∈ closedBall c r) (hz : z ∈ sphere c R) :
    poissonKernel c y z ≤ ((R : ℝ) + r) / ((R : ℝ) - r) := by
  have hnorm_z : ‖z - c‖ = R := by
    simpa [dist_eq_norm] using mem_sphere.mp hz
  have hnorm_y : ‖y - c‖ ≤ r := by
    simpa [dist_eq_norm] using mem_closedBall.mp hy
  have hnorm_y_nonneg : 0 ≤ ‖y - c‖ := norm_nonneg _
  have hR_sub_norm : 0 < (R : ℝ) - ‖y - c‖ := by linarith
  have hR_sub_r : 0 < (R : ℝ) - r := by exact sub_pos.mpr hrR
  have hdenom : (R : ℝ) - ‖y - c‖ ≤ ‖(z - c) - (y - c)‖ := by
    calc
      (R : ℝ) - ‖y - c‖ = ‖z - c‖ - ‖y - c‖ := by rw [hnorm_z]
      _ ≤ ‖(z - c) - (y - c)‖ := norm_sub_norm_le _ _
  have hdenom_sq : ((R : ℝ) - ‖y - c‖) ^ 2 ≤ ‖(z - c) - (y - c)‖ ^ 2 :=
    (sq_le_sq₀ hR_sub_norm.le (norm_nonneg _)).2 hdenom
  have hnumerator : 0 ≤ (R : ℝ) ^ 2 - ‖y - c‖ ^ 2 := by nlinarith
  rw [poissonKernel_def, hnorm_z]
  calc
    ((R : ℝ) ^ 2 - ‖y - c‖ ^ 2) / ‖(z - c) - (y - c)‖ ^ 2 ≤
        ((R : ℝ) ^ 2 - ‖y - c‖ ^ 2) / ((R : ℝ) - ‖y - c‖) ^ 2 :=
      div_le_div_of_nonneg_left hnumerator (sq_pos_of_pos hR_sub_norm) hdenom_sq
    _ = ((R : ℝ) + ‖y - c‖) / ((R : ℝ) - ‖y - c‖) := by
      field_simp
      ring
    _ ≤ ((R : ℝ) + r) / ((R : ℝ) - r) := by
      rw [div_le_div_iff₀ hR_sub_norm hR_sub_r]
      nlinarith

end
end Submission.Rado

namespace Submission.Rado

open Complex Filter InnerProductSpace Metric Real Set Topology

noncomputable section

variable {h : ℂ → ℝ} {c y : ℂ} {R : NNReal} {r : ℝ}

theorem harnack_le (hR : 0 < R) (hrR : r < R)
    (hharmonic : HarmonicOnNhd h (closedBall c R))
    (hnonneg : ∀ z ∈ closedBall c R, 0 ≤ h z)
    (hy : y ∈ closedBall c r) :
    h y ≤ (((R : ℝ) + r) / ((R : ℝ) - r)) * h c := by
  have hy_ball : y ∈ ball c R := by
    exact (mem_ball.mpr <| (mem_closedBall.mp hy).trans_lt hrR)
  have hc_ball : c ∈ ball c (R : ℝ) := mem_ball_self hR
  let hcont : HarmonicContOnCl h (ball c (R : ℝ)) :=
    HarmonicContOnCl.mk_ball (hharmonic.mono ball_subset_closedBall)
      hharmonic.continuousOn
  have hrep := hcont.circleAverage_poissonKernel_smul hy_ball
  have hmean : circleAverage h c (R : ℝ) = h c := by
    apply HarmonicContOnCl.circleAverage_eq
    simpa only [abs_of_nonneg R.coe_nonneg] using hcont
  rw [← hrep, ← hmean]
  change circleAverage (poissonKernel c y • h) c (R : ℝ) ≤
    (((R : ℝ) + r) / ((R : ℝ) - r)) • circleAverage h c (R : ℝ)
  rw [← circleAverage_smul]
  apply circleAverage_mono
  · exact (continuousOn_poissonKernel hy_ball).mul
      (hharmonic.continuousOn.mono sphere_subset_closedBall) |>.circleIntegrable
        R.coe_nonneg
  · exact (hharmonic.continuousOn.mono sphere_subset_closedBall).const_smul
      (((R : ℝ) + r) / ((R : ℝ) - r)) |>.circleIntegrable R.coe_nonneg
  · intro z hz
    have hz' : z ∈ sphere c (R : ℝ) := by simpa using hz
    change poissonKernel c y z * h z ≤
      (((R : ℝ) + r) / ((R : ℝ) - r)) * h z
    exact mul_le_mul_of_nonneg_right
      (poissonKernel_le_harnack hR hrR hy hz')
      (hnonneg z (sphere_subset_closedBall hz'))

theorem harnack_tendstoUniformlyOn {h : ℕ → ℂ → ℝ} {limit : ℂ → ℝ}
    (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R)
    (hharmonic : ∀ n, HarmonicOnNhd (h n) (closedBall c R))
    (hmono : ∀ x ∈ closedBall c R, Monotone fun n => h n x)
    (hpointwise : ∀ x ∈ closedBall c r, Tendsto (fun n => h n x) atTop (𝓝 (limit x))) :
    TendstoUniformlyOn h limit atTop (closedBall c r) := by
  apply UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto
  · rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hc_inner : c ∈ closedBall c r := mem_closedBall_self hr
    have hc_outer : c ∈ closedBall c (R : ℝ) := mem_closedBall_self hR.le
    have hcauchy := (hpointwise c hc_inner).cauchySeq
    have hCpos : 0 < ((R : ℝ) + r) / ((R : ℝ) - r) := by
      positivity
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hcauchy)
      (ε / (((R : ℝ) + r) / ((R : ℝ) - r))) (div_pos hε hCpos)
    exact ⟨N, fun m hm n hn x hx => by
      have hx_outer : x ∈ closedBall c (R : ℝ) :=
        (closedBall_subset_closedBall hrR.le) hx
      rcases le_total n m with hnm | hmn
      · let q : ℂ → ℝ := fun z => h m z - h n z
        have qharmonic : HarmonicOnNhd q (closedBall c R) := by
          intro z hz
          exact (hharmonic m z hz).sub (hharmonic n z hz)
        have qnonneg : ∀ z ∈ closedBall c R, 0 ≤ q z := by
          intro z hz
          exact sub_nonneg.mpr (hmono z hz hnm)
        have hq := harnack_le hR hrR qharmonic qnonneg hx
        have hcenter_nonneg : 0 ≤ h m c - h n c :=
          sub_nonneg.mpr (hmono c hc_outer hnm)
        have hcenter_dist : h m c - h n c < ε / (((R : ℝ) + r) /
            ((R : ℝ) - r)) := by
          simpa [Real.dist_eq, abs_of_nonneg hcenter_nonneg] using hN m hm n hn
        have hxy_nonneg : 0 ≤ h m x - h n x :=
          sub_nonneg.mpr (hmono x hx_outer hnm)
        rw [Real.dist_eq, abs_of_nonneg hxy_nonneg]
        calc
          h m x - h n x ≤ (((R : ℝ) + r) / ((R : ℝ) - r)) *
              (h m c - h n c) := hq
          _ < (((R : ℝ) + r) / ((R : ℝ) - r)) *
              (ε / (((R : ℝ) + r) / ((R : ℝ) - r))) :=
            mul_lt_mul_of_pos_left hcenter_dist hCpos
          _ = ε := by field_simp [ne_of_gt (sub_pos.mpr hrR)]
      · let q : ℂ → ℝ := fun z => h n z - h m z
        have qharmonic : HarmonicOnNhd q (closedBall c R) := by
          intro z hz
          exact (hharmonic n z hz).sub (hharmonic m z hz)
        have qnonneg : ∀ z ∈ closedBall c R, 0 ≤ q z := by
          intro z hz
          exact sub_nonneg.mpr (hmono z hz hmn)
        have hq := harnack_le hR hrR qharmonic qnonneg hx
        have hcenter_nonneg : 0 ≤ h n c - h m c :=
          sub_nonneg.mpr (hmono c hc_outer hmn)
        have hcenter_dist : h n c - h m c < ε / (((R : ℝ) + r) /
            ((R : ℝ) - r)) := by
          simpa [Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr (hmono c hc_outer hmn)), neg_sub]
            using hN m hm n hn
        have hxy_nonneg : 0 ≤ h n x - h m x :=
          sub_nonneg.mpr (hmono x hx_outer hmn)
        rw [dist_comm, Real.dist_eq, abs_of_nonneg hxy_nonneg]
        calc
          h n x - h m x ≤ (((R : ℝ) + r) / ((R : ℝ) - r)) *
              (h n c - h m c) := hq
          _ < (((R : ℝ) + r) / ((R : ℝ) - r)) *
              (ε / (((R : ℝ) + r) / ((R : ℝ) - r))) :=
            mul_lt_mul_of_pos_left hcenter_dist hCpos
          _ = ε := by field_simp [ne_of_gt (sub_pos.mpr hrR)]⟩
  · exact hpointwise

theorem harmonicOn_ball_of_tendstoUniformlyOn {h : ℕ → ℂ → ℝ}
    {limit : ℂ → ℝ} (hR : 0 < R)
    (hharmonic : ∀ n, HarmonicOnNhd (h n) (closedBall c R))
    (hconv : TendstoUniformlyOn h limit atTop (closedBall c R)) :
    HarmonicOnNhd limit (ball c R) := by
  have hlimitContinuous : ContinuousOn limit (closedBall c R) :=
    hconv.continuousOn (Filter.Frequently.of_forall fun n => (hharmonic n).continuousOn)
  let solution : DiskDirichletSolution c R limit := Classical.choice
    (exists_diskDirichletSolution c hR limit
      (hlimitContinuous.mono sphere_subset_closedBall))
  have hEq : EqOn limit solution.u (closedBall c R) := by
    intro x hx
    apply tendsto_nhds_unique (hconv.tendsto_at hx)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((Metric.tendstoUniformlyOn_iff.mp hconv) (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn => ?_⟩
    have hn := hN n hn
    let approximation : DiskDirichletSolution c R (h n) := {
      u := h n
      continuousOn_closedBall := (hharmonic n).continuousOn
      harmonicOn_ball := (hharmonic n).mono ball_subset_closedBall
      eqOn_sphere := fun _ _ => rfl
    }
    have hdist := approximation.dist_leOn_closedBall solution
      (fun z hz => by simpa [dist_comm] using
        (hn z (sphere_subset_closedBall hz)).le) x hx
    exact hdist.trans_lt (half_lt_self hε)
  intro x hx
  have heq : limit =ᶠ[𝓝 x] solution.u := by
    filter_upwards [isOpen_ball.eventually_mem hx] with y hy
    exact hEq (ball_subset_closedBall hy)
  exact (harmonicAt_congr_nhds heq).mpr (solution.harmonicOn_ball x hx)

theorem harnack_limit_harmonic {h : ℕ → ℂ → ℝ} {limit : ℂ → ℝ}
    (hR : 0 < R)
    (hharmonic : ∀ n, HarmonicOnNhd (h n) (closedBall c R))
    (hmono : ∀ x ∈ closedBall c R, Monotone fun n => h n x)
    (hpointwise : ∀ x ∈ closedBall c R,
      Tendsto (fun n => h n x) atTop (𝓝 (limit x))) :
    HarmonicOnNhd limit (ball c R) := by
  intro x hx
  let ρ : NNReal := ⟨(dist x c + (R : ℝ)) / 2, by positivity⟩
  have hρ_pos : 0 < ρ := by
    change 0 < (dist x c + (R : ℝ)) / 2
    positivity
  have hρR : (ρ : ℝ) < R := by
    change (dist x c + (R : ℝ)) / 2 < R
    linarith [mem_ball.mp hx]
  have hxρ : x ∈ ball c (ρ : ℝ) := by
    rw [mem_ball]
    change dist x c < (dist x c + (R : ℝ)) / 2
    linarith [mem_ball.mp hx]
  have hρ_subset : closedBall c (ρ : ℝ) ⊆ closedBall c (R : ℝ) :=
    closedBall_subset_closedBall hρR.le
  have hconv : TendstoUniformlyOn h limit atTop (closedBall c (ρ : ℝ)) :=
    harnack_tendstoUniformlyOn hR hρ_pos.le hρR hharmonic hmono
      (fun y hy => hpointwise y (hρ_subset hy))
  exact harmonicOn_ball_of_tendstoUniformlyOn hρ_pos
    (fun n => (hharmonic n).mono hρ_subset) hconv x hxρ

theorem harnack_limit_harmonic_on_ball {h : ℕ → ℂ → ℝ} {limit : ℂ → ℝ}
    (hR : 0 < R)
    (hharmonic : ∀ n, HarmonicOnNhd (h n) (ball c R))
    (hmono : ∀ x ∈ ball c R, Monotone fun n => h n x)
    (hpointwise : ∀ x ∈ ball c R,
      Tendsto (fun n => h n x) atTop (𝓝 (limit x))) :
    HarmonicOnNhd limit (ball c R) := by
  intro x hx
  let ρ : NNReal := ⟨(dist x c + (R : ℝ)) / 2, by positivity⟩
  have hρ_pos : 0 < ρ := by
    change 0 < (dist x c + (R : ℝ)) / 2
    positivity
  have hρR : (ρ : ℝ) < R := by
    change (dist x c + (R : ℝ)) / 2 < R
    linarith [mem_ball.mp hx]
  have hxρ : x ∈ ball c (ρ : ℝ) := by
    rw [mem_ball]
    change dist x c < (dist x c + (R : ℝ)) / 2
    linarith [mem_ball.mp hx]
  have hρ_subset : closedBall c (ρ : ℝ) ⊆ ball c (R : ℝ) := by
    intro y hy
    exact mem_ball.mpr ((mem_closedBall.mp hy).trans_lt hρR)
  exact harnack_limit_harmonic hρ_pos
    (fun n => (hharmonic n).mono hρ_subset)
    (fun y hy => hmono y (hρ_subset hy))
    (fun y hy => hpointwise y (hρ_subset hy)) x hxρ

end
end Submission.Rado
