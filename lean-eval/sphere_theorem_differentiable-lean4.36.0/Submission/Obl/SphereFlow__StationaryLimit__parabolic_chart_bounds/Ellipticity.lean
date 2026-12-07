import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.ScalarMaximum

/-! Uniform ellipticity of a smooth independent two-frame on a compact set. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.B1

/-- The two covectors obtained by pairing with a basis cannot vanish together. -/
theorem frame_pairing_positive {A₁ A₂ v : R2}
    (hlin : LinearIndependent ℝ ![A₁, A₂]) (hv : v ≠ 0) :
    0 < inner ℝ A₁ v ^ 2 + inner ℝ A₂ v ^ 2 := by
  classical
  let b := basisOfLinearIndependentOfCardEqFinrank hlin (by simp [R2])
  have hb (i : Fin 2) : b i = (![A₁, A₂] : Fin 2 → R2) i := by
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin _) i
  by_contra hpos
  have h0 : inner ℝ A₁ v ^ 2 + inner ℝ A₂ v ^ 2 ≤ 0 := le_of_not_gt hpos
  have h1 : inner ℝ A₁ v = 0 := by nlinarith only [h0, sq_nonneg (inner ℝ A₁ v), sq_nonneg (inner ℝ A₂ v)]
  have h2 : inner ℝ A₂ v = 0 := by nlinarith only [h0, sq_nonneg (inner ℝ A₁ v), sq_nonneg (inner ℝ A₂ v)]
  have hbv : ∀ i : Fin 2, inner ℝ (b i) v = 0 := by
    intro i
    rw [hb]
    fin_cases i
    · simpa using h1
    · simpa using h2
  have hself : inner ℝ v v = 0 := by
    conv_lhs => lhs; rw [← b.sum_repr v]
    simp only [sum_inner, real_inner_smul_left, hbv, mul_zero, Finset.sum_const_zero]
  exact hv ((inner_self_eq_zero (𝕜 := ℝ)).mp hself)

/-- On a compact set, independent continuous frames have a uniform positive
lower bound for their principal quadratic form. -/
theorem compact_frame_coercivity {Q : Set R2} (hQ : IsCompact Q)
    {A₁ A₂ : R2 → R2} (hA₁ : ContinuousOn A₁ Q) (hA₂ : ContinuousOn A₂ Q)
    (hlin : ∀ z ∈ Q, LinearIndependent ℝ ![A₁ z, A₂ z]) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ Q, ∀ v : R2,
      μ * ‖v‖ ^ 2 ≤ inner ℝ (A₁ z) v ^ 2 + inner ℝ (A₂ z) v ^ 2 := by
  classical
  by_cases hne : Q.Nonempty
  swap
  · refine ⟨1, zero_lt_one, ?_⟩
    intro z hz
    exact False.elim (hne ⟨z, hz⟩)
  let S := Q ×ˢ Metric.sphere (0 : R2) 1
  let F : R2 × R2 → ℝ := fun p => inner ℝ (A₁ p.1) p.2 ^ 2 + inner ℝ (A₂ p.1) p.2 ^ 2
  have hS : IsCompact S := hQ.prod (isCompact_sphere (0 : R2) 1)
  have hSne : S.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    refine ⟨(z, eb 0), hz, ?_⟩
    simpa only [Metric.mem_sphere, dist_zero_right] using norm_eb (0 : Fin 2)
  have hFc : ContinuousOn F S :=
    (((hA₁.comp (continuousOn_fst (s := S)) (fun p hp => hp.1)).inner continuousOn_snd).pow 2).add
      (((hA₂.comp (continuousOn_fst (s := S)) (fun p hp => hp.1)).inner continuousOn_snd).pow 2)
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hSne hFc
  have hvnorm : ‖p.2‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hp.2
  have hvne : p.2 ≠ 0 := by intro h; simp [h] at hvnorm
  have hμ : 0 < F p := frame_pairing_positive (hlin p.1 hp.1) hvne
  refine ⟨F p, hμ, ?_⟩
  intro z hz v
  by_cases hv : v = 0
  · simp [hv]
  let w : R2 := ‖v‖⁻¹ • v
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hw : ‖w‖ = 1 := norm_smul_inv_norm hv
  have hzw : (z, w) ∈ S := ⟨hz, by simpa only [Metric.mem_sphere, dist_zero_right] using hw⟩
  have hmw : F p ≤ F (z, w) := isMinOn_iff.mp hmin (z, w) hzw
  have hvw : v = ‖v‖ • w := by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hvnorm, one_smul]
  have hscale : inner ℝ (A₁ z) v ^ 2 + inner ℝ (A₂ z) v ^ 2 = ‖v‖ ^ 2 * F (z, w) := by
    conv_lhs => rw [hvw]
    simp only [F, real_inner_smul_right]
    ring
  rw [hscale]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hmw (sq_nonneg ‖v‖)

/-- The sum-of-squares frame has uniformly elliptic coordinate coefficients. -/
theorem compact_frame_ellipticity {Q : Set R2} (hQ : IsCompact Q)
    {A₁ A₂ : R2 → R2} (hA₁ : ContinuousOn A₁ Q) (hA₂ : ContinuousOn A₂ Q)
    (hlin : ∀ z ∈ Q, LinearIndependent ℝ ![A₁ z, A₂ z]) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ Q, ∀ v : Fin 2 → ℝ,
      μ * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j,
        ((A₁ z) i * (A₁ z) j + (A₂ z) i * (A₂ z) j) * v i * v j := by
  obtain ⟨μ, hμ, hc⟩ := compact_frame_coercivity hQ hA₁ hA₂ hlin
  refine ⟨μ, hμ, ?_⟩
  intro z hz v
  have h := hc z hz (WithLp.toLp 2 v)
  rw [EuclideanSpace.real_norm_sq_eq] at h
  simp only [WithLp.ofLp_toLp] at h
  convert! h using 1
  simp only [PiLp.inner_apply, Real.inner_apply, WithLp.ofLp_toLp, Fin.sum_univ_two]
  ring

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
