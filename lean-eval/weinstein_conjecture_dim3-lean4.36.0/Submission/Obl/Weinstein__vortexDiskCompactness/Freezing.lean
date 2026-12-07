import Submission.Obl.Weinstein__vortexDiskCompactness.RescaledDisks

namespace Submission.Obl.Weinstein__vortexDiskCompactness

open Set Filter Metric Complex Submission.Lib.MonopoleVortices
open scoped Topology ContDiff

variable {r : ℕ → ℝ} {u : ℕ → ℂ → ℂ}

/-- Bounds for replacing a varying frame by its value at the limit of the centers. -/
structure FrameControl (h : SliceData r u) (x p : ℂ) (τ : ℝ) : Prop where
  mem : p ∈ disk
  inner : ‖p‖ ≤ 3/8
  first : ‖h.e x - h.e p‖ ≤ τ
  second : ‖h.f x - h.f p‖ ≤ τ
  lower : area (h.e x) (h.f x) / 2 ≤ area (h.e p) (h.f p)
  upper : area (h.e p) (h.f p) ≤ 2 * area (h.e x) (h.f x)

theorem frameControl_mem_nhds (h : SliceData r u) {x : ℂ} (hx : ‖x‖ ≤ 1/4) {τ : ℝ} (hτ : 0 < τ) :
    {p | FrameControl h x p τ} ∈ 𝓝 x := by
  have hxd : x ∈ disk := mem_ball_zero_iff.mpr (by linarith)
  have hdn := (show IsOpen disk from isOpen_ball).mem_nhds hxd
  have he := (h.ce x hxd).continuousAt hdn
  have hf := (h.cf x hxd).continuousAt hdn
  let α (y) := area (h.e y) (h.f y)
  have hα : ContinuousAt α x :=
    ((continuous_re.continuousAt.comp he).mul (continuous_im.continuousAt.comp hf)).sub
    ((continuous_im.continuousAt.comp he).mul (continuous_re.continuousAt.comp hf))
  have hpos : 0 < α x := h.orient x hxd
  have ht₁ : α x / 2 < α x := by linarith
  have ht₂ : α x < 2 * α x := by linarith
  have hxn : ball (0:ℂ) (3/8) ∈ 𝓝 x := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith))
  filter_upwards [hdn, hxn, Metric.tendsto_nhds.mp he τ hτ, Metric.tendsto_nhds.mp hf τ hτ,
    hα.tendsto.eventually_const_lt ht₁, hα.tendsto.eventually_lt_const ht₂] with p hp hpi h₁ h₂ h₃ h₄
  refine ⟨hp, (mem_ball_zero_iff.mp hpi).le, ?_, ?_, h₃.le, h₄.le⟩
  · simpa only [← dist_eq_norm, dist_comm (h.e x)] using h₁.le
  · simpa only [← dist_eq_norm, dist_comm (h.f x)] using h₂.le

/-- The curvature on a fixed rescaled disk is almost nonpositive. On a fixed
core around a deficit point it is bounded above by a strictly negative number. -/
theorem scaled_point_estimates (h : SliceData r u) (hr : LargeScale r) (n : ℕ)
    {c x z : ℂ} {q δ η : ℝ} (hc : c ∈ disk) (hx : x ∈ disk) (hδ : 0 < δ) (hη : 0 < η)
    (hdef : ‖u n c‖ ≤ 1-δ)
    (hq : h.variationConstant * ‖frame (h.e x) (h.f x)‖ * q ≤ δ/2)
    (hr₁ : h.K/r n ≤ 1) (hrη : h.K/r n ≤ η/8)
    (hsη : h.K/Real.sqrt (r n) ≤ η/8) (hsδ : h.K/Real.sqrt (r n) ≤ δ/4) :
    let s := Real.sqrt (r n)
    let T := s⁻¹ • frame (h.e x) (h.f x)
    let P := place c T
    let A := formPull c T (h.A n)
    let U := u n ∘ P
    FrameControl h x (P z) (η/(4*h.K)) →
      ‖U z‖ ≤ 2 ∧ ‖cov A U z 1 + I*cov A U z I‖ ≤ η ∧
      curv A z 1 I ≤ η ∧ (‖z‖ ≤ q → curv A z 1 I ≤ -(δ/8)) := by
  intro s T P A U hctrl
  let p := P z
  let L := frame (h.e x) (h.f x)
  let α := area (h.e x) (h.f x)
  let β := area (h.e p) (h.f p)
  have hp : p ∈ disk := hctrl.mem
  have hα : 0 < α := h.orient x hx
  have hβ : 0 < β := h.orient p hp
  have hK := h.pos
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith [hr.1 n])
  have hsq : s^2 = r n := Real.sq_sqrt (by linarith [hr.1 n])
  have hdu := ((h.smoothU n).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
  have hdA := ((h.smoothA n).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
  have hu := h.modulus n p hp
  have hu2 : ‖u n p‖ ≤ 2 := by linarith
  refine ⟨hu2, ?_, ?_⟩
  · apply (rescaled_cr (e := h.e x) (f := h.f x) (s := s) (c := c) (z := z) hs
      hdu (h.gradient n p hp) (h.cr n p hp)).trans
    have hb₁ := (le_div_iff₀ (by positivity : 0 < 4*h.K)).mp hctrl.first
    have hb₂ := (le_div_iff₀ (by positivity : 0 < 4*h.K)).mp hctrl.second
    change h.K/s ≤ η/8 at hsη
    linarith
  have hF : β * curv A z 1 I ≤ α * (‖u n p‖^2-1 + h.K/s) :=
    rescaled_curv (e := h.e x) (f := h.f x) (c := c) (z := z) hs hdA hα.le
      (by rw [hsq]; exact h.curvature n p hp)
  have hlo : α/2 ≤ β := hctrl.lower
  have hhi : β ≤ 2*α := hctrl.upper
  change h.K/s ≤ _ at hsη hsδ
  constructor
  · have hx2 : ‖u n p‖^2-1 ≤ 3*(h.K/r n) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ ‖u n p‖+1 by positivity),
        mul_le_mul_of_nonneg_left (show ‖u n p‖+1 ≤ 3 by linarith) (show 0 ≤ h.K/r n from
          div_nonneg hK.le (by linarith [hr.1 n]))]
    apply (mul_le_mul_iff_right₀ hβ).mp
    calc β * curv A z 1 I ≤ _ := hF
         _ ≤ α * (η/2) := by apply mul_le_mul_of_nonneg_left _ hα.le; linarith
         _ ≤ β*η := by linarith [mul_le_mul_of_nonneg_right hlo hη.le]
  · intro hz
    have hv := (le_abs_self _).trans (h.variation hr n c p hc hp)
    have hC := h.variationConstant_pos
    have hdist : dist p c ≤ ‖L‖*‖z‖/s := placed_dist_le c z L hs
    have hcost : h.variationConstant * s * dist p c ≤ δ/2 := by
      calc _ ≤ h.variationConstant * s * (‖L‖*‖z‖/s) := by gcongr
           _ = h.variationConstant * ‖L‖ * ‖z‖ := by field_simp
           _ ≤ h.variationConstant * ‖L‖ * q := by gcongr
           _ ≤ _ := hq
    have hc2 : ‖u n c‖^2 ≤ 1-δ := by
      nlinarith [mul_nonneg (norm_nonneg (u n c)) (show 0 ≤ 1-‖u n c‖ by linarith)]
    change _ ≤ h.variationConstant*s*dist p c at hv
    apply (mul_le_mul_iff_right₀ hβ).mp
    calc β * curv A z 1 I ≤ _ := hF
         _ ≤ α * (-(δ/4)) := by apply mul_le_mul_of_nonneg_left _ hα.le; linarith
         _ ≤ β * (-(δ/8)) := by linarith [mul_le_mul_of_nonneg_right hhi hδ.le]

end Submission.Obl.Weinstein__vortexDiskCompactness
