import Mathlib
import Submission.Seed.OAI360.Subgradient
import Submission.Obl.iharm_semiconvex_contact_jets.QuadraticExpansion

set_option maxHeartbeats 4000000

noncomputable section
open Set Filter Asymptotics
open scoped Topology

namespace Submission.Obl.iharm_semiconvex_contact_jets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma HasQuadraticTaylor.line_remainder {f : V → ℝ} {z : V}
    {p : V →L[ℝ] ℝ} {A : V →L[ℝ] V →L[ℝ] ℝ}
    (hf : HasQuadraticTaylor f z p A) (v : V) :
    (fun t : ℝ => f (z + t • v) - (f z + t * p v + t ^ 2 / 2 * A v v))
      =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
  rw [isLittleO_iff]
  intro c hc
  have hC : 0 < ‖v‖ ^ 2 + 1 := by positivity
  obtain ⟨δ, hδ, hbound⟩ := hf (c / (‖v‖ ^ 2 + 1)) (div_pos hc hC)
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (0 : V)) := by
    have hh : Continuous (fun t : ℝ => t • v) := by fun_prop
    simpa only [zero_smul] using hh.tendsto (0 : ℝ)
  filter_upwards [ht (Metric.ball_mem_nhds (0 : V) hδ)] with t htδ
  have hb := hbound (t • v) (by simpa using htδ)
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at hb
  have hpoly : f z + t * p v + t * (t * A v v) / 2 =
      f z + t * p v + t ^ 2 / 2 * A v v := by ring
  rw [hpoly] at hb
  simp only [Real.norm_eq_abs, norm_smul, mul_pow, sq_abs] at hb ⊢
  rw [abs_of_nonneg (sq_nonneg t)]
  calc
    |f (z + t • v) - (f z + t * p v + t ^ 2 / 2 * A v v)|
      ≤ c / (‖v‖ ^ 2 + 1) * (t ^ 2 * ‖v‖ ^ 2) := hb
    _ ≤ c / (‖v‖ ^ 2 + 1) * (t ^ 2 * (‖v‖ ^ 2 + 1)) := by gcongr; linarith
    _ = c * t ^ 2 := by field_simp

lemma quadratic_remainder_of_derivative {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' a 0) :
    (fun t => f t - (f 0 + t * f' 0 + t ^ 2 / 2 * a)) =o[𝓝 0]
      (fun t : ℝ => t ^ 2) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hf
  let s := Metric.ball (0 : ℝ) δ
  have hs : s ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ
  let R := fun t : ℝ => f t - (f 0 + t * f' 0 + t ^ 2 / 2 * a)
  let R' := fun t : ℝ => f' t - (f' 0 + t * a)
  have hR : ∀ t ∈ s, HasDerivWithinAt R (R' t) s t := by
    intro t ht
    have hd := hball (show dist t 0 < δ from ht)
    convert (hd.sub (((hasDerivAt_id t).mul_const (f' 0)).const_add (f 0) |>.add
      (((hasDerivAt_id t).pow 2).div_const 2 |>.mul_const a))).hasDerivWithinAt using 1 <;>
      dsimp [R, R'] <;> (try ext) <;> (try dsimp) <;> ring
  have hR' : R' =o[𝓝[s] 0] fun t : ℝ => (t - 0) ^ 1 := by
    simpa [R', sub_sub] using hf'.isLittleO.mono nhdsWithin_le_nhds
  have h := (convex_ball (0 : ℝ) δ).isLittleO_pow_succ_real
    (Metric.mem_ball_self hδ) hR hR'
  rw [nhdsWithin_eq_nhds.mpr hs] at h
  simpa [R] using h

lemma line_quadratic_remainder {f : V → ℝ} {z : V}
    (hf : ContDiffAt ℝ 2 f z) (v : V) :
    (fun t : ℝ => f (z + t • v) -
      (f z + t * fderiv ℝ f z v + t ^ 2 / 2 * fderiv ℝ (fderiv ℝ f) z v v))
        =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => z + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hcont : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    simpa using (hline 0).continuousAt.tendsto
  have hloc : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s : ℝ => f (z + s • v)) (fderiv ℝ f (z + t • v) v) t := by
    filter_upwards [hcont (hf.eventually (by norm_num))] with t ht
    change ContDiffAt ℝ 2 f (z + t • v) at ht
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hfd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsecond : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + t • v) v)
      (fderiv ℝ (fderiv ℝ f) z v v) 0 := by
    have hd : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + t • v))
        (fderiv ℝ (fderiv ℝ f) z v) 0 := by
      have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) (z + (0 : ℝ) • v) := by
        simpa using hfd.hasFDerivAt
      exact hd.comp_hasDerivAt 0 (hline 0)
    simpa using hd.clm_apply (hasDerivAt_const (0 : ℝ) v)
  simpa using quadratic_remainder_of_derivative hloc hsecond

lemma quadratic_coefficients_of_local_max {f : ℝ → ℝ} {d a : ℝ}
    (hf : (fun t => f t - (f 0 + t * d + t ^ 2 / 2 * a)) =o[𝓝 0]
      (fun t : ℝ => t ^ 2)) (hmax : IsLocalMax f 0) : d = 0 ∧ a ≤ 0 := by
  have hquad : (fun t : ℝ => t ^ 2 / 2 * a) =o[𝓝 0] (fun t => t) := by
    convert (isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)).const_mul_left (a / 2)
      using 1
    ext t
    ring
  have hd : HasDerivAt f d 0 := by
    rw [hasDerivAt_iff_isLittleO]
    convert (hf.trans_isBigO (isLittleO_pow_id (𝕜 := ℝ) (n := 2)
      (by norm_num)).isBigO).add hquad using 1 <;>
      ext t <;> simp only [sub_zero, smul_eq_mul, Pi.add_apply] <;> ring
  have hd0 := hmax.hasDerivAt_eq_zero hd
  refine ⟨hd0, ?_⟩
  have hlim := hf.tendsto_div_nhds_zero.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hcoef : (0 : ℝ) ≤ -(a / 2) := by
    apply le_of_tendsto hlim
    filter_upwards [hmax.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htpos
    change 0 < t at htpos
    rw [div_le_iff₀ (sq_pos_of_pos htpos), hd0]
    nlinarith
  linarith

lemma quadratic_contact_comparison {f φ : V → ℝ} {z : V}
    {p q : V →L[ℝ] ℝ} {A C : V →L[ℝ] V →L[ℝ] ℝ}
    (hf : HasQuadraticTaylor f z p A) (hφ : ContDiffAt ℝ 2 φ z)
    (hcontact : ∀ᶠ h in 𝓝 (0 : V),
      f (z + h) ≤ f z + φ (z + h) - φ z + q h + C h h / 2) :
    p = fderiv ℝ φ z + q ∧
      ∀ v : V, A v v ≤ fderiv ℝ (fderiv ℝ φ) z v v + C v v := by
  have hcoeff (v : V) : p v - fderiv ℝ φ z v - q v = 0 ∧
      A v v - fderiv ℝ (fderiv ℝ φ) z v v - C v v ≤ 0 := by
    let F : ℝ → ℝ := fun t => f (z + t • v) - φ (z + t • v) -
      q (t • v) - C (t • v) (t • v) / 2
    have hR : (fun t => F t - (F 0 + t * (p v - fderiv ℝ φ z v - q v) +
        t ^ 2 / 2 * (A v v - fderiv ℝ (fderiv ℝ φ) z v v - C v v)))
          =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
      convert (hf.line_remainder v).sub (line_quadratic_remainder hφ v) using 1
      ext t
      simp only [F, zero_smul, add_zero, map_zero, map_smul, smul_eq_mul, smul_apply,
        sub_zero, zero_div, Pi.sub_apply]
      ring
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (0 : V)) := by
      have hh : Continuous (fun t : ℝ => t • v) := by fun_prop
      simpa only [zero_smul] using hh.tendsto (0 : ℝ)
    have hm : IsLocalMax F 0 := by
      filter_upwards [ht hcontact] with t ht
      change f (z + t • v) ≤ f z + φ (z + t • v) - φ z +
        q (t • v) + C (t • v) (t • v) / 2 at ht
      simp only [F, zero_smul, add_zero, map_zero, sub_zero, zero_div]
      linarith
    exact quadratic_coefficients_of_local_max hR hm
  constructor
  · ext v
    have h := (hcoeff v).1
    simp only [add_apply]
    linarith
  · intro v
    have h := (hcoeff v).2
    linarith

end Submission.Obl.iharm_semiconvex_contact_jets
