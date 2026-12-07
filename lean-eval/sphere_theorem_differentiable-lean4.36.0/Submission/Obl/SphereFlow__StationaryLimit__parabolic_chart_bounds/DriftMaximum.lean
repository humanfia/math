import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.FrameMaximum
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.GradientAlgebra

/-! The nonlinear gradient drift is absorbed at a spatial cutoff maximum. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

theorem cutoff_flux_bound {η r g h U V M B : ℝ}
    (hη : 0 ≤ η) (hr : 0 ≤ r) (hM : 0 ≤ M) (hB : 0 ≤ B) (hV0 : 0 ≤ V)
    (hflux : η * g = -r * h) (hcauchy : h ^ 2 ≤ U * V)
    (hU : U ≤ M * r) (hV : V ≤ B * η) :
    η ^ 2 * |g| ≤ Real.sqrt (M * B) * (η * r) * Real.sqrt (η * r) := by
  have hUV := hcauchy.trans (mul_le_mul hU hV hV0 (mul_nonneg hM hr))
  have hmul := mul_le_mul_of_nonneg_left hUV (sq_nonneg (η * r))
  have hsq : (η ^ 2 * |g|) ^ 2 = (η * r) ^ 2 * h ^ 2 := by
    calc
      (η ^ 2 * |g|) ^ 2 = η ^ 2 * (η * g) ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ = η ^ 2 * (-r * h) ^ 2 := by rw [hflux]
      _ = _ := by ring
  have hrhs : (Real.sqrt (M * B) * (η * r) * Real.sqrt (η * r)) ^ 2 =
      (M * B) * (η * r) ^ 3 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hM hB), Real.sq_sqrt (mul_nonneg hη hr)]
    ring
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [hsq, hrhs]
  nlinarith only [hmul]

/-- Quadratic damping survives localization in the presence of a drift whose
coefficient grows as the square root of the unknown. -/
theorem logistic_drift_cutoff_algebra {C B d D E J : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d) (hD : 0 ≤ D) (hE : 0 ≤ E) (hJ : 0 ≤ J) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ η f f' Lf Lη Gη Lv e g : ℝ,
      0 ≤ η → η ≤ 1 → 0 ≤ f → 0 ≤ e → e ≤ E → Lv ≤ 0 →
      η * Lv = η ^ 2 * Lf + η * f * Lη - 2 * f * Gη →
      f' - e * Lf ≤ C - d * f ^ 2 + D * |g| →
      |Lη| ≤ B → Gη ≤ B * η →
      η ^ 2 * |g| ≤ J * (η * f) * Real.sqrt (η * f) →
      η * (η * f') ≤ A + 3 * E * B * (η * f) - (d / 2) * (η * f) ^ 2 := by
  obtain ⟨A, hA, habs⟩ := absorb_cubic (mul_nonneg hD hJ) (half_pos hd)
  refine ⟨C + A, add_nonneg hC hA, ?_⟩
  intro η f f' Lf Lη Gη Lv e g hη hη1 hf he heE hLv hcut hevol hLη hGη hflux
  have hraw := logistic_cutoff_algebra hη hη1 hf hC hB he heE hLv hcut
    (show (f' - D * |g|) - e * Lf ≤ C - d * f ^ 2 by linarith only [hevol]) hLη hGη
  have hfl := mul_le_mul_of_nonneg_left hflux hD
  have hy0 : 0 ≤ η * f := mul_nonneg hη hf
  have hy2 := Real.sq_sqrt hy0
  have hy3 : Real.sqrt (η * f) ^ 3 = (η * f) * Real.sqrt (η * f) := by rw [pow_succ, hy2]
  have hy4 : Real.sqrt (η * f) ^ 4 = (η * f) ^ 2 := by nlinarith only [hy2]
  have hh := habs (Real.sqrt (η * f)) (Real.sqrt_nonneg _)
  rw [hy3, hy4] at hh
  nlinarith only [hraw, hfl, hh, mul_nonneg hD hJ]

/-- A compact cutoff gives a uniform positive-time bound for a logistic
subsolution with the weighted gradient drift. -/
theorem local_logistic_drift_bound {Ω K : Set R2} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {X Y Z : R2 → R2}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    {η : R2 → ℝ} (hη : ContDiffOn ℝ ∞ η Ω)
    (hηrange : ∀ z ∈ K, 0 ≤ η z ∧ η z ≤ 1)
    (hηsupport : Function.support η ⊆ interior K)
    {B C d D E M τ δ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 < d)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hM : 0 ≤ M) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hηL : ∀ z ∈ K, |frameL X Y Z η z| ≤ B)
    (hηG : ∀ z ∈ K, frameG X Y η η z ≤ B * η z)
    {e u f : ℝ → R2 → ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) (Ioi τ ×ˢ Ω))
    (hupos : ∀ t > τ, ∀ z ∈ K, 0 ≤ u t z)
    (he : ∀ t > τ, ∀ z ∈ K, 0 ≤ e t z ∧ e t z ≤ E)
    (hgrad : ∀ t > τ, ∀ z ∈ K, frameG X Y (f t) (f t) z ≤ M * u t z)
    (hevol : ∀ t > τ, ∀ z ∈ K,
      deriv (fun s => u s z) t - e t z * frameL X Y Z (u t) z ≤
        C - d * u t z ^ 2 + D * |frameG X Y (f t) (u t) z|) :
    ∃ R : ℝ, ∀ t : ℝ, τ + δ ≤ t → ∀ z ∈ K, η z * u t z ≤ R := by
  obtain ⟨A, hA, hcutAlg⟩ := logistic_drift_cutoff_algebra hC hB hd hD hE (Real.sqrt_nonneg (M * B))
  let v := fun t z => η z * u t z
  have hvc : ContinuousOn (fun p : ℝ × R2 => v p.1 p.2) (Ioi τ ×ˢ K) :=
    (hη.continuousOn.comp continuousOn_snd (fun p (hp : p ∈ Ioi τ ×ˢ K) => hKΩ hp.2)).mul
      (hu.continuousOn.mono (prod_mono Subset.rfl hKΩ))
  apply uniform_bernstein_after hK hA (show 0 ≤ 3 * E * B by positivity) (half_pos hd) hδ hδ1 hηrange hvc
  intro t ht z hz hm hvpos
  have hzΩ := hKΩ hz
  have hus : ContDiffOn ℝ ∞ (u t) Ω := by
    exact hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => show (t, y) ∈ Ioi τ ×ˢ Ω from ⟨ht, hy⟩)
  have hvs : ContDiffOn ℝ ∞ (v t) Ω := hη.mul hus
  have hηne : η z ≠ 0 := by
    intro h
    have hv0 : v t z = 0 := by dsimp [v]; rw [h, zero_mul]
    linarith
  have hzint := hηsupport hηne
  have hlocal : IsLocalMax (v t) z := hm.isLocalMax (mem_interior_iff_mem_nhds.mp hzint)
  have hcrit := hlocal.fderiv_eq_zero
  have hLmax := frameL_nonpos_at_max (Z := Z) hΩ hX hY hvs hzΩ hlocal
  have hcut := frame_cutoff_at_critical (Z := Z) hΩ hX hY hη hus hzΩ hcrit
  have htime : DifferentiableAt ℝ (fun s => u s z) t := by
    have h := (hu.contDiffAt ((isOpen_Ioi.prod hΩ).mem_nhds
      (show (t, z) ∈ Ioi τ ×ˢ Ω from ⟨ht, hzΩ⟩))).differentiableAt (by simp)
    have hp : DifferentiableAt ℝ (fun s : ℝ => (s, z)) t :=
      differentiableAt_id.prodMk (differentiableAt_const z)
    have hh := h.comp t hp
    exact hh
  have hflux := frameG_cutoff_flux (X := X) (Y := Y) (f := f t)
    ((hη.contDiffAt (hΩ.mem_nhds hzΩ)).differentiableAt (by simp))
    ((hus.contDiffAt (hΩ.mem_nhds hzΩ)).differentiableAt (by simp)) hcrit
  have hfluxbd := cutoff_flux_bound (hηrange z hz).1 (hupos t ht z hz) hM hB
    (show 0 ≤ frameG X Y η η z by dsimp [frameG]; nlinarith only [sq_nonneg (fieldD X η z), sq_nonneg (fieldD Y η z)])
    hflux (frameG_cauchy X Y (f t) η z) (hgrad t ht z hz) (hηG z hz)
  refine ⟨η z * deriv (fun s => u s z) t, htime.hasDerivAt.const_mul (η z), ?_⟩
  exact hcutAlg (η z) (u t z) (deriv (fun s => u s z) t)
    (frameL X Y Z (u t) z) (frameL X Y Z η z) (frameG X Y η η z)
    (frameL X Y Z (v t) z) (e t z) (frameG X Y (f t) (u t) z)
    (hηrange z hz).1 (hηrange z hz).2 (hupos t ht z hz)
    (he t ht z hz).1 (he t ht z hz).2 hLmax hcut (hevol t ht z hz)
    (hηL z hz) (hηG z hz) hfluxbd

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
