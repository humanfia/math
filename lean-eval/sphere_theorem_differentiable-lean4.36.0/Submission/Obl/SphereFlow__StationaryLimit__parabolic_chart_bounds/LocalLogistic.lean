import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.ScalarMaximum

/-! Local bounds for scalar subsolutions with a negative quadratic reaction. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.B1

/-- At a critical point of a cutoff product, its spatial cross terms can be
expressed in terms of derivatives of the cutoff alone. -/
theorem cutoff_operator_at_critical {Ω : Set R2} (hΩ : IsOpen Ω) {η f : R2 → ℝ}
    (hη : ContDiffOn ℝ ∞ η Ω) (hf : ContDiffOn ℝ ∞ f Ω) {z : R2} (hz : z ∈ Ω)
    (a : Fin 2 → Fin 2 → R2 → ℝ) (hcrit : fderiv ℝ (fun y => η y * f y) z = 0) :
    η z * principalL a (fun y => η y * f y) z = η z ^ 2 * principalL a f z +
      η z * f z * principalL a η z - 2 * f z * principalG a η η z := by
  have hηd := (hη.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hfd := (hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hd (i : Fin 2) : η z * pd (eb i) f z = -f z * pd (eb i) η z := by
    have h := fieldD_mul (fun _ : R2 => eb i) hηd hfd
    change (fderiv ℝ (fun y => η y * f y) z) (eb i) =
      η z * pd (eb i) f z + f z * pd (eb i) η z at h
    rw [hcrit, zero_apply] at h
    linarith
  have hG1 : η z * principalG a η f z = -f z * principalG a η η z := by
    simp only [principalG, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    calc η z * (a i j z * pd (eb i) η z * pd (eb j) f z) =
        a i j z * pd (eb i) η z * (η z * pd (eb j) f z) := by ring
      _ = a i j z * pd (eb i) η z * (-f z * pd (eb j) η z) := by rw [hd j]
      _ = _ := by ring
  have hG2 : η z * principalG a f η z = -f z * principalG a η η z := by
    simp only [principalG, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    calc η z * (a i j z * pd (eb i) f z * pd (eb j) η z) =
        a i j z * pd (eb j) η z * (η z * pd (eb i) f z) := by ring
      _ = a i j z * pd (eb j) η z * (-f z * pd (eb i) η z) := by rw [hd i]
      _ = _ := by ring
  rw [principalL_mul hΩ hη hf hz]
  nlinarith only [hG1, hG2]

/-- The pointwise cutoff calculation used by the compact time argument. -/
theorem logistic_cutoff_algebra {η f f' Lf Lη Gη Lv C B d e E : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hf : 0 ≤ f) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (he : 0 ≤ e) (heE : e ≤ E)
    (hLv : Lv ≤ 0)
    (hcut : η * Lv = η ^ 2 * Lf + η * f * Lη - 2 * f * Gη)
    (hevol : f' - e * Lf ≤ C - d * f ^ 2)
    (hLη : |Lη| ≤ B) (hGη : Gη ≤ B * η) :
    η * (η * f') ≤ C + 3 * E * B * (η * f) - d * (η * f) ^ 2 := by
  have hηsq : η ^ 2 ≤ 1 := by nlinarith only [hη, hη1]
  have hCη := mul_le_mul_of_nonneg_left hηsq hC
  have hd := mul_le_mul_of_nonneg_left hevol (sq_nonneg η)
  have hm := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg he hη) hLv
  have hce := congrArg (fun x : ℝ => e * x) hcut
  have hL := (neg_le_abs Lη).trans hLη
  have hLmul := mul_le_mul_of_nonneg_left hL (show 0 ≤ e * η * f by positivity)
  have hGmul := mul_le_mul_of_nonneg_left hGη (show 0 ≤ 2 * e * f by positivity)
  have hE := mul_le_mul_of_nonneg_right heE (show 0 ≤ 3 * B * η * f by positivity)
  nlinarith only [hCη, hd, hm, hce, hLmul, hGmul, hE]

/-- A compactly supported cutoff turns a local scalar logistic inequality
into a bound independent of time and of the initial data. -/
theorem local_logistic_bound {Ω K : Set R2} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {η : R2 → ℝ} (hη : ContDiffOn ℝ ∞ η Ω)
    (hηrange : ∀ z ∈ K, 0 ≤ η z ∧ η z ≤ 1)
    (hηsupport : Function.support η ⊆ interior K)
    {a : Fin 2 → Fin 2 → R2 → ℝ}
    (ha : ∀ z ∈ Ω, ∃ v w : R2, ∀ i j, a i j z = v i * v j + w i * w j)
    {B C d E τ δ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 < d) (hE : 0 ≤ E)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hηL : ∀ z ∈ K, |principalL a η z| ≤ B)
    (hηG : ∀ z ∈ K, principalG a η η z ≤ B * η z)
    {e u : ℝ → R2 → ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) (Ioi τ ×ˢ Ω))
    (hupos : ∀ t > τ, ∀ z ∈ K, 0 ≤ u t z)
    (he : ∀ t > τ, ∀ z ∈ K, 0 ≤ e t z ∧ e t z ≤ E)
    (hevol : ∀ t > τ, ∀ z ∈ K,
      deriv (fun s => u s z) t - e t z * principalL a (u t) z ≤ C - d * u t z ^ 2) :
    ∃ R : ℝ, ∀ t : ℝ, τ + δ ≤ t → ∀ z ∈ K, η z * u t z ≤ R := by
  let v := fun t z => η z * u t z
  have hvc : ContinuousOn (fun p : ℝ × R2 => v p.1 p.2) (Ioi τ ×ˢ K) := by
    exact ((hη.continuousOn.comp continuousOn_snd (fun p (hp : p ∈ Ioi τ ×ˢ K) => hKΩ hp.2)).mul
      (hu.continuousOn.mono (prod_mono Subset.rfl hKΩ)))
  apply uniform_bernstein_after hK hC (show 0 ≤ 3 * E * B by positivity) hd hδ hδ1
    hηrange hvc
  intro t ht z hz hm hvpos
  have hzΩ := hKΩ hz
  have hus : ContDiffOn ℝ ∞ (u t) Ω := by
    have h := hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => show (t, y) ∈ Ioi τ ×ˢ Ω from ⟨ht, hy⟩)
    exact h
  have hvs : ContDiffOn ℝ ∞ (v t) Ω := hη.mul hus
  have hηne : η z ≠ 0 := by
    intro h
    have hv0 : v t z = 0 := by dsimp [v]; rw [h, zero_mul]
    linarith
  have hzint := hηsupport hηne
  have hlocal : IsLocalMax (v t) z := hm.isLocalMax (mem_interior_iff_mem_nhds.mp hzint)
  have hcrit := hlocal.fderiv_eq_zero
  obtain ⟨v₁, v₂, hav⟩ := ha z hzΩ
  have hLmax := principalL_nonpos_of_squares hΩ hvs hzΩ hlocal a v₁ v₂ hav
  have hcut := cutoff_operator_at_critical hΩ hη hus hzΩ a hcrit
  have htime : DifferentiableAt ℝ (fun s => u s z) t := by
    have h := (hu.contDiffAt ((isOpen_Ioi.prod hΩ).mem_nhds (show (t, z) ∈ Ioi τ ×ˢ Ω from ⟨ht, hzΩ⟩))).differentiableAt (by simp)
    have hp : DifferentiableAt ℝ (fun s : ℝ => (s, z)) t :=
      differentiableAt_id.prodMk (differentiableAt_const z)
    have hh := h.comp t hp
    exact hh
  refine ⟨η z * deriv (fun s => u s z) t, htime.hasDerivAt.const_mul (η z), ?_⟩
  exact logistic_cutoff_algebra (hηrange z hz).1 (hηrange z hz).2 (hupos t ht z hz)
    hC hB (he t ht z hz).1 (he t ht z hz).2 hLmax hcut (hevol t ht z hz)
    (hηL z hz) (hηG z hz)

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
