import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.ScalingLimit

/-! A half-plane form of the snail lemma. -/

open Complex Set Filter Topology Function Metric

namespace Submission.Obl.attachment_periodic_access_height

/-- A neutral fixed point reached by a locally univalent half-plane semiconjugacy has
multiplier one. The semiconjugacy need only be injective between points at distance less than
two; rescaling makes every bounded subset eventually injective. -/
lemma snail_halfPlane {F ψ : ℂ → ℂ} {μ : ℂ} {d : ℝ}
    (hF : HasDerivAt F μ 0) (hF0 : F 0 = 0) (hμ : ‖μ‖ = 1) (hd : 1 < d)
    (hψ : DifferentiableOn ℂ ψ {w : ℂ | 0 < w.re})
    (hψn : ∀ w : ℂ, 0 < w.re → ψ w ≠ 0)
    (hψi : ∀ u v : ℂ, 0 < u.re → 0 < v.re → dist u v < 2 → ψ u = ψ v → u = v)
    (hψlim : Tendsto (fun t : ℝ => ψ (t : ℂ)) (𝓝[>] 0) (𝓝 0))
    (hψscale : ∀ w : ℂ, 0 < w.re → F (ψ w) = ψ ((d : ℂ) * w)) : μ = 1 := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have htpos : ∀ n, 0 < t n := by intro n; dsimp only [t]; positivity
  have htone : ∀ n, t n ≤ 1 := by
    intro n
    dsimp only [t]
    exact (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have ht : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall htpos⟩
  have htnorm : ∀ n, ‖(t n : ℂ)‖ = t n := by
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (htpos n)]
  have htnz : ∀ n, (t n : ℂ) ≠ 0 := by
    intro n
    exact_mod_cast (htpos n).ne'
  have hmulre : ∀ n, ∀ w : ℂ, 0 < w.re → 0 < ((t n : ℂ) * w).re := by
    intro n w hw
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using mul_pos (htpos n) hw
  let v : ℕ → ℂ := fun n => ψ (t n : ℂ)
  have hvn : ∀ n, v n ≠ 0 := fun n => hψn _ (htpos n)
  let G : ℕ → ℂ → ℂ := fun n w => ψ ((t n : ℂ) * w) / v n
  have hG : ∀ n, DifferentiableOn ℂ (G n) {w : ℂ | 0 < w.re} := by
    intro n
    exact (hψ.comp (differentiableOn_id.const_mul (t n : ℂ))
      (fun w hw => hmulre n w hw)).div_const _
  have hGn : ∀ n, ∀ w : ℂ, 0 < w.re → G n w ≠ 0 :=
    fun n w hw => div_ne_zero (hψn _ (hmulre n w hw)) (hvn n)
  have hG1 : ∀ n, G n 1 = 1 := by intro n; simp [G, v, hvn n]
  have hGi : ∀ n, ∀ S : Set ℂ, S ⊆ {w : ℂ | 0 < w.re} →
      (∀ u ∈ S, ∀ w ∈ S, t n * dist u w < 2) → InjOn (G n) S := by
    intro n S hS hdist u hu w hw hval
    apply mul_left_cancel₀ (htnz n)
    apply hψi _ _ (hmulre n u (hS hu)) (hmulre n w (hS hw))
    · rw [dist_eq_norm, ← mul_sub, norm_mul, htnorm, ← dist_eq_norm]
      exact hdist u hu w hw
    · exact (div_left_inj' (hvn n)).mp hval
  have hsmall : ∀ n, ∀ a : ℂ, InjOn (G n) (ball a 1 ∩ {w : ℂ | 0 < w.re}) := by
    intro n a
    apply hGi n _ inter_subset_right
    intro u hu w hw
    have hh : dist u w < 2 := by
      have ht := dist_triangle u a w
      have hu' : dist u a < 1 := hu.1
      have hw' : dist a w < 1 := by simpa only [mem_ball, dist_comm] using hw.1
      linarith
    calc
      t n * dist u w ≤ 1 * dist u w := mul_le_mul_of_nonneg_right (htone n) dist_nonneg
      _ < 2 := by simpa using hh
  have hlarge : ∀ R : ℝ, ∀ᶠ n : ℕ in atTop,
      InjOn (G n) ({w : ℂ | 0 < w.re} ∩ ball 0 R) := by
    intro R
    have hlim : Tendsto (fun n => t n * (2 * R)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_mul] using ht.mul_const (2 * R)
    filter_upwards [hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 2)] with n hn
    apply hGi n _ inter_subset_left
    intro u hu w hw
    have hd : dist u w < 2 * R := by
      have hh := dist_triangle u 0 w
      have hu' : dist u 0 < R := hu.2
      have hw' : dist 0 w < R := by simpa only [mem_ball, dist_comm] using hw.2
      linarith
    exact (mul_lt_mul_of_pos_left hd (htpos n)).trans hn
  have hnorm : ∀ n w, v n * G n w = ψ ((t n : ℂ) * w) := by
    intro n w
    dsimp only [G]
    field_simp [hvn n]
  apply unit_multiplier_eq_one_of_normalized_rescaling (v := v) hF hF0 hμ hd
    (hψlim.comp ht') hvn hG hG1 hGn hsmall hlarge
  intro n w hw
  rw [hnorm, hnorm, hψscale _ (hmulre n w hw)]
  congr 1
  ring

end Submission.Obl.attachment_periodic_access_height
