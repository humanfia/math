import Submission.Port.RealIrreducible
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Submission.Obl.parabolic_basin_jordan_boundary

open Set Metric Complex
open scoped ComplexConjugate

/-- **Local boundary uniqueness.** A function continuous on the closed unit disc and holomorphic
inside, which equals `x` on the arc of the unit circle within `ε` of `ξ`, equals `x` at every
point `z` of the disc with `1 - ε ^ 2 / 2 < Re (z * conj ξ)`.

The proof applies the maximum modulus principle to `(φ w - x) * exp (t * (w * conj ξ - c))`
with `c = 1 - ε ^ 2 / 2`: on the arc this vanishes, and on the rest of the circle the
exponential factor has modulus at most `1`; letting the weight `t` grow forces `φ z = x`. -/
lemma eq_of_lt_re_mul_conj_of_eqOn_arc {φ : ℂ → ℂ}
    (hφc : ContinuousOn φ (closedBall (0:ℂ) 1))
    (hφd : DifferentiableOn ℂ φ (ball (0:ℂ) 1))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {ε : ℝ} (hε : 0 ≤ ε) (x : ℂ)
    (harc : ∀ ζ : ℂ, ‖ζ‖ = 1 → dist ζ ξ < ε → φ ζ = x)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (hzre : 1 - ε ^ 2 / 2 < (z * conj ξ).re) :
    φ z = x := by
  set c : ℝ := 1 - ε ^ 2 / 2 with hc
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    (hφc.sub continuousOn_const)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self zero_le_one))
  by_contra hne
  set δ := ‖φ z - x‖ with hδ
  have hδpos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set a := (z * conj ξ).re - c with ha
  have hapos : 0 < a := by rw [ha]; linarith
  set t : ℝ := (M + 1) / (δ * a) with ht
  have htpos : 0 < t := by positivity
  set F : ℂ → ℂ := fun w => (φ w - x) * exp (t * (w * conj ξ - c)) with hF
  have hFd : DiffContOnCl ℂ F (ball (0:ℂ) 1) := by
    refine ⟨?_, ?_⟩
    · exact (hφd.sub_const x).mul (by fun_prop)
    · rw [closure_ball (0:ℂ) one_ne_zero]
      exact (hφc.sub continuousOn_const).mul (by fun_prop)
  have hnormF : ∀ w, ‖F w‖ = ‖φ w - x‖ * Real.exp (t * ((w * conj ξ).re - c)) := by
    intro w
    simp only [F, norm_mul, norm_exp]
    congr 2
    simp
  have hbound : ∀ w ∈ frontier (ball (0:ℂ) 1), ‖F w‖ ≤ M := by
    intro w hw
    rw [frontier_ball (0:ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
    by_cases hwd : dist w ξ < ε
    · simp [F, harc w hw hwd, hM0]
    · push Not at hwd
      rw [hnormF]
      have hre : (w * conj ξ).re ≤ c := by
        have h1 : normSq (w - ξ) = normSq w + normSq ξ - 2 * (w * conj ξ).re := normSq_sub w ξ
        rw [normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq, hw, hξ, ← dist_eq_norm] at h1
        have h2 : ε ^ 2 ≤ dist w ξ ^ 2 := pow_le_pow_left₀ hε hwd 2
        rw [hc]
        nlinarith
      have hexp : Real.exp (t * ((w * conj ξ).re - c)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos htpos.le (by linarith)
      have hwM : ‖φ w - x‖ ≤ M := hM w (by rw [mem_closedBall_zero_iff, hw])
      calc ‖φ w - x‖ * Real.exp (t * ((w * conj ξ).re - c)) ≤ M * 1 :=
            mul_le_mul hwM hexp (Real.exp_pos _).le hM0
        _ = M := mul_one M
  have hFz := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hFd hbound
    (subset_closure hz)
  rw [hnormF, ← hδ, ← ha] at hFz
  have h1 : t * a + 1 ≤ Real.exp (t * a) := Real.add_one_le_exp _
  have h2 : δ * (t * a) = M + 1 := by
    rw [ht]
    field_simp
  nlinarith

/-- **Boundary uniqueness on an arc.** A function continuous on the closed unit disc, holomorphic
and injective inside, is not constant on any open arc of the unit circle. Otherwise, by
`eq_of_lt_re_mul_conj_of_eqOn_arc`, it would take the constant value at two distinct points
`r₁ ξ`, `r₂ ξ` of the disc. -/
theorem exists_ne_on_sphere_arc {φ : ℂ → ℂ}
    (hφc : ContinuousOn φ (Metric.closedBall (0:ℂ) 1))
    (hφd : DifferentiableOn ℂ φ (Metric.ball (0:ℂ) 1))
    (hφi : Set.InjOn φ (Metric.ball (0:ℂ) 1))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {ε : ℝ} (hε : 0 < ε) (x : ℂ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ dist ζ ξ < ε ∧ φ ζ ≠ x := by
  by_contra hcon
  push Not at hcon
  set c : ℝ := max (1 - ε ^ 2 / 2) 0 with hc
  have hc1 : c < 1 := max_lt (by nlinarith) one_pos
  have hc0 : 0 ≤ c := le_max_right _ _
  have hmem : ∀ r : ℝ, 0 ≤ r → r < 1 → (r : ℂ) * ξ ∈ ball (0:ℂ) 1 := by
    intro r hr0 hr1
    rw [mem_ball_zero_iff, norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0]
    exact hr1
  have key : ∀ r : ℝ, c < r → r < 1 → φ ((r : ℂ) * ξ) = x := by
    intro r hr1 hr2
    apply eq_of_lt_re_mul_conj_of_eqOn_arc hφc hφd hξ hε.le x hcon (hmem r (by linarith) hr2)
    have : (r : ℂ) * ξ * conj ξ = (r : ℂ) := by
      rw [mul_assoc, mul_conj, normSq_eq_norm_sq, hξ]
      simp
    rw [this, ofReal_re]
    exact lt_of_le_of_lt (le_max_left _ _) hr1
  have hr₁ : c < (1 + c) / 2 := by linarith
  have hr₁' : (1 + c) / 2 < 1 := by linarith
  have hr₂ : c < (3 + c) / 4 := by linarith
  have hr₂' : (3 + c) / 4 < 1 := by linarith
  have heq := hφi (hmem _ (by linarith) hr₁') (hmem _ (by linarith) hr₂')
    ((key _ hr₁ hr₁').trans (key _ hr₂ hr₂').symm)
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp at hξ
  have hr := ofReal_injective (mul_right_cancel₀ hξ0 heq)
  linarith

end Submission.Obl.parabolic_basin_jordan_boundary
