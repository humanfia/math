import Submission.Obl.iharm_contact_initial_slopes.EnvelopeAnalysis

open Set Filter
open scoped Topology Pointwise

namespace Submission.Obl.iharm_contact_initial_slopes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private def reflectedNeg (f : E × ℝ → ℝ) (w : E × ℝ) : ℝ := -f (w.1, -w.2)

private theorem reflectedNeg_growth {f : E × ℝ → ℝ} {S : Set ℝ}
    (hf : SubquadGrowth f S) : SubquadGrowth (reflectedNeg f) {t : ℝ | -t ∈ S} := by
  intro δ hδ T
  obtain ⟨A, hA⟩ := hf δ hδ T
  refine ⟨A, fun y t ht hT => ?_⟩
  simpa [reflectedNeg] using hA y (-t) ht (by simpa using hT)

private theorem reflectedNeg_continuousOn {f : E × ℝ → ℝ} {S : Set ℝ}
    (hc : ContinuousOn f {z : E × ℝ | z.2 ∈ S}) :
    ContinuousOn (reflectedNeg f) {z : E × ℝ | -z.2 ∈ S} := by
  apply ContinuousOn.neg
  exact hc.comp (f := fun w : E × ℝ => (w.1, -w.2)) (by fun_prop)
    (by intro w hw; exact hw)

private theorem Penv_reflectedNeg (f : E × ℝ → ℝ) (r : ℝ) (z : E × ℝ) :
    Penv r (reflectedNeg f) (z.1, -z.2) = -Menv r f z := by
  unfold Penv Menv
  change sSup (range fun y : E => -f (y, -(-z.2 + r)) - ‖y - z.1‖ ^ 2 / (2 * r)) = _
  rw [show -(-z.2 + r) = z.2 - r by ring]
  have heq : (range fun y : E => -f (y, z.2 - r) - ‖y - z.1‖ ^ 2 / (2 * r)) =
      -(range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r)) := by
    ext v
    constructor
    · rintro ⟨y, rfl⟩
      rw [Set.mem_neg]
      exact ⟨y, by ring⟩
    · intro hv
      rw [Set.mem_neg] at hv
      rcases hv with ⟨y, hy⟩
      exact ⟨y, by linarith⟩
  rw [heq, Real.sSup_neg]

theorem Menv_attained {f : E × ℝ → ℝ} {S : Set ℝ} (hf : SubquadGrowth f S)
    (hc : ContinuousOn f {z : E × ℝ | z.2 ∈ S}) {r : ℝ} (hr : 0 < r)
    (z : E × ℝ) (hS : z.2 - r ∈ S) :
    ∃ y : E, Menv r f z = f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r) := by
  obtain ⟨y, hy⟩ := Penv_attained (reflectedNeg_growth hf) (reflectedNeg_continuousOn hc)
    hr (z.1, -z.2) (by change -(-z.2 + r) ∈ S; convert hS using 1 <;> ring)
  rw [Penv_reflectedNeg] at hy
  dsimp [reflectedNeg] at hy
  rw [show -(-z.2 + r) = z.2 - r by ring] at hy
  exact ⟨y, by linarith⟩

/-- Any choice of backward optimizers approaches the center as its length tends to zero. -/
theorem backward_optimizers_tendsto {f : E × ℝ → ℝ} {a : ℝ}
    (hf : SubquadGrowth f (Ioi a)) (z : E × ℝ) (hz : a < z.2)
    {y : ℝ → E}
    (hy : ∀ r : ℝ, 0 < r → r < z.2 - a →
      Menv r f z = f (y r, z.2 - r) + ‖y r - z.1‖ ^ 2 / (2 * r)) :
    Tendsto (fun r : ℝ => (y r, z.2 - r)) (𝓝[>] 0) (𝓝 z) := by
  have hg := reflectedNeg_growth hf
  obtain ⟨C, hC, hdist⟩ := hg.forward_optimizer_distance_bound (z.1, -z.2) zero_lt_one
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 ∧ r < z.2 - a := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : 0 < z.2 - a))] with r hr h1 ha
    exact ⟨hr, h1.le, ha⟩
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsquare : Tendsto (fun r => ‖y r - z.1‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (g := fun r : ℝ => C * r)
      (Eventually.of_forall (fun r => sq_nonneg _)) ?_
      (by simpa using tendsto_const_nhds.mul hid)
    filter_upwards [hevent] with r hr
    have hS : z.2 - r ∈ Ioi a := by change a < z.2 - r; linarith [hr.2.2]
    apply hdist r hr.1 hr.2.1 (by change -(-z.2 + r) ∈ Ioi a; convert hS using 1 <;> ring)
    have hm := Menv_le hf hr.1 z hS z.1
    rw [hy r hr.1 hr.2.2] at hm
    dsimp [forwardObjective, reflectedNeg]
    rw [show -(-z.2 + r) = z.2 - r by ring]
    simp only [add_zero, add_sub_cancel, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_div, sub_zero] at hm ⊢
    linarith
  have hnorm : Tendsto (fun r => ‖y r - z.1‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsquare
  have hylimit : Tendsto y (𝓝[>] 0) (𝓝 z.1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have htlimit : Tendsto (fun r : ℝ => z.2 - r) (𝓝[>] 0) (𝓝 z.2) := by
    simpa using tendsto_const_nhds.sub hid
  exact hylimit.prodMk_nhds htlimit

end Submission.Obl.iharm_contact_initial_slopes
