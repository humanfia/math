import Submission.Obl.k4_scalar_grid_cartesian_field.CoreWholeBlock

namespace Submission.Obl.k4_scalar_grid_cartesian_field

open Set MeasureTheory MvPolynomial

/-- The finite Cartesian interpolation may stop at source incidences; the time upgrade is separate. -/
def CorePacket.PointwiseOutput {M : ℕ} (p : CorePacket M) (C : ℝ) (q : ℕ) : Prop :=
  ∃ (𝒯 : Fin 2 → MvPolynomial (Fin 2) ℝ) (S : Set Incidence),
    MeasurableSet S ∧ S ⊆ p.S₀ ∧
    (∀ e, (𝒯 e).totalDegree ≤ 2 * M) ∧
    (∀ e b, |(𝒯 e).coeff b| ≤ C * p.Λ ^ q) ∧
    ENNReal.ofReal (1 / (C * p.Λ ^ q)) * p.ρ p.S₀ ≤ p.ρ S ∧
    ∀ x ∈ S, |coreResidual 𝒯 p.h ![p.a, p.y₀] x.1 x.2| ≤ C * p.Λ ^ q * p.εT

noncomputable def coreWholeConstant (M : ℕ) (C : ℝ) : ℝ :=
  (16 * ((2 * M : ℕ) + 2 : ℝ) * C) ^ (2 * M + 1) * C + 2 * C

def coreWholePower (M q : ℕ) : ℕ := (q + 2) * (2 * M + 1) + q + 2

/-- Source-only interpolation gives the exact whole-block output with fixed polynomial losses. -/
theorem CorePacket.output_of_pointwise {M : ℕ} (p : CorePacket M) {C : ℝ} {q : ℕ}
    (hC : 1 ≤ C) (hsource : p.PointwiseOutput C q) :
    p.Output (coreWholeConstant M C) (coreWholePower M q) := by
  obtain ⟨𝒯, S, hS, hSS₀, hdegree, hcoeff, hmass, hfit⟩ := hsource
  have hCp : 0 < C := by linarith
  have hΛp : 0 < p.Λ := by linarith [p.hΛ]
  have hpow : 1 ≤ p.Λ ^ q := one_le_pow₀ p.hΛ
  have hCpow : 1 ≤ C * p.Λ ^ q := one_le_mul_of_one_le_of_one_le hC hpow
  have hε : 0 < p.εT := by rw [p.hεT]; exact Real.rpow_pos_of_pos (by linarith [p.hN]) _
  let α := 1 / (C * p.Λ ^ q)
  have hα : 0 < α := by dsimp [α]; positivity
  have hαone : α ≤ 1 := by dsimp [α]; simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hCpow
  obtain ⟨U, hU, hUS, hUmass, hwhole⟩ := p.whole_block_of_source 𝒯 (2 * M) hdegree S hS hSS₀
    hα hαone (by positivity : 0 ≤ C * p.Λ ^ q * p.εT) hmass hfit
  have hconst₀ : 0 ≤ (16 * ((2 * M : ℕ) + 2 : ℝ) * C) ^ (2 * M + 1) * C := by positivity
  have hconst : 2 * C ≤ coreWholeConstant M C := by dsimp [coreWholeConstant]; linarith
  have hconstC : C ≤ coreWholeConstant M C := by linarith
  have hconstp : 0 < coreWholeConstant M C := hCp.trans_le hconstC
  have hq : q ≤ coreWholePower M q := by unfold coreWholePower; omega
  have hq₂ : q + 2 ≤ coreWholePower M q := by unfold coreWholePower; omega
  have hqerr : (q + 2) * (2 * M + 1) + q ≤ coreWholePower M q := by unfold coreWholePower; omega
  refine ⟨𝒯, U, hU, hUS.trans hSS₀, hdegree, ?_, ?_, ?_⟩
  · intro e b
    exact (hcoeff e b).trans (mul_le_mul hconstC (pow_le_pow_right₀ p.hΛ hq) (by positivity) hconstp.le)
  · apply le_trans _ hUmass
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    have heq : α / (2 * p.Λ ^ 2) = 1 / (2 * C * p.Λ ^ (q + 2)) := by
      dsimp [α]
      rw [pow_add]
      field_simp
    rw [heq]
    apply one_div_le_one_div_of_le (by positivity : 0 < 2 * C * p.Λ ^ (q + 2))
    exact mul_le_mul hconst (pow_le_pow_right₀ p.hΛ hq₂) (by positivity) hconstp.le
  · intro x hx t ht
    apply (hwhole x hx t ht).trans
    have heq : (8 * ((2 * M : ℕ) + 2 : ℝ) / (α / (2 * p.Λ ^ 2))) ^ (2 * M + 1) *
        (C * p.Λ ^ q * p.εT) =
        ((16 * ((2 * M : ℕ) + 2 : ℝ) * C) ^ (2 * M + 1) * C) *
          p.Λ ^ ((q + 2) * (2 * M + 1) + q) * p.εT := by
      have hfactor : 8 * ((2 * M : ℕ) + 2 : ℝ) / (α / (2 * p.Λ ^ 2)) =
          (16 * ((2 * M : ℕ) + 2 : ℝ) * C) * p.Λ ^ (q + 2) := by
        dsimp [α]
        push_cast
        rw [pow_add]
        field_simp
        <;> ring
      rw [hfactor, mul_pow, ← pow_mul, pow_add p.Λ ((q + 2) * (2 * M + 1)) q]
      ring
    rw [heq]
    have hc : (16 * ((2 * M : ℕ) + 2 : ℝ) * C) ^ (2 * M + 1) * C ≤ coreWholeConstant M C := by
      unfold coreWholeConstant
      linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hc (pow_le_pow_right₀ p.hΛ hqerr) (by positivity) hconstp.le) hε.le

end Submission.Obl.k4_scalar_grid_cartesian_field
