import Submission.Obl.k4_raw_critical_segment_forests.PriorInverse
import Submission.Obl.k4_raw_native_atlas_normalization.Assembly

namespace Submission.Obl.k4_raw_critical_segment_forests

open MeasureTheory Filter
open Submission.Obl.k4_finite_width_output_exclusion

noncomputable section

/-- Package supplied saturated parents for the accepted raw normalization,
without pruning any parent or changing any assignment or incidence selection. -/
theorem prepare_given_parents {p : Data} (hp : Valid p) {r : ℝ} (hrL : r ≤ p.L)
    {M D : ℕ} (φ : ℕ → ℕ) (ε κ : ℕ → ℝ) (par : (n : ℕ) → Atlas p (φ n))
    (hφ : StrictMono φ) (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (nhds 0))
    (hpar : ∀ n, PreparedParent p M D r (ε n) (κ n) (par n)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ s : k4_raw_native_atlas_normalization.Prepared p r (M : ℝ) 0,
        s.φ = φ ∘ ψ ∧ ∀ n, HEq (s.a n) (refineLists r (par (ψ n))) := by
  classical
  let error : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hepos (n : ℕ) : 0 < error n := by dsimp [error]; positivity
  have hele (n : ℕ) : error n ≤ 1 := by
    dsimp [error]
    exact (div_le_one (by positivity)).mpr
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))])
  have hfreq (n : ℕ) : ∃ᶠ j in atTop,
      ε j ≤ error n / 4 ∧ 3 ≤ p.N (φ j) ^ (error n / 4) := by
    have hα : 0 < error n / 4 := by positivity
    exact ((hεlim.eventually (eventually_lt_nhds hα)).and
      (((tendsto_rpow_atTop hα).comp (hp.scale_tendsto.comp hφ.tendsto_atTop)).eventually_ge_atTop 3)).frequently.mono
        (fun j hj => ⟨hj.1.le, hj.2⟩)
  obtain ⟨ψ, hψ, hsel⟩ := extraction_forall_of_frequently hfreq
  let χ := φ ∘ ψ
  let M' := max M (2 * M + ⌈max (p.f r) 0⌉₊ + 1)
  have hMM' : M ≤ M' := le_max_left _ _
  have hκpos (n : ℕ) : 0 < κ (ψ n) := lt_of_lt_of_le zero_lt_one (hpar (ψ n)).1
  have hκN (n : ℕ) : κ (ψ n) ≤ p.N (χ n) ^ (error n / 4) :=
    (hpar (ψ n)).2.2.1.trans (Real.rpow_le_rpow_of_exponent_le (hp.scale_ge_one _)
      (hsel n).1)
  have hεle (n : ℕ) : ε (ψ n) ≤ 1 := (hsel n).1.trans (by linarith [hele n])
  have hknown (n : ℕ) : (refineLists r (par (ψ n))).KnownAt M' D (κ (ψ n)) r := by
    have hk := (knownParent_of_preparedParent hp hrL (hpar (ψ n))).2.2.2.2
    exact k4_raw_native_atlas_normalization.known_mono hk (hp.scale_ge_one _)
      hMM' le_rfl (hκpos n) le_rfl (fun b => (hp.B_pos _ b).le)
  let s : k4_raw_native_atlas_normalization.Prepared p r (M : ℝ) 0 := {
    φ := χ
    M := M'
    D := D
    error := error
    loss := fun n => κ (ψ n)
    a := fun n => refineLists r (par (ψ n))
    mono := hφ.comp hψ
    error_pos := hepos
    error_le := hele
    error_lim := tendsto_one_div_add_atTop_nhds_zero_nat
    loss_ge := fun n => (hpar (ψ n)).1
    known := hknown
    bound := by
      intro n
      have hN := hp.scale_ge_one (χ n)
      have hNpos := hp.scale_pos (χ n)
      have hhalf : error n / 4 + error n / 4 ≤ error n := by linarith [hepos n]
      apply max_le
      · exact ((hpar (ψ n)).2.1.trans (hκN n)).trans
          (Real.rpow_le_rpow_of_exponent_le hN (by linarith [hepos n]))
      · calc
          3 * κ (ψ n) ≤ p.N (χ n) ^ (error n / 4) * p.N (χ n) ^ (error n / 4) :=
            mul_le_mul (hsel n).2 (hκN n) (hκpos n).le (by positivity)
          _ = p.N (χ n) ^ (error n / 4 + error n / 4) := (Real.rpow_add hNpos _ _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN hhalf
    time := by
      intro n
      have ht := (hpar (ψ n)).2.2.2.1
      apply ht.trans
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (hp.scale_ge_one _) (by linarith [hepos n])
    width := by
      intro n b
      have hc := (hpar (ψ n)).2.2.2.2.1.2.2.1 b
      have hw := (det_time_bound (hκpos n).le hc).trans
        (pow_le_pow_left₀ (hκpos n).le (hκN n) 2)
      have heq : (p.N (χ n) ^ (error n / 4)) ^ 2 = p.N (χ n) ^ (error n / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hp.scale_pos (χ n)).le]
        congr 1
        ring
      rw [heq] at hw
      exact hw.trans (Real.rpow_le_rpow_of_exponent_le (hp.scale_ge_one _)
        (by linarith [hepos n]))
    prior_pos := by
      intro n b
      have hpos := ((hpar (ψ n)).prior_saturation hp b).1
      change 0 < (p.ν (χ n) ((par (ψ n)).γ b) ((par (ψ n)).A b)).toReal at hpos
      by_contra hn
      have hz : p.ν (χ n) ((par (ψ n)).γ b) ((par (ψ n)).A b) = 0 :=
        le_antisymm (le_of_not_gt hn) bot_le
      rw [hz, ENNReal.toReal_zero] at hpos
      exact lt_irrefl 0 hpos
    prior_inv := fun n b => ((hpar (ψ n)).prior_inverse hp (hεle n) b).trans
      (pow_le_pow_right₀ (hp.scale_ge_one _) (le_max_right _ _))
    time_poly := fun n => ((hpar (ψ n)).2.2.2.1).trans
      (pow_le_pow_right₀ (hp.scale_ge_one _) hMM') }
  exact ⟨ψ, hψ, s, rfl, fun n => HEq.rfl⟩

end
end Submission.Obl.k4_raw_critical_segment_forests
