import Mathlib

namespace Submission.Obl.k4_finite_affine_candidate_return

/-- The determinant floor cancels the native narrowness exponent. The
remaining product of strip widths is small in the old frame. -/
theorem native_strip_area_power
    {N S J K D ℓ s v η ε : ℝ}
    (hN : 1 ≤ N) (hS : 1 ≤ S) (hK : 0 < K)
    (hv : 0 ≤ v) (hη : η ≤ v / 16)
    (hJ : J ≤ N ^ ε) (hKupper : K ≤ S ^ (v / 100))
    (hdet : S ^ (-ℓ * s) / K ≤ D) :
    J * (S ^ η * S ^ (-ℓ * s - v)) ≤
      D * (N ^ (ε / 2) * S ^ (-v / 3)) ^ 2 := by
  have hN₀ : 0 < N := by linarith
  have hS₀ : 0 < S := by linarith
  have hD : 0 ≤ D := le_trans (by positivity) hdet
  have hdet' : S ^ (-ℓ * s) ≤ D * K := (div_le_iff₀ hK).mp hdet
  have hgain : K * S ^ (η - v) ≤ S ^ (-2 * v / 3) := by
    calc
      _ ≤ S ^ (v / 100) * S ^ (η - v) :=
        mul_le_mul_of_nonneg_right hKupper (by positivity)
      _ = S ^ (v / 100 + (η - v)) := (Real.rpow_add hS₀ _ _).symm
      _ ≤ S ^ (-2 * v / 3) := Real.rpow_le_rpow_of_exponent_le hS (by linarith)
  have hE : S ^ η * S ^ (-ℓ * s - v) = S ^ (-ℓ * s) * S ^ (η - v) := by
    rw [← Real.rpow_add hS₀, ← Real.rpow_add hS₀]
    congr 1
    ring
  have hsq : (N ^ (ε / 2) * S ^ (-v / 3)) ^ 2 = N ^ ε * S ^ (-2 * v / 3) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hN₀.le, ← Real.rpow_mul_natCast hS₀.le]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hE, hsq]
  calc
    _ ≤ N ^ ε * (S ^ (-ℓ * s) * S ^ (η - v)) :=
      mul_le_mul_of_nonneg_right hJ (by positivity)
    _ ≤ N ^ ε * ((D * K) * S ^ (η - v)) := by
      gcongr
    _ = D * (N ^ ε * (K * S ^ (η - v))) := by ring
    _ ≤ D * (N ^ ε * S ^ (-2 * v / 3)) := by gcongr
    _ = _ := by ring

/-- The original epsilon budget absorbs the fixed factor in the thin-frame
lemma, leaving a quarter of the native velocity gain in old coordinates. -/
theorem native_strip_width_power
    {N S ε v : ℝ} (hN : 1 ≤ N) (hS : 1 ≤ S)
    (hv : 0 ≤ v) (hlarge : 2 ≤ N ^ (ε / 2)) :
    2 * (N ^ (ε / 2) * S ^ (-v / 3)) ≤ N ^ ε * S ^ (-v / 4) := by
  have hN₀ : 0 < N := by linarith
  have hS₀ : 0 < S := by linarith
  calc
    _ ≤ N ^ (ε / 2) * (N ^ (ε / 2) * S ^ (-v / 4)) := by
      apply mul_le_mul hlarge _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hS (by linarith)) (by positivity)
    _ = N ^ ε * S ^ (-v / 4) := by
      rw [← mul_assoc, ← Real.rpow_add hN₀]
      congr 2
      ring

/-- Native epsilon is at most one sixteenth of the candidate velocity gain. -/
theorem native_strip_small_exponents
    {n : ℕ} {R ρ v η : ℝ}
    (hn : 2 ≤ n) (hR : 1 < R) (hRn : R ≤ n)
    (hρ : 0 < ρ) (hρupper : ρ ≤ 1 / 4)
    (hv : R⁻¹ ≤ v) (hη : η ≤ ρ / (4 * R)) :
    0 < v ∧ η ≤ v / 16 ∧ ρ / (1000000 * ((n : ℝ) + 1)) ≤ v / 100 := by
  have hR₀ : 0 < R := by linarith
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hv₀ : 0 < v := (inv_pos.mpr hR₀).trans_le hv
  have hRv : 1 ≤ R * v := by
    simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ hR₀).mp hv
  have hηv : η ≤ v / 16 := by
    have hηR : η * (4 * R) ≤ ρ := (le_div_iff₀ (by positivity)).mp hη
    nlinarith
  refine ⟨hv₀, hηv, ?_⟩
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 1000000 * ((n : ℝ) + 1))).mpr
  have hnv : 1 ≤ (n : ℝ) * v := le_trans hRv (mul_le_mul_of_nonneg_right hRn hv₀.le)
  nlinarith

/-- Both the full native gain (for quadratics) and its quarter (for strips)
are admissible old gains. -/
theorem source_return_gain_bounds
    {n : ℕ} {R ρ v aU h₀ L r : ℝ}
    (hn : 2 ≤ n) (hR : 1 < R) (hRn : R ≤ n)
    (hρ : 0 < ρ) (hρupper : ρ ≤ 1 / 4)
    (hv : R⁻¹ ≤ v) (hvR : v ≤ R) (haU : 0 < aU)
    (hstage : aU * n ≤ 1 / 8)
    (hh₀ : h₀ ≤ ρ * aU / (1000000 * ((n : ℝ) + 1)))
    (hL : 0 ≤ L) (hr : r ≤ L / 2) :
    (h₀ ≤ aU * v ∧ aU * v ≤ 1 / 8 ∧ r + 2 * (aU * v) * L ≤ L) ∧
    (h₀ ≤ aU * v / 4 ∧ aU * v / 4 ≤ 1 / 8 ∧ r + 2 * (aU * v / 4) * L ≤ L) := by
  have hR₀ : 0 < R := by linarith
  obtain ⟨hv₀, _, hsmall⟩ := native_strip_small_exponents hn hR hRn hρ hρupper hv
    (show (0 : ℝ) ≤ ρ / (4 * R) by positivity)
  have hvn : v ≤ n := hvR.trans hRn
  have hu : aU * v ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left hvn haU.le).trans hstage
  have hl : h₀ ≤ aU * v / 4 := by
    have h := mul_le_mul_of_nonneg_left hsmall haU.le
    have heq : ρ * aU / (1000000 * ((n : ℝ) + 1)) =
        aU * (ρ / (1000000 * ((n : ℝ) + 1))) := by ring
    rw [heq] at hh₀
    nlinarith
  have hpos : 0 < aU * v := mul_pos haU hv₀
  have htime : r + 2 * (aU * v) * L ≤ L := by
    have h := mul_le_mul_of_nonneg_right hu hL
    nlinarith
  exact ⟨⟨by linarith, hu, htime⟩, ⟨hl, by linarith, by nlinarith⟩⟩

end Submission.Obl.k4_finite_affine_candidate_return
