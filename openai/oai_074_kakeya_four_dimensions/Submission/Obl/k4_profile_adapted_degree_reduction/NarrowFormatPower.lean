import Submission.Obl.k4_profile_adapted_degree_reduction.TemplateNonflat
import Submission.Obl.k4_raw_localized_native_systems.DSourceNumerics
import Submission.Obl.k4_scalar_candidate_original_return.EncodingBudget

namespace Submission.Obl.k4_profile_adapted_degree_reduction

noncomputable section

/-- One fixed exponent controls the whole actual template/refinement format,
including the true finite slope alphabet `Fin (2*n+1)`. -/
def narrowFormatPower (Mf Mt q : ℕ) (g : ℝ) : ℕ :=
  Mf+Mt+⌈3*g⌉₊+⌈((narrowPowerCost q : ℝ)+1)*g⌉₊+2*(q+1)^2+7

theorem narrow_format_power_bounds (Mf Mt q : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    1 ≤ narrowFormatPower Mf Mt q g ∧ Mf ≤ narrowFormatPower Mf Mt q g ∧
      Mt ≤ narrowFormatPower Mf Mt q g ∧
      3*g ≤ (narrowFormatPower Mf Mt q g : ℝ) ∧
      ∀ N : ℝ, 2 ≤ N →
      ((2*⌈N^(((narrowPowerCost q : ℝ)+1)*g)⌉₊+1 : ℕ) : ℝ) ≤
        N^(narrowFormatPower Mf Mt q g) ∧
      2*((q : ℝ)+1)^2+2 ≤ N^(narrowFormatPower Mf Mt q g) := by
  let M := narrowFormatPower Mf Mt q g
  let h := ((narrowPowerCost q : ℝ)+1)*g
  have hM1 : 1 ≤ M := by dsimp only [M, narrowFormatPower]; omega
  have hMf : Mf ≤ M := by dsimp only [M, narrowFormatPower]; omega
  have hMt : Mt ≤ M := by dsimp only [M, narrowFormatPower]; omega
  have hMg : ⌈3*g⌉₊ ≤ M := by dsimp only [M, narrowFormatPower]; omega
  have hMh : ⌈h⌉₊+3 ≤ M := by dsimp only [M, h, narrowFormatPower]; omega
  have hMD : 2*(q+1)^2+2 ≤ M := by dsimp only [M, narrowFormatPower]; omega
  refine ⟨hM1, hMf, hMt, (Nat.le_ceil _).trans (Nat.cast_le.mpr hMg), ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hh : 0 ≤ h := by dsimp only [h]; positivity
  have hn := Submission.Obl.k4_raw_localized_native_systems.current_list_ceil_le
    hN1 hh (by simpa only [Real.rpow_one] using hN : 2 ≤ N^(1 : ℝ))
  have hNh : 1 ≤ N^(h+1) := Real.one_le_rpow hN1 (by linarith)
  have h3 : (3 : ℝ) ≤ N^2 := by nlinarith
  constructor
  · calc
      _ ≤ 3*N^(h+1) := by push_cast; linarith
      _ ≤ N^(2 : ℕ)*N^(h+1) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = N^(h+3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hN0]
        congr 1
        ring
      _ ≤ N^M := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le hN1
        have hcast : ((⌈h⌉₊+3 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr hMh
        push_cast at hcast
        linarith [Nat.le_ceil h]
  · calc
      _ = ((2*(q+1)^2+2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ N^(2*(q+1)^2+2) :=
        Submission.Obl.k4_scalar_candidate_original_return.nat_budget_le_power hN _
      _ ≤ N^M := pow_le_pow_right₀ hN1 hMD

end
end Submission.Obl.k4_profile_adapted_degree_reduction
