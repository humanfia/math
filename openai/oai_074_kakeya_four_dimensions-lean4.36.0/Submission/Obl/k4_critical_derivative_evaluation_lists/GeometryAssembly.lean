import Submission.Obl.k4_critical_derivative_evaluation_lists.GeometricInput

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open Filter

namespace Data

variable {α : Type} [MeasurableSpace α] {cfg : Data α}

/-- A fixed polynomial bound for the original geometric estimates suffices;
its exponent and constant are chosen before any list or mass loss. -/
theorem Valid.lists_of_group_geometry (h : cfg.Valid)
    (hgeometry : ∀ s : ℝ, 0 < s → 1000 * s < cfg.U → 1000 * s < cfg.e₀ → s < 1 →
      ∃ A : ℝ, 1 ≤ A ∧ ∃ p : ℕ, ∀ᶠ k in atTop, ∃ D : ℝ,
        0 < D ∧ D ≤ 1 ∧ cfg.N k ^ (-s) ≤ cfg.K k ^ 2 * D ∧
        Nonempty (GroupGeometry cfg k s D (A * cfg.K k ^ p))) : cfg.Lists := by
  apply h.lists_of_native_scalar_inputs
  intro s hs hsU hse hs1 ζ hζ
  obtain ⟨A, hA, p, hgeo⟩ := hgeometry s hs hsU hse hs1
  let Q : ℕ → ℝ := fun k => 10000 * A * cfg.K k ^ (p + 4)
  have hN1 (k) : 1 ≤ cfg.N k := by linarith [h.scale k]
  have hQevent := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN1 h.scale_limit h.subpower.1 h.subpower.2 (p + 4)
    (a := 0) (b := ζ) hζ (A := 10000 * A) (by positivity)
  have hsmall := Submission.Obl.k4_profile_density_bounds.eventually_const_mul_rpow_lt
    h.scale_limit (a := -s) (b := 0) (by linarith) 13
  have hshort := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN1 h.scale_limit h.subpower.1 h.subpower.2 (p + 4)
    (a := -4 * s) (b := -s) (by linarith) (A := 10000 * A) (by positivity)
  filter_upwards [hgeo, hQevent, hsmall, hshort] with k hk hQeventk hsmallk hshortk
  have hQbound : Q k ≤ cfg.N k ^ ζ := by
    simpa only [Q, Real.rpow_zero, mul_one] using hQeventk.le
  obtain ⟨D, hD, hD1, hDa, ⟨geo⟩⟩ := hk
  have hK : 1 ≤ cfg.K k := h.subpower.1 k
  have hK0 : 0 ≤ cfg.K k := by linarith
  have hp : 1 ≤ cfg.K k ^ p := one_le_pow₀ hK
  have h4 : 1 ≤ cfg.K k ^ 4 := one_le_pow₀ hK
  have hX : 1 ≤ A * cfg.K k ^ p := by
    calc
      1 ≤ A := hA
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ A)
  have hQeq : Q k = 10000 * A * cfg.K k ^ p * cfg.K k ^ 4 := by
    dsimp only [Q]
    rw [pow_add]
    ring
  have hQweight : 100 * (4 * cfg.K k ^ 2) ^ 2 ≤ Q k := by
    calc
      _ = 1600 * cfg.K k ^ 4 := by ring
      _ ≤ (10000 * A * cfg.K k ^ p) * cfg.K k ^ 4 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hX]) (pow_nonneg hK0 _)
      _ = _ := hQeq.symm
  have h4K : cfg.K k ≤ cfg.K k ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hK (show 1 ≤ 4 by norm_num)
  have hQcoeff : 3 * cfg.K k ≤ Q k := by nlinarith only [hQweight, h4K]
  have hQlo : 10000 * A * cfg.K k ^ p ≤ Q k := by
    calc
      _ ≤ (10000 * A * cfg.K k ^ p) * cfg.K k ^ 4 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 10000 * A * cfg.K k ^ p)
      _ = _ := hQeq.symm
  have hQC : 26 * (A * cfg.K k ^ p) ≤ Q k := by nlinarith only [hQlo, hX]
  have hC : 0 ≤ A * cfg.K k ^ p := by positivity
  have hsmall' : 13 * cfg.N k ^ (-s) ≤ 1 := by
    simpa only [Real.rpow_zero] using hsmallk.le
  refine ⟨Q k, D, by linarith, hQbound, ⟨?_⟩⟩
  exact h.native_scalar_input_of_geometry hs.le geo hD hD1 hDa hC hQC hQcoeff hQweight
    hsmall' hshortk.le

end Data
end Submission.Obl.k4_critical_derivative_evaluation_lists
