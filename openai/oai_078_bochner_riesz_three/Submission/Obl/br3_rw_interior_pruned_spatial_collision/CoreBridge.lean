import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Core
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.CorePowers
import Submission.Lib.BR3TwoSided.Basic

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3TwoSided (Configuration Lower)

/-- The finite collision estimate has a uniform fixed gain once the source
and its two scalar envelopes fit the errors chosen before the configuration. -/
theorem exists_low_collision_gain
    {s s' d t t' ηz ηa ρz ρa cz ca : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hss' : s ≤ s') (hs'1 : s' ≤ 1)
    (hd : 0 ≤ d) (hd2 : d ≤ 2) (hgap : t < t')
    (hηz : 0 < ηz) (hηa : 0 < ηa) (hρz : 0 < ρz) (hρa : 0 < ρa)
    (hcz : 0 < cz) (hca : 0 < ca)
    (hBz : ∀ r : ℝ, 0 < r → r < ρz → ∀ (P : Finset Plane) (m : ℕ)
      (T : Plane → Finset Plane), Gain.Adapted.SpreadBush.ZCfg r ηz s d P m T →
        cz * r ^ (-t + (t' - t) / 16) * m ≤ ((P.biUnion T).card : ℝ))
    (hBa : ∀ r : ℝ, 0 < r → r < ρa → ∀ (P : Finset Plane) (m : ℕ)
      (T : Plane → Finset Plane), Gain.Adapted.Coarse.Cfg r ηa s' d P m T →
        ca * r ^ (-t' + (t' - t) / 16) * m ≤ ((P.biUnion T).card : ℝ)) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
      ∀ ρ η Δ R₀ : ℝ, 0 < ρ → 0 < Δ → Δ * Δ = ρ → Δ < D →
        0 ≤ η → η ≤ ε / 2 → 0 < R₀ → ρ ≤ R₀ →
      ∀ P m T, Configuration ρ η s d P m T → Lower ρ η d P →
        (∀ x ∈ P, Lower ρ η s (T x)) →
      ∀ J L : ℕ, R₀ ≤ 2 ^ J * Δ / 2 → 0 < L → P.card * m < 2 ^ L →
        (L : ℝ) ≤ Δ ^ (-ε) →
        max (2 * 4 ^ s') (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s')) ≤ Δ ^ (-ε) →
        (∑ j ∈ Finset.range (J + 1),
          Gain.conditionalCollision P m T (Gain.slopeLabel (2 ^ j * Δ))
            (Gain.spatialLabel (Δ / 2 ^ j)) / (1 * (2 ^ j * Δ) ^ s')) ≤ 1 / 16 →
        ρ ^ (-(t + (t' - t) / 4)) * m ≤ ((P.biUnion T).card : ℝ) := by
  obtain ⟨ε, D, hε, hD, hprep⟩ :=
    CorePowers.prepare (r₀ := min ρz (ρa / 5)) hs hs1 hs'1 hd2 hgap hηz hηa
      hcz hca (lt_min hρz (div_pos hρa (by norm_num)))
  refine ⟨ε, D, hε, hD, ?_⟩
  intro ρ η Δ R₀ hρ hΔ hΔρ hΔD hη hηε hR₀ hρR₀ P m T hC hLP hLT J L
    hJ hL hsize hLH hKH hbudget
  obtain ⟨hΔcut, hΔ8, hnums⟩ := hprep Δ hΔ hΔD
  have hΔ1 : Δ ≤ 1 := by linarith
  have hρ1 : ρ ≤ 1 := by rw [← hΔρ]; nlinarith
  have hΔz : Δ < ρz := hΔcut.trans_le (min_le_left _ _)
  have h5Δ : 5 * Δ < ρa := by
    have hh := hΔcut.trans_le (min_le_right _ _)
    linarith
  have hAH : ρ ^ (-η) ≤ Δ ^ (-ε) := by
    have heq : ρ ^ (-η) = Δ ^ (-(2 * η)) := by
      rw [← hΔρ, Real.mul_rpow hΔ.le hΔ.le, ← Real.rpow_add hΔ]
      congr 1
      ring
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_ge hΔ hΔ1 (by linarith)
  obtain ⟨n, hN, hfinish⟩ := hnums (ρ ^ (-η))
    (max (2 * 4 ^ s') (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s')))
    (Real.rpow_pos_of_pos hρ _) hAH hKH L hL hLH
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr hC.2.2.2.2.1
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hrow : (n : ℝ) ≤ ((m : ℝ) / (2 * (64 * L))) /
      (ρ ^ (-η) * (2 * Δ) ^ s * m) := by
    calc
      _ ≤ 1 / (128 * L * ρ ^ (-η) * (2 * Δ) ^ s) := hN.row
      _ = _ := by field_simp; ring
  have hinv : (ρ ^ (-η))⁻¹ = ρ ^ η := by
    rw [Real.rpow_neg hρ.le, inv_inv]
  have hpoint : ρ ^ (-η) * 3 ^ d * 2026 * (2 * (64 * L)) * 54 ≤
      Δ ^ (-ηz) * ρ ^ η := by
    simpa only [div_eq_mul_inv, hinv] using hN.point
  have hcore := Gain.gain_core hC hLP hLT hρ hΔ hΔρ hΔ8.le hs.le hss' hd hd2 hη
    J hR₀ hρR₀ hJ (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8) hbudget
    hBz hcz hΔz hBa hca h5Δ L hL hsize
    (by simpa only [mul_one] using hN.coarse) n hrow hN.positive hN.slope hpoint
  have hret : (Δ * Δ) ^ (ε / 2) ≤ ρ ^ η := by
    rw [hΔρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hηε
  have hfixed := hfinish (m : ℝ) ((P.biUnion T).card : ℝ) hm.le (by
    calc
      _ ≤ ρ ^ η * Δ ^ s * m * (cz * Δ ^ (-t + (t' - t) / 16)) *
          (ca * (5 * Δ) ^ (-t' + (t' - t) / 16)) * ((n / 9 : ℕ) : ℝ) / 2592 := by
            gcongr
      _ = (ρ ^ η * Δ ^ s * m / 18) *
          (cz * Δ ^ (-t + (t' - t) / 16) * ((n / 9 : ℕ) : ℝ)) *
          (ca * (5 * Δ) ^ (-t' + (t' - t) / 16) / 144) := by ring
      _ ≤ _ := hcore)
  simpa only [hΔρ] using hfixed

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
