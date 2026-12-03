/-
Adapted from: here:o069, session x0263, branch x0263, commit ff6c809cf55e.
Source: Submission/Lib/BR3ScalarTangents/TangentProfiles.lean.
This same-tree helper was not in the accepted library when adapted.
Written by session x0263 from the supplied paper and pinned Mathlib.
-/

import Mathlib

namespace Submission.Obl.br3_zero_endpoint_profile_tangent

/-- A derivative at a point controls every normalized prefix increment
on each sufficiently short interval containing that point. -/
theorem derivative_interval_profile {S : ℝ → ℝ} {s x ε : ℝ}
    (hS : HasDerivAt S s x) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r t : ℝ,
      r ≤ x → x ≤ t → r < t → |r - x| < δ → |t - x| < δ →
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        |(S (r + u * (t - r)) - S r) / (t - r) - s * u| ≤ ε := by
  obtain ⟨δ, hδ, Hδ⟩ := Metric.eventually_nhds_iff.mp
    (hS.isLittleO.bound (half_pos hε))
  refine ⟨δ, hδ, ?_⟩
  intro r t hrx hxt hrt hrδ htδ u hu hu1
  have hη : 0 < t - r := sub_pos.mpr hrt
  let q := r + u * (t - r)
  have hrq : r ≤ q := by dsimp only [q]; nlinarith
  have hqt : q ≤ t := by dsimp only [q]; nlinarith
  have hqδ : |q - x| < δ := by
    apply abs_lt.mpr
    obtain ⟨hrlo, hrhi⟩ := abs_lt.mp hrδ
    obtain ⟨htlo, hthi⟩ := abs_lt.mp htδ
    constructor <;> linarith
  have hqη : |q - x| ≤ t - r := by
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hrη : |r - x| ≤ t - r := by
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have Hq : |S q - S x - (q - x) * s| ≤ (ε / 2) * |q - x| := by
    simpa only [Real.norm_eq_abs, smul_eq_mul] using
      Hδ (by simpa only [Real.dist_eq] using hqδ)
  have Hr : |S r - S x - (r - x) * s| ≤ (ε / 2) * |r - x| := by
    simpa only [Real.norm_eq_abs, smul_eq_mul] using
      Hδ (by simpa only [Real.dist_eq] using hrδ)
  have herror : |S q - S r - s * (q - r)| ≤ ε * (t - r) := by
    calc
      _ = |(S q - S x - (q - x) * s) - (S r - S x - (r - x) * s)| := by
        congr 1
        ring
      _ ≤ |S q - S x - (q - x) * s| + |S r - S x - (r - x) * s| := abs_sub _ _
      _ ≤ (ε / 2) * |q - x| + (ε / 2) * |r - x| := add_le_add Hq Hr
      _ ≤ ε * (t - r) := by nlinarith
  have heq :
      (S (r + u * (t - r)) - S r) / (t - r) - s * u =
        (S q - S r - s * (q - r)) / (t - r) := by
    dsimp only [q]
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos hη]
  exact (div_le_iff₀ hη).mpr herror

/-- The same derivative estimate applies to every subinterval of the
chosen interval, with its error still measured in the outer duration. -/
theorem derivative_subinterval_profile {F : ℝ → ℝ} {v x ε : ℝ}
    (hF : HasDerivAt F v x) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r t : ℝ,
      r ≤ x → x ≤ t → r < t → |r - x| < δ → |t - x| < δ →
      ∀ y z : ℝ, r ≤ y → y ≤ t → r ≤ z → z ≤ t →
        |(F z - F y) / (t - r) - v * ((z - y) / (t - r))| ≤ ε := by
  obtain ⟨δ, hδ, Hδ⟩ := derivative_interval_profile hF (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  intro r t hrx hxt hrt hrδ htδ y z hry hyt hrz hzt
  have hη : 0 < t - r := sub_pos.mpr hrt
  have huy : 0 ≤ (y - r) / (t - r) := div_nonneg (sub_nonneg.mpr hry) hη.le
  have huy1 : (y - r) / (t - r) ≤ 1 := (div_le_iff₀ hη).mpr (by linarith)
  have huz : 0 ≤ (z - r) / (t - r) := div_nonneg (sub_nonneg.mpr hrz) hη.le
  have huz1 : (z - r) / (t - r) ≤ 1 := (div_le_iff₀ hη).mpr (by linarith)
  have hy : r + ((y - r) / (t - r)) * (t - r) = y := by
    rw [div_mul_cancel₀ _ hη.ne']
    ring
  have hz : r + ((z - r) / (t - r)) * (t - r) = z := by
    rw [div_mul_cancel₀ _ hη.ne']
    ring
  have Hy := Hδ r t hrx hxt hrt hrδ htδ _ huy huy1
  have Hz := Hδ r t hrx hxt hrt hrδ htδ _ huz huz1
  rw [hy] at Hy
  rw [hz] at Hz
  calc
    _ = |((F z - F r) / (t - r) - v * ((z - r) / (t - r))) -
        ((F y - F r) / (t - r) - v * ((y - r) / (t - r)))| := by
      congr 1
      ring
    _ ≤ |(F z - F r) / (t - r) - v * ((z - r) / (t - r))| +
        |(F y - F r) / (t - r) - v * ((y - r) / (t - r))| := abs_sub _ _
    _ ≤ ε := by linarith only [Hy, Hz]

/-- At a point with nonpositive derivative, the terminal value is at
most a small outer-duration error above every value on a short interval. -/
theorem derivative_nonpos_interval_bound {F : ℝ → ℝ} {v x ε : ℝ}
    (hF : HasDerivAt F v x) (hv : v ≤ 0) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r t : ℝ,
      r ≤ x → x ≤ t → r < t → |r - x| < δ → |t - x| < δ →
      ∀ y : ℝ, r ≤ y → y ≤ t → F t - F y ≤ ε * (t - r) := by
  obtain ⟨δ, hδ, Hδ⟩ := derivative_subinterval_profile hF hε
  refine ⟨δ, hδ, ?_⟩
  intro r t hrx hxt hrt hrδ htδ y hry hyt
  have hη : 0 < t - r := sub_pos.mpr hrt
  have hh := (abs_le.mp (Hδ r t hrx hxt hrt hrδ htδ y t hry hyt hrt.le le_rfl)).2
  have hvterm : v * ((t - y) / (t - r)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hv (div_nonneg (sub_nonneg.mpr hyt) hη.le)
  exact (div_le_iff₀ hη).mp (by linarith only [hh, hvterm])

/-- Convert a normalized affine error to an absolute increment bound. -/
 theorem normalized_increment_abs_bound {c v ε L Δ : ℝ}
    (hL : 0 < L) (hΔ : 0 ≤ Δ) (herr : |c / L - v * (Δ / L)| ≤ ε) :
    |c| ≤ |v| * Δ + ε * L := by
  have heq : c / L - v * (Δ / L) = (c - v * Δ) / L := by ring
  rw [heq, abs_div, abs_of_pos hL] at herr
  have herror := (div_le_iff₀ hL).mp herr
  calc
    |c| = |(c - v * Δ) + v * Δ| := by congr 1; ring
    _ ≤ |c - v * Δ| + |v * Δ| := abs_add_le _ _
    _ ≤ ε * L + |v * Δ| := add_le_add herror le_rfl
    _ = |v| * Δ + ε * L := by rw [abs_mul, abs_of_nonneg hΔ]; ring

end Submission.Obl.br3_zero_endpoint_profile_tangent
