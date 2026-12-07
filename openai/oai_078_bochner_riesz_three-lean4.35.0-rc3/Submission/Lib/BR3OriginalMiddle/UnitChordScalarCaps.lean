/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/UnitChordScalarCaps.lean,
branch x0145 after5903e82c, same session.
-/

import Submission.Lib.BR3OriginalMiddle.PairedDirectionChoice

namespace Submission.Lib.BR3OriginalMiddle

open Finset
open scoped Classical

/-- In the dominant affine chart, normalizing the chord divides the
free scalar population by a coefficient of absolute value at least
one half. This costs a fixed scalar Frostman factor. -/
theorem unit_dominant_component_ge_half {u v : ℝ}
    (hunit : u ^ 2 + v ^ 2 = 1) (hdom : |v| ≤ |u|) : 1 / 2 ≤ |u| := by
  have hs : |u| ^ 2 + |v| ^ 2 = 1 := by simpa only [sq_abs] using hunit
  have hv : |v| ^ 2 ≤ |u| ^ 2 := (sq_le_sq₀ (abs_nonneg v) (abs_nonneg u)).mpr hdom
  by_contra! hu
  have hsmall : |u| ^ 2 < (1 / 2 : ℝ) ^ 2 := (sq_lt_sq₀ (abs_nonneg u) (by norm_num)).mpr hu
  nlinarith only [hs, hv, hsmall]

theorem probability_scalar_cap_affine {Θ : Type*} [Fintype Θ]
    (lam f : Θ → ℝ) (hlam : ∀ θ, 0 ≤ lam θ) (hlam1 : ∑ θ, lam θ = 1)
    {ρ C s a b : ℝ} (hρ : 0 < ρ) (hC : 1 ≤ C) (hs : 0 ≤ s)
    (ha : 1 / 2 ≤ |a|) (ha1 : |a| ≤ 1)
    (hcap : ∀ t R, ρ ≤ R → R ≤ 1 →
      (∑ θ ∈ univ.filter (fun θ => |f θ - t| ≤ R), lam θ) ≤ C * R ^ s)
    (t R : ℝ) (hR : ρ ≤ R) :
    (∑ θ ∈ univ.filter (fun θ => |a * f θ + b - t| ≤ R), lam θ) ≤
      (C * (2 : ℝ) ^ s) * R ^ s := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hR0 : 0 < R := hρ.trans_le hR
  have ha0 : 0 < |a| := lt_of_lt_of_le (by norm_num) ha
  have hane : a ≠ 0 := abs_pos.mp ha0
  have hall (t R : ℝ) (hR : ρ ≤ R) :
      (∑ θ ∈ univ.filter (fun θ => |f θ - t| ≤ R), lam θ) ≤ C * R ^ s := by
    by_cases hR1 : R ≤ 1
    · exact hcap t R hR hR1
    · have hp : 1 ≤ R ^ s := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) (not_le.mp hR1).le hs
      calc
        _ ≤ ∑ θ, lam θ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun θ _ _ => hlam θ)
        _ = 1 := hlam1
        _ ≤ R ^ s := hp
        _ ≤ C * R ^ s := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (hρ.le.trans hR) _)
  have hRR : R ≤ R / |a| := (le_div_iff₀ ha0).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ha1 hR0.le)
  have hscaled : R / |a| ≤ 2 * R := (div_le_iff₀ ha0).mpr (by
    have hh := mul_le_mul_of_nonneg_left ha hR0.le
    nlinarith only [hh])
  have hsub : univ.filter (fun θ => |a * f θ + b - t| ≤ R) ⊆
      univ.filter (fun θ => |f θ - (t - b) / a| ≤ R / |a|) := by
    intro θ hθ
    refine mem_filter.mpr ⟨mem_univ _, (le_div_iff₀ ha0).mpr ?_⟩
    calc
      _ = |a * (f θ - (t - b) / a)| := by rw [abs_mul]; ring
      _ = |a * f θ + b - t| := by congr 1; field_simp [hane] <;> ring
      _ ≤ R := (mem_filter.mp hθ).2
  calc
    _ ≤ ∑ θ ∈ univ.filter (fun θ => |f θ - (t - b) / a| ≤ R / |a|), lam θ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun θ _ _ => hlam θ)
    _ ≤ C * (R / |a|) ^ s := hall _ _ (hR.trans hRR)
    _ ≤ C * (2 * R) ^ s := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg hR0.le ha0.le) hscaled hs) hC0
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR0.le]; ring

/-- The actual free-label flip is an affine rescaling of the original
third scalar in the dominant chart. No extra point or label slice is
introduced when passing to a literal unit chord. -/
theorem unit_chord_flip_scalar_cap {Θ : Type*} [Fintype Θ]
    (lam c r : Θ → ℝ) (hlam : ∀ θ, 0 ≤ lam θ) (hlam1 : ∑ θ, lam θ = 1)
    {ρ C s u v c0 r0 : ℝ} (hρ : 0 < ρ) (hC : 1 ≤ C) (hs : 0 ≤ s)
    (hunit : u ^ 2 + v ^ 2 = 1) (hdom : |v| ≤ |u|)
    (hcap : ∀ t R, ρ ≤ R → R ≤ 1 →
      (∑ θ ∈ univ.filter (fun θ => |r θ + (v / u) * c θ - t| ≤ R), lam θ) ≤ C * R ^ s)
    (t R : ℝ) (hR : ρ ≤ R) :
    (∑ θ ∈ univ.filter (fun θ => |-stripFlip u v (c θ - c0) (r θ - r0) - t| ≤ R), lam θ) ≤
      (C * (2 : ℝ) ^ s) * R ^ s := by
  have hu := unit_dominant_component_ge_half hunit hdom
  have hune : u ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hu)
  have heq (θ : Θ) : -stripFlip u v (c θ - c0) (r θ - r0) =
      (-u) * (r θ + (v / u) * c θ) + u * (r0 + (v / u) * c0) := by
    unfold stripFlip
    field_simp [hune] <;> ring
  simp_rw [heq]
  exact probability_scalar_cap_affine lam (fun θ => r θ + (v / u) * c θ) hlam hlam1 hρ hC hs
    (by simpa only [abs_neg] using hu) (by simpa only [abs_neg] using (strip_unit_abs hunit).1)
    hcap t R hR

end Submission.Lib.BR3OriginalMiddle
