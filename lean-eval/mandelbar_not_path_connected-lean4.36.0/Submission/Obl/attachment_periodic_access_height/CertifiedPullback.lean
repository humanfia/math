import Submission.Port.RealIrreducible
import Submission.Seed.Mandelbar.CW

/-!
# Disk certificates for lifting a curve through an antiquadratic map

A strict lower bound on the image of the disk boundary, together with one
known endpoint, selects a square-root branch throughout a real interval.
The second estimate refines an endpoint once this branch has been selected.
All numerical hypotheses are norms of explicitly supplied centers.
-/

open Complex Set Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma two_norm_sub_le_norm_add (z a : ℂ) : 2 * ‖a‖ - ‖z - a‖ ≤ ‖z + a‖ := by
  have h := norm_sub_le (z + a) (z - a)
  rw [show z + a - (z - a) = 2 * a by ring, norm_mul, Complex.norm_two] at h
  linarith

/-- A continuous lift stays in the chosen disk if its image cannot meet the
image of the disk boundary. -/
theorem pullback_curve_disk {c a a' : ℂ} {γ : ℝ → ℂ} {l h r ρ A e : ℝ}
    (hcont : ContinuousOn γ (Icc l h))
    (him : ∀ t ∈ Icc l h, ‖Tantibar c (γ t) - a'‖ ≤ ρ)
    (htop : ‖γ h - a‖ < r) (hA : A ≤ ‖a‖)
    (herr : ‖Tantibar c a - a'‖ ≤ e)
    (hbound : ρ + e < r * (2 * A - r)) :
    ∀ t ∈ Icc l h, ‖γ t - a‖ < r := by
  intro t ht
  by_contra hbad
  have hr : 0 < r := (norm_nonneg _).trans_lt htop
  have hn : ContinuousOn (fun u => ‖γ u - a‖) (Icc t h) :=
    ((hcont.mono (Icc_subset_Icc ht.1 le_rfl)).sub continuousOn_const).norm
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc' ht.2 hn
    ⟨htop.le, le_of_not_gt hbad⟩
  change ‖γ u - a‖ = r at hue
  have hui : u ∈ Icc l h := ⟨ht.1.trans hu.1, hu.2⟩
  have hlow : r * (2 * A - r) ≤ ‖Tantibar c (γ u) - Tantibar c a‖ := by
    rw [norm_tantibar_sub, hue]
    apply mul_le_mul_of_nonneg_left _ hr.le
    have := two_norm_sub_le_norm_add (γ u) a
    rw [hue] at this
    linarith
  have hupp : ‖Tantibar c (γ u) - Tantibar c a‖ ≤ ρ + e := by
    calc
      _ ≤ ‖Tantibar c (γ u) - a'‖ + ‖a' - Tantibar c a‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ρ + e := by rw [norm_sub_rev a']; exact add_le_add (him u hui) herr
  linarith

/-- Refine the endpoint of a selected square-root branch. The larger disk
supplies a positive lower bound on the other factor `w + b`. -/
theorem pullback_point_disk {c w a b b' : ℂ} {R d B ρ e r : ℝ}
    (hw : ‖w - a‖ ≤ R) (hab : ‖a - b‖ ≤ d) (hB : B ≤ ‖b‖)
    (him : ‖Tantibar c w - b'‖ ≤ ρ)
    (herr : ‖Tantibar c b - b'‖ ≤ e)
    (hpos : 0 < 2 * B - R - d)
    (hbound : ρ + e ≤ r * (2 * B - R - d)) : ‖w - b‖ ≤ r := by
  have hwb : ‖w - b‖ ≤ R + d :=
    (norm_sub_le_norm_sub_add_norm_sub w a b).trans (add_le_add hw hab)
  have hsum : 2 * B - R - d ≤ ‖w + b‖ := by
    have := two_norm_sub_le_norm_add w b
    linarith
  have hprod : ‖w - b‖ * (2 * B - R - d) ≤ ρ + e := by
    calc
      _ ≤ ‖w - b‖ * ‖w + b‖ := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ = ‖Tantibar c w - Tantibar c b‖ := (norm_tantibar_sub c w b).symm
      _ ≤ ‖Tantibar c w - b'‖ + ‖b' - Tantibar c b‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ρ + e := by rw [norm_sub_rev b']; exact add_le_add him herr
  exact (mul_le_mul_iff_left₀ hpos).mp (hprod.trans hbound)

end Submission.Obl.attachment_periodic_access_height
