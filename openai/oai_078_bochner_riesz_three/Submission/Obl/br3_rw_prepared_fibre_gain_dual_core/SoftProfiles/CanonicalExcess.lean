/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/CanonicalExcess.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalZoom
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Witness
import Submission.Obl.br3_rw_multiscale_of_expansion.ProfileWindows
import Submission.Obl.br3_weighted_graph_separation.Scales

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos log_mesh)

/-- An actual fibre-prefix excess forces both the relative mesh and the
spatial zoom radius to be small powers of the original precision. -/
theorem scales_of_fibre_excess (N k : ℕ) {ρ s η θ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hθ : 0 < θ) (hη : η ≤ θ / 2)
    (hsmall : Real.log 16 < θ / 2 * Real.log (1 / ρ))
    (S : Finset Plane) (hbox : ∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hcard : (S.card : ℝ) ≤ ρ ^ (-s - η))
    (hexcess : ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ s <
      ((S.image (blockGrid N k)).card : ℝ)) :
    mesh N k < ρ ^ (θ / 4) ∧ ρ / mesh N k < ρ ^ (θ / 4) := by
  obtain ⟨hleft, hright⟩ :=
    Submission.Obl.br3_rw_sharp_joint_reverse_pruning.fibre_excess_log_bounds
      N k hρ S hbox hcard hexcess
  have hL : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hA : 0 ≤ (N : ℝ) * k * Real.log 2 := by positivity
  have hhead : θ / 4 * Real.log (1 / ρ) < (N : ℝ) * k * Real.log 2 := by
    nlinarith
  have hdiff : 0 < Real.log (1 / ρ) - (N : ℝ) * k * Real.log 2 := by
    have hpos : 0 < s * (Real.log (1 / ρ) - (N : ℝ) * k * Real.log 2) := by nlinarith
    exact (mul_pos_iff_of_pos_left hs).mp hpos
  have htail : θ / 4 * Real.log (1 / ρ) <
      Real.log (1 / ρ) - (N : ℝ) * k * Real.log 2 := by
    nlinarith
  rw [one_div, Real.log_inv] at hhead htail
  constructor
  · apply (Real.log_lt_log_iff (mesh_pos N k) (Real.rpow_pos_of_pos hρ _)).mp
    rw [log_mesh, Real.log_rpow hρ]
    nlinarith only [hhead]
  · apply (Real.log_lt_log_iff (div_pos hρ (mesh_pos N k)) (Real.rpow_pos_of_pos hρ _)).mp
    rw [Real.log_div hρ.ne' (mesh_pos N k).ne', log_mesh, Real.log_rpow hρ]
    nlinarith only [htail]

/-- The constant degree loss in the actual canonical model preserves a
strict finest-degree excess after its explicit small-scale budget. -/
theorem degree_excess_survives_zoom {ρ R s θ : ℝ} {n n' : ℕ}
    (hρ : 0 < ρ) (hR : 0 < R) (hρR : ρ ≤ R) (hθ : 0 < θ)
    (hcost : (224 * (4 / 3 : ℝ) ^ (s + θ / 2)) * R ^ (θ / 2) ≤ 1)
    (hexcess : ρ ^ (-θ) * R ^ (-s) < (n : ℝ))
    (hdegree : (n : ℝ) ≤ 224 * (n' : ℝ)) :
    (3 * R / 4) ^ (-(s + θ / 2)) < (n' : ℝ) := by
  have hzoom : (3 * R / 4) ^ (-(s + θ / 2)) =
      (4 / 3 : ℝ) ^ (s + θ / 2) * R ^ (-(s + θ / 2)) := by
    rw [show 3 * R / 4 = R / (4 / 3 : ℝ) by ring,
      Real.div_rpow hR.le (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4 / 3), div_inv_eq_mul]
    ring
  have hpow : R ^ (θ / 2) * R ^ (-(s + θ)) = R ^ (-(s + θ / 2)) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hbound : 224 * (3 * R / 4) ^ (-(s + θ / 2)) ≤ ρ ^ (-θ) * R ^ (-s) := by
    calc
      _ = ((224 * (4 / 3 : ℝ) ^ (s + θ / 2)) * R ^ (θ / 2)) * R ^ (-(s + θ)) := by
        rw [hzoom, ← hpow]
        ring
      _ ≤ 1 * R ^ (-(s + θ)) := mul_le_mul_of_nonneg_right hcost (by positivity)
      _ = R ^ (-θ) * R ^ (-s) := by
        rw [one_mul, ← Real.rpow_add hR]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hρ hρR (by linarith)) (by positivity)
  nlinarith only [hbound, hexcess, hdegree]

/-- The new finest-degree budget is uniform in the block length and
all zoom scales below the power supplied by a genuine prefix witness. -/
theorem exists_degree_excess_cutoff (s θ : ℝ) (hθ : 0 < θ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∀ R : ℝ, 0 < R → R ≤ ρ ^ (θ / 4) →
        (224 * (4 / 3 : ℝ) ^ (s + θ / 2)) * R ^ (θ / 2) ≤ 1 := by
  obtain ⟨D, hD, hsmall⟩ := Submission.Obl.br3_weighted_graph_separation.exists_small_power
    (show 0 < θ ^ 2 / 8 by positivity)
    (show 0 < 224 * (4 / 3 : ℝ) ^ (s + θ / 2) by positivity)
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD R hR hRρ
  have hp : R ^ (θ / 2) ≤ ρ ^ (θ ^ 2 / 8) := by
    calc
      _ ≤ (ρ ^ (θ / 4)) ^ (θ / 2) :=
        Real.rpow_le_rpow hR.le hRρ (by positivity)
      _ = _ := by rw [← Real.rpow_mul hρ.le]; congr 1; ring
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (hsmall ρ hρ hρD)

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree
