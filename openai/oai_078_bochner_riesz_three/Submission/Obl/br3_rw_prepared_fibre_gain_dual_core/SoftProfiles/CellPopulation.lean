/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/CellPopulation.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalExcess
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.FlatLower

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion
  (mesh mesh_pos mesh_succ mesh_window_factor cell)

/-- The point cell complementary to the fibre witness fits inside the
actual relative zoom radius; the predecessor scale controls the reverse
comparison by a constant depending only on the block length. -/
theorem complementary_cell_radius {N n k : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hkn : k ≤ n)
    (hscale : mesh N n ≤ ρ / 4) (hprev : ρ / 4 < mesh N (n - 1)) :
    2 * mesh N (n - k) ≤ ρ / mesh N k ∧
      ρ / mesh N k ≤ (4 * (2 : ℝ) ^ N) * mesh N (n - k) := by
  have hn : 0 < n := by
    by_contra hnot
    have hn0 : n = 0 := by omega
    simp only [hn0, mesh, Nat.mul_zero, pow_zero, div_one] at hscale
    linarith
  have hfactor := mesh_window_factor N k n hkn
  have hpred : mesh N (n - 1) = (2 : ℝ) ^ N * mesh N n := by
    simpa only [Nat.sub_add_cancel hn] using mesh_succ N (n - 1)
  constructor
  · apply (le_div_iff₀ (mesh_pos N k)).mpr
    nlinarith only [hfactor, hscale, hρ]
  · apply (div_le_iff₀ (mesh_pos N k)).mpr
    rw [hpred, hfactor] at hprev
    nlinarith only [hprev]

/-- The frozen actual point-prefix bound supplies the original population
budget in every complementary point cell. No conditional nonconcentration
hypothesis is added; the entire block cost is displayed explicitly. -/
theorem complementary_cell_population {N n k : ℕ} {ρ ψ d : ℝ} {P : Finset Plane}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 ≤ d) (hkn : k ≤ n)
    (hscale : mesh N n ≤ ρ / 4) (hprev : ρ / 4 < mesh N (n - 1))
    (hreg : ∀ j : ℕ, j ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      (cell P (blockGrid N j) x).card = (cell P (blockGrid N j) y).card)
    (hprefix : ∀ j : ℕ, j ≤ n → ((P.image (blockGrid N j)).card : ℝ) ≤
      ρ ^ (-ψ) * (mesh N j) ^ (-d))
    {x : Plane} (hx : x ∈ P) :
    (P.card : ℝ) ≤ (4 * (2 : ℝ) ^ N) ^ d * ρ ^ (-ψ) *
      (ρ / mesh N k) ^ (-d) * (cell P (blockGrid N (n - k)) x).card := by
  have hm := mesh_pos N (n - k)
  have hr : 0 < ρ / mesh N k := div_pos hρ (mesh_pos N k)
  have hlower := FlatLower.population_lower_of_count hρ (Nat.sub_le n k) hreg
    (hprefix (n - k) (Nat.sub_le n k)) hx
  have hpoint : (P.card : ℝ) ≤ ρ ^ (-ψ) * (mesh N (n - k)) ^ (-d) *
      (cell P (blockGrid N (n - k)) x).card := by
    have hh := mul_le_mul_of_nonneg_left hlower
      (show 0 ≤ ρ ^ (-ψ) * (mesh N (n - k)) ^ (-d) by positivity)
    have hcancel : (ρ ^ (-ψ) * (mesh N (n - k)) ^ (-d)) *
        (ρ ^ ψ * (mesh N (n - k)) ^ d * P.card) = P.card := by
      rw [Real.rpow_neg hρ.le, Real.rpow_neg hm.le]
      field_simp
    rw [hcancel] at hh
    convert hh using 1 <;> ring
  have hrad := (complementary_cell_radius hρ hρ1 hkn hscale hprev).2
  have hpow : (mesh N (n - k)) ^ (-d) ≤
      (4 * (2 : ℝ) ^ N) ^ d * (ρ / mesh N k) ^ (-d) := by
    have hpow := Real.rpow_le_rpow_of_nonpos hr hrad (by linarith : -d ≤ 0)
    rw [Real.mul_rpow (by positivity) hm.le, Real.rpow_neg (by positivity : 0 ≤ 4 * (2 : ℝ) ^ N)] at hpow
    have hh := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ (4 * (2 : ℝ) ^ N) ^ d by positivity)
    have hbase : (0 : ℝ) < (4 * (2 : ℝ) ^ N) ^ d := by positivity
    field_simp at hh
    exact hh
  exact hpoint.trans (by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hρ.le (-ψ)))
      (Nat.cast_nonneg (cell P (blockGrid N (n - k)) x).card)
    convert hh using 1 <;> ring)

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree
