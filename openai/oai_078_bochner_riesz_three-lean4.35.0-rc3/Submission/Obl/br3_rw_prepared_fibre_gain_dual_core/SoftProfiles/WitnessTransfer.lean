/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/WitnessTransfer.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.PrefixTransfer
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalExcess

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos cell)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- A retained terminal subgraph keeps the original excess on any new
regularization grid. The new block length is fixed first; all original
block lengths share this cutoff. -/
theorem retained_excess_on_new_grid {s θ : ℝ} (hs : 0 ≤ s) (hθ : 0 < θ) (J : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ η v d : ℝ, v ≤ θ / 4 → ∀ N n k n' : ℕ,
      mesh N n ≤ ρ / 4 → k ≤ n → mesh J n' ≤ mesh N k →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 < m → Configuration ρ η s d m P T →
      (∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
        (cell (T x) (blockGrid N k) l).card = (cell (T y) (blockGrid N k) l').card) →
      (∃ x ∈ P, ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ s <
        (((T x).image (blockGrid N k)).card : ℝ)) →
      ∀ x ∈ P, ∀ W : Finset Plane, W ⊆ terminalPencil (mesh N n) P T x →
      ρ ^ v * m ≤ (W.card : ℝ) → ∃ j : ℕ, j ≤ n' ∧
        (2 * ρ) ^ (-(θ / 4)) * ((2 : ℝ) ^ (J * j)) ^ s <
          ((W.image (blockGrid J j)).card : ℝ) := by
  obtain ⟨D, hD, hsmall⟩ := Submission.Obl.br3_weighted_graph_separation.exists_small_power
    (show 0 < θ / 2 by positivity)
    (show 0 < (2 : ℝ) ^ (-(θ / 4)) * (((2 : ℝ) ^ J) ^ s) by positivity)
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 η v d hv N n k n' hscale hkn hfine P m T hm hcfg hreg hexcess x hx W hW hdegree
  have hex := retained_prefix_excess hρ hscale hkn P m T hm hcfg hreg hexcess hx W hW hdegree
  apply prefix_excess_new_grid hρ hs (show 0 ≤ θ / 4 by positivity) hkn hfine _ W hex
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (show θ / 2 ≤ θ - v - θ / 4 by linarith))
    (by positivity)).trans (hsmall ρ hρ hρD)

/-- A strict original degree cap remains the cap required by the
quarter-excess cell theorem at twice the precision. -/
theorem exists_doubled_degree_cap_cutoff (s θ : ℝ) (hθ : 0 < θ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∀ m m' : ℕ, (m : ℝ) ≤ ρ ^ (-s - θ / 16) → m' ≤ m →
        (m' : ℝ) ≤ (2 * ρ) ^ (-s - θ / 8) := by
  obtain ⟨D, hD, hsmall⟩ := Submission.Obl.br3_weighted_graph_separation.exists_small_power
    (show 0 < θ / 16 by positivity) (show 0 < (2 : ℝ) ^ (s + θ / 8) by positivity)
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD m m' hm hret
  have hp : ρ ^ (-s - θ / 16) =
      ((2 : ℝ) ^ (s + θ / 8) * ρ ^ (θ / 16)) * (2 * ρ) ^ (-s - θ / 8) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hρ.le]
    have htwo : (2 : ℝ) ^ (s + θ / 8) * (2 : ℝ) ^ (-s - θ / 8) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show s + θ / 8 + (-s - θ / 8) = 0 by ring, Real.rpow_zero]
    have hrho : ρ ^ (θ / 16) * ρ ^ (-s - θ / 8) = ρ ^ (-s - θ / 16) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    calc
      _ = 1 * ρ ^ (-s - θ / 16) := (one_mul _).symm
      _ = _ := by rw [← htwo, ← hrho]; ring
  calc
    _ ≤ (m : ℝ) := Nat.cast_le.mpr hret
    _ ≤ ρ ^ (-s - θ / 16) := hm
    _ = ((2 : ℝ) ^ (s + θ / 8) * ρ ^ (θ / 16)) * (2 * ρ) ^ (-s - θ / 8) := hp
    _ ≤ 1 * (2 * ρ) ^ (-s - θ / 8) :=
      mul_le_mul_of_nonneg_right (hsmall ρ hρ hρD) (by positivity)
    _ = _ := one_mul _

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
