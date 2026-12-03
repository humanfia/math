/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/FlatLower.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Adapted from this LOT tree, o202/x0750, commite0d6f57c254b5c3f829255b64cef2d898182a32d,
-- Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/FlatLower.lean. Original source attributions are retained below.
-- Adapted from this LOT tree o146, branch x0739, LowerBounds.lean.
-- Adapted from LOT o140, split s062 (x0525), Submission/Obl/br3_rw_ahlfors_to_sparse_regular_gain/LowerBounds.lean; checked helpers by x0511.
import Submission.Obl.br3_rw_multiscale_of_expansion.Windows

/-!
# Lower ball populations from exact grid populations

The population hypothesis here is an additional quantitative hypothesis. Exact
block regularity by itself does not imply it.
-/

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.FlatLower

open Finset
open Submission.Obl.br3_rw_multiscale_of_expansion
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- Round down to a block mesh, retaining the factor depending on the block length. -/
theorem exists_mesh_below (N n : ℕ) {r : ℝ}
    (hlo : mesh N n ≤ r) (hhi : r ≤ 1) :
    ∃ k : ℕ, k ≤ n ∧ mesh N k ≤ r ∧ r ≤ (2 : ℝ) ^ N * mesh N k := by
  have hex : ∃ k, mesh N k ≤ r := ⟨n, hlo⟩
  let k := Nat.find hex
  have hkn : k ≤ n := Nat.find_min' hex hlo
  have hkr : mesh N k ≤ r := Nat.find_spec hex
  refine ⟨k, hkn, hkr, ?_⟩
  by_cases hk : k = 0
  · rw [hk]
    have hp : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    simpa only [mesh, Nat.mul_zero, pow_zero, div_one, mul_one] using hhi.trans hp
  · have hprev : r < mesh N (k - 1) :=
      lt_of_not_ge (Nat.find_min hex (show k - 1 < k by omega))
    have hsucc : k - 1 + 1 = k := by omega
    rw [mesh_succ, hsucc] at hprev
    exact hprev.le

/-- A whole grid cell at mesh `h` lies in the radius `2h` ball about each
of its points. -/
theorem cell_subset_ball (N k : ℕ) (P : Finset Plane) (x : Plane) :
    cell P (blockGrid N k) x ⊆
      P.filter (fun y => dist y x ≤ 2 * mesh N k) := by
  intro y hy
  exact mem_filter.mpr ⟨(mem_cell.mp hy).1,
    (grid_cell_dist_lt N k (mem_cell.mp hy).2).le⟩

/-- A lower power bound for the exact populations gives a lower ball bound
at every radius above twice the terminal mesh. -/
theorem ball_card_lower_of_population (N n : ℕ) (P : Finset Plane)
    (p : ℕ → ℕ)
    (hpop : ∀ k, k ≤ n → ∀ x ∈ P, (cell P (blockGrid N k) x).card = p k)
    {t K : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hprofile : ∀ k, k ≤ n →
      K * (mesh N k) ^ t * (P.card : ℝ) ≤ (p k : ℝ))
    {x : Plane} (hx : x ∈ P) {r : ℝ}
    (hrlo : 2 * mesh N n ≤ r) (hrhi : r ≤ 1) :
    (K * (2 * (2 : ℝ) ^ N) ^ (-t)) * r ^ t * (P.card : ℝ) ≤
      ((P.filter (fun y => dist y x ≤ r)).card : ℝ) := by
  have hr : 0 < r := by linarith [mesh_pos N n]
  obtain ⟨k, hkn, hkr, hrk⟩ :=
    exists_mesh_below N n (r := r / 2) (by linarith) (by linarith)
  have hsub : cell P (blockGrid N k) x ⊆
      P.filter (fun y => dist y x ≤ r) := by
    intro y hy
    have hmem := mem_filter.mp (cell_subset_ball N k P x hy)
    exact mem_filter.mpr ⟨hmem.1, hmem.2.trans (by linarith)⟩
  have hmesh : r / (2 * (2 : ℝ) ^ N) ≤ mesh N k := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * 2 ^ N)).mpr
    nlinarith
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ r / (2 * (2 : ℝ) ^ N)) hmesh ht
  have hid : (r / (2 * (2 : ℝ) ^ N)) ^ t =
      (2 * (2 : ℝ) ^ N) ^ (-t) * r ^ t := by
    rw [Real.div_rpow hr.le (by positivity), Real.rpow_neg (by positivity)]
    ring
  calc
    _ = K * (r / (2 * (2 : ℝ) ^ N)) ^ t * (P.card : ℝ) := by rw [hid]; ring
    _ ≤ K * (mesh N k) ^ t * (P.card : ℝ) := by gcongr
    _ ≤ (p k : ℝ) := hprofile k hkn
    _ = ((cell P (blockGrid N k) x).card : ℝ) := by rw [hpop k hkn x hx]
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)

/-- A bound on the ACTUAL occupied-prefix count gives a lower bound on
its exact cell population. No logarithmic profile witnesses are needed. -/
theorem population_lower_of_count {N n k : ℕ} {P : Finset Plane}
    {ρ ψ d : ℝ} (hρ : 0 < ρ) (hk : k ≤ n)
    (hreg : ∀ j, j ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      (cell P (blockGrid N j) x).card = (cell P (blockGrid N j) y).card)
    (hprefix : ((P.image (blockGrid N k)).card : ℝ) ≤
      ρ ^ (-ψ) * (mesh N k) ^ (-d))
    {x : Plane} (hx : x ∈ P) :
    ρ ^ ψ * (mesh N k) ^ d * P.card ≤ (cell P (blockGrid N k) x).card := by
  classical
  have hmeshpos := mesh_pos N k
  have htotal := card_eq_cells_mul_population P (blockGrid N k) x hx
    (fun y hy => hreg k hk y hy x hx)
  have htotalR : (P.card : ℝ) = ((P.image (blockGrid N k)).card : ℝ) *
      (cell P (blockGrid N k) x).card := by exact_mod_cast htotal
  have hcoef : ρ ^ ψ * (mesh N k) ^ d * ((P.image (blockGrid N k)).card : ℝ) ≤ 1 := by
    calc
      _ ≤ ρ ^ ψ * (mesh N k) ^ d * (ρ ^ (-ψ) * (mesh N k) ^ (-d)) := by gcongr
      _ = (ρ ^ ψ * ρ ^ (-ψ)) * ((mesh N k) ^ d * (mesh N k) ^ (-d)) := by ring
      _ = 1 := by
        rw [← Real.rpow_add hρ, ← Real.rpow_add (mesh_pos N k)]
        simp
  calc
    _ = (ρ ^ ψ * (mesh N k) ^ d * ((P.image (blockGrid N k)).card : ℝ)) *
        (cell P (blockGrid N k) x).card := by rw [htotalR]; ring
    _ ≤ 1 * (cell P (blockGrid N k) x).card :=
      mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    _ = _ := one_mul _

/-- Controlled actual prefix counts imply centered lower populations at
all radii. The entire block-dependent constant remains in `hcost`. -/
theorem lower_of_prefix_counts {N n : ℕ} {P : Finset Plane}
    {ρ η ψ d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d)
    (hscale : 2 * mesh N n ≤ ρ)
    (hcost : (2 * (2 : ℝ) ^ N) ^ d * ρ ^ (η - ψ) ≤ 1)
    (hreg : ∀ k, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      (cell P (blockGrid N k) x).card = (cell P (blockGrid N k) y).card)
    (hprefix : ∀ k, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
      ρ ^ (-ψ) * (mesh N k) ^ (-d)) :
    ∀ x ∈ P, ∀ r : ℝ, ρ ≤ r → r ≤ 1 →
      ρ ^ η * r ^ d * P.card ≤ ((P.filter (fun y => dist y x ≤ r)).card : ℝ) := by
  classical
  intro x hx r hr hr1
  have hlower := ball_card_lower_of_population N n P
    (fun k => (cell P (blockGrid N k) x).card)
    (fun k hk y hy => hreg k hk y hy x hx) hd (by positivity : 0 ≤ ρ ^ ψ)
    (fun k hk => population_lower_of_count hρ hk hreg (hprefix k hk) hx)
    hx (hscale.trans hr) hr1
  have hfactor : ρ ^ η ≤ ρ ^ ψ * (2 * (2 : ℝ) ^ N) ^ (-d) := by
    have hC : 0 < (2 * (2 : ℝ) ^ N) ^ d := by positivity
    apply (mul_le_mul_iff_right₀ hC).mp
    calc
      _ = ρ ^ ψ * ((2 * (2 : ℝ) ^ N) ^ d * ρ ^ (η - ψ)) := by
        rw [show η = ψ + (η - ψ) by ring, Real.rpow_add hρ]
        ring
      _ ≤ ρ ^ ψ * 1 := mul_le_mul_of_nonneg_left hcost (by positivity)
      _ = _ := by
        rw [Real.rpow_neg (by positivity : 0 ≤ 2 * (2 : ℝ) ^ N)]
        field_simp
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor
    (Real.rpow_nonneg (hρ.le.trans hr) _)) (Nat.cast_nonneg _)).trans hlower

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.FlatLower
