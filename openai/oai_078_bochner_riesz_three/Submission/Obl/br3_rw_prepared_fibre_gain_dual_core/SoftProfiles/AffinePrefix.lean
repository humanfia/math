/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/AffinePrefix.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Lib.BR3SpatialTrees
import Submission.Lib.BR3Incidence
import Submission.Obl.br3_isotropic_grid_projections.Counting
import Submission.Obl.br3_rw_regularize.Grid
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PrefixConversion

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Lib.BR3SpatialTrees (affineGrid affineGrid_cell_image_card)

/-- Coordinate contractions and arbitrary translations change occupied
prefix counts by at most four. The two charts share the same finite source,
so the statement applies directly to subsets of a point cell. -/
theorem chart_prefix_comparison {X : Type*} [DecidableEq X]
    (S : Finset X) (p q : X → Plane) (a b : Fin 2 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hchart : ∀ x i, q x i = a i * p x i + b i) (N k : ℕ) :
    (((S.image q).image (blockGrid N k)).card : ℝ) ≤
      4 * ((S.image p).image (blockGrid N k)).card := by
  classical
  rw [image_image, image_image]
  apply Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers
  intro c
  let W := S.filter (fun x => blockGrid N k (p x) = c)
  let L := (2 : ℝ) ^ (N * k)
  have hL : 0 < L := by dsimp [L]; positivity
  let C : Fin 2 → Finset ℤ := fun i =>
    ((W.image (fun x => p x i)).image (affineGrid (L * a i) (L * b i)))
  have hCi (i : Fin 2) : (C i).card ≤ 2 := by
    apply affineGrid_cell_image_card (v := 0) _ hL (mul_nonneg hL.le (ha i)) 1
      (by simpa only [Nat.cast_one, one_mul, mul_one] using
        mul_le_mul_of_nonneg_left (ha1 i) hL.le) (c i)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hc := congrFun (mem_filter.mp hx).2 i
    simpa only [affineGrid, add_zero, blockGrid, L] using hc
  let V := Fintype.piFinset C
  have hsub : W.image (fun x => blockGrid N k (q x)) ⊆ V := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_image.mpr
    refine ⟨p x i, mem_image_of_mem _ hx, ?_⟩
    change ⌊L * a i * p x i + L * b i⌋ = ⌊(2 : ℝ) ^ (N * k) * q x i⌋
    rw [hchart]
    congr 1
    dsimp [L]
    ring
  have hV : V.card ≤ 4 := by
    dsimp only [V]
    rw [Fintype.card_piFinset, Fin.prod_univ_two]
    simpa using Nat.mul_le_mul (hCi 0) (hCi 1)
  exact_mod_cast (card_le_card hsub).trans hV

/-- An explicit coefficient at finitely many block levels, together
with the actual endpoint cardinality, controls every binary prefix.
The coefficient stays explicit instead of changing a loss exponent. -/
theorem block_to_bit_coefficient {N n : ℕ} {C d : ℝ} (P : Finset Plane)
    (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hsize : (P.card : ℝ) ≤ C * ((2 : ℝ) ^ (N * n)) ^ d)
    (hprefix : ∀ k : ℕ, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
      C * ((2 : ℝ) ^ (N * k)) ^ d) (j : ℕ) :
    ((P.image (blockGrid 1 j)).card : ℝ) ≤
      (C * ((2 : ℝ) ^ N) ^ d) * ((2 : ℝ) ^ j) ^ d := by
  classical
  have hB : 1 ≤ ((2 : ℝ) ^ N) ^ d := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hd
  by_cases hjn : j ≤ N * n
  · let hex : ∃ k : ℕ, j ≤ N * k := ⟨n, hjn⟩
    let k := Nat.find hex
    have hjk : j ≤ N * k := Nat.find_spec hex
    have hkn : k ≤ n := Nat.find_min' hex hjn
    have hkj : N * k ≤ j + N := by
      by_cases hk : k = 0
      · simp only [hk, Nat.mul_zero]
        omega
      · have hprev : ¬ j ≤ N * (k - 1) := Nat.find_min hex (by dsimp [k]; omega)
        have heq : N * k = N * (k - 1) + N := by
          calc
            _ = N * ((k - 1) + 1) := by congr 1; omega
            _ = _ := by rw [Nat.mul_add, Nat.mul_one]
        omega
    have hgrid : blockGrid 1 (N * k) = blockGrid N k := by
      funext x i
      simp only [blockGrid, Nat.one_mul]
    have hcoarse := Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.binary_grid_card_mono
      j (N * k) hjk P
    rw [hgrid] at hcoarse
    have hpow : ((2 : ℝ) ^ (N * k)) ^ d ≤
        ((2 : ℝ) ^ N) ^ d * ((2 : ℝ) ^ j) ^ d := by
      calc
        _ ≤ ((2 : ℝ) ^ (j + N)) ^ d :=
          Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) hkj) hd
        _ = _ := by rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]; ring
    calc
      _ ≤ ((P.image (blockGrid N k)).card : ℝ) := Nat.cast_le.mpr hcoarse
      _ ≤ C * ((2 : ℝ) ^ (N * k)) ^ d := hprefix k hkn
      _ ≤ C * (((2 : ℝ) ^ N) ^ d * ((2 : ℝ) ^ j) ^ d) := mul_le_mul_of_nonneg_left hpow hC
      _ = _ := by ring
  · have hnj : N * n ≤ j := by omega
    calc
      _ ≤ (P.card : ℝ) := Nat.cast_le.mpr card_image_le
      _ ≤ C * ((2 : ℝ) ^ (N * n)) ^ d := hsize
      _ ≤ C * ((2 : ℝ) ^ j) ^ d := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) hnj) hd) hC
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hB
          (show 0 ≤ C * ((2 : ℝ) ^ j) ^ d by positivity)
        convert hh using 1 <;> ring

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
