/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/BlockPopulation.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized.ShiftedPopulation
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.BlockCells

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_succ)

namespace Pruning

/-- An original block mesh finer than a chart bin is available before the
terminal level. Its ratio cost depends only on the block length. -/
theorem exists_finer_block_mesh (N n : ℕ) {H : ℝ}
    (_hH : 0 < H) (hH4 : H ≤ 4) (hterminal : 4 * mesh N n < H) :
    ∃ j : ℕ, j ≤ n ∧ mesh N j ≤ H / 4 ∧ H / mesh N j ≤ 4 * (2 : ℝ) ^ N := by
  have hpow : 0 < (2 : ℝ) ^ N := by positivity
  obtain ⟨i, _, hin, hHi, hiH⟩ :=
    Submission.Obl.br3_rw_multiscale_of_expansion.exists_mesh_near N 0 n
      (Nat.zero_le _) (H / 4) (by linarith) (by simpa [mesh] using (by linarith : H / 4 ≤ 1))
  have hin' : i < n := by
    by_contra h
    have : i = n := by omega
    rw [this] at hHi
    linarith
  have heq := mesh_succ N i
  refine ⟨i + 1, by omega, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hpow).mp
    calc
      (2 : ℝ) ^ N * mesh N (i + 1) = mesh N i := heq.symm
      _ ≤ (2 : ℝ) ^ N * (H / 4) := hiH
  · apply (div_le_iff₀ (mesh_pos N (i + 1))).mpr
    nlinarith [heq]

/-- The original block population gives the shifted-chart bin cap needed
by sharp two ends, without any regularity claim about a pruned graph. -/
theorem shifted_block_bin_population_le (N n : ℕ) {H : ℝ}
    (hH : 0 < H) (hH4 : H ≤ 4) (hterminal : 4 * mesh N n < H) :
    ∃ j : ℕ, j ≤ n ∧ mesh N j ≤ H / 4 ∧
      (∀ l l' : Plane, grid (mesh N j) l = grid (mesh N j) l' →
        |l' 0 - l 0| ≤ mesh N j) ∧
      ∀ (z : Plane) (w a b : ℝ), 0 < w → w ≤ 1 / 4 → |z 0| ≤ 2 →
        ∀ (T : Finset Plane) (M : ℕ),
          (∀ l ∈ T, (T.filter (fun l' =>
            grid (mesh N j) l' = grid (mesh N j) l)).card = M) →
          ∀ c : ℤ × ℤ,
            ((T.filter (fun l =>
              grid H (Localized.lnMapS z w a b l) = c)).card : ℝ) ≤
                (208 * (2 : ℝ) ^ N + 2) ^ 2 * M := by
  obtain ⟨j, hj, hjH, hratio⟩ := exists_finer_block_mesh N n hH hH4 hterminal
  refine ⟨j, hj, hjH, ?_, ?_⟩
  · intro l l' hll'
    exact (Submission.Obl.br3_rw_critical_endpoint.Boot.coord_close_of_cell_eq
      (mesh_pos N j) hll'.symm).1.le
  · intro z w a b hw hw4 hz T M hpop c
    have := Localized.shifted_bin_population_le_of_ratio (a := a) (b := b) hw hw4 hz hH
      (mesh_pos N j) hratio T M hpop c
    convert this using 1
    ring

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
