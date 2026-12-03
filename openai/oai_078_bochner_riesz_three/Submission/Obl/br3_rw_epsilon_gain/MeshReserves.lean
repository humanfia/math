-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/MeshReserves.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_bourgain_subset_projection.SumProduct00
import Submission.Obl.br3_heavy_transverse_projection_grid.FiberCore

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Obl.br3_heavy_transverse_projection_grid (constant_mul_rpow_le)

/-- Comparing meshes within a fixed factor costs only a fixed power constant,
for either sign of the exponent. -/
theorem comparable_mesh_rpow {ρ δ a : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hlo : ρ / 64 ≤ δ) (hhi : δ ≤ ρ) :
    δ ^ a ≤ (64 : ℝ) ^ |a| * ρ ^ a := by
  by_cases ha : 0 ≤ a
  · have hbase := Real.rpow_le_rpow hδ.le hhi ha
    have hconst : (1 : ℝ) ≤ (64 : ℝ) ^ |a| :=
      Real.one_le_rpow (by norm_num) (abs_nonneg a)
    exact hbase.trans (le_mul_of_one_le_left (Real.rpow_nonneg hρ.le _) hconst)
  · have han : a ≤ 0 := (lt_of_not_ge ha).le
    calc
      _ ≤ (ρ / 64) ^ a :=
        Real.rpow_le_rpow_of_nonpos (div_pos hρ (by norm_num)) hlo han
      _ = (64 : ℝ) ^ |a| * ρ ^ a := by
        rw [Real.div_rpow hρ.le (by norm_num : (0 : ℝ) ≤ 64), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 64) a, abs_of_nonpos han]
        ring

/-- Fixed rounding and bin-count constants are absorbed simultaneously while
changing from the original scale to a comparable finer grid mesh. -/
theorem exists_mesh_reserves (e η C B : ℝ) (he : 0 < e) (hη : 0 < η) :
    ∃ η₀ D : ℝ, 0 < η₀ ∧ 0 < D ∧ D ≤ 1 ∧ η₀ ≤ η / 4 ∧ η₀ ≤ e / 4 ∧
      ∀ t ρ δ : ℝ, 0 < t → t ≤ 2 → 0 < ρ → ρ < D → ρ / 64 ≤ δ → δ ≤ ρ →
        δ ^ (η - t) ≤ ρ ^ (η₀ - t) ∧
        ρ ^ (-t - η₀) ≤ δ ^ (-t - η) ∧
        C * ρ ^ (-η₀) ≤ δ ^ (-η) ∧
        δ ^ e ≤ ρ ^ (e / 2) ∧
        B * ρ ^ (-t / 2 - e / 2) ≤ δ ^ (-t / 2 - e) := by
  let η₀ := min (η / 4) (e / 4)
  have hη₀ : 0 < η₀ := lt_min (by linarith) (by linarith)
  have hη₀η : η₀ ≤ η / 4 := min_le_left _ _
  have hη₀e : η₀ ≤ e / 4 := min_le_right _ _
  let M := max ((64 : ℝ) ^ (η + 2)) (max C B)
  obtain ⟨D, hD, hD1, hM⟩ :=
    Submission.Obl.br3_bourgain_subset_projection.Counting.exists_power_bound M hη₀
  refine ⟨η₀, D, hη₀, hD, hD1, hη₀η, hη₀e, ?_⟩
  intro t ρ δ ht ht2 hρ hρD hlo hhi
  have hρ1 : ρ ≤ 1 := hρD.le.trans hD1
  have hδ : 0 < δ := (div_pos hρ (by norm_num : (0 : ℝ) < 64)).trans_le hlo
  have hpower := hM ρ hρ hρD.le
  have habs : |η - t| ≤ η + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hgrid : (64 : ℝ) ^ |η - t| ≤ ρ ^ (-η₀) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 64) habs).trans
      ((le_max_left _ _).trans hpower)
  have hC : C ≤ ρ ^ (-η₀) :=
    ((le_max_left C B).trans (le_max_right _ _)).trans hpower
  have hB : B ≤ ρ ^ (-η₀) :=
    ((le_max_right C B).trans (le_max_right _ _)).trans hpower
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (comparable_mesh_rpow hρ hδ hlo hhi).trans
      (constant_mul_rpow_le hρ hρ1 hgrid (by linarith))
  · calc
      _ ≤ ρ ^ (-t - η) :=
        Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hδ hhi (by linarith)
  · calc
      _ ≤ ρ ^ (-η) := constant_mul_rpow_le hρ hρ1 hC (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hδ hhi (by linarith)
  · exact (Real.rpow_le_rpow hδ.le hhi he.le).trans
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))
  · calc
      _ ≤ ρ ^ (-t / 2 - e) := constant_mul_rpow_le hρ hρ1 hB (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hδ hhi (by linarith)

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
