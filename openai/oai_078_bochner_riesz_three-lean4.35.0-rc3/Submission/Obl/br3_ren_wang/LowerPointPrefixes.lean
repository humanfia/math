import Submission.Obl.br3_rw_interior_pruned_spatial_collision.SourceCounts
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GridInterface
import Submission.Lib.BR3AffineGain.SamplingCore.Scales

namespace Submission.Obl.br3_ren_wang

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3TwoSided (Upper Lower cells population_bounds)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)

/-- Centered point lower laws give upper binary point-prefix counts at
all scales, including finer than the separation scale. The coefficient
is absolute; no regularity or pencil lower law is needed. -/
theorem lower_point_binary_prefix_bound {ρ η d : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d) (P : Finset Plane)
    (hP : P.Nonempty)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hU : Upper ρ η d P) (hL : Lower ρ η d P) (j : ℕ) :
    ((P.image (blockGrid 1 j)).card : ℝ) ≤
      100 * ρ ^ (-η) * ((2 : ℝ) ^ j) ^ d := by
  classical
  let h := mesh 1 j
  have hh : 0 < h := mesh_pos 1 j
  have hh1 : h ≤ 1 := by
    dsimp [h, mesh]
    simpa only [one_mul, div_one] using one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 1)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ (2 : ℝ) ^ j)
  have hpower : h ^ (-d) = ((2 : ℝ) ^ j) ^ d := by
    simp only [h, mesh, Nat.one_mul, one_div, ← Real.rpow_neg_eq_inv_rpow, neg_neg]
  by_cases hρh : ρ ≤ h
  · have hcount := Submission.Obl.br3_rw_interior_pruned_spatial_collision.occupied_cells_bound
      hρ hρh hh1 hP hL
    have heq : (P.image (cells h)).card = (P.image (blockGrid 1 j)).card :=
      Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.grid_mesh_image_card
        1 (blockGrid 1) (fun _ _ _ => rfl) j P
    rw [heq, hpower] at hcount
    have hprod : 0 ≤ ρ ^ (-η) * ((2 : ℝ) ^ j) ^ d := by positivity
    exact hcount.trans (by nlinarith only [hprod])
  · have hhρ : h ≤ ρ := le_of_not_ge hρh
    have hcard := (population_bounds hρ hρ1 hP hsep hU hL).2
    have hp : ρ ^ (-d) ≤ h ^ (-d) :=
      Real.rpow_le_rpow_of_nonpos hh hhρ (by linarith)
    have hsplit : ρ ^ (-d - η) = ρ ^ (-η) * ρ ^ (-d) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    calc
      _ ≤ (P.card : ℝ) := Nat.cast_le.mpr card_image_le
      _ ≤ 100 * ρ ^ (-d - η) := hcard
      _ = (100 * ρ ^ (-η)) * ρ ^ (-d) := by rw [hsplit]; ring
      _ ≤ (100 * ρ ^ (-η)) * h ^ (-d) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by rw [hpower]

/-- An arbitrarily small extra source loss pays the absolute coefficient
in all binary point prefixes. The cutoff is independent of every block
length and every dimension. -/
theorem exists_lower_point_prefix_allowance {ψ : ℝ} (hψ : 0 < ψ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ ≤ 1 →
      ∀ η d : ℝ, η ≤ ψ / 2 → 0 ≤ d → ∀ P : Finset Plane,
      P.Nonempty →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
      Upper ρ η d P → Lower ρ η d P →
      ∀ j : ℕ, ((P.image (blockGrid 1 j)).card : ℝ) ≤
        ρ ^ (-ψ) * ((2 : ℝ) ^ j) ^ d := by
  obtain ⟨D, hD, hsmall⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < ψ / 2 by positivity) (by norm_num : (0 : ℝ) < 100)
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 η d hη hd P hP hsep hU hL j
  have hcost : 100 * ρ ^ (-η) ≤ ρ ^ (-ψ) := by
    calc
      _ = (100 * ρ ^ (ψ - η)) * ρ ^ (-ψ) := by
        rw [mul_assoc, ← Real.rpow_add hρ]
        congr 2
        ring
      _ ≤ (100 * ρ ^ (ψ / 2)) * ρ ^ (-ψ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)) (by norm_num)) (by positivity)
      _ ≤ 1 * ρ ^ (-ψ) := mul_le_mul_of_nonneg_right (hsmall ρ hρ hρD) (by positivity)
      _ = _ := one_mul _
  exact (lower_point_binary_prefix_bound hρ hρ1 hd P hP hsep hU hL j).trans
    (mul_le_mul_of_nonneg_right hcost (by positivity))

end Submission.Obl.br3_ren_wang
