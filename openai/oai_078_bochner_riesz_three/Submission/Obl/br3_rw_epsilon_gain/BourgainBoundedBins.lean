-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/BourgainBoundedBins.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.BourgainLineChart
import Submission.Obl.br3_rw_local_strip_abc_exclusion.Bins

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Lib.BR3Incidence
open scoped Classical

/-- At the fixed fine mesh needed for the window's original line separation,
a normalized projection occupies at most `9283` times the original height
code bins. The estimate uses the accepted arbitrary-error bin comparison. -/
theorem bounded_line_projection_bins {ι : Type*} (F : Finset ι) (p : ι → Plane)
    (u : ι → ℝ) (y : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hclose : ∀ j ∈ F, |p j 0 * y + p j 1 - u j| ≤ δ) :
    ((F.image (fun j => ⌊(lineBox (p j) 1 - columnBox y * lineBox (p j) 0) /
      (δ / 37120)⌋)).card : ℝ) ≤ 9283 * (F.image (fun j => ⌊u j / δ⌋)).card := by
  classical
  let μ := δ / 37120
  let f (j : ι) := (lineBox (p j) 1 - columnBox y * lineBox (p j) 0) / μ
  let g (j : ι) : ℝ := 2320 * (⌊u j / δ⌋ : ℤ)
  let c := (1 / 2 - (y + 4) / 16) / μ
  have hfg : ∀ j ∈ F, |f j - (g j + c)| ≤ 4640 := by
    intro j hj
    have hdiv : |(p j 0 * y + p j 1) / δ - u j / δ| ≤ 1 := by
      rw [← sub_div, abs_div, abs_of_pos hδ]
      exact (div_le_iff₀ hδ).mpr (by simpa using hclose j hj)
    have hfrac : |u j / δ - (⌊u j / δ⌋ : ℤ)| ≤ 1 := by
      have hlo := Int.floor_le (u j / δ)
      have hhi := Int.lt_floor_add_one (u j / δ)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hnorm : |(p j 0 * y + p j 1) / δ - (⌊u j / δ⌋ : ℤ)| ≤ 2 :=
      (abs_sub_le _ _ _).trans (by linarith)
    have heq : f j - (g j + c) =
        2320 * ((p j 0 * y + p j 1) / δ - (⌊u j / δ⌋ : ℤ)) := by
      dsimp [f, g, c, μ]
      rw [lineBox_projection]
      dsimp [lineCodeBox]
      field_simp
      ring
    rw [heq, abs_mul]
    norm_num
    linarith
  have hc := Submission.Obl.br3_rw_local_strip_abc_exclusion.card_image_floor_le_of_close
    F f g c 4640 hfg
  norm_num only [Nat.ceil_ofNat, Nat.cast_ofNat, mul_one, add_zero] at hc
  have himage : F.image (fun j => ⌊g j⌋) =
      (F.image (fun j => ⌊u j / δ⌋)).image (fun n : ℤ => ⌊2320 * (n : ℝ)⌋) := by
    simp only [Finset.image_image, Function.comp_def, g]
  rw [himage] at hc
  have hb : (((F.image (fun j => ⌊u j / δ⌋)).image
      (fun n : ℤ => ⌊2320 * (n : ℝ)⌋)).card : ℝ) ≤
      (F.image (fun j => ⌊u j / δ⌋)).card := by exact_mod_cast Finset.card_image_le
  have hh := hc.trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 9283))
  exact hh

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
