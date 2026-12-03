/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/PairedCoordinateCodes.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.StripGridPredictions

namespace Submission.Lib.BR3OriginalMiddle

open Finset FiniteBlocks
open scoped Classical

abbrev PairedCoordinateCode := Fin 4 → ℤ

noncomputable def frameGroupCode {Ω : Type*} (ρ : ℝ) (X Y W Z : Ω → ℝ)
    (g : Fin 3) (P : Ω) : PairedCoordinateCode :=
  ![![bin ρ (X P), 0, 0, 0], ![0, bin ρ (Y P), bin ρ (W P), 0], ![0, 0, 0, bin ρ (Z P)]] g

noncomputable def pairedNormal {Ω : Type*} (u v : ℝ) (Y0 W0 : Ω → ℝ) (P : Ω) : ℝ :=
  stripNormal u v 0 0 (Y0 P) (W0 P)

noncomputable def pairedAlong {Ω : Type*} (u v : ℝ) (Y1 W1 : Ω → ℝ) (P : Ω) : ℝ :=
  stripAlong u v 0 0 (Y1 P) (W1 P)

noncomputable def pairedOldFrameCodes {Ω : Type*} (ρ : ℝ)
    (X Y0 W0 Z0 Y1 W1 Z1 : Ω → ℝ) (i : Fin 2) (g : Fin 3) (P : Ω) : PairedCoordinateCode :=
  ![frameGroupCode ρ X Y0 W0 Z0, frameGroupCode ρ X Y1 W1 Z1] i g P

noncomputable def pairedNewFrameCodes {Ω : Type*} (ρ u v : ℝ)
    (X Y0 W0 Z0 Y1 W1 Z1 : Ω → ℝ) (i : Fin 2) (g : Fin 3) (P : Ω) : PairedCoordinateCode :=
  ![![![bin ρ (X P), 0, 0, 0],
        ![bin ρ (Y0 P), bin ρ (W0 P), bin ρ (pairedNormal u v Y0 W0 P), 0],
        ![0, 0, 0, bin ρ (Z0 P)]],
    ![![bin ρ (X P), 0, 0, 0],
        ![bin ρ (pairedAlong u v Y1 W1 P), bin ρ (pairedNormal u v Y0 W0 P), 0, 0],
        ![0, 0, 0, bin ρ (Z1 P)]]] i g

noncomputable def pairedFrameCover (u v : ℝ) (i : Fin 2) (g : Fin 3)
    (a : PairedCoordinateCode) : Finset PairedCoordinateCode :=
  ![![{a}, (stripEnlargedCellCover u v (a 1, a 2)).image
        (fun b => ![b.1.1, b.1.2, b.2, 0]), {a}],
    ![{a}, (stripRotationCover u v (a 1, a 2)).image
        (fun b => ![b.1, b.2, 0, 0]), {a}]] i g

def pairedFrameCoverSize (i : Fin 2) (g : Fin 3) : ℕ := ![![1, 7, 1], ![1, 25, 1]] i g

theorem pairedFrameCoverSize_pos (i : Fin 2) (g : Fin 3) : 0 < pairedFrameCoverSize i g := by
  fin_cases i <;> fin_cases g <;> norm_num [pairedFrameCoverSize]

theorem pairedFrameCoverSize_prod (i : Fin 2) :
    (∏ g, (pairedFrameCoverSize i g : ℝ)) = ![(7 : ℝ), 25] i := by
  fin_cases i <;> norm_num [Fin.prod_univ_three, pairedFrameCoverSize]

/-- The only nontrivial prediction lists have seven or twenty-five
entries; the scalar groups are left unchanged. -/
theorem pairedFrameCover_card_le (u v : ℝ) (i : Fin 2) (g : Fin 3) (a : PairedCoordinateCode) :
    (pairedFrameCover u v i g a).card ≤ pairedFrameCoverSize i g := by
  fin_cases i <;> fin_cases g
  · change ({a} : Finset PairedCoordinateCode).card ≤ 1
    simp
  · change ((stripEnlargedCellCover u v (a 1, a 2)).image
      (fun b => (![b.1.1, b.1.2, b.2, 0] : PairedCoordinateCode))).card ≤ 7
    exact card_image_le.trans (by rw [stripEnlargedCellCover_card])
  · change ({a} : Finset PairedCoordinateCode).card ≤ 1
    simp
  · change ({a} : Finset PairedCoordinateCode).card ≤ 1
    simp
  · change ((stripRotationCover u v (a 1, a 2)).image
      (fun b => (![b.1, b.2, 0, 0] : PairedCoordinateCode))).card ≤ 25
    exact card_image_le.trans (by rw [stripRotationCover_card])
  · change ({a} : Finset PairedCoordinateCode).card ≤ 1
    simp

/-- The rotated normal is exactly invariant under a change of label
parallel to the chosen direction. -/
theorem paired_normal_eq {u v α y0 w0 y1 w1 X : ℝ}
    (hy : y1 = y0 + α * u * X) (hw : w1 = w0 + α * v * X) :
    stripNormal u v 0 0 y1 w1 = stripNormal u v 0 0 y0 w0 := by
  unfold stripNormal
  rw [hy, hw]
  ring

theorem paired_along_eq {u v α y0 w0 y1 w1 X : ℝ}
    (hunit : u ^ 2 + v ^ 2 = 1)
    (hy : y1 = y0 + α * u * X) (hw : w1 = w0 + α * v * X) :
    stripAlong u v 0 0 y1 w1 = u * y0 + v * w0 + α * X := by
  calc
    _ = u * y0 + v * w0 + α * (u ^ 2 + v ^ 2) * X := by
      unfold stripAlong
      rw [hy, hw]
      ring
    _ = _ := by rw [hunit]; ring

/-- Both new coordinate systems are finite bounded-list changes of
the ORIGINAL finest codes at their respective pinned labels. -/
theorem pairedFrameCodes_prediction {Ω : Type*} {ρ u v α : ℝ}
    (hρ : 0 < ρ) (hunit : u ^ 2 + v ^ 2 = 1)
    (X Y0 W0 Z0 Y1 W1 Z1 : Ω → ℝ)
    (hY : ∀ P, Y1 P = Y0 P + α * u * X P)
    (hW : ∀ P, W1 P = W0 P + α * v * X P)
    (i : Fin 2) (g : Fin 3) (P : Ω) :
    pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 i g P ∈
      pairedFrameCover u v i g (pairedOldFrameCodes ρ X Y0 W0 Z0 Y1 W1 Z1 i g P) := by
  fin_cases i <;> fin_cases g
  · change (![bin ρ (X P), 0, 0, 0] : PairedCoordinateCode) ∈ {![bin ρ (X P), 0, 0, 0]}
    exact mem_singleton_self _
  · change (![bin ρ (Y0 P), bin ρ (W0 P), bin ρ (pairedNormal u v Y0 W0 P), 0] : PairedCoordinateCode) ∈
      (stripEnlargedCellCover u v (bin ρ (Y0 P), bin ρ (W0 P))).image
        (fun b => ![b.1.1, b.1.2, b.2, 0])
    exact mem_image.mpr ⟨((bin ρ (Y0 P), bin ρ (W0 P)), bin ρ (pairedNormal u v Y0 W0 P)),
      strip_enlarged_cell_prediction hρ hunit (by simp only [pairedNormal, sub_self, abs_zero]; exact hρ.le), rfl⟩
  · change (![0, 0, 0, bin ρ (Z0 P)] : PairedCoordinateCode) ∈ {![0, 0, 0, bin ρ (Z0 P)]}
    exact mem_singleton_self _
  · change (![bin ρ (X P), 0, 0, 0] : PairedCoordinateCode) ∈ {![bin ρ (X P), 0, 0, 0]}
    exact mem_singleton_self _
  · change (![bin ρ (pairedAlong u v Y1 W1 P), bin ρ (pairedNormal u v Y0 W0 P), 0, 0] : PairedCoordinateCode) ∈
      (stripRotationCover u v (bin ρ (Y1 P), bin ρ (W1 P))).image (fun b => ![b.1, b.2, 0, 0])
    apply mem_image.mpr
    refine ⟨(bin ρ (pairedAlong u v Y1 W1 P), bin ρ (pairedNormal u v Y0 W0 P)), ?_, rfl⟩
    have hnormal := paired_normal_eq (hY P) (hW P)
    simpa only [pairedAlong, pairedNormal, hnormal] using strip_rotation_bin_prediction hρ hunit (Y1 P) (W1 P)
  · change (![0, 0, 0, bin ρ (Z1 P)] : PairedCoordinateCode) ∈ {![0, 0, 0, bin ρ (Z1 P)]}
    exact mem_singleton_self _

noncomputable def pairedCellOffset (ρ u v : ℝ) (a : PairedCoordinateCode) : ℝ :=
  u * (a 0 : ℝ) * ρ + v * (a 1 : ℝ) * ρ

/-- The first enlarged middle code predicts L by an affine X expression
up to two meshes, exactly as required by the conditional scalar cap. -/
theorem pairedAlong_offset_error {Ω : Type*} {ρ u v α : ℝ}
    (hρ : 0 < ρ) (hunit : u ^ 2 + v ^ 2 = 1)
    (X Y0 W0 Z0 Y1 W1 Z1 : Ω → ℝ)
    (hY : ∀ P, Y1 P = Y0 P + α * u * X P)
    (hW : ∀ P, W1 P = W0 P + α * v * X P) (P : Ω) :
    |pairedAlong u v Y1 W1 P -
      (pairedCellOffset ρ u v (pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 0 1 P) + α * X P)| ≤ 2 * ρ := by
  have halong := paired_along_eq hunit (hY P) (hW P)
  change |stripAlong u v 0 0 (Y1 P) (W1 P) -
    ((u * (bin ρ (Y0 P) : ℝ) * ρ + v * (bin ρ (W0 P) : ℝ) * ρ) + α * X P)| ≤ _
  rw [halong]
  have hu := (strip_unit_abs hunit).1
  have hv := (strip_unit_abs hunit).2
  calc
    _ = |u * (Y0 P - (bin ρ (Y0 P) : ℝ) * ρ) + v * (W0 P - (bin ρ (W0 P) : ℝ) * ρ)| := by congr 1; ring
    _ ≤ |u| * |Y0 P - (bin ρ (Y0 P) : ℝ) * ρ| + |v| * |W0 P - (bin ρ (W0 P) : ℝ) * ρ| := by
      simpa only [abs_mul] using abs_add_le
        (u * (Y0 P - (bin ρ (Y0 P) : ℝ) * ρ)) (v * (W0 P - (bin ρ (W0 P) : ℝ) * ρ))
    _ ≤ 1 * ρ + 1 * ρ := add_le_add
      (mul_le_mul hu (abs_sub_bin_le hρ _) (abs_nonneg _) zero_le_one)
      (mul_le_mul hv (abs_sub_bin_le hρ _) (abs_nonneg _) zero_le_one)
    _ = _ := by ring

end Submission.Lib.BR3OriginalMiddle
