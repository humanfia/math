-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/LineGridCoarsening.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.RootCoarseningLists

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Obl.br3_packet_preliminary_rate

namespace Cut

/-- A translated source-line cell, with separate velocity and
transported-position meshes. Both offsets may depend on the time box. -/
noncomputable def lineGridKey (Av Ax : ℝ) (ov ox v x : E2) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (cellIdx Av (v - ov), cellIdx Ax (x - ox))

noncomputable def shiftedGridMidpoint (A : ℝ) (o : E2) (key : ℤ × ℤ) : E2 :=
  o + rootGridMidpoint A key

theorem norm_sub_shiftedGridMidpoint_le {A : ℝ} (hA : 0 < A) (o v : E2) :
    ‖v - shiftedGridMidpoint A o (cellIdx A (v - o))‖ ≤ A := by
  have hh := norm_sub_rootGridMidpoint_le hA (v - o)
  convert hh using 1 <;> congr 1 <;> simp only [shiftedGridMidpoint] <;> module

/-- The actual rounded line label. Its two columns may have different
broad and normal widths; its frame is kept literally. -/
noncomputable def lineNormalLabel (Bv Av Bx Ax : ℝ) (ov ox : E2)
    (U : E2 →ₗᵢ[ℝ] E2) (key : (ℤ × ℤ) × (ℤ × ℤ)) : RootNormalLabel :=
  (U, (Tags.roundIdx Bv ((U (shiftedGridMidpoint Av ov key.1)) 0),
      Tags.roundIdx Av ((U (shiftedGridMidpoint Av ov key.1)) 1)),
    (Tags.roundIdx Bx ((U (shiftedGridMidpoint Ax ox key.2)) 0),
      Tags.roundIdx Ax ((U (shiftedGridMidpoint Ax ox key.2)) 1)))

noncomputable def lineNormalVelocity (Bv Av : ℝ) (q : RootNormalLabel) : E2 :=
  Tags.shiftCenter q.1 0 (2 * Bv * (q.2.1.1 : ℝ)) (2 * Av * (q.2.1.2 : ℝ))

noncomputable def lineNormalPosition (Bx Ax : ℝ) (q : RootNormalLabel) : E2 :=
  Tags.shiftCenter q.1 0 (2 * Bx * (q.2.2.1 : ℝ)) (2 * Ax * (q.2.2.2 : ℝ))

private theorem shifted_cell_mem_rounded_rectangle {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (U : E2 →ₗᵢ[ℝ] E2) (o v : E2) :
    let m := shiftedGridMidpoint A o (cellIdx A (v - o))
    InRect U (Tags.shiftCenter U 0
      (2 * B * (Tags.roundIdx B ((U m) 0) : ℝ))
      (2 * A * (Tags.roundIdx A ((U m) 1) : ℝ))) (2 * B) (2 * A) v := by
  dsimp only
  let m := shiftedGridMidpoint A o (cellIdx A (v - o))
  have hnear : ‖v - m‖ ≤ A := norm_sub_shiftedGridMidpoint_le hA o v
  have hcoord (j : Fin 2) : |(U v) j - (U m) j| ≤ A := by
    have hh := abs_coord_le_norm (U (v - m)) j
    rw [U.norm_map, map_sub] at hh
    exact hh.trans hnear
  have hround0 := Tags.abs_sub_roundIdx_le (hA.trans_le hAB) ((U m) 0)
  have hround1 := Tags.abs_sub_roundIdx_le hA ((U m) 1)
  unfold InRect
  rw [Tags.frame_sub_shiftCenter]
  simp only [map_sub, map_zero, PiLp.sub_apply, PiLp.zero_apply, sub_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · have hh := abs_add_le ((U v) 0 - (U m) 0)
      ((U m) 0 - 2 * B * (Tags.roundIdx B ((U m) 0) : ℝ))
    ring_nf at hh hround0 ⊢
    linarith [hcoord 0]
  · have hh := abs_add_le ((U v) 1 - (U m) 1)
      ((U m) 1 - 2 * A * (Tags.roundIdx A ((U m) 1) : ℝ))
    ring_nf at hh hround1 ⊢
    linarith [hcoord 1]

/-- A single fixed doubling contains the ENTIRE translated isotropic
line cell, in both columns, for every orthonormal frame. The enlargement
depends only on the rounded label and the four fixed widths. -/
theorem line_cell_mem_normal_coarsening {Av Ax Bv Bx : ℝ}
    (hAv : 0 < Av) (hAx : 0 < Ax) (hAvBv : Av ≤ Bv) (hAxBx : Ax ≤ Bx)
    (U : E2 →ₗᵢ[ℝ] E2) (ov ox v x : E2) (key : (ℤ × ℤ) × (ℤ × ℤ))
    (hkey : lineGridKey Av Ax ov ox v x = key) :
    let q := lineNormalLabel Bv Av Bx Ax ov ox U key
    InRect U (lineNormalVelocity Bv Av q) (2 * Bv) (2 * Av) v ∧
      InRect U (lineNormalPosition Bx Ax q) (2 * Bx) (2 * Ax) x := by
  subst key
  exact ⟨shifted_cell_mem_rounded_rectangle hAv hAvBv U ov v,
    shifted_cell_mem_rounded_rectangle hAx hAxBx U ox x⟩

/-- Literal source-to-aperture proximity gives the integer prediction
error of a rounded midpoint coordinate. This works at either broad or
normal width, and is uniform in the translated grid offset. -/
theorem shifted_midpoint_roundIdx_difference_le {A B C : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) (hC : 0 ≤ C)
    (U : E2 →ₗᵢ[ℝ] E2) (o v z : E2) (k : Fin 2)
    (hstrip : |(U (v - z)) k| ≤ C * B) :
    |(Tags.roundIdx B ((U (shiftedGridMidpoint A o (cellIdx A (v - o)))) k) : ℝ) -
      Tags.roundIdx B ((U z) k)| ≤ C + 3 := by
  let m := shiftedGridMidpoint A o (cellIdx A (v - o))
  have hnear : ‖m - v‖ ≤ A := by
    rw [norm_sub_rev]
    exact norm_sub_shiftedGridMidpoint_le hA o v
  have hcoord : |(U m) k - (U v) k| ≤ A := by
    have hh := abs_coord_le_norm (U (m - v)) k
    rw [U.norm_map, map_sub] at hh
    exact hh.trans hnear
  have hstrip' : |(U v) k - (U z) k| ≤ C * B := by
    simpa only [map_sub, PiLp.sub_apply] using hstrip
  have hmid : |(U m) k - (U z) k| ≤ (C + 1) * B := by
    have hh := abs_add_le ((U m) k - (U v) k) ((U v) k - (U z) k)
    have heq : (U m) k - (U z) k = ((U m) k - (U v) k) + ((U v) k - (U z) k) := by ring
    rw [heq]
    nlinarith
  have hh := roundIdx_difference_le (hA.trans_le hAB) (show 0 ≤ C + 1 by linarith) hmid
  linarith

end Cut

end Submission.Obl.br3_forced_root_gap_rate_improvement
