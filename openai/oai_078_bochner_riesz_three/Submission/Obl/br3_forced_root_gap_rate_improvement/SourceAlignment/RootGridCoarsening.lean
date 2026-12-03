-- Adapted from this LOT tree, obligation o139, session x0595, commit 2109f78b175cba8dbe72a005a597dddcfcae3c94
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/RootGridCoarsening.lean
-- Earlier attributions are retained. Native o110 PacketSystem is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.SourceCaps
import Submission.Obl.br3_packet_preliminary_rate.ContribCover

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Obl.br3_packet_preliminary_rate

namespace Cut

/-- Center of one literal axis-parallel square. -/
noncomputable def rootGridMidpoint (w : ℝ) (k : ℤ × ℤ) : E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![w * ((k.1 : ℝ) + 1 / 2), w * ((k.2 : ℝ) + 1 / 2)]

@[simp] theorem rootGridMidpoint_zero (w : ℝ) (k : ℤ × ℤ) :
    rootGridMidpoint w k 0 = w * ((k.1 : ℝ) + 1 / 2) := by simp [rootGridMidpoint]

@[simp] theorem rootGridMidpoint_one (w : ℝ) (k : ℤ × ℤ) :
    rootGridMidpoint w k 1 = w * ((k.2 : ℝ) + 1 / 2) := by simp [rootGridMidpoint]

/-- A point of the square is within one mesh of its actual midpoint. -/
theorem norm_sub_rootGridMidpoint_le {w : ℝ} (hw : 0 < w) (v : E2) :
    ‖v - rootGridMidpoint w (cellIdx w v)‖ ≤ w := by
  have hcoord (x : ℝ) : |x - w * ((⌊x / w⌋ : ℝ) + 1 / 2)| ≤ w / 2 := by
    have h1 := Int.floor_le (x / w)
    have h2 := Int.lt_floor_add_one (x / w)
    have heq : w * (x / w) = x := mul_div_cancel₀ _ hw.ne'
    rw [abs_le]
    constructor <;> nlinarith
  have h := norm_le_abs_add_abs (v - rootGridMidpoint w (cellIdx w v))
  simp only [PiLp.sub_apply, rootGridMidpoint_zero, rootGridMidpoint_one, cellIdx] at h
  simp only [cellIdx]
  linarith [hcoord (v 0), hcoord (v 1)]

/-- The velocity and root-position isotropic grid key. -/
noncomputable def rootGridKey (w : ℝ) (v x : E2) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (cellIdx w v, cellIdx w x)

/-- A rounded root rectangle label: its real frame and four integer
coordinates, broad mesh one and narrow mesh w in each source column. -/
abbrev RootNormalLabel := (E2 →ₗᵢ[ℝ] E2) × (ℤ × ℤ) × (ℤ × ℤ)

noncomputable def rootNormalLabel (w : ℝ) (U : E2 →ₗᵢ[ℝ] E2)
    (key : (ℤ × ℤ) × (ℤ × ℤ)) : RootNormalLabel :=
  (U, (Tags.roundIdx 1 ((U (rootGridMidpoint w key.1)) 0),
      Tags.roundIdx w ((U (rootGridMidpoint w key.1)) 1)),
    (Tags.roundIdx 1 ((U (rootGridMidpoint w key.2)) 0),
      Tags.roundIdx w ((U (rootGridMidpoint w key.2)) 1)))

noncomputable def rootNormalVelocity (w : ℝ) (q : RootNormalLabel) : E2 :=
  Tags.shiftCenter q.1 0 (2 * (q.2.1.1 : ℝ)) (2 * w * (q.2.1.2 : ℝ))

noncomputable def rootNormalPosition (w : ℝ) (q : RootNormalLabel) : E2 :=
  Tags.shiftCenter q.1 0 (2 * (q.2.2.1 : ℝ)) (2 * w * (q.2.2.2 : ℝ))

/-- The rounded rectangle faithfully contains the ENTIRE source cell,
independently of the chosen endpoint orientation. -/
theorem root_cell_mem_normal_coarsening {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (U : E2 →ₗᵢ[ℝ] E2) (v x : E2) (key : (ℤ × ℤ) × (ℤ × ℤ))
    (hkey : rootGridKey w v x = key) :
    InRect U (rootNormalVelocity w (rootNormalLabel w U key)) 2 (2 * w) v ∧
      InRect U (rootNormalPosition w (rootNormalLabel w U key)) 2 (2 * w) x := by
  have hvkey : cellIdx w v = key.1 := congrArg Prod.fst hkey
  have hxkey : cellIdx w x = key.2 := congrArg Prod.snd hkey
  have hv := norm_sub_rootGridMidpoint_le hw v
  have hx := norm_sub_rootGridMidpoint_le hw x
  rw [hvkey] at hv
  rw [hxkey] at hx
  have point (y : E2) (k : ℤ × ℤ) (hnear : ‖y - rootGridMidpoint w k‖ ≤ w) :
      InRect U (Tags.shiftCenter U 0
        (2 * (Tags.roundIdx 1 ((U (rootGridMidpoint w k)) 0) : ℝ))
        (2 * w * (Tags.roundIdx w ((U (rootGridMidpoint w k)) 1) : ℝ))) 2 (2 * w) y := by
    have hcoord (j : Fin 2) : |(U y) j - (U (rootGridMidpoint w k)) j| ≤ w := by
      have h := abs_coord_le_norm (U (y - rootGridMidpoint w k)) j
      rw [U.norm_map, map_sub] at h
      exact h.trans hnear
    have hround0 := Tags.abs_sub_roundIdx_le zero_lt_one ((U (rootGridMidpoint w k)) 0)
    have hround1 := Tags.abs_sub_roundIdx_le hw ((U (rootGridMidpoint w k)) 1)
    unfold InRect
    rw [Tags.frame_sub_shiftCenter]
    simp only [map_sub, map_zero, PiLp.sub_apply, PiLp.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · have hh := abs_add_le ((U y) 0 - (U (rootGridMidpoint w k)) 0)
        ((U (rootGridMidpoint w k)) 0 - 2 * (Tags.roundIdx 1 ((U (rootGridMidpoint w k)) 0) : ℝ))
      simp only [mul_one] at hround0
      ring_nf at hh hround0 hround1 ⊢
      linarith [hcoord 0]
    · have hh := abs_add_le ((U y) 1 - (U (rootGridMidpoint w k)) 1)
        ((U (rootGridMidpoint w k)) 1 - 2 * w * (Tags.roundIdx w ((U (rootGridMidpoint w k)) 1) : ℝ))
      ring_nf at hh hround0 hround1 ⊢
      linarith [hcoord 1]
  exact ⟨point v key.1 hv, point x key.2 hx⟩

end Cut

end Submission.Obl.br3_forced_root_gap_rate_improvement
