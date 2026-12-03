import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.Geometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.PhysicalNormalStrips

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open scoped Classical

/-- Equality in the literal offset grid bounds each physical coordinate,
independently of the size or choice of its offset. -/
theorem abs_coord_sub_of_grid_eq {width : ℝ} (hw : 0 < width) (j : Fin 16)
    (off : Fin 4 → ℝ) {x y : Fin 4 → ℝ}
    (hxy : gridLabel width j off x = gridLabel width j off y) (k : Fin 4) :
    |x k - y k| ≤ width := by
  have hx := abs_sub_gridCentre_le hw j off x k
  have hy := abs_sub_gridCentre_le hw j off y k
  rw [congrFun hxy k] at hx
  calc
    |x k - y k| ≤ |x k - (width * ((gridLabel width j off y k : ℝ) +
        (j : ℕ) / 16 + 1 / 2) - off k)| +
        |(width * ((gridLabel width j off y k : ℝ) + (j : ℕ) / 16 + 1 / 2) - off k) - y k| :=
      abs_sub_le _ _ _
    _ ≤ width / 2 + width / 2 := add_le_add hx ((abs_sub_comm _ _).trans_le hy)
    _ = width := by ring

/-- The coarse candidate cell already bounds both source columns against
the observed line referred to the root time. Position uses twice the mesh. -/
theorem source_proximity_of_same_cell (S : PacketSystem) {width : ℝ} (hw : 0 < width)
    (j : Fin 16) (off : Fin 4 → ℝ) {i : Fin S.n} {O : Fin S.m}
    (hcell : atomCell S width j off i = siteCell S width j off O) :
    ‖S.V i - S.W O‖ ≤ 2 * width ∧ ‖S.X i - rootRef S O‖ ≤ 4 * width := by
  have hc := abs_coord_sub_of_grid_eq hw j off hcell
  have hv0 := hc 0
  have hv1 := hc 1
  have hx0 := hc 2
  have hx1 := hc 3
  simp [coords4] at hv0 hv1 hx0 hx1
  have hV := Submission.Obl.br3_packet_preliminary_rate.norm_le_abs_add_abs (S.V i - S.W O)
  have hX := Submission.Obl.br3_packet_preliminary_rate.norm_le_abs_add_abs (S.X i - rootRef S O)
  simp only [PiLp.sub_apply] at hV hX
  rw [← sub_div, abs_div] at hx0 hx1
  norm_num at hx0 hx1
  constructor <;> linarith

/-- Original source normal strips for EVERY actual candidate follow from
its coarse cell and native endpoint compatibility. -/
theorem candidate_root_normal_strips
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B) (ht : 0 ≤ S.t)
    {C e : ℝ} (hC : 0 < C) (j : Fin 16) (off : Fin 4 → ℝ)
    {F : Finset (Fin S.n)} {Rc : ℝ} {O : Fin S.m} {i : Fin S.n} {D : Aperture}
    (hcomp : S.Compat O D) (ha : e ≤ D.a) (hscale : S.ρt ≤ S.ε ^ e)
    (hi : i ∈ candidates S (C * S.ρt) j off Rc F (query S (C * S.ρt) j off O)) :
    |(D.U (S.V i - D.z)) 1| ≤ (4 * C + 2) * S.ε ^ e ∧
      |(D.U (S.X i - (D.w + ((1 : ℝ) / 2 - S.boxCenter D.k) • D.z))) 1| ≤
        (4 * C + 2) * S.ε ^ e := by
  have hrho := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  obtain ⟨-, hcell, -⟩ := Finset.mem_filter.mp hi
  have hnear := source_proximity_of_same_cell S (mul_pos hC hrho) j off hcell
  have hV : ‖S.V i - S.W O‖ ≤ (4 * C) * S.ρt := by nlinarith [hnear.1]
  have hroot : rootRef S O = S.rootPos O := by
    unfold rootRef Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rootPos
    module
  have hX : ‖S.X i - S.rootPos O‖ ≤ (4 * C) * S.ρt := by
    rw [← hroot]
    exact hnear.2.trans_eq (by ring)
  exact PacketSystem.near_source_root_normal_strips hS ht hcomp (r := 4 * C) (by positivity) ha hscale hV hX

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
