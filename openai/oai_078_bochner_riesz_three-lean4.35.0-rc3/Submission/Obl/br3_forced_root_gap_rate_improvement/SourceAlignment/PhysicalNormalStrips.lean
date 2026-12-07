-- Adapted from this LOT tree, obligation o139, session x0595, commit 2109f78b175cba8dbe72a005a597dddcfcae3c94
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/PhysicalNormalStrips.lean
-- Native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.TransverseEntropy
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PacketCoherence
import Submission.Obl.br3_packet_preliminary_rate.ContribGeometry

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- Buffered velocity and root-position proximity place the ORIGINAL
source atom in the normal strips of an actual compatible endpoint aperture.
The centers are the literal root-referred aperture centers; no physical
root-coherence or classical-law premise is supplied. -/
theorem near_source_root_normal_strips {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) (ht : 0 ≤ S.t) {O : Fin S.m} {D : Aperture}
    (hcomp : S.Compat O D) {i : Fin S.n} {r e : ℝ} (hr : 0 ≤ r)
    (ha : e ≤ D.a) (hscale : S.ρt ≤ S.ε ^ e)
    (hV : ‖S.V i - S.W O‖ ≤ r * S.ρt)
    (hX : ‖S.X i - S.rootPos O‖ ≤ r * S.ρt) :
    |(D.U (S.V i - D.z)) 1| ≤ (r + 2) * S.ε ^ e ∧
      |(D.U (S.X i - (D.w + ((1 : ℝ) / 2 - S.boxCenter D.k) • D.z))) 1| ≤
        (r + 2) * S.ε ^ e := by
  have ha' : S.ε ^ D.a ≤ S.ε ^ e :=
    Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le ha
  have hat : S.ε ^ (D.a + S.t) ≤ S.ε ^ e :=
    Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le (by linarith)
  have hV' : ‖S.V i - S.W O‖ ≤ r * S.ε ^ e :=
    hV.trans (mul_le_mul_of_nonneg_left hscale hr)
  have hX' : ‖S.X i - S.rootPos O‖ ≤ r * S.ε ^ e :=
    hX.trans (mul_le_mul_of_nonneg_left hscale hr)
  have hC : S.boxCenter D.k ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hcomp.1]
    exact Submission.Obl.br3_packet_preliminary_rate.TimeBoxes.center_mem S.nt
      (inClass_siteWindow hS O).1
  have hCabs : |(1 : ℝ) / 2 - S.boxCenter D.k| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [hC.2], by linarith [hC.1]⟩
  have hVcoord : |(D.U (S.V i - S.W O)) 1| ≤ r * S.ε ^ e := by
    have hh := abs_coord_le_norm (D.U (S.V i - S.W O)) 1
    rw [D.U.norm_map] at hh
    exact hh.trans hV'
  have hXcoord : |(D.U (S.X i - S.rootPos O)) 1| ≤ r * S.ε ^ e := by
    have hh := abs_coord_le_norm (D.U (S.X i - S.rootPos O)) 1
    rw [D.U.norm_map] at hh
    exact hh.trans hX'
  constructor
  · have hid : S.V i - D.z = (S.V i - S.W O) + (S.W O - D.z) := by module
    rw [hid, map_add]
    have hh := abs_add_le (D.U (S.V i - S.W O) 1) (D.U (S.W O - D.z) 1)
    have hD := hcomp.2.1.2.trans ha'
    change |D.U (S.V i - S.W O) 1 + D.U (S.W O - D.z) 1| ≤ _
    nlinarith [Real.rpow_pos_of_pos hS.1 e]
  · have hroot := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rootPos_eq_refPos_add hcomp
    have hid : S.X i - (D.w + ((1 : ℝ) / 2 - S.boxCenter D.k) • D.z) =
        (S.X i - S.rootPos O) + (S.refPos O - D.w) +
          ((1 : ℝ) / 2 - S.boxCenter D.k) • (S.W O - D.z) := by
      rw [hroot]
      module
    rw [hid, map_add, map_add, map_smul]
    change |(D.U (S.X i - S.rootPos O) 1 + D.U (S.refPos O - D.w) 1) +
        ((1 : ℝ) / 2 - S.boxCenter D.k) * D.U (S.W O - D.z) 1| ≤ _
    have hDpos := hcomp.2.2.2.trans hat
    have hDvel := hcomp.2.1.2.trans ha'
    have hshear : |((1 : ℝ) / 2 - S.boxCenter D.k) * D.U (S.W O - D.z) 1| ≤
        (1 / 2 : ℝ) * S.ε ^ e := by
      rw [abs_mul]
      exact mul_le_mul hCabs hDvel (abs_nonneg _) (by norm_num)
    have hh₁ := abs_add_le (D.U (S.X i - S.rootPos O) 1) (D.U (S.refPos O - D.w) 1)
    have hh₂ := abs_add_le
      (D.U (S.X i - S.rootPos O) 1 + D.U (S.refPos O - D.w) 1)
      (((1 : ℝ) / 2 - S.boxCenter D.k) * D.U (S.W O - D.z) 1)
    nlinarith [Real.rpow_pos_of_pos hS.1 e]

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
