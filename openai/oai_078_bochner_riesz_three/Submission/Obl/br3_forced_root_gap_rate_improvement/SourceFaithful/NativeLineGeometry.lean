-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/NativeLineGeometry.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.LineGridCoarsening
import Submission.Lib.BR3PacketAssembly.TimeBoxes

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Obl.br3_packet_preliminary_rate

namespace Cut

private theorem inRect_of_near (U : E2 →ₗᵢ[ℝ] E2) (z v y : E2) {B A E : ℝ}
    (hy : InRect U z B A y) (hnear : ‖v - y‖ ≤ E) :
    InRect U z (B + E) (A + E) v := by
  have hid : v - z = (v - y) + (y - z) := by module
  have hcoord (k : Fin 2) : |(U (v - y)) k| ≤ E := by
    have hh := abs_coord_le_norm (U (v - y)) k
    rw [U.norm_map] at hh
    exact hh.trans hnear
  unfold InRect
  rw [hid, map_add]
  constructor
  · have hh := abs_add_le ((U (v - y)) 0) ((U (y - z)) 0)
    change |(U (v - y)) 0 + (U (y - z)) 0| ≤ _
    linarith [hcoord 0, hy.1]
  · have hh := abs_add_le ((U (v - y)) 1) ((U (y - z)) 1)
    change |(U (v - y)) 1 + (U (y - z)) 1| ≤ _
    linarith [hcoord 1, hy.2]

end Cut

namespace PacketSystem

/-- The actual dyadic center correction costs half the natural time
width, including at the closed final time box. -/
theorem abs_boxCenter_sub_le_half_rpow {S : PacketSystem} (hε : 0 < S.ε)
    {O : Fin S.m} (htime : S.c O ∈ Set.Icc (0 : ℝ) 1) :
    |S.boxCenter (S.box (S.c O)) - S.c O| ≤ S.ε ^ S.t / 2 := by
  have hd := Submission.Lib.BR3PacketAssembly.TimeBoxes.dist_center_le S.nt htime
  have hw := Submission.Lib.BR3PacketAssembly.TimeBoxes.width_le hε S.t
  change |S.c O - S.boxCenter (S.box (S.c O))| ≤ (1 / 2 : ℝ) / 2 ^ S.nt at hd
  change 1 / (2 : ℝ) ^ S.nt ≤ S.ε ^ S.t at hw
  rw [abs_sub_comm] at hd
  have heq : (1 / 2 : ℝ) / 2 ^ S.nt = (1 / (2 : ℝ) ^ S.nt) / 2 := by ring
  rw [heq] at hd
  linarith

/-- Literal native compatibility and candidate proximity imply all four
coordinate bounds for the faithful two-scale line coarsening. Velocity
may vary over the entire coarse line-cell mesh. Its time-box transport
correction is exactly at the smaller position mesh. -/
theorem candidate_line_coarsening_rectangles {S : PacketSystem}
    (hε : 0 < S.ε) (hε1 : S.ε ≤ 1) {O : Fin S.m} {D : Aperture}
    (htime : S.c O ∈ Set.Icc (0 : ℝ) 1) (hcomp : S.Compat O D)
    {i : Fin S.n} {b a Cv Cx : ℝ} (hba : b ≤ a)
    (hb : b ≤ D.b) (ha : a ≤ D.a) (hCv : 0 ≤ Cv) (hCx : 0 ≤ Cx)
    (hV : ‖S.V i - S.W O‖ ≤ Cv * S.ε ^ a)
    (htransport : ‖S.Y O - S.X i - (S.c O - (1 / 2 : ℝ)) • S.V i‖ ≤
      Cx * (S.ε ^ (a + S.t) / 2)) :
    InRect D.U D.z ((Cx + Cv + 2) * S.ε ^ b) ((Cx + Cv + 2) * S.ε ^ a) (S.V i) ∧
      InRect D.U D.w ((Cx + Cv + 2) * (S.ε ^ (b + S.t) / 2))
        ((Cx + Cv + 2) * (S.ε ^ (a + S.t) / 2))
        (S.X i + (S.boxCenter D.k - (1 / 2 : ℝ)) • S.V i) := by
  have hAvBv : S.ε ^ a ≤ S.ε ^ b := Real.rpow_le_rpow_of_exponent_ge hε hε1 hba
  have hAxBx : S.ε ^ (a + S.t) / 2 ≤ S.ε ^ (b + S.t) / 2 := by
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith : b + S.t ≤ a + S.t)) (by norm_num)
  have hvb : S.ε ^ D.b ≤ S.ε ^ b := Real.rpow_le_rpow_of_exponent_ge hε hε1 hb
  have hva : S.ε ^ D.a ≤ S.ε ^ a := Real.rpow_le_rpow_of_exponent_ge hε hε1 ha
  have hxb : S.ε ^ (D.b + S.t) ≤ S.ε ^ (b + S.t) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have hxa : S.ε ^ (D.a + S.t) ≤ S.ε ^ (a + S.t) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have htime' : |S.boxCenter D.k - S.c O| ≤ S.ε ^ S.t / 2 := by
    rw [← hcomp.1]
    exact abs_boxCenter_sub_le_half_rpow hε htime
  have hcorr : ‖(S.boxCenter D.k - S.c O) • (S.V i - S.W O)‖ ≤
      Cv * (S.ε ^ (a + S.t) / 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (S.ε ^ S.t / 2) * (Cv * S.ε ^ a) :=
        mul_le_mul htime' hV (norm_nonneg _) (by positivity)
      _ = _ := by rw [Real.rpow_add hε]; ring
  let point := S.X i + (S.boxCenter D.k - (1 / 2 : ℝ)) • S.V i
  have hid : point - S.refPos O =
      -(S.Y O - S.X i - (S.c O - (1 / 2 : ℝ)) • S.V i) +
        (S.boxCenter D.k - S.c O) • (S.V i - S.W O) := by
    dsimp only [point, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.refPos]
    rw [hcomp.1]
    module
  have hpoint : ‖point - S.refPos O‖ ≤ (Cx + Cv) * (S.ε ^ (a + S.t) / 2) := by
    rw [hid]
    have hh := norm_add_le (-(S.Y O - S.X i - (S.c O - (1 / 2 : ℝ)) • S.V i))
      ((S.boxCenter D.k - S.c O) • (S.V i - S.W O))
    rw [norm_neg] at hh
    nlinarith
  have hvrect := Cut.inRect_of_near D.U D.z (S.V i) (S.W O) hcomp.2.1 hV
  have hxrect := Cut.inRect_of_near D.U D.w point (S.refPos O) hcomp.2.2 hpoint
  have hvscale := mul_le_mul_of_nonneg_left hAvBv hCv
  have hxscale := mul_le_mul_of_nonneg_left hAxBx (show 0 ≤ Cx + Cv by positivity)
  constructor
  · exact ⟨hvrect.1.trans (by nlinarith [Real.rpow_pos_of_pos hε b]),
      hvrect.2.trans (by nlinarith [Real.rpow_pos_of_pos hε a])⟩
  · exact ⟨hxrect.1.trans (by nlinarith), hxrect.2.trans (by nlinarith)⟩

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
