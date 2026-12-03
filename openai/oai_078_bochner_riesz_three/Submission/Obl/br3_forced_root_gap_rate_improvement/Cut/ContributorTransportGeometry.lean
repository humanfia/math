-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/ContributorTransportGeometry.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PacketCoherence
import Submission.Obl.br3_packet_preliminary_rate.ContribGeometry

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- Literal coarse-cell contributors follow the affine trajectory at the
actual box center, to the displayed natural-scale error. This is a statement
about the original source positions and velocities, not analysis masses. -/
theorem contrib_transport_distance_le {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {O : Fin S.m} {D : Aperture} (hcomp : S.Compat O D)
    {r : ℝ} (hr : 0 ≤ r) {i : Fin S.n} (hi : i ∈ S.contrib r (S.coarse O)) :
    ‖S.X i + (S.boxCenter D.k - (1 / 2 : ℝ)) • S.V i - S.refPos O‖ ≤
      (3 * r + 7) * S.ρt := by
  obtain ⟨hV, hX⟩ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.contrib_norm_sub_le hS hi
  have hC : S.boxCenter D.k ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hcomp.1]
    exact Submission.Obl.br3_packet_preliminary_rate.TimeBoxes.center_mem S.nt
      (inClass_siteWindow hS O).1
  have hCabs : |S.boxCenter D.k - (1 / 2 : ℝ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [hC.1], by linarith [hC.2]⟩
  have hid : S.X i + (S.boxCenter D.k - (1 / 2 : ℝ)) • S.V i - S.refPos O =
      (S.X i - S.rootPos O) + (S.boxCenter D.k - (1 / 2 : ℝ)) • (S.V i - S.W O) := by
    rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rootPos_eq_refPos_add hcomp]
    module
  rw [hid]
  calc
    _ ≤ ‖S.X i - S.rootPos O‖ +
        ‖(S.boxCenter D.k - (1 / 2 : ℝ)) • (S.V i - S.W O)‖ := norm_add_le _ _
    _ ≤ (2 * r + 5) * S.ρt + (1 / 2 : ℝ) * ((2 * r + 1) * S.ρt) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hX (mul_le_mul hCabs hV (norm_nonneg _) (by norm_num))
    _ ≤ _ := by nlinarith [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS]

/-- A strict uncertainty margin makes the actual contributors faithful
to doubled endpoint rectangles. No enlargement of the depth exponents or
regularity of a site-dependent window is used in this geometric step. -/
theorem contrib_mem_doubled_transport_rect {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) (ht : 0 ≤ S.t) {O : Fin S.m} {D : Aperture}
    (hadm : S.Admissible D) (hcomp : S.Compat O D)
    {r : ℝ} (hr : 0 ≤ r) {i : Fin S.n} (hi : i ∈ S.contrib r (S.coarse O))
    (hscale : (3 * r + 7) * S.ρt ≤ S.ε ^ (D.a + S.t)) :
    InRect D.U D.z (2 * S.ε ^ D.b) (2 * S.ε ^ D.a) (S.V i) ∧
      InRect D.U D.w (2 * S.ε ^ (D.b + S.t)) (2 * S.ε ^ (D.a + S.t))
        (S.X i + (S.boxCenter D.k - (1 / 2 : ℝ)) • S.V i) := by
  obtain ⟨hV, -⟩ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.contrib_norm_sub_le hS hi
  have hP := contrib_transport_distance_le hS hcomp hr hi
  have hVscale : (2 * r + 1) * S.ρt ≤ S.ε ^ (D.a + S.t) := by
    apply le_trans _ hscale
    exact mul_le_mul_of_nonneg_right (by linarith)
      (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS).le
  have hba : S.ε ^ (D.a + S.t) ≤ S.ε ^ (D.b + S.t) :=
    Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le (by linarith [hadm.2.1])
  have haa : S.ε ^ (D.a + S.t) ≤ S.ε ^ D.a :=
    Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le (by linarith)
  have hab : S.ε ^ D.a ≤ S.ε ^ D.b :=
    Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le hadm.2.1
  have velocity (j : Fin 2) (d : ℝ) (hd : S.ε ^ (D.a + S.t) ≤ S.ε ^ d)
      (hW : |(D.U (S.W O - D.z)) j| ≤ S.ε ^ d) :
      |(D.U (S.V i - D.z)) j| ≤ 2 * S.ε ^ d := by
    have hid : S.V i - D.z = (S.V i - S.W O) + (S.W O - D.z) := by module
    rw [hid, map_add]
    calc
      _ ≤ |(D.U (S.V i - S.W O)) j| + |(D.U (S.W O - D.z)) j| := abs_add_le _ _
      _ ≤ ‖D.U (S.V i - S.W O)‖ + S.ε ^ d :=
        add_le_add (abs_coord_le_norm _ j) hW
      _ = ‖S.V i - S.W O‖ + S.ε ^ d := by rw [D.U.norm_map]
      _ ≤ 2 * S.ε ^ d := by linarith [hV.trans (hVscale.trans hd)]
  have position (j : Fin 2) (d : ℝ)
      (hd : S.ε ^ (D.a + S.t) ≤ S.ε ^ (d + S.t))
      (hY : |(D.U (S.refPos O - D.w)) j| ≤ S.ε ^ (d + S.t)) :
      |(D.U (S.X i + (S.boxCenter D.k - (1 / 2 : ℝ)) • S.V i - D.w)) j| ≤
        2 * S.ε ^ (d + S.t) := by
    have hid : S.X i + (S.boxCenter D.k - (1 / 2 : ℝ)) • S.V i - D.w =
        (S.X i + (S.boxCenter D.k - (1 / 2 : ℝ)) • S.V i - S.refPos O) +
          (S.refPos O - D.w) := by module
    rw [hid, map_add]
    calc
      _ ≤ |(D.U (S.X i + (S.boxCenter D.k - (1 / 2 : ℝ)) • S.V i - S.refPos O)) j| +
        |(D.U (S.refPos O - D.w)) j| := abs_add_le _ _
      _ ≤ ‖D.U (S.X i + (S.boxCenter D.k - (1 / 2 : ℝ)) • S.V i - S.refPos O)‖ +
        S.ε ^ (d + S.t) := add_le_add (abs_coord_le_norm _ j) hY
      _ = ‖S.X i + (S.boxCenter D.k - (1 / 2 : ℝ)) • S.V i - S.refPos O‖ +
        S.ε ^ (d + S.t) := by rw [D.U.norm_map]
      _ ≤ _ := by linarith [hP.trans (hscale.trans hd)]
  exact ⟨⟨velocity 0 D.b (haa.trans hab) hcomp.2.1.1,
      velocity 1 D.a haa hcomp.2.1.2⟩,
    position 0 D.b hba hcomp.2.2.1, position 1 D.a le_rfl hcomp.2.2.2⟩

/-- Choose a polynomial contributor enlargement below a fixed uncertainty
margin. One precision threshold makes the literal enlarged contributors
faithful, uniformly over all systems, apertures and stochastic laws. -/
theorem exists_contributor_transport_precision (B : ClassBounds) (hR : 0 ≤ B.R)
    {δ μ : ℝ} (hδ : 0 < δ) (hδμ : δ < μ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ a : ℝ, a + S.t + μ ≤ (S.HP - S.t) / 2 →
        (3 * (S.ε ^ (-δ) + 2 * B.R + 2) + 7) * S.ρt ≤ S.ε ^ (a + S.t) := by
  let C := 6 * B.R + 16
  let p := μ - δ
  have hp : 0 < p := by dsimp [p]; linarith
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨Real.exp ((-Real.log C) / p), Real.exp_pos _, ?_⟩
  intro S hS hε a ha
  let T := S.ε ^ (-δ)
  have hT : 1 ≤ T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hS.1 hS.2.1.le
    (by linarith)
  have hconstant : 3 * (T + 2 * B.R + 2) + 7 ≤ C * T := by
    have hh := mul_nonneg (show 0 ≤ 6 * B.R + 13 by linarith) (sub_nonneg.mpr hT)
    dsimp [C]
    nlinarith
  have hlog := Real.log_lt_log hS.1 hε
  rw [Real.log_exp] at hlog
  have hlog' := (lt_div_iff₀ hp).mp hlog
  have hcost : C * S.ε ^ p ≤ 1 := by
    apply (Real.log_le_log_iff (mul_pos hC (Real.rpow_pos_of_pos hS.1 _)) zero_lt_one).mp
    rw [Real.log_one, Real.log_mul hC.ne' (Real.rpow_pos_of_pos hS.1 _).ne',
      Real.log_rpow hS.1]
    nlinarith
  have hρ : S.ρt ≤ S.ε ^ (a + S.t + μ) := by
    rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_eq_rpow hS]
    exact Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le ha
  have hpow : T * S.ε ^ (a + S.t + μ) = S.ε ^ p * S.ε ^ (a + S.t) := by
    dsimp [T]
    rw [← Real.rpow_add hS.1, ← Real.rpow_add hS.1]
    congr 1
    dsimp [p]
    ring
  calc
    _ ≤ (C * T) * S.ρt := mul_le_mul_of_nonneg_right hconstant
      (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS).le
    _ = C * (T * S.ρt) := by ring
    _ ≤ C * (T * S.ε ^ (a + S.t + μ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ (by positivity)) hC.le
    _ = (C * S.ε ^ p) * S.ε ^ (a + S.t) := by rw [hpow]; ring
    _ ≤ S.ε ^ (a + S.t) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcost
        (Real.rpow_pos_of_pos hS.1 _).le

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
