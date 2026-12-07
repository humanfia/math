import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.SourceGeometry

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open scoped Classical
open Submission.Obl.br3_packet_preliminary_rate
open Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem

/-- The root-scale query cell locates the observed box-referred position.
This bound uses the actual floor cell, including its half-mesh centre. -/
theorem query_position_coord_le {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (O : Fin S.m) (k : Fin 2) :
    |S.refPos O k - cellCoord S.ρ0 (query S width j off O).2.2 k| ≤ S.ρ0 / 2 := by
  have hp := PacketSystem.rho0_pos hS
  have h1 := Int.floor_le (S.refPos O k / S.ρ0)
  have h2 := Int.lt_floor_add_one (S.refPos O k / S.ρ0)
  have hq : cellCoord S.ρ0 (query S width j off O).2.2 k =
      S.ρ0 * ((⌊S.refPos O k / S.ρ0⌋ : ℝ) + 1 / 2) := by
    unfold cellCoord query
    fin_cases k <;> simp
  rw [hq, abs_le]
  have he : S.ρ0 * (S.refPos O k / S.ρ0) = S.refPos O k := by field_simp
  constructor <;> nlinarith

/-- Every literal query candidate is close to the observed line, with
the sharp velocity scale retained separately from the position scale. -/
theorem candidate_line_proximity {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {width : ℝ} (hw : 0 < width) (j : Fin 16)
    (off : Fin 4 → ℝ) {Rc : ℝ} {F : Finset (Fin S.n)}
    {O : Fin S.m} {i : Fin S.n}
    (hi : i ∈ candidates S width j off Rc F (query S width j off O)) :
    ‖S.V i - S.W O‖ ≤ 2 * width ∧
      ‖S.Y O - S.X i - (S.c O - 1 / 2) • S.V i‖ ≤
        2 * Rc + S.ρ0 + 2 * width * (S.ρ0 / S.ρt) ^ 2 := by
  obtain ⟨_, hcell, hcoords⟩ := Finset.mem_filter.mp hi
  have hvel := (source_proximity_of_same_cell S hw j off hcell).1
  refine ⟨hvel, ?_⟩
  have hpos (k : Fin 2) :
      |(S.X i + (S.boxCenter (S.box (S.c O)) - 1 / 2) • S.V i - S.refPos O) k| ≤
        Rc + S.ρ0 / 2 := by
    have hsplit :
        (S.X i + (S.boxCenter (S.box (S.c O)) - 1 / 2) • S.V i - S.refPos O) k =
          ((S.X i + (S.boxCenter (query S width j off O).2.1 - 1 / 2) • S.V i) k -
            cellCoord S.ρ0 (query S width j off O).2.2 k) +
          (cellCoord S.ρ0 (query S width j off O).2.2 k - S.refPos O k) := by
      simp only [query, PiLp.sub_apply]
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (hcoords k)
      ((abs_sub_comm _ _).trans_le (query_position_coord_le hS width j off O k)))
  have hposNorm :
      ‖S.X i + (S.boxCenter (S.box (S.c O)) - 1 / 2) • S.V i - S.refPos O‖ ≤
        2 * Rc + S.ρ0 := by
    have hb := norm_le_abs_add_abs
      (S.X i + (S.boxCenter (S.box (S.c O)) - 1 / 2) • S.V i - S.refPos O)
    linarith [hpos 0, hpos 1]
  have htime : |S.boxCenter (S.box (S.c O)) - S.c O| ≤ (S.ρ0 / S.ρt) ^ 2 := by
    rw [abs_sub_comm]
    exact abs_sub_boxCenter_le hS (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).1
  have he : S.Y O - S.X i - (S.c O - 1 / 2) • S.V i =
      -(S.X i + (S.boxCenter (S.box (S.c O)) - 1 / 2) • S.V i - S.refPos O) +
        (S.boxCenter (S.box (S.c O)) - S.c O) • (S.V i - S.W O) := by
    unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.refPos
    module
  rw [he]
  calc
    _ ≤ ‖S.X i + (S.boxCenter (S.box (S.c O)) - 1 / 2) • S.V i - S.refPos O‖ +
        |S.boxCenter (S.box (S.c O)) - S.c O| * ‖S.V i - S.W O‖ := by
      exact (norm_add_le _ _).trans_eq (by rw [norm_neg, norm_smul, Real.norm_eq_abs])
    _ ≤ (2 * Rc + S.ρ0) + (S.ρ0 / S.ρt) ^ 2 * (2 * width) :=
      add_le_add hposNorm (mul_le_mul htime hvel (norm_nonneg _) (sq_nonneg _))
    _ = _ := by ring

/-- At the native coarse width, all candidates fit a fixed multiple of
the truncation radius. The constant also dominates their velocity error. -/
theorem candidate_native_proximity {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {R' T : ℝ} (hR' : 0 ≤ R') (hT : 1 ≤ T)
    (hρ : S.ρ0 ≤ S.ρt) (j : Fin 16) (off : Fin 4 → ℝ)
    {F : Finset (Fin S.n)} {O : Fin S.m} {i : Fin S.n}
    (hi : i ∈ candidates S (64 * (2 * R' + 1) * S.ρt) j off
      ((T + 2 * R' + 1) * S.ρ0) F
      (query S (64 * (2 * R' + 1) * S.ρt) j off O)) :
    ‖S.V i - S.W O‖ ≤ 256 * (2 * R' + 1) * S.ρt ∧
      ‖S.Y O - S.X i - (S.c O - 1 / 2) • S.V i‖ ≤
        256 * (2 * R' + 1) * T * S.ρ0 := by
  have hp := PacketSystem.rhot_pos hS
  have hp0 := PacketSystem.rho0_pos hS
  have hw : 0 < 64 * (2 * R' + 1) * S.ρt := by positivity
  obtain ⟨hv, hx⟩ := candidate_line_proximity hS hw j off hi
  have hrat : (S.ρ0 / S.ρt) ^ 2 * S.ρt ≤ S.ρ0 := by
    have he : (S.ρ0 / S.ρt) ^ 2 * S.ρt = S.ρ0 * (S.ρ0 / S.ρt) := by
      field_simp
    rw [he]
    exact (mul_le_mul_of_nonneg_left ((div_le_one hp).mpr hρ) hp0.le).trans_eq (mul_one _)
  have hs : 2 * (64 * (2 * R' + 1) * S.ρt) * (S.ρ0 / S.ρt) ^ 2 ≤
      128 * (2 * R' + 1) * S.ρ0 := by
    have hh := mul_le_mul_of_nonneg_left hrat
      (show 0 ≤ 128 * (2 * R' + 1) by positivity)
    nlinarith only [hh]
  have hcoef : 2 * T + 4 * R' + 3 + 128 * (2 * R' + 1) ≤
      256 * (2 * R' + 1) * T := by
    nlinarith [mul_nonneg hR' (sub_nonneg.mpr hT)]
  constructor
  · exact hv.trans (by nlinarith)
  · calc
      _ ≤ (2 * T + 4 * R' + 3 + 128 * (2 * R' + 1)) * S.ρ0 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hp0.le

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
