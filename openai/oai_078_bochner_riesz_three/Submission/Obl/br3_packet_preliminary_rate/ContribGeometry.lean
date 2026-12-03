import Submission.Obl.br3_packet_preliminary_rate.Cells

/-! Root aperture geometry for the weighted contributor comparison. -/

namespace Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

variable {S : PacketSystem} {B : ClassBounds}

/-- The natural packet radius expressed in precision-depth coordinates. -/
theorem rhot_eq_rpow (hS : S.InClass B) : S.ρt = S.ε ^ ((S.HP - S.t) / 2) := by
  have hlam : 0 < S.lam := by linarith [hS.2.2.1]
  have hell : 0 < S.ℓ := Real.log_pos (one_lt_one_div hS.1 hS.2.1)
  have hHP : S.HP * S.ℓ = Real.log S.lam := by
    exact div_mul_cancel₀ _ hell.ne'
  have hlog : S.ℓ = -Real.log S.ε := by simp [ℓ]
  apply Real.log_injOn_pos (rhot_pos hS) (Real.rpow_pos_of_pos hS.1 _)
  rw [ρt, Real.log_mul (Real.rpow_pos_of_pos hlam _).ne'
    (Real.rpow_pos_of_pos hS.1 _).ne', Real.log_rpow hlam, Real.log_rpow hS.1,
    Real.log_rpow hS.1]
  rw [hlog] at hHP
  nlinarith

/-- Contributor and site centers in one coarse cell differ by at most a fixed number of
natural packet radii. -/
theorem contrib_norm_sub_le (hS : S.InClass B) {O : Fin S.m} {r : ℝ}
    {i : Fin S.n} (hi : i ∈ S.contrib r (S.coarse O)) :
    ‖S.V i - S.W O‖ ≤ (2 * r + 1) * S.ρt ∧
      ‖S.X i - S.rootPos O‖ ≤ (2 * r + 5) * S.ρt := by
  obtain ⟨hco, hv, hx⟩ := S.mem_contrib.mp hi
  have hW := nearCell_cellIdx S.ρt (S.W O)
  have hP := nearCell_cellIdx S.ρt (S.rootPos O)
  have hρ := rhot_pos hS
  constructor
  · calc
      ‖S.V i - S.W O‖ ≤ |(S.V i - S.W O) 0| + |(S.V i - S.W O) 1| :=
        norm_le_abs_add_abs _
      _ ≤ (r + 1 / 2) * S.ρt + (r + 1 / 2) * S.ρt :=
        add_le_add (NearCell.coord_sub_le hρ hv hW 0)
          (NearCell.coord_sub_le hρ hv hW 1)
      _ = (2 * r + 1) * S.ρt := by ring
  · calc
      ‖S.X i - S.rootPos O‖ ≤ |(S.X i - S.rootPos O) 0| + |(S.X i - S.rootPos O) 1| :=
        norm_le_abs_add_abs _
      _ ≤ (r + 2 + 1 / 2) * S.ρt + (r + 2 + 1 / 2) * S.ρt :=
        add_le_add (NearCell.coord_sub_le hρ hx hP 0)
          (NearCell.coord_sub_le hρ hx hP 1)
      _ = (2 * r + 5) * S.ρt := by ring

/-- The center transported to the root time is the box-center position plus the
remaining transport from that center. -/
theorem rootPos_eq_refPos_add {O : Fin S.m} {D : Aperture} (hcomp : S.Compat O D) :
    S.rootPos O = S.refPos O + ((1 : ℝ) / 2 - S.boxCenter D.k) • S.W O := by
  unfold rootPos refPos
  rw [hcomp.1]
  module

/-- Every potential contributor lies in a fixed enlargement of the root rectangles
of a compatible endpoint aperture. -/
theorem contrib_mem_enlarged_rect (hS : S.InClass B) (ht : 0 ≤ S.t)
    {O : Fin S.m} {D : Aperture} (hadm : S.Admissible D) (hcomp : S.Compat O D)
    {r : ℝ} (hr : 0 ≤ r) {i : Fin S.n} (hi : i ∈ S.contrib r (S.coarse O)) :
    (|(D.U (S.V i - D.z)) 0| ≤ (2 * r + 7) * S.ε ^ D.b ∧
      |(D.U (S.V i - D.z)) 1| ≤ (2 * r + 7) * S.ε ^ D.a) ∧
    (|(D.U (S.X i - (D.w + ((1 : ℝ) / 2 - S.boxCenter D.k) • D.z))) 0| ≤
        (2 * r + 7) * S.ε ^ D.b ∧
      |(D.U (S.X i - (D.w + ((1 : ℝ) / 2 - S.boxCenter D.k) • D.z))) 1| ≤
        (2 * r + 7) * S.ε ^ D.a) := by
  have hρ := rhot_pos hS
  have hρa : S.ρt ≤ S.ε ^ D.a := by
    rw [rhot_eq_rpow hS]
    exact Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le hadm.2.2
  have hab : S.ε ^ D.a ≤ S.ε ^ D.b :=
    Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le hadm.2.1
  have hρb := hρa.trans hab
  obtain ⟨hV, hX⟩ := contrib_norm_sub_le hS hi
  obtain ⟨hε, hε1, hlam1, hHlo, hHhi, htlo, htHP, hPhase, hcols, hseps, hη,
    hcolt, hsept, hψ⟩ := hS
  have hC : S.boxCenter D.k ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hcomp.1]
    exact TimeBoxes.center_mem S.nt (hψ O).1
  have hCabs : |(1 : ℝ) / 2 - S.boxCenter D.k| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [hC.1, hC.2]
  have hposid : S.X i - (D.w + ((1 : ℝ) / 2 - S.boxCenter D.k) • D.z) =
      (S.X i - S.rootPos O) + (S.refPos O - D.w) +
        ((1 : ℝ) / 2 - S.boxCenter D.k) • (S.W O - D.z) := by
    rw [rootPos_eq_refPos_add hcomp]
    module
  have coord (j : Fin 2) (d : ℝ) (hρd : S.ρt ≤ S.ε ^ d)
      (hv : |(D.U (S.W O - D.z)) j| ≤ S.ε ^ d)
      (hx : |(D.U (S.refPos O - D.w)) j| ≤ S.ε ^ (d + S.t)) :
      |(D.U (S.V i - D.z)) j| ≤ (2 * r + 7) * S.ε ^ d ∧
      |(D.U (S.X i - (D.w + ((1 : ℝ) / 2 - S.boxCenter D.k) • D.z))) j| ≤
        (2 * r + 7) * S.ε ^ d := by
    have hed : 0 < S.ε ^ d := Real.rpow_pos_of_pos hε d
    have hxd : S.ε ^ (d + S.t) ≤ S.ε ^ d :=
      Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by linarith)
    have hv' : |(D.U (S.V i - S.W O)) j| ≤ (2 * r + 1) * S.ε ^ d := by
      calc
        _ ≤ ‖D.U (S.V i - S.W O)‖ := abs_coord_le_norm _ j
        _ = ‖S.V i - S.W O‖ := D.U.norm_map _
        _ ≤ (2 * r + 1) * S.ρt := hV
        _ ≤ (2 * r + 1) * S.ε ^ d := mul_le_mul_of_nonneg_left hρd (by linarith)
    have hx' : |(D.U (S.X i - S.rootPos O)) j| ≤ (2 * r + 5) * S.ε ^ d := by
      calc
        _ ≤ ‖D.U (S.X i - S.rootPos O)‖ := abs_coord_le_norm _ j
        _ = ‖S.X i - S.rootPos O‖ := D.U.norm_map _
        _ ≤ (2 * r + 5) * S.ρt := hX
        _ ≤ (2 * r + 5) * S.ε ^ d := mul_le_mul_of_nonneg_left hρd (by linarith)
    constructor
    · have hid : S.V i - D.z = (S.V i - S.W O) + (S.W O - D.z) := by module
      rw [hid, map_add]
      calc
        _ ≤ |(D.U (S.V i - S.W O)) j| + |(D.U (S.W O - D.z)) j| := abs_add_le _ _
        _ ≤ (2 * r + 1) * S.ε ^ d + S.ε ^ d := add_le_add hv' hv
        _ ≤ (2 * r + 7) * S.ε ^ d := by nlinarith
    · rw [hposid, map_add, map_add, map_smul]
      calc
        _ ≤ |(D.U (S.X i - S.rootPos O)) j| + |(D.U (S.refPos O - D.w)) j| +
            |((1 : ℝ) / 2 - S.boxCenter D.k) * (D.U (S.W O - D.z)) j| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (2 * r + 5) * S.ε ^ d + S.ε ^ d + (1 / 2) * S.ε ^ d := by
          rw [abs_mul]
          exact add_le_add (add_le_add hx' (hx.trans hxd))
            (mul_le_mul hCabs hv (abs_nonneg _) (by norm_num))
        _ ≤ (2 * r + 7) * S.ε ^ d := by nlinarith
  have h0 := coord 0 D.b hρb hcomp.2.1.1 hcomp.2.2.1
  have h1 := coord 1 D.a hρa hcomp.2.1.2 hcomp.2.2.2
  exact ⟨⟨h0.1, h1.1⟩, h0.2, h1.2⟩

end PacketSystem

end Submission.Obl.br3_packet_preliminary_rate
