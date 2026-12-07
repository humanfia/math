import Submission.Obl.br3_forced_root_gap_rate_improvement.NormalCopyIntersection

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Lib.BR3Transport

/-- A common upper width controls a rectangle's physical diameter. -/
theorem rectangle_norm_le {v z r : ℂ} {A B R : ℝ} (hr : ‖r‖ = 1)
    (hv : InRectangle v z r B A) (hB : B ≤ R) (hA : A ≤ R) : ‖v - z‖ ≤ 2 * R := by
  calc
    _ = ‖(v - z) * r‖ := by rw [norm_mul, hr, mul_one]
    _ ≤ |((v - z) * r).re| + |((v - z) * r).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ _ := by linarith [hv.1, hv.2]

/-- Actual endpoint compatibility bounds both columns at every coarser
isotropic depth, including after moving to the literal earlier anchor. -/
theorem physical_earlier_column_distances {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {r b : ℝ} (hrt : r ≤ S.t) {O : Fin S.m} {D : Aperture}
    (hD : S.Compat O D) (hAdm : S.Admissible D) (hb : b ≤ D.b) :
    ‖planeComplex (S.W O) - planeComplex D.z‖ ≤ 2 * S.ε ^ b ∧
    ‖planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O)) -
      (planeComplex D.w +
        (PacketSystem.earlierCenter S r (S.c O) - S.boxCenter D.k) • planeComplex D.z)‖ ≤
        6 * S.ε ^ (r + b) := by
  have hba : b ≤ D.a := hb.trans hAdm.2.1
  have hv := rectangle_norm_le (apertureFrame_norm D)
    ((apertureFrame_rectangle D _ _ _ _).mp hD.2.1)
    (Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le hb)
    (Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le hba)
  have hx := rectangle_norm_le (apertureFrame_norm D)
    ((apertureFrame_rectangle D _ _ _ _).mp hD.2.2)
    (Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le (show b + S.t ≤ D.b + S.t by linarith))
    (Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le (show b + S.t ≤ D.a + S.t by linarith))
  have hc := PacketSystem.fineCenter_sub_earlierCenter_le hS hrt O
  rw [hD.1, abs_sub_comm] at hc
  have hid : planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O)) -
      (planeComplex D.w +
        (PacketSystem.earlierCenter S r (S.c O) - S.boxCenter D.k) • planeComplex D.z) =
      (planeComplex (S.refPos O) - planeComplex D.w) +
        (PacketSystem.earlierCenter S r (S.c O) - S.boxCenter D.k) •
          (planeComplex (S.W O) - planeComplex D.z) := by
    unfold PacketSystem.earlierPosition Submission.Obl.br3_packet_preliminary_rate.PacketSystem.refPos
    rw [hD.1]
    simp only [map_add, map_smul, Complex.real_smul]
    push_cast
    ring
  refine ⟨hv, ?_⟩
  rw [hid]
  have hpow := Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le
    (show r + b ≤ b + S.t by linarith)
  have hεr : 0 < S.ε ^ r := Real.rpow_pos_of_pos hS.1 _
  calc
    _ ≤ ‖planeComplex (S.refPos O) - planeComplex D.w‖ +
      ‖(PacketSystem.earlierCenter S r (S.c O) - S.boxCenter D.k) •
        (planeComplex (S.W O) - planeComplex D.z)‖ := norm_add_le _ _
    _ = _ + |PacketSystem.earlierCenter S r (S.c O) - S.boxCenter D.k| *
        ‖planeComplex (S.W O) - planeComplex D.z‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 2 * S.ε ^ (r + b) + (2 * S.ε ^ r) * (2 * S.ε ^ b) :=
      add_le_add (hx.trans (mul_le_mul_of_nonneg_left hpow (by norm_num)))
        (mul_le_mul hc hv (norm_nonneg _) (by positivity))
    _ = _ := by rw [Real.rpow_add hS.1]; ring

/-- The normalized physical coarse midpoint lies in one fixed isotropic
ball at every coarser aperture depth. -/
theorem buffered_midpoint_column_distances
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    {T : Type*} {cT : T → ℝ} {VT YT : T → E2}
    {C r u b : ℝ} (hC : 1 ≤ C) (hrt : r ≤ S.t) (hbu : b ≤ u)
    {j : Fin 16} (M : BufferedMenu S cT VT YT C r u j)
    {O : Fin S.m} {D : Aperture} (hD : S.Compat O D) (hAdm : S.Admissible D)
    (hb : b ≤ D.b) :
    ‖gridVelocityMidpoint S.ε u j (M.bins (M.output O)) - apertureVelocityCenter C D‖ ≤ 3 * S.ε ^ b ∧
    ‖gridPositionMidpoint S.ε u j (M.bins (M.output O)) - aperturePositionCenter S C r D‖ ≤ 3 * S.ε ^ b := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hV : 0 < 64 * C := by positivity
  have h128 : 0 < 128 * C := by positivity
  have hεr : 0 < S.ε ^ r := Real.rpow_pos_of_pos hS.1 _
  have hP : 0 < 128 * C * S.ε ^ r := by positivity
  have hu := Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le hbu
  have hnear := gridMidpoint_near_columns hS.1 hC0 j (M.bins (M.output O))
    (planeComplex (S.W O))
    (planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O)))
    (M.output_bins O).symm
  have hd := physical_earlier_column_distances hS hrt hD hAdm hb
  have hsv : ‖(64 * C : ℝ)⁻¹ • planeComplex (S.W O) - apertureVelocityCenter C D‖ ≤ S.ε ^ b := by
    unfold apertureVelocityCenter
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hV]
    calc
      _ ≤ (64 * C : ℝ)⁻¹ * (2 * S.ε ^ b) :=
        mul_le_mul_of_nonneg_left hd.1 (inv_nonneg.mpr hV.le)
      _ = (2 / (64 * C)) * S.ε ^ b := by ring
      _ ≤ 1 * S.ε ^ b := mul_le_mul_of_nonneg_right ((div_le_one hV).mpr (by linarith))
        (Real.rpow_pos_of_pos hS.1 _).le
      _ = _ := one_mul _
  have hsp : ‖(128 * C * S.ε ^ r : ℝ)⁻¹ •
      planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O)) -
      aperturePositionCenter S C r D‖ ≤ S.ε ^ b := by
    have ht := M.time_of_compatible hS.1 hS.2.1 hrt hD
    have htime : PacketSystem.earlierCenter S r (S.c O) = apertureEarlierTime S r D := by
      rw [M.output_time] at ht
      exact ht
    unfold aperturePositionCenter
    rw [← htime, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hP]
    calc
      _ ≤ (128 * C * S.ε ^ r : ℝ)⁻¹ * (6 * S.ε ^ (r + b)) :=
        mul_le_mul_of_nonneg_left hd.2 (inv_nonneg.mpr hP.le)
      _ = (6 / (128 * C)) * S.ε ^ b := by rw [Real.rpow_add hS.1]; field_simp
      _ ≤ 1 * S.ε ^ b := mul_le_mul_of_nonneg_right ((div_le_one h128).mpr (by linarith))
        (Real.rpow_pos_of_pos hS.1 _).le
      _ = _ := one_mul _
  constructor
  · simpa only [dist_eq_norm] using (dist_triangle _ ((64 * C : ℝ)⁻¹ • planeComplex (S.W O)) _).trans
      (by simp only [dist_eq_norm]; linarith only [hnear.1, hsv, hu])
  · simpa only [dist_eq_norm] using (dist_triangle _ ((128 * C * S.ε ^ r : ℝ)⁻¹ •
      planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O))) _).trans
      (by simp only [dist_eq_norm]; linarith only [hnear.2, hsp, hu])

end Submission.Obl.br3_forced_root_gap_rate_improvement
