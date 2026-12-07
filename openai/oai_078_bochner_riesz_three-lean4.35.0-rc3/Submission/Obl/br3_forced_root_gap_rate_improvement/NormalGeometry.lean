import Submission.Obl.br3_forced_root_gap_rate_improvement.GridMidpoints
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalPacking
import Submission.Lib.BR3PacketCut.TwoColumnIntersection

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Lib.BR3Transport

/-- A unit complex representative of an actual real physical aperture frame. -/
noncomputable def apertureFrame (D : Aperture) : ℂ :=
  Classical.choose (exists_complex_rectangle_frame D.U)

theorem apertureFrame_norm (D : Aperture) : ‖apertureFrame D‖ = 1 :=
  (Classical.choose_spec (exists_complex_rectangle_frame D.U)).1

theorem apertureFrame_rectangle (D : Aperture) (v z : E2) (b a : ℝ) :
    InRect D.U z b a v ↔ InRectangle (planeComplex v) (planeComplex z) (apertureFrame D) b a :=
  (Classical.choose_spec (exists_complex_rectangle_frame D.U)).2 v z b a

/-- Moving an aperture to the actual earlier reference time loses only a
fixed factor in its normal strip width. -/
theorem physical_earlier_normal_strip {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {r : ℝ} (hrt : r ≤ S.t) {O : Fin S.m} {D : Aperture}
    (hD : S.Compat O D) :
    |((planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O)) -
      (planeComplex D.w +
        (PacketSystem.earlierCenter S r (S.c O) - S.boxCenter D.k) • planeComplex D.z)) *
      apertureFrame D).im| ≤ 3 * S.ε ^ (r + D.a) := by
  have hεr : 0 < S.ε ^ r := Real.rpow_pos_of_pos hS.1 _
  have hv := ((apertureFrame_rectangle D _ _ _ _).mp hD.2.1).2
  have hx := ((apertureFrame_rectangle D _ _ _ _).mp hD.2.2).2
  have hc := PacketSystem.fineCenter_sub_earlierCenter_le hS hrt O
  rw [hD.1] at hc
  rw [abs_sub_comm] at hc
  have hid : (planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O)) -
      (planeComplex D.w +
        (PacketSystem.earlierCenter S r (S.c O) - S.boxCenter D.k) • planeComplex D.z)) *
        apertureFrame D =
      (planeComplex (S.refPos O) - planeComplex D.w) * apertureFrame D +
        (PacketSystem.earlierCenter S r (S.c O) - S.boxCenter D.k) •
          ((planeComplex (S.W O) - planeComplex D.z) * apertureFrame D) := by
    unfold PacketSystem.earlierPosition Submission.Obl.br3_packet_preliminary_rate.PacketSystem.refPos
    rw [hD.1]
    simp only [map_add, map_smul, Complex.real_smul]
    push_cast
    ring
  rw [hid, Complex.add_im, Complex.smul_im, smul_eq_mul]
  have hpow : S.ε ^ (D.a + S.t) ≤ S.ε ^ (r + D.a) :=
    Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le (by linarith)
  calc
    _ ≤ |((planeComplex (S.refPos O) - planeComplex D.w) * apertureFrame D).im| +
      |(PacketSystem.earlierCenter S r (S.c O) - S.boxCenter D.k) *
        ((planeComplex (S.W O) - planeComplex D.z) * apertureFrame D).im| := abs_add_le _ _
    _ ≤ S.ε ^ (r + D.a) + (2 * S.ε ^ r) * S.ε ^ D.a :=
      add_le_add (hx.trans hpow) (by
        rw [abs_mul]
        exact mul_le_mul hc hv (abs_nonneg _) (by positivity))
    _ = _ := by rw [Real.rpow_add hS.1]; ring

end Submission.Obl.br3_forced_root_gap_rate_improvement

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Lib.BR3Transport

/-- The normal component changes by at most the physical displacement. -/
theorem normal_component_perturb {v v₀ z r : ℂ} (hr : ‖r‖ = 1) :
    |((v - z) * r).im| ≤ ‖v - v₀‖ + |((v₀ - z) * r).im| := by
  have hid : (v - z) * r = (v - v₀) * r + (v₀ - z) * r := by ring
  rw [hid, Complex.add_im]
  have hb := Complex.abs_im_le_norm ((v - v₀) * r)
  rw [norm_mul, hr, mul_one] at hb
  exact (abs_add_le _ _).trans (add_le_add hb le_rfl)

/-- Both normalized grid-midpoint columns inherit actual endpoint normal
strips at every common lower bound for their occupied narrow depth. -/
theorem buffered_midpoint_normal_strips
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    {T : Type*} {cT : T → ℝ} {VT YT : T → E2}
    {C r u a₀ : ℝ} (hC : 1 ≤ C) (hrt : r ≤ S.t) (hau : a₀ ≤ u)
    {j : Fin 16} (M : BufferedMenu S cT VT YT C r u j)
    {O : Fin S.m} {D : Aperture} (hD : S.Compat O D) (haD : a₀ ≤ D.a) :
    |((gridVelocityMidpoint S.ε u j (M.bins (M.output O)) -
        (64 * C : ℝ)⁻¹ • planeComplex D.z) * apertureFrame D).im| ≤ 3 * S.ε ^ a₀ ∧
    |((gridPositionMidpoint S.ε u j (M.bins (M.output O)) -
        (128 * C * S.ε ^ r : ℝ)⁻¹ • (planeComplex D.w +
          (M.time (M.output O) - S.boxCenter D.k) • planeComplex D.z)) *
        apertureFrame D).im| ≤ 3 * S.ε ^ a₀ := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hV : 0 < 64 * C := by positivity
  have hεr : 0 < S.ε ^ r := Real.rpow_pos_of_pos hS.1 _
  have h128 : 0 < 128 * C := by positivity
  have hP : 0 < 128 * C * S.ε ^ r := by positivity
  have ha := Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le haD
  have hu := Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le hau
  have hnear := gridMidpoint_near_columns hS.1 hC0 j (M.bins (M.output O))
    (planeComplex (S.W O))
    (planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O)))
    (M.output_bins O).symm
  have hv := ((apertureFrame_rectangle D _ _ _ _).mp hD.2.1).2
  have hx := physical_earlier_normal_strip hS hrt hD
  have hscaledV : |(((64 * C : ℝ)⁻¹ • planeComplex (S.W O) -
      (64 * C : ℝ)⁻¹ • planeComplex D.z) * apertureFrame D).im| ≤ S.ε ^ a₀ := by
    rw [← smul_sub, smul_mul_assoc, Complex.smul_im, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hV)]
    have hfac : (64 * C : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hV).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left (hv.trans ha) (inv_nonneg.mpr hV.le)).trans
      (by simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hfac (Real.rpow_pos_of_pos hS.1 a₀).le))
  have hscaledP : |(((128 * C * S.ε ^ r : ℝ)⁻¹ •
      planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O)) -
      (128 * C * S.ε ^ r : ℝ)⁻¹ • (planeComplex D.w +
        (M.time (M.output O) - S.boxCenter D.k) • planeComplex D.z)) * apertureFrame D).im| ≤
      S.ε ^ a₀ := by
    rw [M.output_time, ← smul_sub, smul_mul_assoc, Complex.smul_im, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hP)]
    have hfac : (3 : ℝ) / (128 * C) ≤ 1 := (div_le_one h128).mpr (by linarith)
    calc
      _ ≤ (128 * C * S.ε ^ r : ℝ)⁻¹ * (3 * S.ε ^ (r + D.a)) :=
        mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hP.le)
      _ = (3 / (128 * C)) * S.ε ^ D.a := by
        rw [Real.rpow_add hS.1]
        field_simp <;> ring
      _ ≤ 1 * S.ε ^ a₀ := mul_le_mul hfac ha (Real.rpow_pos_of_pos hS.1 _).le (by norm_num)
      _ = _ := one_mul _
  constructor
  · have hn := normal_component_perturb (v₀ := (64 * C : ℝ)⁻¹ • planeComplex (S.W O))
      (v := gridVelocityMidpoint S.ε u j (M.bins (M.output O)))
      (z := (64 * C : ℝ)⁻¹ • planeComplex D.z) (apertureFrame_norm D)
    nlinarith only [hn, hnear.1, hscaledV, hu]
  · have hn := normal_component_perturb
      (v₀ := (128 * C * S.ε ^ r : ℝ)⁻¹ •
        planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O)))
      (v := gridPositionMidpoint S.ε u j (M.bins (M.output O)))
      (z := (128 * C * S.ε ^ r : ℝ)⁻¹ • (planeComplex D.w +
        (M.time (M.output O) - S.boxCenter D.k) • planeComplex D.z)) (apertureFrame_norm D)
    nlinarith only [hn, hnear.2, hscaledP, hu]

end Submission.Obl.br3_forced_root_gap_rate_improvement
