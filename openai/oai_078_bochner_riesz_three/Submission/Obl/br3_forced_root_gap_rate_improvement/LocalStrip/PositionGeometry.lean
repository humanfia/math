import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.FineStrips
import Submission.Obl.br3_forced_root_gap_rate_improvement.GridGeometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.NormalGeometry
import Submission.Obl.br3_packet_preliminary_rate.ContribGeometry

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

/-- Projective sine is symmetric for unit complex frames. -/
theorem normal_angle_symm {n r : ℂ} (hn : ‖n‖ = 1) (hr : ‖r‖ = 1) :
    |(n / r).im| = |(r / n).im| := by
  have hn2 : Complex.normSq n = 1 := by rw [Complex.normSq_eq_norm_sq, hn]; norm_num
  have hr2 : Complex.normSq r = 1 := by rw [Complex.normSq_eq_norm_sq, hr]; norm_num
  simp only [Complex.div_im, hn2, hr2, div_one]
  rw [show n.im * r.re - n.re * r.im = -(r.im * n.re - r.re * n.im) by ring, abs_neg]

/-- A narrow component in one unit frame controls the component in a
nearby unit frame, with angle error multiplied only by the residual vector.
This is the difference form of the coarse-center projection used in
local LOT o060 x0568 Direct/IncomingNormalLists.lean (post19:24Z). -/
theorem normal_component_in_near_frame {n r v : ℂ} (hn : ‖n‖ = 1) (hr : ‖r‖ = 1)
    {θ : ℝ} (hangle : |(n / r).im| ≤ θ) :
    |(v * n).im| ≤ ‖v‖ * θ + |(v * r).im| := by
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; norm_num)
  have hratio : ‖n / r‖ = 1 := by rw [norm_div, hn, hr]; norm_num
  have hre := (Complex.abs_re_le_norm (n / r)).trans_eq hratio
  have hvr : |(v * r).re| ≤ ‖v‖ := by
    simpa only [norm_mul, hr, mul_one] using Complex.abs_re_le_norm (v * r)
  have hid : (v * r) * (n / r) = v * n := by field_simp
  rw [← hid, Complex.mul_im]
  calc
    _ ≤ |(v * r).re * (n / r).im| + |(v * r).im * (n / r).re| := abs_add_le _ _
    _ = |(v * r).re| * |(n / r).im| + |(v * r).im| * |(n / r).re| := by rw [abs_mul, abs_mul]
    _ ≤ ‖v‖ * θ + |(v * r).im| * 1 := add_le_add
      (mul_le_mul hvr hangle (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hre (abs_nonneg _))
    _ = _ := by ring

/-- The literal candidate query records both unrotated root-scale position
cells. Equal queries therefore have physical position diameter at most2rho0,
independently of the tangent width of an endpoint aperture. -/
theorem refPos_dist_of_query_eq {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ) {O O' : Fin S.m}
    (hq : query S width j off O = query S width j off O') :
    ‖S.refPos O - S.refPos O'‖ ≤ 2 * S.ρ0 := by
  have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have h0 := congrArg (fun q : Query => q.2.2.1) hq
  have h1 := congrArg (fun q : Query => q.2.2.2) hq
  have hh0 := abs_sub_le_of_shifted_floor_eq (a := S.refPos O 0) (b := S.refPos O' 0) (shift := 0) hρ
    (by simpa only [query, sub_zero] using h0)
  have hh1 := abs_sub_le_of_shifted_floor_eq (a := S.refPos O 1) (b := S.refPos O' 1) (shift := 0) hρ
    (by simpa only [query, sub_zero] using h1)
  have hh := Submission.Obl.br3_packet_preliminary_rate.norm_le_abs_add_abs
    (S.refPos O - S.refPos O')
  simp only [PiLp.sub_apply] at hh
  linarith

/-- Two sites in one literal query, compatible with the same endpoint
aperture, have small normal-position diameter in the predicted frame.
The broad side of the aperture does not enter: its rotation error is
charged only against the query's actual root-scale diameter. -/
theorem fine_strip_projection_diameter {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {h η Cp : ℝ} (hh : 0 ≤ h) (hη : 0 ≤ η) (hCp : 0 ≤ Cp)
    (ht : S.t = 2 * h) (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    {O O' : Fin S.m} {D : Aperture}
    (hq : query S width j off O = query S width j off O')
    (hc : S.Compat O D) (hc' : S.Compat O' D)
    (ha : (S.HP - S.t) / 2 - η ≤ D.a)
    (n : ℂ) (hn : ‖n‖ = 1)
    (halign : |(apertureFrame D / n).im| ≤ Cp * S.ε ^ (4 * h)) :
    |(complexRealFrame n hn (S.refPos O - S.refPos O')) 0| ≤ 2 * S.ρ0 ∧
    |(complexRealFrame n hn (S.refPos O - S.refPos O')) 1| ≤
      (2 + 2 * Cp) * S.σt * S.ε ^ (-η) := by
  let v := S.refPos O - S.refPos O'
  have hdist : ‖v‖ ≤ 2 * S.ρ0 := refPos_dist_of_query_eq hS width j off hq
  have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hσ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.sigmat_pos hS
  have hnormal (O : Fin S.m) (hc : S.Compat O D) :
      |((planeComplex (S.refPos O) - planeComplex D.w) * apertureFrame D).im| ≤
        S.ε ^ (D.a + S.t) :=
    ((apertureFrame_rectangle D (S.refPos O) D.w
      (S.ε ^ (D.b + S.t)) (S.ε ^ (D.a + S.t))).mp hc.2.2).2
  have hD : |(planeComplex v * apertureFrame D).im| ≤ 2 * S.ε ^ (D.a + S.t) := by
    have hid : planeComplex v * apertureFrame D =
        (planeComplex (S.refPos O) - planeComplex D.w) * apertureFrame D -
        (planeComplex (S.refPos O') - planeComplex D.w) * apertureFrame D := by
      simp only [v, map_sub]
      ring
    rw [hid, Complex.sub_im]
    exact (abs_sub _ _).trans (by linarith [hnormal O hc, hnormal O' hc'])
  have hsigmapow : S.σt = S.ε ^ ((S.HP - S.t) / 2 + S.t) := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr hσ)
      (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos hS.1 _))
    rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_sigmat_eq hS,
      Real.log_rpow hS.1,
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS]
    ring
  have hnarrow : S.ε ^ (D.a + S.t) ≤ S.σt * S.ε ^ (-η) := by
    rw [hsigmapow, ← Real.rpow_add hS.1]
    exact Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le (by linarith)
  have hsig : S.σt = S.ρ0 * S.ε ^ h := by
    change S.lam ^ (-(1 : ℝ) / 2) * S.ε ^ (S.t / 2) = _
    rw [ht]
    congr 1
    congr 1
    ring
  have hsmall : S.ρ0 * S.ε ^ (4 * h) ≤ S.σt := by
    rw [hsig]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le (by linarith)) hρ.le
  have hone : 1 ≤ S.ε ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hS.1 hS.2.1.le (by linarith)
  have hclose : |(n / apertureFrame D).im| ≤ Cp * S.ε ^ (4 * h) := by
    rw [normal_angle_symm hn (apertureFrame_norm D)]
    exact halign
  have hp := normal_component_in_near_frame hn (apertureFrame_norm D) hclose
    (v := planeComplex v)
  have hscaled : ‖planeComplex v‖ * (Cp * S.ε ^ (4 * h)) ≤
      2 * Cp * S.σt * S.ε ^ (-η) := by
    rw [planeComplex_norm]
    calc
      _ ≤ (2 * S.ρ0) * (Cp * S.ε ^ (4 * h)) :=
        mul_le_mul_of_nonneg_right hdist
          (mul_nonneg hCp (Real.rpow_pos_of_pos hS.1 _).le)
      _ = (2 * Cp) * (S.ρ0 * S.ε ^ (4 * h)) := by ring
      _ ≤ (2 * Cp) * S.σt := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hone
          (show 0 ≤ (2 * Cp) * S.σt by positivity)
  have hframe : (complexRealFrame n hn v) 1 = (planeComplex v * n).im := by
    rw [← planeComplex_im, planeComplex_complexRealFrame, mul_comm]
  constructor
  · exact (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm
      (complexRealFrame n hn v) 0).trans ((complexRealFrame n hn).norm_map v ▸ hdist)
  · rw [hframe]
    nlinarith

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
