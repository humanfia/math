import Submission.Obl.Clifford__trialAmplitudeJets.TransferJets
import Submission.Lib.CliffordTrialSlope

/-! # Real bound on the inverse differential of the radial chart -/
open Set
open scoped Topology ContDiff
open Submission.Lib.CliffordTrialChart (K w X K_pos range_band)
open Submission.Lib.CliffordEllipse.Ellipse (Plane)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Obl.Clifford__trialAmplitudeJets.Lift
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Radial

variable {p : Plane}

theorem w_low (hp : p ∈ band) : 0.999 ≤ w p.1 := by
  obtain ⟨hl,hr⟩ := range_band hp
  unfold w
  nlinarith

theorem jac_range (hp : p ∈ band) :
    J p.1 ≤ 6.4 ∧ K p.1 / J p.1 ≤ 1.001 := by
  have hs := narrow (range_band hp)
  have hj := J_pos hs
  have hv := v_pos hs
  obtain ⟨hl,hr⟩ := range_band hp
  have hk : -26 ≤ k' p.1 ∧ k' p.1 ≤ 0 :=
    Submission.Lib.CliffordTrialSlope.Lift.k'_range hp
  constructor
  · rw [J_eq hs,div_le_iff₀ (by positivity)]
    unfold v w
    nlinarith only [sq_nonneg p.1,mul_nonneg (sq_nonneg p.1) (sub_nonneg.mpr hl)]
  rw [div_le_iff₀ hj]
  rcases le_total 0 p.1 with h|h
  · have he : K p.1 ≤ J p.1 := by
      unfold J
      linarith only [mul_nonpos_of_nonneg_of_nonpos h hk.2]
    linarith
  have hh : 6 ≤ J p.1 := by
    have hv' : v p.1 ≤ 1 := by unfold v; linarith
    rw [J_eq hs,le_div_iff₀ (by positivity)]
    linarith only [w_low hp,pow_le_pow_left₀ hv.le hv' 3]
  have hx : K p.1 = J p.1 + p.1*k' p.1 := (sub_add_cancel _ _).symm
  nlinarith only [hh,hx,mul_le_mul_of_nonpos_left hk.1 h,hl]

theorem norm_Y (hp : p ∈ band) : ‖Y p‖ ≤ 13/2 := by
  have hj := J_pos (narrow (range_band hp))
  have hk := K_pos hp
  obtain ⟨hu,hv⟩ := jac_range hp
  have hx : -26 ≤ k' p.1 ∧ k' p.1 ≤ 0 :=
    Submission.Lib.CliffordTrialSlope.Lift.k'_range hp
  have hs : |p.2| ≤ p.1+13/100000 := hp.1
  have hA : |A p| ≤ 13/2 := by
    rw [A,abs_of_pos (by positivity),show K p.1^2/J p.1 = (K p.1/J p.1)^2*J p.1 by field_simp]
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hv 2) hu hj.le
      (by positivity)).trans (by norm_num)
  have hB : |B p|+|D p| ≤ 13/2 := by
    rw [B,D,abs_div,abs_mul,abs_mul,abs_of_nonpos hx.2,abs_of_pos hk,abs_of_pos hj]
    have he : |p.2| * -k' p.1 * K p.1 / J p.1 =
        K p.1 / J p.1 * (|p.2| * -k' p.1) := by ring
    rw [he]
    have hb : K p.1 + |p.2| * -k' p.1 ≤ 6.404 := by
      unfold J at hu
      linarith only [hu,hx.1,mul_le_mul_of_nonneg_right hs (neg_nonneg.mpr hx.2)]
    linarith only [hk,hb,mul_le_mul_of_nonneg_right hv
      (mul_nonneg (abs_nonneg p.2) (neg_nonneg.mpr hx.2))]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  rw [Y_apply,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
  have h₁ : |u.1| ≤ ‖u‖ := norm_fst_le u
  have h₂ : |u.2| ≤ ‖u‖ := norm_snd_le u
  refine ⟨mul_le_mul hA h₁ (abs_nonneg _) (by norm_num),(abs_add_le ..).trans ?_⟩
  rw [abs_mul,abs_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hB (norm_nonneg u))
  rw [add_mul]
  gcongr

end Submission.Obl.Clifford__gaussianProfile.Radial
