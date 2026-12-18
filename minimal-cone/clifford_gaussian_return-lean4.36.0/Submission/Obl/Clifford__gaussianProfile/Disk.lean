import Submission.Obl.Clifford__gaussianProfile.Matrix

/-! # The inverse radial matrix on a complex neighborhood of the band -/
open Set Metric
open scoped Topology ContDiff
open Submission.Lib.CliffordTrialChart (w range_band)
open Submission.Lib.CliffordEllipse.Ellipse (Space Plane emb)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordHessianBoxes (Kc K₁ J J_eq M V W)
open Submission.Obl.Clifford__trialAmplitudeJets.Transfer (Y aa bb)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Radial

variable {p : Plane} {z : Space} {s : ℂ}

structure Disk (s : ℂ) : Prop where
  size : ‖s‖ ≤ 1.011
  complement : ‖1-s‖ ≤ 1.011
  lower : 0.984 ≤ ‖V s‖
  upper : ‖V s‖ ≤ 2.52
  weight : 0.94 ≤ ‖W s‖

theorem disk (hp : p ∈ band) (h : ‖s-(p.1:ℂ)‖ ≤ 0.01) : Disk s := by
  obtain ⟨hl,hr⟩ := range_band hp
  have hn : ‖(p.1:ℂ)‖ ≤ 1.001 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  have hs : ‖s‖ ≤ 1.011 := by linarith only [h,hn,norm_sub_norm_le s (p.1:ℂ)]
  have ht : ‖1-s‖ ≤ 1.011 := by
    have hc : ‖1-(p.1:ℂ)‖ ≤ 1.001 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith
    rw [show 1-s = 1-↑p.1 - (s-↑p.1) by ring]
    exact (norm_sub_le ..).trans (by linarith)
  have hv : ‖V s - ↑(1+3*p.1/2:ℝ)‖ ≤ 0.015 := by
    rw [show V s - ↑(1+3*p.1/2:ℝ) = 3*(s-↑p.1)/2 by unfold V; push_cast; ring]
    norm_num [norm_mul,norm_div]
    linarith
  have hb : ‖(↑(1+3*p.1/2:ℝ):ℂ)‖ = 1 + 3*p.1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1 + 3*p.1/2)]
  have ha := abs_le.mp ((abs_norm_sub_norm_le (V s) ↑(1+3*p.1/2:ℝ)).trans hv)
  refine ⟨hs,ht,by linarith,by linarith,?_⟩
  have hc : ‖↑(9/2-6*p.1:ℝ) - 3*(s-↑p.1)‖ ≤ 4.6 := by
    apply (norm_sub_le ..).trans
    have ht : |9/2-6*p.1| ≤ 4.51 := by rw [abs_le]; constructor <;> linarith
    rw [Complex.norm_real,Real.norm_eq_abs,norm_mul]
    norm_num
    linarith
  have he : W s - ↑(w p.1) = (s-↑p.1)*(↑(9/2-6*p.1:ℝ)-3*(s-↑p.1)) := by
    unfold W w
    push_cast
    ring
  have hu := norm_sub_norm_le (↑(w p.1):ℂ) (W s)
  rw [norm_sub_rev,he,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hu
  linarith only [hu,w_low hp,le_abs_self (w p.1),mul_le_mul h hc (norm_nonneg _) (by norm_num)]

namespace Disk
variable (h : Disk s)
include h

theorem v_ne : V s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.lower)

theorem j_ne : J s ≠ 0 := by
  have hw : W s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.weight)
  rw [J_eq h.v_ne]
  exact div_ne_zero (mul_ne_zero (by norm_num) hw)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ h.v_ne))

theorem k_le : ‖Kc s‖ ≤ 7.8 := by
  apply (norm_add_le ..).trans
  norm_num [norm_mul,norm_div,norm_pow]
  calc
    _ ≤ 1.011 + 32 * 1.011 / (5 * (0.984:ℝ)^2) := by
      gcongr <;> first | exact h.size | exact h.complement | exact h.lower
    _ ≤ _ := by norm_num

theorem kj_le : ‖Kc s‖/‖J s‖ ≤ 6 := by
  have he : Kc s/J s = (s*V s^2+32*(1-s)/5)*5*V s/(32*W s) := by
    have hn := h.v_ne
    rw [J_eq hn,Kc,div_div_eq_mul_div]
    congr 1
    field_simp
  rw [← norm_div,he,norm_div,norm_mul,norm_mul,norm_mul]
  norm_num
  have hb : ‖s * V s ^ 2 + 32*(1-s)/5‖ ≤ 13 := by
    apply (norm_add_le ..).trans
    norm_num [norm_mul,norm_pow,norm_div]
    calc
      _ ≤ 1.011 * (2.52:ℝ)^2 + 32 * 1.011 / 5 := by gcongr <;> first | exact h.size | exact h.upper | exact h.complement
      _ ≤ _ := by norm_num
  calc
    _ ≤ 13 * 5 * 2.52 / (32 * (0.94:ℝ)) := by gcongr <;> first | exact h.upper | exact h.weight
    _ ≤ _ := by norm_num

theorem k₁j_le : ‖K₁ s‖/‖J s‖ ≤ 9 := by
  have he : K₁ s/J s = (5*V s^3/32 - (4-3*s/2))/W s := by
    have hn := h.v_ne
    have hw : W s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.weight)
    rw [J_eq hn,K₁]
    field_simp
  rw [← norm_div,he,norm_div]
  have hb : ‖4-3*s/2‖ ≤ 5.52 := by
    apply (norm_sub_le ..).trans
    norm_num [norm_mul,norm_div]
    linarith only [h.size]
  have hc : ‖5*V s^3/32 - (4-3*s/2)‖ ≤ 8.1 := by
    apply (norm_sub_le ..).trans
    norm_num [norm_mul,norm_div,norm_pow]
    linarith only [hb,pow_le_pow_left₀ (norm_nonneg _) h.upper 3]
  calc
    _ ≤ 8.1 / (0.94:ℝ) := by gcongr; exact h.weight
    _ ≤ _ := by norm_num

end Disk

theorem complex_bound (hp : p ∈ band) (hz : z ∈ closedBall (emb p) 0.01) :
    M z ≤ 100 ∧ ∀ u, ContDiffAt ℂ ∞ (fun y => Y y u) z := by
  rw [mem_closedBall,dist_eq_norm,Prod.norm_def,max_le_iff] at hz
  have h := disk hp (s := z.1) hz.1
  have hy : ‖z.2‖ ≤ 1.011 := by
    have hu : ‖(p.2:ℂ)‖ ≤ 1.001 := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      linarith [hp.1,(range_band hp).2]
    have hv : ‖z.2 - (p.2:ℂ)‖ ≤ 0.01 := hz.2
    linarith only [hu,hv,norm_sub_norm_le z.2 (p.2:ℂ)]
  constructor
  · unfold M
    apply max_le
    · rw [sq,mul_div_assoc]
      exact (mul_le_mul h.k_le h.kj_le (by positivity) (by norm_num)).trans (by norm_num)
    rw [show ‖z.2‖*‖K₁ z.1‖*‖Kc z.1‖/‖J z.1‖ =
      ‖z.2‖*(‖K₁ z.1‖/‖J z.1‖)*‖Kc z.1‖ by ring]
    exact (add_le_add h.k_le (mul_le_mul
      (mul_le_mul hy h.k₁j_le (by positivity) (by norm_num)) h.k_le (norm_nonneg _)
      (by norm_num))).trans (by norm_num)
  intro u
  have hd : ContDiffAt ℂ ∞ Kc z.1 := by
    have hv := h.v_ne
    unfold Kc
    have hs : ContDiffAt ℂ ∞ V z.1 := by unfold V; fun_prop
    exact contDiffAt_id.add ((contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).div
      (contDiffAt_const.mul (hs.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero _ hv)))
  have hd' : ContDiffAt ℂ ∞ K₁ z.1 := by
    have hv : 1+3*z.1/2 ≠ 0 := h.v_ne
    unfold K₁ V
    fun_prop (disch := simp [hv])
  have hj : ContDiffAt ℂ ∞ J z.1 := hd.sub (contDiffAt_id.mul hd')
  have ha : ContDiffAt ℂ ∞ aa z.1 := (hd.pow 2).div hj h.j_ne
  have hb : ContDiffAt ℂ ∞ bb z.1 := (hd'.mul hd).div hj h.j_ne
  exact ((ha.comp z contDiffAt_fst).mul contDiffAt_const).prodMk
    (((hd.comp z contDiffAt_fst).mul contDiffAt_const).add
      ((contDiffAt_snd.mul (hb.comp z contDiffAt_fst)).mul contDiffAt_const))

end Submission.Obl.Clifford__gaussianProfile.Radial
