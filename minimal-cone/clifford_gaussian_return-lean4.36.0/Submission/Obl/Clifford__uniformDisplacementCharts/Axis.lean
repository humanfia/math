import Mathlib
import Submission.Lib.CliffordAnchor
import Submission.Lib.CliffordDisplacement

/-! Uniform transversality on the normalized graph, including collapsed blocks. -/
open CliffordGaussianReturn Filter Set Metric
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordStationary Submission.Lib.CliffordGraph
open Submission.Lib.CliffordTransport (Guard)
open Submission.Lib.CliffordDisplacement (cylinder shift)
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__uniformDisplacementCharts

variable {δ d T : ℝ} {g : Scalar} {z : Base}

theorem dot_bound {v w : X} {b : ℝ} (hv : ∀ i, |v i| ≤ b)
    (hw : ∀ i, |w i| ≤ d) : |dot v w| ≤ 5 * b * d := by
  have hb := (abs_nonneg _).trans (hv 0)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 5, b * d := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (hv i) (hw i) (abs_nonneg _) hb
    _ = _ := by simp [mul_assoc]

/-- If all coordinate derivatives are small, exchange of the two blocks
forces the point to be close to a collapsed orbit. -/
theorem gap_sq (hg : Shape g) (hz : z ∈ domain g)
    (hw : ∀ i, |gx (profile g) (chart g z) i| ≤ d) :
    (z.1 - |g z|)^2 ≤ 5 * d := by
  let x := (chart g z).1
  have hq : q x = z.1 := (chart_q hz).1
  have hl : L x = -g z := (chart_q hz).2
  have hx : ∀ i, |x i| ≤ 1 := by
    have hm : dot x x + (chart g z).2 = 1 := chart_mass hz
    exact fun i => (norm_le_pi_norm x i).trans (by
      nlinarith [norm_sq_le x, chart_nonneg hz])
  have hv : ∀ i, |exchange x i| ≤ 1 := by
    have h : A x + B x ≤ 1 := hq.trans_le (by linarith [hz.2,sq_nonneg z.2])
    have ha (i) : |A x * x i| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (A_nonneg _)]
      nlinarith [hx i, A_nonneg x, B_nonneg x]
    have hb (i) : |B x * x i| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (B_nonneg _)]
      nlinarith [hx i, A_nonneg x, B_nonneg x]
    intro i
    fin_cases i <;> simp [exchange] <;> first | simpa using ha 2 | simpa using ha 3 | simpa using hb 0 | simpa using hb 1
  have h := Submission.Lib.CliffordGraph.slope hg (x := x) (chart_nonneg hz) (chart_mass hz)
    (exchange_tangent x)
  rw [fderiv_dot, exchange_diff, show exchange x 4 = 0 from rfl, mul_zero,
    show ((0,0) : Base) = 0 from rfl, map_zero, add_zero] at h
  have hb := (le_abs_self _).trans (dot_bound hv hw)
  rw [h,mul_one] at hb
  have he : z.1 ^ 2 - g z ^ 2 = 4 * (A x * B x) := by
    rw [← hq,← neg_sq (g z),← hl,q,L]
    ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hz.1) (abs_nonneg (g z)), sq_abs (g z)]

theorem guard_estimate (hg : Shape g) (hδ : Guard g δ) (hz : z ∈ domain g)
    (ht : 1 ≤ T) (hy : |z.2| ≤ T * z.1) (hq' : 0 < z.1)
    (hw : ∀ i, |gx (profile g) (chart g z) i| ≤ d) :
    δ ≤ (1 + 2*T) * (z.1 - |g z|) + 5 * T * d := by
  let x := (chart g z).1
  have hq : q x = z.1 := (chart_q hz).1
  have hl : L x = -g z := (chart_q hz).2
  have ht' : x 4 = z.2 := rfl
  have hv : ∀ i, |tilt x i| ≤ T * z.1 := by
    have hm : dot x x + (chart g z).2 = 1 := chart_mass hz
    have hx : ‖x‖ ≤ 1 := by nlinarith [norm_sq_le x, chart_nonneg hz]
    have hv' (i) : |-(x 4) * x i| ≤ T * z.1 := by
      rw [abs_mul,abs_neg,ht']
      exact (mul_le_of_le_one_right (abs_nonneg _) ((norm_le_pi_norm x i).trans hx)).trans hy
    have hab : |q x| ≤ T * z.1 := by
      rw [hq,abs_of_pos hq']
      exact le_mul_of_one_le_left hq'.le ht
    intro i
    fin_cases i <;> first | exact hv' _ | exact hab
  obtain ⟨σ,hσ,hgap⟩ : ∃ σ : ℝ, |σ| = 1 ∧ |g z - σ*z.1| = z.1 - |g z| := by
    obtain ⟨ha,hb⟩ := abs_le.mp hz.1
    rcases le_total 0 (g z) with h|h
    · exact ⟨1,abs_one, by rw [one_mul, abs_of_nonpos (sub_nonpos.mpr hb),abs_of_nonneg h]; ring⟩
    · refine ⟨-1,by norm_num,?_⟩
      rw [neg_one_mul,abs_of_nonneg (by linarith : 0 ≤ g z - -z.1),abs_of_nonpos h]
      ring
  have hs := Submission.Lib.CliffordGraph.slope hg (x := x) (chart_nonneg hz) (chart_mass hz) (tilt_tangent x)
  rw [fderiv_dot,tilt_diff,show tilt x 4 = q x from rfl,hq,hl,ht'] at hs
  have he : z.1 * Submission.Lib.CliffordTransport.slope g z σ =
      dot (tilt x) (gx (profile g) (chart g z)) - 2*z.2*(g z - σ*z.1) := by
    rw [hs,Submission.Lib.CliffordTransport.slope,
      show ((-2*z.2*z.1,z.1) : Base) = z.1 • (-2*z.2,1) by
        ext <;> simp; ring, map_smul,smul_eq_mul]
    ring
  have hb : |Submission.Lib.CliffordTransport.slope g z σ| ≤
      5*T*d + 2*T*(z.1-|g z|) := by
    apply (mul_le_mul_iff_right₀ hq').mp
    conv_lhs => lhs; rw [← abs_of_pos hq']
    rw [← abs_mul,he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    have hbd := add_le_add (dot_bound hv hw) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy (show (0:ℝ) ≤ 2 by norm_num)) (abs_nonneg (g z - σ*z.1)))
    rw [hgap] at hbd ⊢
    apply hbd.trans_eq; ring
  linarith [(hδ z hz).2 σ hσ]

theorem axis_lower (hd : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ g : Scalar, SmoothOdd g → Guard g δ →
      ∀ z ∈ domain g, ∃ i : Fin 5, d ≤ |gx (profile g) (chart g z) i| := by
  let T := 1 + δ⁻¹
  have ht : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have ht' : 0 < T := zero_lt_one.trans_le ht
  let a := δ / (4*(1+2*T))
  have ha : 0 < a := by unfold a; positivity
  have ha' : (1+2*T)*a = δ/4 := by unfold a; field_simp
  let d := min (a^2/5) (δ/(10*T))
  have hdp : 0 < d := by unfold d; positivity
  refine ⟨d,hdp,fun g hg hδ z hz => ?_⟩
  have hS := Submission.Lib.CliffordAnchor.shape_of_guard hg hd hδ
  have hq := (abs_nonneg _).trans hz.1
  have hy : |z.2| ≤ T*z.1 := by
    rw [show T = 1 + δ⁻¹ from rfl,add_mul,one_mul]
    exact le_add_of_nonneg_of_le hq ((le_inv_mul_iff₀ hd).mpr (hδ z hz).1)
  have hd' : d*(10*T) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  rcases hq.eq_or_lt with h|h
  · have h0 : z.2 = 0 := abs_nonpos_iff.mp (hy.trans_eq (by rw [← h,mul_zero]))
    have hx : (chart g z).1 = 0 := by
      apply (dot_eq_zero _).mp
      rw [dot_q,(chart_q hz).1,show (chart g z).1 4 = z.2 from rfl,h0,← h]
      norm_num
    have ht0 : dot (chart g z).1 (axis 4) = 0 := by simp [hx,dot]
    have hs := Submission.Lib.CliffordGraph.slope hS (x := (chart g z).1) (chart_nonneg hz) (chart_mass hz) ht0
    rw [(chart_q hz).1,show (chart g z).1 4 = z.2 from rfl,
      show Submission.Lib.CliffordAngular.Mode.refl (chart g z).1 = 0 by rw [hx,map_zero],
      show dot 0 (axis (4 : Fin 5)) = 0 by simp [dot],mul_zero,zero_add,
      show axis (4 : Fin 5) 4 = 1 by simp [axis]] at hs
    refine ⟨4,?_⟩
    change d ≤ |fderiv ℝ (profile g) (chart g z) (axis 4,0)|
    have hh := (hδ z hz).2 1 abs_one
    have hz0 := abs_nonpos_iff.mp (hz.1.trans_eq h.symm)
    rw [hs,mul_one,show (z.1,z.2) = z from rfl]
    simp only [Submission.Lib.CliffordTransport.slope,hz0,← h,h0,
      mul_zero,sub_zero,add_zero,abs_zero,zero_add] at hh ⊢
    nlinarith
  · by_contra! hn
    have hw := fun i => (hn i).le
    have h₁ := gap_sq hS hz hw
    have h₂ := guard_estimate hS hδ hz ht hy h hw
    have h₃ : z.1 - |g z| ≤ a := by nlinarith [show d ≤ a^2/5 from min_le_left _ _]
    nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1+2*T by positivity)]

end Submission.Obl.Clifford__uniformDisplacementCharts
