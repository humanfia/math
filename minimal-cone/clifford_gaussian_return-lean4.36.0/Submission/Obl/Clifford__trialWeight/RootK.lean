-- Adapted from o074 x0200 f902264, RootK.lean
import Submission.Obl.Clifford__trialWeight.Matrix
import Submission.Obl.Clifford__trialWeight.Root

/-! # The analytic radial multiplier on small complex balls -/
open Set Metric
open scoped ContDiff
open Submission.Lib.CliffordEllipse.Ellipse (Plane Space emb)
open Submission.Lib.CliffordTrialChart (K K_pos K_upper range_band)
open Submission.Lib.CliffordJetTransport (band)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialWeight.Root

def V (s : ℂ) := 1 + 3*s/2
def H (p : Space) := p.1 + 32*(1-p.1)/(5*V p.1^2)

theorem H_real (p : Plane) : H (emb p) = ↑(K p.1) := by
  change (p.1:ℂ) + 32*(1-p.1)/(5*V p.1^2) = _
  delta K V
  push_cast
  rfl

variable {p : Plane}

theorem K_lower (hp : p ∈ band) : 1/4 ≤ K p.1 := by
  have h := range_band hp
  obtain ⟨hl,hu⟩ := Lift.v_range hp
  have ha : 0 < Lift.v p.1 := by linarith
  have vb : 9/10 ≤ Lift.v p.1^2 := by nlinarith
  have vc : Lift.v p.1^2 ≤ 7 := by nlinarith
  change 1/4 ≤ p.1 + 32*(1-p.1)/(5*Lift.v p.1^2)
  rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  rcases le_total p.1 (1/4) with he|he
  · linarith [mul_le_mul_of_nonneg_left vc (sub_nonneg.mpr he),h.1]
  · linarith [mul_le_mul_of_nonpos_left vb (sub_nonpos.mpr he),h.2]

theorem V_real (hp : p ∈ band) : ‖V p.1‖ = Lift.v p.1 := by
  have h : V p.1 = ↑(Lift.v p.1) := by delta V Lift.v; push_cast; rfl
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Lift.v_pos (Lift.narrow (range_band hp)))]

theorem V_change {t s : ℂ} (h : ‖t-s‖ ≤ 3/10000) : ‖V t - V s‖ ≤ 1/1000 := by
  rw [show V t - V s = 3*(t-s)/2 by delta V; ring]
  rw [norm_div,norm_mul]
  norm_num
  linarith

theorem correction {t s : ℂ} (ht : 99/100 ≤ ‖V t‖) (hs : 99/100 ≤ ‖V s‖)
    (ha : ‖V t‖ ≤ 3) (hb : ‖V s‖ ≤ 3) (hc : ‖1-s‖ ≤ 2)
    (he : ‖t-s‖ ≤ 3/10000) :
    ‖32*(1-t)/(5*V t^2) - 32*(1-s)/(5*V s^2)‖ ≤ 1/8 := by
  have ht' : V t ≠ 0 := norm_pos_iff.mp (by linarith)
  have hs' : V s ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [show 32*(1-t)/(5*V t^2) - 32*(1-s)/(5*V s^2) =
      32*(s-t)/(5*V t^2) + 32*(1-s)*(V s - V t)*(V s + V t)/(5*V t^2*V s^2) by
        field_simp; ring]
  apply (norm_add_le ..).trans
  simp only [norm_div,norm_mul,norm_pow,norm_sub_rev s t,norm_sub_rev (V s) (V t)]
  norm_num
  have ht₂ := pow_le_pow_left₀ (by norm_num) ht 2
  have hs₂ := pow_le_pow_left₀ (by norm_num) hs 2
  have hv := V_change he
  have hp : ‖V s + V t‖ ≤ 6 := (norm_add_le ..).trans (by linarith)
  have hr : 0 < ‖V t‖ := by linarith
  have hr' : 0 < ‖V s‖ := by linarith
  calc
    _ ≤ (32:ℝ)*(3/10000)/(5*(99/100)^2) + 32*2*(1/1000)*6/(5*(99/100)^2*(99/100)^2) := by
      gcongr
    _ ≤ _ := by norm_num

theorem H_bound (hp : p ∈ band) {z : Space} (hz : z ∈ closedBall (emb p) (3/10000)) :
    ContDiffAt ℂ ∞ H z ∧ 0 < (H z).re ∧ ‖H z‖ ≤ 8 := by
  have ht : ‖z.1 - (p.1:ℂ)‖ ≤ 3/10000 := (norm_fst_le (z-emb p)).trans
    (by rwa [mem_closedBall,dist_eq_norm] at hz)
  have hd := V_change ht
  have hv := V_real hp
  obtain ⟨ha,hb⟩ := Lift.v_range hp
  have hl : 99/100 ≤ ‖V z.1‖ := by
    linarith [norm_sub_norm_le (V p.1) (V z.1),norm_sub_rev (V p.1) (V z.1)]
  have hu : ‖V z.1‖ ≤ 3 := by linarith [norm_sub_norm_le (V z.1) (V p.1)]
  have hv₀ : V z.1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hc : ‖(1:ℂ)-p.1‖ ≤ 2 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have h := range_band hp
    rw [abs_le]
    constructor <;> linarith [h.1,h.2]
  have he : ‖H z - H (emb p)‖ ≤ 1/5 := by
    delta H
    rw [add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add ht
      (correction hl (by linarith) hu (by linarith) hc ht)).trans (by norm_num))
  rw [H_real] at he
  refine ⟨?_,?_,?_⟩
  · delta H V
    delta V at hv₀
    fun_prop (disch := norm_num [hv₀])
  · have hn := (Complex.abs_re_le_norm _).trans he
    rw [Complex.sub_re,Complex.ofReal_re,abs_le] at hn
    linarith [hn.1,K_lower hp]
  · have hn := (norm_sub_norm_le _ _).trans he
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (K_pos hp)] at hn
    linarith [K_upper hp]

end Submission.Obl.Clifford__trialWeight.Root
