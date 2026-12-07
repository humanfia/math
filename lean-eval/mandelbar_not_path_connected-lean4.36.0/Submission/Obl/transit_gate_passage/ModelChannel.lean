import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.TubeChannel

/-! Passage channels in the symmetric model from local step estimates and endpoint brackets. -/

open Complex

namespace Submission.Obl.transit_gate_passage

set_option maxHeartbeats 1200000 in
/-- The geometric channel construction. The only map hypothesis is a pair of local one-step bounds. -/
theorem model_passageControl {F : ℂ → ℂ} {w : ℂ}
    {A h L E r lo hi b H T budget : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hrsmall : r ≤ 1 / 12) (hhr : h ≤ r)
    (hL : 6 ≤ L) (hE : 0 ≤ E)
    (hsize : 2 * L * (r + h) ≤ 1 / 16)
    (hnum : 2 * |A| * (r + 2 * L * (r ^ 2 + h ^ 2)) ≤ 1 / 8)
    (herror : E * (2 * r ^ 2) ≤ 1 / 4)
    (hlor : -r ≤ lo) (hhir : hi ≤ r) (hhi0 : 0 < hi)
    (hhhi : h ^ 2 ≤ hi / 12)
    (hbudget : 2 * E * (hi - lo) ≤ budget) (hheight : H + budget ≤ L / 2)
    (hlo : lo ≤ w.re) (hhi : w.re ≤ hi)
    (hstartThin : |w.im| ≤ L * (w.re ^ 2 + h ^ 2))
    (hstartHeight : |(modelCoordinate A h w).im| ≤ H)
    (hstartRe : (modelCoordinate A h w).re < T)
    (hupper : T + 4 + L < (modelCoordinate A h (hi / 2 : ℝ)).re)
    (hb0 : 0 ≤ b) (hbhi : b ≤ hi)
    (hlower : (modelCoordinate A h (b : ℂ)).re + L < T)
    (hstep : ∀ v : ℂ, lo ≤ v.re → v.re ≤ hi →
      |v.im| ≤ L * (v.re ^ 2 + h ^ 2) →
      ‖F v - v - ((v.re ^ 2 + h ^ 2 : ℝ) : ℂ)‖ ≤ (v.re ^ 2 + h ^ 2) / 2 ∧
      ‖modelCoordinate A h (F v) - modelCoordinate A h v - 1‖ ≤ E * (v.re ^ 2 + h ^ 2)) :
    ∃ p : PassageControl F (modelCoordinate A h) w T budget,
      ∀ v ∈ p.channel, lo ≤ v.re ∧ v.re ≤ hi ∧
        |v.im| ≤ L * (v.re ^ 2 + h ^ 2) ∧
        (T ≤ (modelCoordinate A h v).re → b ≤ v.re) := by
  have hL0 : 0 ≤ L := by linarith
  have hnorm (x : ℝ) (hxlo : lo ≤ x) (hxhi : x ≤ hi) : |x| ≤ r :=
    abs_le.mpr ⟨hlor.trans hxlo, hxhi.trans hhir⟩
  have hsq (x : ℝ) (hx : |x| ≤ r) : x ^ 2 ≤ r ^ 2 := by
    have ht := mul_self_le_mul_self (abs_nonneg x) hx
    nlinarith [sq_abs x]
  have hvctl (v : ℂ) (hvlo : lo ≤ v.re) (hvhi : v.re ≤ hi)
      (hvthin : |v.im| ≤ 2 * L * (v.re ^ 2 + h ^ 2)) :
      |v.im| ≤ 2 * (v.re ^ 2 + h ^ 2) * |(modelCoordinate A h v).im| ∧
        |(modelCoordinate A h v).re - (modelCoordinate A h (v.re : ℂ)).re| ≤ L := by
    have hx := hnorm v.re hvlo hvhi
    have hsz : 2 * L * (|v.re| + h) ≤ 1 / 16 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hx h) (by positivity : 0 ≤ 2 * L)
      linarith
    have hn : 2 * |A| * (|v.re| + 2 * L * (v.re ^ 2 + h ^ 2)) ≤ 1 / 8 := by
      apply le_trans _ hnum
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add hx (mul_le_mul_of_nonneg_left
        (by linarith only [hsq _ hx] : v.re ^ 2 + h ^ 2 ≤ r ^ 2 + h ^ 2) (by positivity))
    simpa only [mul_div_cancel_left₀ L (by norm_num : (2 : ℝ) ≠ 0)] using
      model_vertical_control hh (by positivity : 0 ≤ 2 * L) hsz hvthin hn
  have hAr : 2 * |A| * r ≤ 1 / 2 := by
    have hn : 0 ≤ 2 * |A| * (2 * L * (r ^ 2 + h ^ 2)) := by positivity
    nlinarith
  have hmono := (model_realaxis_strictMonoOn hh hr.le hAr).monotoneOn
  have hstep' : ∀ v : ℂ, lo ≤ v.re → v.re ≤ hi →
      |v.im| ≤ L * (v.re ^ 2 + h ^ 2) → (modelCoordinate A h v).re < T + 4 →
      v.re ≤ (F v).re ∧ (F v).re ≤ hi ∧
      |(F v).im| ≤ 2 * L * ((F v).re ^ 2 + h ^ 2) ∧
      ‖modelCoordinate A h (F v) - modelCoordinate A h v - 1‖ ≤ 1 / 4 ∧
      ‖modelCoordinate A h (F v) - modelCoordinate A h v - 1‖ ≤ 2 * E * ((F v).re - v.re) := by
    intro v hvl hvh hvt hT
    have hx := hnorm v.re hvl hvh
    have hthin' : |v.im| ≤ 2 * L * (v.re ^ 2 + h ^ 2) := by
      have hn : 0 ≤ L * (v.re ^ 2 + h ^ 2) := by positivity
      linarith
    have hvdiff := (abs_le.mp (hvctl v hvl hvh hthin').2).1
    have hxm : v.re ∈ Set.Icc (-r) r := abs_le.mp hx
    have hmidm : hi / 2 ∈ Set.Icc (-r) r := ⟨by linarith, by linarith⟩
    have hxmid : v.re ≤ hi / 2 := by
      by_contra hbad
      have hm := hmono hmidm hxm (le_of_lt (lt_of_not_ge hbad))
      linarith
    obtain ⟨hsp, hse⟩ := hstep v hvl hvh hvt
    obtain ⟨hslow, hfast, hnormd⟩ := model_step_bounds (by positivity : 0 ≤ v.re ^ 2 + h ^ 2) hsp
    have hdre : (F v - v).re = (F v).re - v.re := Complex.sub_re _ _
    have hinc : v.re ≤ (F v).re := by rw [hdre] at hslow; nlinarith only [hslow, sq_nonneg v.re, sq_nonneg h]
    have hhi' : (F v).re ≤ hi := by
      have hb := step_re_le_upper hhi0 (hhir.trans (by linarith only [hrsmall]))
        (by linarith only [(abs_le.mp hx).1, hrsmall] : -(1 / 6 : ℝ) ≤ v.re) hxmid hhhi hfast
      simpa only [Complex.sub_re, add_sub_cancel] using hb
    have hwide := step_mem_wide_tube hL (hx.trans hrsmall) hvt
      ⟨by rw [hdre]; linarith only [hinc], hfast, hnormd⟩
    have hS : v.re ^ 2 + h ^ 2 ≤ 2 * r ^ 2 := by
      have hv2 := hsq _ hx
      have hh2 : h ^ 2 ≤ r ^ 2 := by nlinarith only [hh, hhr, hr]
      linarith only [hv2, hh2]
    have hquarter : ‖modelCoordinate A h (F v) - modelCoordinate A h v - 1‖ ≤ 1 / 4 :=
      hse.trans ((mul_le_mul_of_nonneg_left hS hE).trans herror)
    have hprogress : ‖modelCoordinate A h (F v) - modelCoordinate A h v - 1‖ ≤
        2 * E * ((F v).re - v.re) := by
      have hm := mul_le_mul_of_nonneg_left hslow hE
      rw [hdre] at hm
      nlinarith only [hm, hse]
    exact ⟨hinc, hhi', by simpa only [add_sub_cancel] using hwide, hquarter, hprogress⟩
  obtain ⟨p, hp⟩ := tube_passageControl hh hL0 (by positivity : 0 ≤ 2 * E)
    hbudget hheight hlo hhi hstartThin hstartHeight hstartRe
    (hstep := hstep') (hvertical := fun v hl hh ht => (hvctl v hl hh ht).1)
  refine ⟨p, ?_⟩
  intro v hv
  obtain ⟨hvl, hvh, hvt, _⟩ := hp v hv
  refine ⟨hvl, hvh, hvt, ?_⟩
  intro hT
  by_contra hbx
  have hxb : v.re ≤ b := (lt_of_not_ge hbx).le
  have hxr := hnorm v.re hvl hvh
  have hxm : v.re ∈ Set.Icc (-r) r := abs_le.mp hxr
  have hbm : b ∈ Set.Icc (-r) r := ⟨by linarith, hbhi.trans hhir⟩
  have hm := hmono hxm hbm hxb
  have hthin' : |v.im| ≤ 2 * L * (v.re ^ 2 + h ^ 2) := by
    have hn : 0 ≤ L * (v.re ^ 2 + h ^ 2) := by positivity
    linarith
  have hvdiff := (abs_le.mp (hvctl v hvl hvh hthin').2).2
  linarith

end Submission.Obl.transit_gate_passage
