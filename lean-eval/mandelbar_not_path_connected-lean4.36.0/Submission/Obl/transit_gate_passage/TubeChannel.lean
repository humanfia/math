import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.PassageControl
import Submission.Obl.transit_gate_passage.ModelEstimates

/-! A channel whose height allowance grows with spatial progress.
The vertical estimate prevents escape through either side. -/

open Complex

namespace Submission.Obl.transit_gate_passage

/-- Local thin-tube geometry gives a controlled passage channel. -/
theorem tube_passageControl {F χ : ℂ → ℂ} {w : ℂ}
    {h L C lo hi H T budget : ℝ}
    (hh : 0 < h) (_hL : 0 ≤ L) (hC : 0 ≤ C)
    (hbudget : C * (hi - lo) ≤ budget) (hheight : H + budget ≤ L / 2)
    (hlo : lo ≤ w.re) (hhi : w.re ≤ hi)
    (hstartThin : |w.im| ≤ L * (w.re ^ 2 + h ^ 2))
    (hstartHeight : |(χ w).im| ≤ H) (hstartRe : (χ w).re < T)
    (hstep : ∀ v : ℂ, lo ≤ v.re → v.re ≤ hi →
      |v.im| ≤ L * (v.re ^ 2 + h ^ 2) → (χ v).re < T + 4 →
      v.re ≤ (F v).re ∧ (F v).re ≤ hi ∧
      |(F v).im| ≤ 2 * L * ((F v).re ^ 2 + h ^ 2) ∧
      ‖χ (F v) - χ v - 1‖ ≤ 1 / 4 ∧
      ‖χ (F v) - χ v - 1‖ ≤ C * ((F v).re - v.re))
    (hvertical : ∀ v : ℂ, lo ≤ v.re → v.re ≤ hi →
      |v.im| ≤ 2 * L * (v.re ^ 2 + h ^ 2) →
      |v.im| ≤ 2 * (v.re ^ 2 + h ^ 2) * |(χ v).im|) :
    ∃ p : PassageControl F χ w T budget,
      ∀ v ∈ p.channel, lo ≤ v.re ∧ v.re ≤ hi ∧
        |v.im| ≤ L * (v.re ^ 2 + h ^ 2) ∧ |(χ v).im| ≤ H + budget := by
  let S : Set ℂ := {v | lo ≤ v.re ∧ v.re ≤ hi ∧
    |v.im| ≤ L * (v.re ^ 2 + h ^ 2) ∧
    |(χ v).im - (χ w).im| ≤ C * (v.re - w.re)}
  have hH (v : ℂ) (hv : v ∈ S) : |(χ v).im| ≤ H + budget := by
    have hb : C * (v.re - w.re) ≤ budget :=
      (mul_le_mul_of_nonneg_left (sub_le_sub hv.2.1 hlo) hC).trans hbudget
    have ht := abs_add_le ((χ v).im - (χ w).im) (χ w).im
    simp only [sub_add_cancel] at ht
    linarith [hv.2.2.2]
  have hstart : w ∈ S := by
    exact ⟨hlo, hhi, hstartThin, by simp⟩
  have hSstep (v : ℂ) (hv : v ∈ S) (hre : (χ v).re < T + 4) :
      F v ∈ S ∧ ‖χ (F v) - χ v - 1‖ ≤ 1 / 4 ∧
      ‖χ (F v) - χ v - 1‖ ≤ C * ((F v).re - v.re) := by
    obtain ⟨hinc, hupper, hwide, hquarter, herr⟩ := hstep v hv.1 hv.2.1 hv.2.2.1 hre
    have hlower := hv.1.trans hinc
    have himstep : |(χ (F v)).im - (χ v).im| ≤ C * ((F v).re - v.re) := by
      simpa only [Complex.sub_im, Complex.one_im, sub_zero] using
        (Complex.abs_im_le_norm (χ (F v) - χ v - 1)).trans herr
    have himtotal : |(χ (F v)).im - (χ w).im| ≤ C * ((F v).re - w.re) := by
      have ht := abs_add_le ((χ (F v)).im - (χ v).im) ((χ v).im - (χ w).im)
      rw [sub_add_sub_cancel] at ht
      linarith [hv.2.2.2]
    have himbound : |(χ (F v)).im| ≤ H + budget := by
      have hb : C * ((F v).re - w.re) ≤ budget :=
        (mul_le_mul_of_nonneg_left (sub_le_sub hupper hlo) hC).trans hbudget
      have ht := abs_add_le ((χ (F v)).im - (χ w).im) (χ w).im
      rw [sub_add_cancel] at ht
      linarith
    have hvbound := hvertical (F v) hlower hupper hwide
    have hthin : |(F v).im| ≤ L * ((F v).re ^ 2 + h ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left (himbound.trans hheight)
        (by positivity : 0 ≤ 2 * ((F v).re ^ 2 + h ^ 2))
      nlinarith
    exact ⟨⟨hlower, hupper, hthin, himtotal⟩, hquarter, herr⟩
  refine ⟨{
    channel := S
    position := fun v => v.re
    lower := lo
    upper := hi
    C := C
    C_nonneg := hC
    budget_bound := hbudget
    start_mem := hstart
    start_re := hstartRe
    position_lower := fun v hv => hv.1
    position_upper := fun v hv => hv.2.1
    step := hSstep }, ?_⟩
  intro v hv
  exact ⟨hv.1, hv.2.1, hv.2.2.1, hH v hv⟩

/-- A step from the thin tube remains in a tube twice as wide before height is used. -/
theorem step_mem_wide_tube {v d : ℂ} {h L : ℝ}
    (hL : 6 ≤ L) (hx : |v.re| ≤ 1 / 12)
    (hthin : |v.im| ≤ L * (v.re ^ 2 + h ^ 2))
    (hstep : 0 ≤ d.re ∧ d.re ≤ 3 * (v.re ^ 2 + h ^ 2) / 2 ∧
      ‖d‖ ≤ 3 * (v.re ^ 2 + h ^ 2) / 2) :
    |(v + d).im| ≤ 2 * L * ((v + d).re ^ 2 + h ^ 2) := by
  let S := v.re ^ 2 + h ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hy : |(v + d).im| ≤ (L + 3 / 2) * S := by
    have hb := (Complex.abs_im_le_norm d).trans hstep.2.2
    have ht := abs_add_le v.im d.im
    simp only [Complex.add_im]
    nlinarith
  have hxlo : -(1 / 12 : ℝ) ≤ v.re := (abs_le.mp hx).1
  have hp : 3 * S / 4 ≤ (v + d).re ^ 2 + h ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hxlo hstep.1
    have hd := sq_nonneg d.re
    simp only [Complex.add_re]
    dsimp [S] at *
    nlinarith [hstep.2.1]
  have hm := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 2 * L)
  nlinarith

/-- An upper spatial endpoint can be protected using a threshold at its midpoint. -/
theorem step_re_le_upper {x d h b : ℝ} (hb : 0 < b) (hbsmall : b ≤ 1 / 6)
    (hx : -(1 / 6 : ℝ) ≤ x) (hxb : x ≤ b / 2)
    (hh : h ^ 2 ≤ b / 12) (hd : d ≤ 3 * (x ^ 2 + h ^ 2) / 2) :
    x + d ≤ b := by
  by_cases hx0 : 0 ≤ x
  · have hsq : x ^ 2 ≤ b ^ 2 / 4 := by nlinarith
    have hbsq : b ^ 2 ≤ b / 6 := by nlinarith
    nlinarith
  · have hsq : x ^ 2 ≤ -x / 6 := by nlinarith
    nlinarith

end Submission.Obl.transit_gate_passage
