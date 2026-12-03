import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Total
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Cell

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2

open MeasureTheory

/-- A common constant covers the three possible dimensions. -/
theorem movingAnalysis_of_stripAnalysis (hStrip : StripAnalysis) : MovingAnalysis := by
  intro R a₀ a₁ A M J hR ha₀ hJ
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  obtain ⟨Ct, hCt, hTotal⟩ := exists_total R a₀ A M J hR0 ha₀
  obtain ⟨Cs, hCs, hStrip⟩ := hStrip R a₀ a₁ A M J hR ha₀ hJ
  let Cc : ℝ := J * ((8 * R + 2) ^ 2 * 18 ^ 2) * (|M 0| ^ 2 * Real.pi)
  have hCc : 0 ≤ Cc := by dsimp only [Cc]; positivity
  let C : ℝ := Ct + Cs + Cc + 1
  have hCtC : Ct ≤ C := by dsimp only [C]; linarith
  have hCsC : Cs ≤ C := by dsimp only [C]; linarith
  have hCcC : Cc ≤ C := by dsimp only [C]; linarith
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro σ ζ Φ hPhase s ρ c₀ U V X f d hs hsρ hρ1 hc₀ hd hf hfs
    m c W Y ψ χ hsite hsep
  have hρ : 0 < ρ := hs.trans_le hsρ
  have hE : 0 ≤ ∫ v, ‖f v‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  interval_cases d
  · have hb := hTotal a₁ σ ζ Φ hPhase s ρ c₀ hs hsρ hρ1 hc₀ m c W Y ψ χ
      (fun O => ⟨(hsite O).1, (hsite O).2.1, (hsite O).2.2.2.1⟩) hsep f hf
    simpa only [pow_zero, mul_one] using
      hb.trans (mul_le_mul_of_nonneg_right hCtC hE)
  · have hb := hStrip σ ζ Φ hPhase s ρ c₀ U V X f hs hsρ hρ1 hc₀ hf
      (fun v hv => ⟨(hfs v hv).1, (hfs v hv).2.1 (by decide)⟩)
      m c W Y ψ χ
      (fun O => ⟨(hsite O).1, (hsite O).2.1, (hsite O).2.2.1,
        (hsite O).2.2.2.1, by simpa using (hsite O).2.2.2.2 (by decide)⟩) hsep
    simpa only [pow_one] using hb.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCsC (by positivity)) hE)
  · have hb := cell_analysis R M Φ U V X c W Y ψ χ hR0 hs hρ
      (fun O => (hsite O).2.2.1) (fun O => (hsite O).2.2.2.1)
      (fun O => by simpa using (hsite O).2.2.2.2 (by decide)) hsep
      f hf (fun v hv => (hfs v hv).2.2 rfl)
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCcC (sq_nonneg _)) hE)

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2
