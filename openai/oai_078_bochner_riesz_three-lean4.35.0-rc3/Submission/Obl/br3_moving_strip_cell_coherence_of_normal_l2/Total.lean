import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Model
import Submission.Obl.br3_packet_preliminary_rate.SmoothMoving
import Submission.Obl.br3_reference_phase_root_fourier_frame.Main

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2

open MeasureTheory
open scoped ContDiff

/-- The accepted nearby-time Bessel theorem gives the total analysis bound. -/
theorem exists_total (R a₀ : ℝ) (A M : ℕ → ℝ) (J : ℕ)
    (hR : 0 ≤ R) (ha₀ : 0 < a₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a₁ σ : ℝ) (ζ : Plane → Plane → Plane)
      (Φ : ℝ → Plane → Plane → ℝ), Phase a₀ a₁ A σ ζ Φ →
      ∀ (s ρ c₀ : ℝ), 0 < s → s ≤ ρ → ρ ≤ 1 →
      c₀ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (m : ℕ) (c : Fin m → ℝ) (W Y : Fin m → Plane)
        (ψ : Fin m → Plane → ℂ) (χ : Fin m → Fin J),
      (∀ O, c O ∈ Set.Icc (0 : ℝ) 1 ∧
        |c O - c₀| ≤ (s / ρ) ^ 2 ∧ Window R M (ψ O)) →
      (∀ O O', O ≠ O' → χ O = χ O' →
        ρ ≤ ‖W O - W O'‖ ∨
        s ^ 2 / ρ ≤ ‖(Y O + (c₀ - c O) • W O) -
          (Y O' + (c₀ - c O') • W O')‖) →
      ∀ (f : Plane → ℂ), MemLp f 2 →
      (∑ O, ‖test Φ s ρ (c O) (W O) (Y O) (ψ O) f‖ ^ 2) ≤
        C * ∫ v, ‖f v‖ ^ 2 := by
  obtain ⟨C, hC, hAnalysis⟩ :=
    br3_packet_preliminary_rate.SmoothMoving.exists_analysis R a₀ 1 A M hR ha₀ J
  refine ⟨C + 1, by linarith, ?_⟩
  intro a₁ σ ζ Φ hPhase s ρ c₀ hs hsρ hρ1 hc₀ m c W Y ψ χ hsite hsep f hf
  have hρ : 0 < ρ := hs.trans_le hsρ
  have hlam : 0 < s ^ (-2 : ℤ) := zpow_pos hs _
  have hscale : (s ^ (-2 : ℤ) * ρ)⁻¹ = s ^ 2 / ρ := by
    simp only [zpow_neg, zpow_ofNat]
    field_simp
  have hclose (O : Fin m) : |s ^ (-2 : ℤ) * ρ ^ 2 * (c O - c₀)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (mul_pos hlam (sq_pos_of_pos hρ))]
    calc
      _ ≤ (s ^ (-2 : ℤ) * ρ ^ 2) * (s / ρ) ^ 2 :=
        mul_le_mul_of_nonneg_left (hsite O).2.1 (by positivity)
      _ = 1 := by simp only [zpow_neg, zpow_ofNat]; field_simp
  have hphase' : br3_packet_preliminary_rate.SmoothBessel.Phase a₀ A σ ζ Φ :=
    ⟨hPhase.2.2.1, fun v p u => (hPhase.2.2.2.2.1 v p u).1,
      hPhase.2.2.2.2.2.1, hPhase.2.2.2.2.2.2⟩
  have hb := hAnalysis _ hlam σ hPhase.1 ζ Φ hphase' c₀ hc₀ ρ hρ hρ1
    m c W Y ψ χ (fun O => (hsite O).1) hclose
    (by simpa only [hscale] using hsep) (fun O => (hsite O).2.2) f hf
  have htest (O : Fin m) : ‖test Φ s ρ (c O) (W O) (Y O) (ψ O) f‖ =
      ρ⁻¹ * ‖∫ v, Complex.exp (Complex.I *
        ((s ^ (-2 : ℤ) * Φ (c O) (Y O) v : ℝ) : ℂ)) *
        ψ O (ρ⁻¹ • (v - W O)) * f v‖ := by
    rw [test, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp_rw [← htest] at hb
  rw [← br3_reference_phase_root_fourier_frame.Main.integral_norm_sq_eq hf] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith)
    (integral_nonneg fun _ => sq_nonneg _))

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2
