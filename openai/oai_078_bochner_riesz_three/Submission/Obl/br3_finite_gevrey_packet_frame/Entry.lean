import Submission.Obl.br3_finite_gevrey_packet_frame.Pairing

open MeasureTheory

namespace Submission.Obl.br3_finite_gevrey_packet_frame

/-- The order-zero mixed estimate bounds every entry of the normalized frame. -/
theorem exists_frame_entry_bound (hMD : MixedDecay) {χ : E2 → ℝ} {K : ℝ}
    (hpart : SquarePartition χ K) (a₀ A R : ℝ)
    (ha₀ : 0 < a₀) (hA : 1 ≤ A) (hR : 1 ≤ R) (M : ℕ → ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (lam : ℝ), 2 ≤ lam →
      ∀ (a₁ σ : ℝ) (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ),
      (σ = 1 ∨ σ = -1) → PhaseClass a₀ a₁ A σ ζ Φ →
      ∀ s : ℝ, s = lam ^ (-(1 : ℝ) / 2) →
      ∀ (c ρ : ℝ) (W Y V X : E2) (ψ : E2 → ℂ),
      c ∈ Set.Icc (0 : ℝ) 1 → s ≤ ρ → ρ ≤ 1 → ‖W‖ ≤ R → ‖Y‖ ≤ R → Win R M ψ →
      ‖test Φ lam c ρ W Y ψ
        (atom Φ lam s V X (frameEta χ ζ Φ lam s V X))‖ ≤ T := by
  obtain ⟨T, hT, hentry⟩ := hMD a₀ A R 0 2 M
    (fun k => K ^ (k + 1) * (k.factorial : ℝ) ^ 3) 0 ha₀ hA hR
  refine ⟨T, hT, ?_⟩
  intro lam hlam a₁ σ ζ Φ hσ hphase s hs c ρ W Y V X ψ hc hsρ hρ1 hW hY hψ
  have hs0 := (Submission.Obl.br3_uniform_reference_root_windows.rho_facts hlam hs).1
  have hρ : 0 < ρ := hs0.trans_le hsρ
  have hb := hentry lam hlam a₁ σ ζ Φ hσ hphase s hs c ρ hc hsρ hρ1
    W Y V 0 (Submission.Obl.br3_uniform_reference_root_windows.modVec ζ V X)
    ψ (fun z => (χ z : ℂ)) hW hY (by simp) hψ (reference_window_win hpart)
  simp only [pow_zero, mul_one] at hb
  have ha : atom Φ lam s V X (frameEta χ ζ Φ lam s V X) =
      fun v => (5 : ℂ)⁻¹ * modAtom Φ lam s V 0
        (Submission.Obl.br3_uniform_reference_root_windows.modVec ζ V X)
        (fun z => (χ z : ℂ)) v :=
    funext (frameEta_atom χ ζ Φ lam hs0.ne' V X)
  rw [ha, test_const_mul, norm_mul]
  calc
    _ ≤ 1 * ‖test Φ lam c ρ W Y ψ (modAtom Φ lam s V 0
      (Submission.Obl.br3_uniform_reference_root_windows.modVec ζ V X)
      (fun z => (χ z : ℂ)))‖ := by gcongr; norm_num
    _ ≤ T * (s / ρ) := by simpa using hb
    _ ≤ T := mul_le_of_le_one_right hT ((div_le_one hρ).mpr hsρ)

end Submission.Obl.br3_finite_gevrey_packet_frame
