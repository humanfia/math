import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.DirectStrip
import Submission.Obl.br3_packet_preliminary_rate.MovingWindows
import Submission.Obl.br3_strong_of_restricted_measurable.KernelOperator

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2

open MeasureTheory Finset

/-- Time transport stays within one uniform window class. A supported
measurable representative permits the common-mode comparison for every L2 input. -/
theorem stripAnalysis_of_continuousNormalStrip_direct
    (hNormal : ContinuousNormalStrip) : StripAnalysis := by
  intro R a₀ a₁ A M J hR ha₀ hJ
  obtain ⟨M', hmove⟩ := br3_packet_preliminary_rate.exists_moved_window_bounds A M 1 R
  obtain ⟨C, hC, hfixed⟩ := exists_fixed_strip hNormal R a₀ a₁ A M' J hR ha₀
  refine ⟨C, hC, ?_⟩
  intro σ ζ Φ hPhase s ρ c₀ U V X f hs hsρ hρ1 hc₀ hf hfs m c W Y ψ χ hsite hsep
  have hρ : 0 < ρ := hs.trans_le hsρ
  let P : Fin m → Plane := fun O => Y O + (c₀ - c O) • W O
  let ψ' : Fin m → Plane → ℂ := fun O =>
    br3_packet_preliminary_rate.movedWindow Φ (s ^ (-2 : ℤ)) c₀ (c O) ρ (W O) (Y O) (ψ O)
  have hclose (O : Fin m) : |s ^ (-2 : ℤ) * ρ ^ 2 * (c O - c₀)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (mul_pos (zpow_pos hs _) (sq_pos_of_pos hρ))]
    calc
      _ ≤ (s ^ (-2 : ℤ) * ρ ^ 2) * (s / ρ) ^ 2 :=
        mul_le_mul_of_nonneg_left (hsite O).2.1 (by positivity)
      _ = 1 := by simp only [zpow_neg, zpow_ofNat]; field_simp
  have hψ' (O : Fin m) : Window R M' (ψ' O) :=
    hmove ζ Φ hPhase.2.2.1 hPhase.2.2.2.2.2.1 hPhase.2.2.2.2.2.2
      (s ^ (-2 : ℤ)) c₀ (c O) ρ (W O) (Y O) (ψ O)
      hc₀ (hsite O).1 hρ.le hρ1 (hclose O) (hsite O).2.2.2.1
  let Kv : Set Plane := {v | ‖v - V‖ ≤ R * ρ ∧ |(U (v - V)) 1| ≤ s}
  have hfzero (v : Plane) (hv : v ∉ Kv) : f v = 0 := by
    by_contra hn
    exact hv (hfs v hn)
  obtain ⟨g, hgm, hgf, hgz⟩ :=
    br3_strong_of_restricted_measurable.exists_stronglyMeasurable_ae_eq_vanishing
      hf.aestronglyMeasurable hfzero
  have hg : MemLp g 2 := (memLp_congr_ae hgf).mpr hf
  have hgfs (v : Plane) (hv : g v ≠ 0) :
      ‖v - V‖ ≤ R * ρ ∧ |(U (v - V)) 1| ≤ s := by
    by_contra hn
    exact hv (hgz v hn)
  have hb := hfixed σ ζ Φ hPhase s ρ c₀ U V X g hs hsρ hρ1 hc₀ hgm.measurable hg hgfs
    m W P ψ' χ (fun O => ⟨(hsite O).2.2.1, hψ' O, (hsite O).2.2.2.2⟩) hsep
  have htest (O : Fin m) : test Φ s ρ (c O) (W O) (Y O) (ψ O) f =
      test Φ s ρ c₀ (W O) (P O) (ψ' O) g := by
    unfold test
    congr 1
    apply integral_congr_ae
    filter_upwards [hgf] with v hv
    rw [hv]
    exact congrArg (fun k : ℂ => k * f v)
      (br3_packet_preliminary_rate.kernel_eq_movedWindow Φ (s ^ (-2 : ℤ))
        c₀ (c O) hρ.ne' (W O) (Y O) (ψ O) v)
  have henergy : (∫ v, ‖g v‖ ^ 2) = ∫ v, ‖f v‖ ^ 2 :=
    integral_congr_ae (hgf.mono fun v hv => congrArg (fun z : ℂ => ‖z‖ ^ 2) hv)
  simp_rw [← htest] at hb
  rwa [henergy] at hb

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2
