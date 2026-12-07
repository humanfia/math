import Submission.Port.RealIrreducible
import Submission.Obl.root_repelling_loop_nonzero_height_band.AccessReduction
import Submission.Obl.root_repelling_loop_nonzero_height_band.EscapeTopology

open Set Complex
open LeanEval.ComplexAnalysis

namespace Submission.Obl.root_repelling_loop_nonzero_height_band

/-- It is enough to construct common accesses for the two actual components
of the escaping set; their openness and connectedness need not be supplied. -/
theorem nonzero_height_band_of_common_component_access
    {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {p u : ℂ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hhalf : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (hure : u.re < -R - 2) (huesc : Ψ u ∉ filledJulia c)
    (hpU : AccessibleFrom
      (pathComponentIn {ξ | TranslatedEscape c Ψ R ξ} u) p)
    (hpV : AccessibleFrom
      (pathComponentIn {ξ | TranslatedEscape c Ψ R ξ}
        (starRingEnd ℂ u + 1 / 2)) p)
    {t : ℝ} (ht : |t| ≤ |u.im|) (hne : t ≠ 0) : EscapingHeight c Ψ R t := by
  let E : Set ℂ := {ξ | TranslatedEscape c Ψ R ξ}
  have hE : IsOpen E := isOpen_translatedEscape hd
  have hu : u ∈ E := by
    refine ⟨0, ?_, ?_⟩
    · simpa only [Nat.cast_zero, sub_zero] using (show u.re < -R by linarith)
    · simpa only [Nat.cast_zero, sub_zero] using huesc
  have hv : starRingEnd ℂ u + 1 / 2 ∈ E := by
    refine ⟨0, ?_, ?_⟩
    · simp only [Nat.cast_zero, sub_zero, add_re, conj_re, div_ofNat_re, one_re]
      linarith
    · simp only [Nat.cast_zero, sub_zero]
      rw [← hhalf u (by linarith), iterate_mem_filledJulia_iff]
      exact huesc
  exact nonzero_height_band_of_common_access hd hhalf
    (hE.pathComponentIn u) (isPathConnected_pathComponentIn hu).isConnected
    (hE.pathComponentIn _) (isPathConnected_pathComponentIn hv).isConnected
    (fun ξ h => (show ξ ∈ E from pathComponentIn_subset h))
    (fun ξ h => (show ξ ∈ E from pathComponentIn_subset h))
    hpU hpV (mem_pathComponentIn_self hu) (mem_pathComponentIn_self hv) ht hne

end Submission.Obl.root_repelling_loop_nonzero_height_band
