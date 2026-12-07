import Submission.Port.RealIrreducible
import Submission.Obl.root_repelling_loop_nonzero_height_band.TranslatedCurves
import Submission.Obl.parabolic_characteristic_component_properties.Bounded

open Set Complex Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.root_repelling_loop_nonzero_height_band

theorem norm_le_of_mem_filledJulia {c w : ℂ} (hw : w ∈ filledJulia c) :
    ‖w‖ ≤ ‖c‖ + 2 := by
  obtain ⟨M, hM⟩ := hw
  by_contra h
  have hlarge : ‖c‖ + 2 ≤ ‖w‖ := (lt_of_not_ge h).le
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hesc := parabolic_characteristic_component_properties.linear_escape hlarge n
  have hb := hM n
  linarith [norm_nonneg w]

theorem filledJulia_eq_iInter (c : ℂ) :
    filledJulia c = ⋂ n : ℕ, {w : ℂ | ‖(Tantibar c)^[n] w‖ ≤ ‖c‖ + 2} := by
  ext w
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · intro hw n
    exact norm_le_of_mem_filledJulia ((iterate_mem_filledJulia_iff c w n).mpr hw)
  · intro hw
    exact ⟨‖c‖ + 2, hw⟩

theorem isClosed_filledJulia (c : ℂ) : IsClosed (filledJulia c) := by
  rw [filledJulia_eq_iInter]
  apply isClosed_iInter
  intro n
  have hcont : Continuous (fun w : ℂ => (Tantibar c)^[n] w) :=
    (Submission.Seed.Mandelbar.continuous_iterate_tantibar n).comp
      (continuous_const.prodMk continuous_id)
  exact isClosed_le hcont.norm continuous_const

theorem isCompact_filledJulia (c : ℂ) : IsCompact (filledJulia c) := by
  apply (isCompact_closedBall (0 : ℂ) (‖c‖ + 2)).of_isClosed_subset
    (isClosed_filledJulia c)
  intro w hw
  simpa only [mem_closedBall, dist_zero_right] using norm_le_of_mem_filledJulia hw

theorem isOpen_repelling_escape {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) :
    IsOpen {ξ : ℂ | ξ.re < -R ∧ Ψ ξ ∉ filledJulia c} :=
  hd.continuousOn.isOpen_inter_preimage (isOpen_leftHalfPlane R)
    (isClosed_filledJulia c).isOpen_compl

theorem isOpen_translatedEscape {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) :
    IsOpen {ξ : ℂ | TranslatedEscape c Ψ R ξ} := by
  have heq : {ξ : ℂ | TranslatedEscape c Ψ R ξ} =
      ⋃ n : ℕ, (fun ξ : ℂ => ξ - (n : ℂ)) ⁻¹'
        {ξ : ℂ | ξ.re < -R ∧ Ψ ξ ∉ filledJulia c} := by
    ext ξ
    simp only [mem_ofPred_eq, TranslatedEscape, mem_iUnion, mem_preimage]
  rw [heq]
  exact isOpen_iUnion (fun n => (isOpen_repelling_escape hd).preimage
    (continuous_id.sub continuous_const))

/-- The set of escaping heights is open because imaginary-part projection is
an open map. -/
theorem isOpen_escapingHeights {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) :
    IsOpen {t : ℝ | EscapingHeight c Ψ R t} := by
  have heq : {t : ℝ | EscapingHeight c Ψ R t} =
      Complex.im '' {ξ : ℂ | ξ.re < -R ∧ Ψ ξ ∉ filledJulia c} := by
    ext t
    constructor
    · rintro ⟨ξ, hξ, him, he⟩
      exact ⟨ξ, ⟨hξ, he⟩, him⟩
    · rintro ⟨ξ, ⟨hξ, he⟩, him⟩
      exact ⟨ξ, hξ, him, he⟩
  rw [heq]
  exact Complex.isOpenMap_im _ (isOpen_repelling_escape hd)

end Submission.Obl.root_repelling_loop_nonzero_height_band
