import Submission.Port.RealIrreducible
import Submission.Obl.root_repelling_loop_nonzero_height_band.HeightBand

-- v4.36 port: noncomputable section
noncomputable section


open Set Complex
open LeanEval.ComplexAnalysis

namespace Submission.Obl.root_repelling_loop_nonzero_height_band

theorem sub_nat_re_lt {R : ℝ} {ξ : ℂ} (hξ : ξ.re < -R) (n : ℕ) :
    (ξ - (n : ℂ)).re < -R := by
  simp only [sub_re, natCast_re]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem repelling_sub_nat_mem_filledJulia_iff {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hhalf : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    {ξ : ℂ} (hξ : ξ.re < -R) (n : ℕ) :
    Ψ (ξ - (n : ℂ)) ∈ filledJulia c ↔ Ψ ξ ∈ filledJulia c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← sub_sub]
    exact (repelling_sub_one_mem_filledJulia_iff hd hhalf (sub_nat_re_lt hξ n)).trans ih

/-- Escape after moving sufficiently far left. This describes escape in the
whole coordinate plane without assigning values to the coordinate outside
its half-plane of definition. -/
def TranslatedEscape (c : ℂ) (Ψ : ℂ → ℂ) (R : ℝ) (ξ : ℂ) : Prop :=
  ∃ n : ℕ, (ξ - (n : ℂ)).re < -R ∧ Ψ (ξ - (n : ℂ)) ∉ filledJulia c

/-- Any two sufficiently far left representatives have the same escape status. -/
theorem translated_mem_filledJulia_iff {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hhalf : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    {ξ : ℂ} {m n : ℕ}
    (hm : (ξ - (m : ℂ)).re < -R) (hn : (ξ - (n : ℂ)).re < -R) :
    Ψ (ξ - (m : ℂ)) ∈ filledJulia c ↔ Ψ (ξ - (n : ℂ)) ∈ filledJulia c := by
  have haux : ∀ {i j : ℕ}, i ≤ j → (ξ - (i : ℂ)).re < -R →
      (Ψ (ξ - (j : ℂ)) ∈ filledJulia c ↔ Ψ (ξ - (i : ℂ)) ∈ filledJulia c) := by
    intro i j hij hi
    have he : ξ - (j : ℂ) = ξ - (i : ℂ) - ((j - i : ℕ) : ℂ) := by
      rw [Nat.cast_sub hij]
      ring
    rw [he]
    exact repelling_sub_nat_mem_filledJulia_iff hd hhalf hi (j - i)
  rcases le_total m n with hmn | hnm
  · exact (haux hmn hm).symm
  · exact haux hnm hn

theorem translatedEscape_iff_at_shift {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hhalf : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    {ξ : ℂ} {n : ℕ} (hn : (ξ - (n : ℂ)).re < -R) :
    TranslatedEscape c Ψ R ξ ↔ Ψ (ξ - (n : ℂ)) ∉ filledJulia c := by
  constructor
  · rintro ⟨m, hm, hesc⟩ hbound
    exact hesc ((translated_mem_filledJulia_iff hd hhalf hm hn).mpr hbound)
  · intro hesc
    exact ⟨n, hn, hesc⟩

/-- Compactness supplies one integer for both complete curves. -/
theorem exists_uniform_left_translation (γ₁ γ₂ : C(unitInterval, ℂ)) (R : ℝ) :
    ∃ n : ℕ, (∀ s, (γ₁ s - (n : ℂ)).re < -R) ∧
      ∀ s, (γ₂ s - (n : ℂ)).re < -R := by
  obtain ⟨B₁, hB₁⟩ := (isCompact_range γ₁.continuous).bddAbove_image
    Complex.continuous_re.continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_range γ₂.continuous).bddAbove_image
    Complex.continuous_re.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (max B₁ B₂ + R)
  refine ⟨n, ?_, ?_⟩
  · intro s
    have hs : (γ₁ s).re ≤ B₁ := hB₁ (mem_image_of_mem _ (mem_range_self s))
    have hb := le_max_left B₁ B₂
    simp only [sub_re, natCast_re]
    linarith
  · intro s
    have hs : (γ₂ s).re ≤ B₂ := hB₂ (mem_image_of_mem _ (mem_range_self s))
    have hb := le_max_right B₁ B₂
    simp only [sub_re, natCast_re]
    linarith

/-- Two curves in the entire coordinate plane can be translated together into
the repelling half-plane before the closed-band argument is applied. -/
theorem nonzero_height_band_of_translated_curves {c : ℂ} {Ψ : ℂ → ℂ} {R H h : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hhalf : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (γlo γhi : C(unitInterval, ℂ))
    (hlo_escape : ∀ s, s ≠ 0 → TranslatedEscape c Ψ R (γlo s))
    (hhi_escape : ∀ s, s ≠ 0 → TranslatedEscape c Ψ R (γhi s))
    (hlo_zero : (γlo 0).im = h) (hhi_zero : (γhi 0).im = h)
    (hlo_one : (γlo 1).im = -H) (hhi_one : (γhi 1).im = H)
    {t : ℝ} (ht : |t| ≤ H) (hne : t ≠ 0) : EscapingHeight c Ψ R t := by
  obtain ⟨n, hnlo, hnhi⟩ := exists_uniform_left_translation γlo γhi R
  let δlo : C(unitInterval, ℂ) := γlo - ContinuousMap.const _ (n : ℂ)
  let δhi : C(unitInterval, ℂ) := γhi - ContinuousMap.const _ (n : ℂ)
  have himlo : ∀ s, (δlo s).im = (γlo s).im := by
    intro s
    simp [δlo]
  have himhi : ∀ s, (δhi s).im = (γhi s).im := by
    intro s
    simp [δhi]
  apply nonzero_height_band_of_two_curves hd hhalf δlo δhi hnlo hnhi
    (fun s hs => (translatedEscape_iff_at_shift hd hhalf (hnlo s)).mp (hlo_escape s hs))
    (fun s hs => (translatedEscape_iff_at_shift hd hhalf (hnhi s)).mp (hhi_escape s hs))
    (h := h) (H := H) ?_ ?_ ?_ ?_ ht hne
  · rw [himlo, hlo_zero]
  · rw [himhi, hhi_zero]
  · rw [himlo, hlo_one]
  · rw [himhi, hhi_one]

end Submission.Obl.root_repelling_loop_nonzero_height_band
