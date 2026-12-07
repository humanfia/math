import Submission.Port.RealIrreducible
import Submission.Obl.root_repelling_loop_nonzero_height_band.RepellingHeights

open Set

namespace Submission.Obl.root_repelling_loop_nonzero_height_band

/-- Intermediate values along a curve are realized away from its initial point
if their height differs from the initial height. -/
theorem height_of_curve {c : ℂ} {Ψ : ℂ → ℂ} {R t : ℝ}
    (γ : C(unitInterval, ℂ))
    (hleft : ∀ s, (γ s).re < -R)
    (hescape : ∀ s, s ≠ 0 → Ψ (γ s) ∉ filledJulia c)
    (hbetween : t ∈ uIcc (γ 0).im (γ 1).im)
    (hne : t ≠ (γ 0).im) : EscapingHeight c Ψ R t := by
  have hcont : Continuous (fun s : unitInterval => (γ s).im) :=
    Complex.continuous_im.comp γ.continuous
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc
    (a := (0 : unitInterval)) (b := 1) hcont.continuousOn hbetween
  refine ⟨γ s, hleft s, hs, hescape s ?_⟩
  intro hzero
  subst s
  exact hne hs.symm

/-- Two curves, escaping except at their initial points of common height,
give a closed band of escaping heights with at most one exception. -/
theorem height_band_except_of_two_curves {c : ℂ} {Ψ : ℂ → ℂ} {R H h : ℝ}
    (γlo γhi : C(unitInterval, ℂ))
    (hlo_left : ∀ s, (γlo s).re < -R)
    (hhi_left : ∀ s, (γhi s).re < -R)
    (hlo_escape : ∀ s, s ≠ 0 → Ψ (γlo s) ∉ filledJulia c)
    (hhi_escape : ∀ s, s ≠ 0 → Ψ (γhi s) ∉ filledJulia c)
    (hlo_zero : (γlo 0).im = h) (hhi_zero : (γhi 0).im = h)
    (hlo_one : (γlo 1).im = -H) (hhi_one : (γhi 1).im = H)
    {t : ℝ} (ht : |t| ≤ H) (hne : t ≠ h) : EscapingHeight c Ψ R t := by
  rcases le_total t h with hle | hle
  · apply height_of_curve γlo hlo_left hlo_escape
    · rw [hlo_zero, hlo_one]
      exact mem_uIcc.mpr (Or.inr ⟨(abs_le.mp ht).1, hle⟩)
    · rwa [hlo_zero]
  · apply height_of_curve γhi hhi_left hhi_escape
    · rw [hhi_zero, hhi_one]
      exact mem_uIcc.mpr (Or.inl ⟨hle, (abs_le.mp ht).2⟩)
    · rwa [hhi_zero]

/-- Negation symmetry removes a possible exceptional height unless it is zero. -/
theorem nonzero_band_of_symmetric_except {P : ℝ → Prop} {H h : ℝ}
    (hsymm : ∀ t, P t → P (-t))
    (hband : ∀ t, |t| ≤ H → t ≠ h → P t)
    {t : ℝ} (ht : |t| ≤ H) (hne : t ≠ 0) : P t := by
  by_cases he : t = h
  · have hneg : -t ≠ h := by
      intro hneg
      apply hne
      linarith
    simpa only [neg_neg] using hsymm (-t) (hband (-t) (by simpa using ht) hneg)
  · exact hband t ht he

/-- The analytic and intermediate-value steps of the height-band theorem,
with the two escaping curves supplied explicitly. -/
theorem nonzero_height_band_of_two_curves {c : ℂ} {Ψ : ℂ → ℂ} {R H h : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hhalf : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (LeanEval.ComplexAnalysis.Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (γlo γhi : C(unitInterval, ℂ))
    (hlo_left : ∀ s, (γlo s).re < -R)
    (hhi_left : ∀ s, (γhi s).re < -R)
    (hlo_escape : ∀ s, s ≠ 0 → Ψ (γlo s) ∉ filledJulia c)
    (hhi_escape : ∀ s, s ≠ 0 → Ψ (γhi s) ∉ filledJulia c)
    (hlo_zero : (γlo 0).im = h) (hhi_zero : (γhi 0).im = h)
    (hlo_one : (γlo 1).im = -H) (hhi_one : (γhi 1).im = H)
    {t : ℝ} (ht : |t| ≤ H) (hne : t ≠ 0) : EscapingHeight c Ψ R t := by
  apply nonzero_band_of_symmetric_except (P := EscapingHeight c Ψ R)
    (fun _ ht => escapingHeight_neg hd hhalf ht) (h := h) (H := H) ?_ ht hne
  intro u hu hne
  exact height_band_except_of_two_curves γlo γhi hlo_left hhi_left hlo_escape hhi_escape
    hlo_zero hhi_zero hlo_one hhi_one hu hne

end Submission.Obl.root_repelling_loop_nonzero_height_band
