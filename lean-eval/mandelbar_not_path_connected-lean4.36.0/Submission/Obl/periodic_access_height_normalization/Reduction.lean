import Submission.Port.RealIrreducible
import Submission.Obl.periodic_access_height_normalization.AccessTail

/-!
# Reduction: one normalized coordinate pair suffices

The frozen statement asks for the access-height property in *every* normalized
attracting/repelling coordinate pair. By `exists_critical_height` the eventual critical
height is the same for all attracting coordinates, and by `rep_eq_translate` and
`access_tail_of_absorbing` the access tail sits at the same heights in every repelling
parametrization. So it is enough to prove it for a single pair (`heightBound_all`), and the
height conclusion follows for every normalized pair.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.periodic_access_height_normalization

/-- **Normalization independence.** If the access-height property holds for one normalized
coordinate pair, it holds for every normalized coordinate pair. -/
theorem heightBound_all {c z : ℂ} {γ : ℝ → ℂ} (hD : Data c z) (hγ : Access c z γ)
    (h1 : ∃ (Φ₁ Ψ₁ : ℂ → ℂ) (U₁ : Set ℂ) (R₁ : ℝ), Att c z Φ₁ U₁ ∧ Rep c z Ψ₁ R₁ ∧
      HeightBound c z γ Φ₁ Ψ₁ R₁) :
    ∀ (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), Att c z Φ U → Rep c z Ψ R →
      HeightBound c z γ Φ Ψ R := by
  obtain ⟨-, hinj, hz5, -, hd1, hd2, ht⟩ := hD
  obtain ⟨t₀, ht₀⟩ := exists_critical_height hz5 hd1 hd2 hinj ht
  obtain ⟨Φ₁, Ψ₁, U₁, R₁, hA₁, hR₁, t, htev, hwit⟩ := h1
  have htt : t = t₀ := by
    obtain ⟨n, hn1, hn2⟩ := (htev.and (ht₀ Φ₁ U₁ hA₁)).exists
    rw [← hn1, hn2]
  intro Φ Ψ U R hA hR
  refine ⟨t₀, ht₀ Φ U hA, fun a => ?_⟩
  obtain ⟨Ψ₀, R₀, h₀, habs⟩ := standard_repelling hz5 hd1 hd2
  obtain ⟨b₁, M₁, hb₁⟩ := rep_eq_translate hz5 hd1 h₀ habs hR₁
  obtain ⟨b, Mb, hb⟩ := rep_eq_translate hz5 hd1 h₀ habs hR
  set M₂ : ℝ := max (max (M₁ + |b₁|) (R₁ + 2 + |b₁|)) (max (Mb + |b|) (R + 2 + |b|)) + 1
    with hM₂
  have e1 := le_max_left (M₁ + |b₁|) (R₁ + 2 + |b₁|)
  have e2 := le_max_right (M₁ + |b₁|) (R₁ + 2 + |b₁|)
  have e3 := le_max_left (Mb + |b|) (R + 2 + |b|)
  have e4 := le_max_right (Mb + |b|) (R + 2 + |b|)
  have e5 := le_max_left (max (M₁ + |b₁|) (R₁ + 2 + |b₁|)) (max (Mb + |b|) (R + 2 + |b|))
  have e6 := le_max_right (max (M₁ + |b₁|) (R₁ + 2 + |b₁|)) (max (Mb + |b|) (R + 2 + |b|))
  have f1 := neg_abs_le b₁
  have f2 := neg_abs_le b
  have f3 := le_abs_self b₁
  have f4 := le_abs_self b
  obtain ⟨a₂, ha₂⟩ := access_tail_of_absorbing hz5 hd1 h₀ habs hγ M₂
  obtain ⟨q, ξ₀, hq, hξ₀re, hξ₀, hξ₀t⟩ := hwit (min a a₂)
  obtain ⟨η, hη, he⟩ := ha₂ q (lt_of_lt_of_le hq (min_le_right _ _))
  -- the given witness is `η - b₁`
  have hid : ξ₀ = η - b₁ := by
    apply hR₁.2.1 (show ξ₀.re < -R₁ by linarith)
      (show (η - b₁).re < -R₁ by simp only [sub_re, ofReal_re]; linarith)
    rw [hξ₀, hb₁ (η - b₁) (by simp only [sub_re, ofReal_re]; linarith), sub_add_cancel, he]
  refine ⟨q, η - b, lt_of_lt_of_le hq (min_le_left _ _), ?_, ?_, ?_⟩
  · simp only [sub_re, ofReal_re]; linarith
  · rw [hb (η - b) (by simp only [sub_re, ofReal_re]; linarith), sub_add_cancel, he]
  · rw [hid, htt] at hξ₀t
    simpa only [sub_im, ofReal_im, sub_zero] using hξ₀t

end Submission.Obl.periodic_access_height_normalization
