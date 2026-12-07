import Mathlib

/-!
# The one-dimensional logic of the closing argument

Along a curve from a maximum point `x₀` of `S`, parametrized on `[0, 1]` with length function
`ℓ` (continuous, nondecreasing, `ℓ 0 = 0`), the values `f s = S(γ s)` satisfy
`|f s - f s'| ≤ L |ℓ s - ℓ s'|`. If every initial segment along which `f ≥ m` has length at
most `Λ` (Myers), and `L Λ'` is small for some `Λ' > Λ`, then `f` stays above `S(x₀) - L Λ'`.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace MyersLogic

open Set

/-- The closing argument along one curve. -/
theorem closing_along_curve (f ℓ : ℝ → ℝ) (S₀ L Λ Λ' m : ℝ)
    (hℓc : ContinuousOn ℓ (Icc 0 1)) (hℓ0 : ℓ 0 = 0) (hℓm : MonotoneOn ℓ (Icc 0 1))
    (hf0 : f 0 = S₀) (hL : 0 ≤ L)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, |f s - f 0| ≤ L * ℓ s)
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ < Λ') (hm : S₀ - L * Λ' ≥ m)
    (hmyers : ∀ s ∈ Icc (0 : ℝ) 1, (∀ s' ∈ Icc 0 s, m ≤ f s') → ℓ s ≤ Λ) :
    S₀ - L * Λ' ≤ f 1 := by
  by_cases h1 : ℓ 1 ≤ Λ'
  · have := hlip 1 ⟨zero_le_one, le_rfl⟩
    have h2 : L * ℓ 1 ≤ L * Λ' := mul_le_mul_of_nonneg_left h1 hL
    have := (abs_le.mp this).1
    linarith
  · -- the length reaches `Λ'` at some parameter `s₁ < 1`
    push_neg at h1
    have hΛ'0 : 0 ≤ Λ' := by linarith
    obtain ⟨s₁, hs₁, hℓs₁⟩ : ∃ s₁ ∈ Icc (0 : ℝ) 1, ℓ s₁ = Λ' :=
      intermediate_value_Icc zero_le_one hℓc ⟨by rw [hℓ0]; exact hΛ'0, h1.le⟩
    -- along `[0, s₁]` the values stay above `m`
    have hstay : ∀ s' ∈ Icc 0 s₁, m ≤ f s' := by
      intro s' hs'
      have hs'I : s' ∈ Icc (0 : ℝ) 1 := ⟨hs'.1, hs'.2.trans hs₁.2⟩
      have hℓle : ℓ s' ≤ ℓ s₁ := hℓm hs'I hs₁ hs'.2
      have := (abs_le.mp (hlip s' hs'I)).1
      have h2 : L * ℓ s' ≤ L * Λ' := mul_le_mul_of_nonneg_left (hℓs₁ ▸ hℓle) hL
      linarith
    have := hmyers s₁ hs₁ hstay
    linarith

end MyersLogic

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
