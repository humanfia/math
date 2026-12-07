import Submission.Obl.k4_native_base_flattening.UniformAveraging

/-!
The frozen resolution N is REAL, while the plank cover uses a NATURAL mesh
denominator. Enlarge the format base to ceil(N) before applying the accepted
uniform flattening theorem. The error is still bounded in the ORIGINAL N.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Obl.k4_native_base_flattening

noncomputable section

theorem nativeMixtureFormat_mono_base {n n' : ℝ} {M D : ℕ}
    {f : (Fin 7 → ℝ) → ℝ} (hpow : n ^ M ≤ n' ^ M)
    (hf : NativeMixtureFormat n M D f) : NativeMixtureFormat n' M D f := by
  obtain ⟨m, c, A, B, hm, hc, hA, hB, hsA, hsB, heq⟩ := hf
  refine ⟨m, c, A, B, hm.trans hpow, fun j => ⟨(hc j).1, (hc j).2.trans hpow⟩,
    ?_, ?_, fun j a ha i => (hsA j a ha i).trans hpow, hsB, heq⟩
  · intro j
    obtain ⟨mA, hmA, pA, hpA, bA, hmemA⟩ := hA j
    exact ⟨mA, hmA.trans hpow, pA, hpA, bA, hmemA⟩
  · intro j
    obtain ⟨mB, hmB, pB, hpB, bB, hmemB⟩ := hB j
    exact ⟨mB, hmB.trans hpow, pB, hpB, bB, hmemB⟩

/-- A genuine integer mesh works for every original formatted density.
Its exponent is fixed before resolution, coefficients, source and H. -/
theorem uniform_integer_native_flattening (M D q : ℕ) :
    ∃ H : ℕ, ∀ n : ℝ, 2 ≤ n → ∀ f : (Fin 7 → ℝ) → ℝ,
      NativeMixtureFormat n M D f →
      ∃ g : (Fin 7 → ℝ) → ℝ, Measurable g ∧
        (∀ x, 0 ≤ g x ∧ g x ≤ (⌈n⌉₊ : ℝ) ^ (2 * M)) ∧
        (∀ x y, (∀ i ∉ baseCoordinates, x i = y i) →
          (∀ i ∈ baseCoordinates,
            ⌊(((⌈n⌉₊ ^ H : ℕ) : ℝ) * x i)⌋ =
              ⌊(((⌈n⌉₊ ^ H : ℕ) : ℝ) * y i)⌋) → g x = g y) ∧
        Submission.Lib.K4ModelReduction.supportedInCube g ((⌈n⌉₊ : ℝ) ^ (M + 3)) ∧
        Submission.Lib.K4ModelReduction.densityL1Distance volume g f ≤
          ENNReal.ofReal ((n ^ q)⁻¹) := by
  obtain ⟨H, hflat⟩ := uniform_native_flattening M D q
  refine ⟨H, ?_⟩
  intro n hn f hf
  have hn0 : 0 ≤ n := by linarith
  have hceil : n ≤ (⌈n⌉₊ : ℝ) := Nat.le_ceil n
  have hceil2 : 2 ≤ (⌈n⌉₊ : ℝ) := hn.trans hceil
  have hf' : NativeMixtureFormat (⌈n⌉₊ : ℝ) M D f :=
    nativeMixtureFormat_mono_base (pow_le_pow_left₀ hn0 hceil _) hf
  obtain ⟨g, hg, hgb, hcell, hs, herr⟩ := hflat (⌈n⌉₊ : ℝ) hceil2 f hf'
  refine ⟨g, hg, hgb, ?_, hs, herr.trans ?_⟩
  · intro x y ho hc
    apply hcell x y ho
    simpa only [Nat.cast_pow] using hc
  · apply ENNReal.ofReal_le_ofReal
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hn0 hceil q)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
