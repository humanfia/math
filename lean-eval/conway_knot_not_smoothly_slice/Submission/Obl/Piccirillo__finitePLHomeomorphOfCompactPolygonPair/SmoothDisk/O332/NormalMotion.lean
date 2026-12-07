import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Displacement

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.boundedAmplitude, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalMotion.lean:10-11, lib 73afa41051ce.
/-- Bounded reparametrization with a positive derivative at zero. -/
def boundedAmplitude (ℓ t : ℝ) : ℝ := ℓ * t / (1 + t ^ 2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.contDiff_boundedAmplitude, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalMotion.lean:13-16, lib 73afa41051ce.
lemma contDiff_boundedAmplitude (ℓ : ℝ) : ContDiff ℝ ∞ (boundedAmplitude ℓ) := by
  unfold boundedAmplitude
  exact (contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2))
    (fun t => ne_of_gt (by positivity))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.boundedAmplitude_zero, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalMotion.lean:18-19, lib 73afa41051ce.
@[simp] lemma boundedAmplitude_zero (ℓ : ℝ) : boundedAmplitude ℓ 0 = 0 := by
  simp [boundedAmplitude]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.abs_boundedAmplitude_lt, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalMotion.lean:21-28, lib 73afa41051ce.
lemma abs_boundedAmplitude_lt {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) :
    |boundedAmplitude ℓ t| < ℓ := by
  have hd : 0 < 1 + t ^ 2 := by positivity
  have ht : |t| < 1 + t ^ 2 := by
    have hsq := sq_nonneg (|t| - 1)
    nlinarith [abs_nonneg t, sq_abs t]
  rw [boundedAmplitude, abs_div, abs_mul, abs_of_pos hℓ, abs_of_pos hd, div_lt_iff₀ hd]
  exact mul_lt_mul_of_pos_left ht hℓ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.hasDerivAt_boundedAmplitude, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalMotion.lean:30-35, lib 73afa41051ce.
lemma hasDerivAt_boundedAmplitude (ℓ : ℝ) : HasDerivAt (boundedAmplitude ℓ) ℓ 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul ℓ).div
    ((hasDerivAt_const (0 : ℝ) 1).add ((hasDerivAt_id (0 : ℝ)).pow 2)) (by norm_num)
  convert h using 1
  · rfl
  · norm_num

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_normal_motion, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalMotion.lean:37-68, lib 73afa41051ce.
/-- A compactly supported normal displacement can be parametrized for all real
times. It keeps the complex coordinate exactly fixed. -/
theorem exists_normal_motion {χ : ℂ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) :
    ∃ ℓ > 0, ∃ H : ℝ → (ℂ × ℝ) ≃ₜ (ℂ × ℝ),
      (∀ t x, H t x = (x.1, x.2 + boundedAmplitude ℓ t * χ x)) ∧
      (∀ t, ContDiff ℝ ∞ (H t) ∧ ContDiff ℝ ∞ (H t).symm) ∧
      ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℝ) => H p.1 p.2) ∧
      (∀ x, H 0 x = x) ∧
      ∀ t x, x ∉ tsupport χ → H t x = x := by
  obtain ⟨δ, hδ, hdisp⟩ := exists_displacement_homeomorph hχ hc
  have ha (t : ℝ) : ‖((0 : ℂ), boundedAmplitude δ t)‖ < δ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using abs_boundedAmplitude_lt hδ t
  choose H hH hHs hHi using fun t => hdisp ((0 : ℂ), boundedAmplitude δ t) (ha t)
  have hform (t : ℝ) (x : ℂ × ℝ) :
      H t x = (x.1, x.2 + boundedAmplitude δ t * χ x) := by
    rw [hH]
    ext <;> simp [mul_comm]
  refine ⟨δ, hδ, H, hform, fun t => ⟨hHs t, hHi t⟩, ?_, ?_, ?_⟩
  · have heq : (fun p : ℝ × (ℂ × ℝ) => H p.1 p.2) =
        fun p => (p.2.1, p.2.2 + boundedAmplitude δ p.1 * χ p.2) := funext fun p => hform _ _
    rw [heq]
    exact (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add
        (((contDiff_boundedAmplitude δ).comp contDiff_fst).mul (hχ.comp contDiff_snd)))
  · intro x
    simp [hform]
  · intro t x hx
    have hχx : χ x = 0 := by
      by_contra hn
      exact hx (subset_closure hn)
    simp [hform, hχx]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
