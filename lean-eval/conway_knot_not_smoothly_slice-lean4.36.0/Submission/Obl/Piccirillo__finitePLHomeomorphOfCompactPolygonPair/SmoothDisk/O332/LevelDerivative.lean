import Mathlib

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.fderiv_eq_mul_re_of_zero_plane, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/LevelDerivative.lean:10-31, lib 73afa41051ce.
theorem fderiv_eq_mul_re_of_zero_plane {g : ℂ × ℝ → ℝ} {W : Set (ℂ × ℝ)}
    (hW : IsOpen W) {x : ℂ × ℝ} (hx : x ∈ W) (hxre : x.1.re = 0)
    (hg : DifferentiableAt ℝ g x)
    (hzero : ∀ y ∈ W, y.1.re = 0 → g y = 0) :
    ∀ v : ℂ × ℝ, fderiv ℝ g x v = fderiv ℝ g x (1, 0) * v.1.re := by
  have hkill (v : ℂ × ℝ) (hv : v.1.re = 0) : fderiv ℝ g x v = 0 := by
    have hc : Continuous (fun t : ℝ => x + t • v) := continuous_const.add (continuous_id.smul continuous_const)
    have he : (fun t : ℝ => g (x + t • v)) =ᶠ[𝓝 0] fun _ => 0 := by
      have hxc : x + (0 : ℝ) • v ∈ W := by simpa using hx
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hW.mem_nhds hxc)] with t ht
      apply hzero _ ht
      simp [hxre, hv, Complex.smul_re]
    have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
    have hg' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by simpa using hg.hasFDerivAt
    have hd := hg'.comp_hasDerivAt 0 hl
    exact (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  intro v
  have hw : (v - v.1.re • ((1 : ℂ), (0 : ℝ))).1.re = 0 := by simp [Complex.smul_re]
  have h := hkill _ hw
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
  exact h.trans (mul_comm _ _)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_nonzero_level_coefficient, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/LevelDerivative.lean:33-44, lib 73afa41051ce.
theorem exists_nonzero_level_coefficient {g : ℂ × ℝ → ℝ} {W : Set (ℂ × ℝ)}
    (hW : IsOpen W) {x : ℂ × ℝ} (hx : x ∈ W) (hxre : x.1.re = 0)
    (hg : DifferentiableAt ℝ g x) (hreg : fderiv ℝ g x ≠ 0)
    (hzero : ∀ y ∈ W, y.1.re = 0 → g y = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v : ℂ × ℝ, fderiv ℝ g x v = c * v.1.re := by
  have h := fderiv_eq_mul_re_of_zero_plane hW hx hxre hg hzero
  refine ⟨fderiv ℝ g x (1, 0), ?_, h⟩
  intro hc
  apply hreg
  apply ContinuousLinearMap.ext
  intro v
  simpa [hc] using h v

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
