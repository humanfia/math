/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedPath.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Lib.BR3DepthProfiles.AspectRigidity
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Rademacher

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Set Filter MeasureTheory

/-- Once the aspect is matched, the two original nesting inequalities
control both sides of every increment of the minimum depth. -/
theorem matched_path_increment {b a : ℝ → ℝ} {m : ℝ}
    (hb : AntitoneOn b (Icc 0 1)) (ha : MonotoneOn (fun u => a u + u) (Icc 0 1))
    (hmatch : ∀ u ∈ Icc (0 : ℝ) 1, a u - b u = m * u)
    {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hrt : r ≤ t) :
    0 ≤ b r - b t ∧ b r - b t ≤ (1 + m) * (t - r) := by
  have h₁ := hb hr ht hrt
  have h₂ := ha hr ht hrt
  have hmr := hmatch r hr
  have hmt := hmatch t ht
  constructor <;> nlinarith

theorem matched_path_lipschitzOn {b a : ℝ → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hb : AntitoneOn b (Icc 0 1)) (ha : MonotoneOn (fun u => a u + u) (Icc 0 1))
    (hmatch : ∀ u ∈ Icc (0 : ℝ) 1, a u - b u = m * u) :
    LipschitzOnWith (⟨1 + m, by linarith⟩ : NNReal) b (Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro r hr t ht
  rcases le_total r t with hrt | htr
  · have hh := matched_path_increment hb ha hmatch hr ht hrt
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg hh.1, abs_of_nonpos (sub_nonpos.mpr hrt)]
    change b r - b t ≤ (1 + m) * -(r - t)
    nlinarith [hh.2]
  · have hh := matched_path_increment hb ha hmatch ht hr htr
    rw [dist_comm (b r), dist_comm r, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg hh.1, abs_of_nonpos (sub_nonpos.mpr htr)]
    change b t - b r ≤ (1 + m) * -(t - r)
    nlinarith [hh.2]

/-- Extend the selected path globally without changing any of its
values on the time interval. The derivative bounds then hold at every
interior time, including points where the derivative is defined as zero. -/
theorem exists_matched_path_extension {b a : ℝ → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hb : AntitoneOn b (Icc 0 1)) (ha : MonotoneOn (fun u => a u + u) (Icc 0 1))
    (hmatch : ∀ u ∈ Icc (0 : ℝ) 1, a u - b u = m * u)
    (hrange : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ b u ∧ b u + (1 + m) * u ≤ 1 + m) :
    ∃ b' : ℝ → ℝ, LipschitzWith (⟨1 + m, by linarith⟩ : NNReal) b' ∧
      EqOn b b' (Icc 0 1) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ b' u ∧ b' u + (1 + m) * u ≤ 1 + m) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ -deriv b' u ∧ -deriv b' u ≤ 1 + m) := by
  obtain ⟨b', hb'lip, heq⟩ := (matched_path_lipschitzOn hm hb ha hmatch).extend_real
  have hanti : AntitoneOn b' (Icc 0 1) := by
    intro u hu v hv huv
    rw [← heq hu, ← heq hv]
    exact hb hu hv huv
  refine ⟨b', hb'lip, heq, ?_, ?_⟩
  · intro u hu
    rw [← heq ⟨hu.1.le, hu.2.le⟩]
    exact hrange u hu
  · intro u hu
    have hsign := hanti.derivWithin_nonpos (x := u)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)] at hsign
    have hnorm : |deriv b' u| ≤ 1 + m := by
      simpa using! norm_deriv_le_of_lipschitz hb'lip (x₀ := u)
    exact ⟨neg_nonneg.mpr hsign, (neg_le_abs _).trans hnorm⟩

/-- Positive conditional orientation growth transfers to a positive time
rate once the zero conditional orientation costs have been removed. -/
theorem positive_time_derivative {S : ℝ → ℝ} {κ : ℝ}
    (hS : LipschitzWith 1 S) (hκ : 0 < κ)
    (hgrowth : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      u < v → κ * (v - u) ≤ S v - S u) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), 0 < deriv S u ∧ deriv S u ≤ 1 := by
  have hmono : MonotoneOn (fun u => S u - κ * u) (Ioo 0 1) := by
    intro u hu v hv huv
    rcases huv.eq_or_lt with rfl | huv
    · exact le_rfl
    · have hh := hgrowth u hu v hv huv
      nlinarith
  filter_upwards [ae_restrict_of_ae hS.ae_differentiableAt,
    ae_restrict_mem measurableSet_Ioo] with u hdu hu
  have hnonneg := hmono.derivWithin_nonneg (x := u)
  rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hu)] at hnonneg
  have hd : HasDerivAt (fun v => S v - κ * v) (deriv S u - κ) u := by
    simpa using! hdu.hasDerivAt.sub ((hasDerivAt_id u).const_mul κ)
  rw [hd.deriv] at hnonneg
  have hnorm : |deriv S u| ≤ 1 := by
    simpa using norm_deriv_le_of_lipschitz hS (x₀ := u)
  exact ⟨lt_of_lt_of_le hκ (by linarith), (le_abs_self _).trans hnorm⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
