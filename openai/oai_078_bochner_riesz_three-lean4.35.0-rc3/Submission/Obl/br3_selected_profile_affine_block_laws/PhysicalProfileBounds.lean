/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalProfileBounds.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PhysicalProfileBounds.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/PhysicalProfileBounds.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DataBounds
import Submission.Obl.br3_selected_profile_affine_block_laws.LabelPrefixes
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedFrames

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open scoped Classical

lemma particleFrame_abs_le {c R D : ℝ} {V A : ℂ}
    (hc : |c| ≤ 1) (hR : |R| ≤ 1) (hV : ‖V‖ ≤ D) (hA : ‖A‖ ≤ D) :
    ∀ k, |particleFrame c R V A k| ≤ 4 * D := by
  have hD : 0 ≤ D := (norm_nonneg V).trans hV
  have hraw : ∀ k : Fin 4, |(![V.re, A.re, V.im, A.im] : Fin 4 → ℝ) k| ≤ D := by
    intro k
    fin_cases k
    · exact (Complex.abs_re_le_norm V).trans hV
    · exact (Complex.abs_re_le_norm A).trans hA
    · exact (Complex.abs_im_le_norm V).trans hV
    · exact (Complex.abs_im_le_norm A).trans hA
  rw [particleFrame_eq_blockShear]
  simpa only [show (1 + (1 : ℝ)) ^ 2 = 4 by norm_num] using
    blockShear_coordinate_bound zero_le_one hD hc (by simpa only [abs_neg] using hR) _ hraw

section

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

lemma matchedLabelGrid_zero_card_le (ρ m : ℝ) (time normal : Ω → ℝ)
    (htime : ∀ ω, |time ω| ≤ 1) (hnormal : ∀ ω, |normal ω| ≤ 1) :
    (Finset.univ.image (matchedLabelGrid ρ m 0 time normal)).card ≤ 9 := by
  have hf : ∀ ω k, |matchedLabelGrid ρ m 0 time normal ω k| ≤ (1 : ℤ) := by
    intro ω k
    fin_cases k
    · simpa [matchedLabelGrid, dataDepthGrid, scalarDepthBin, parameterDepthLevel_zero] using
        floor_abs_le_nat 1 (by simpa only [Nat.cast_one] using htime ω)
    · simpa [matchedLabelGrid, dataDepthGrid, scalarDepthBin, parameterDepthLevel_zero] using
        floor_abs_le_nat 1 (by simpa only [Nat.cast_one] using hnormal ω)
  simpa using finite_grid_image_card_le (matchedLabelGrid ρ m 0 time normal) 1 hf

/-- Bounded physical particles and the initial common prefix give a
uniform anchor for the full profile, with no particle-alphabet term. -/
lemma physical_profile_initial_anchor (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) {ρ m : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hℓ : 1 ≤ Real.log (1 / ρ))
    (time normal c R : Ω → ℝ) (V A : Ω → ℂ) (N : ℕ)
    (htime : ∀ ω, |time ω| ≤ 1) (hnormal : ∀ ω, |normal ω| ≤ 1)
    (hc : ∀ ω, |c ω| ≤ 1) (hR : ∀ ω, |R ω| ≤ 1)
    (hV : ∀ ω, ‖V ω‖ ≤ (N : ℝ)) (hA : ∀ ω, ‖A ω‖ ≤ (N : ℝ)) :
    |finiteObservationDepthProfile μ particle
      (finiteGridTag (matchedLabelGrid ρ m 0 time normal)) ρ
      (fun ω => particleFrame (c ω) (R ω) (V ω) (A ω)) 0| ≤
        Real.log (((8 * N + 1) ^ 4 : ℕ) : ℝ) + Real.log 9 := by
  have hcard : Fintype.card (Finset.univ.image (matchedLabelGrid ρ m 0 time normal)) ≤ 9 := by
    simpa using matchedLabelGrid_zero_card_le ρ m time normal htime hnormal
  have hdata : ∀ᵐ ω ∂μ, ∀ k,
      |particleFrame (c ω) (R ω) (V ω) (A ω) k| ≤ ((4 * N : ℕ) : ℝ) := by
    apply Filter.Eventually.of_forall
    intro ω k
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      particleFrame_abs_le (hc ω) (hR ω) (hV ω) (hA ω) k
  have hh := finiteObservationDepthProfile_zero_bounds μ particle
    (finiteGridTag (matchedLabelGrid ρ m 0 time normal)) hρ hρ1
    (fun ω => particleFrame (c ω) (R ω) (V ω) (A ω)) (4 * N) 9 hcard hdata
  have heq : 2 * (4 * N) + 1 = 8 * N + 1 := by ring
  rw [heq] at hh
  have hlog : 0 ≤ Real.log (((8 * N + 1) ^ 4 : ℕ) : ℝ) + Real.log 9 := by
    apply add_nonneg
    · apply Real.log_nonneg
      have hp : 0 < (8 * N + 1) ^ 4 := by positivity
      exact_mod_cast Nat.succ_le_of_lt hp
    · exact Real.log_nonneg (by norm_num)
  rw [abs_of_nonneg hh.1]
  exact hh.2.trans ((div_le_iff₀ (lt_of_lt_of_le zero_lt_one hℓ)).mpr
    (le_mul_of_one_le_right hlog hℓ))

end

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
