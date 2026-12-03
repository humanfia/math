/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AngleChains.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o063, branch x0237, commit bdcfae2.
Source: Submission/Obl/br3_compact_positive_aspect_rate_improvement/AngleChains.lean. Written in this workspace by x0237.
Original attributions retained below; relocated to o134 by x0483.
The limiting chain theorem is generalized here to arbitrary changing finite sample types.
-/

import Submission.Obl.br3_near_extremizer_coarse_angle_selection.PairGeometry
import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped Classical Topology
open Finset Filter
open Submission.Lib.BR3Transport
open Submission.Obl.br3_near_extremizer_coarse_angle_selection (unit_div_eq)

/-- Angular sine is subadditive along unit frames, including the
projective ambiguity between a frame and its negative. -/
theorem unit_frame_sine_triangle {u v w : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |(v * star u).im| ≤ |(v * star w).im| + |(w * star u).im| := by
  have hw0 : w ≠ 0 := by intro hz; simp [hz] at hw
  have hinv : w⁻¹ = star w := by simpa only [one_div, one_mul] using (unit_div_eq hw (s := (1 : ℂ)))
  have heq : (v * star w) * (w * star u) = v * star u := by
    rw [← hinv]
    field_simp
  have hx : ‖v * star w‖ = 1 := by rw [norm_mul, norm_star, hv, hw, one_mul]
  have hs : ‖w * star u‖ = 1 := by rw [norm_mul, norm_star, hw, hu, one_mul]
  have hb := (rotated_rectangle_bounds
    (show |(w * star u).re| ≤ 1 from (Complex.abs_re_le_norm _).trans_eq hs)
    (show |(w * star u).im| ≤ 1 from (Complex.abs_im_le_norm _).trans_eq hs)
    (le_rfl : |(w * star u).im| ≤ |(w * star u).im|)
    (show |(v * star w).re| ≤ 1 from (Complex.abs_re_le_norm _).trans_eq hx)
    (le_rfl : |(v * star w).im| ≤ |(v * star w).im|)).2
  rw [heq, one_mul] at hb
  linarith only [hb]

/-- A finite chain costs its length as a multiplicative width constant,
with no multiplication of the depth exponent. -/
theorem unit_frame_chain_sine_le (q : ℕ) (R : ℕ → ℂ)
    (hR : ∀ j, j ≤ q → ‖R j‖ = 1) :
    |(R q * star (R 0)).im| ≤ ∑ j ∈ range q, |(R (j + 1) * star (R j)).im| := by
  induction q with
  | zero => simp [Complex.mul_im, mul_comm]
  | succ q ih =>
    have hh := unit_frame_sine_triangle (hR 0 (by omega)) (hR (q + 1) le_rfl) (hR q (by omega))
    have hi := ih (fun j hj => hR j (by omega))
    rw [sum_range_succ]
    linarith only [hh, hi]

/-- A large endpoint angle forces a large adjacent angle. The extra one
in the width factor keeps the event boundaries harmless. -/
theorem unit_frame_chain_bad_edge (q : ℕ) (R : ℕ → ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hR : ∀ j, j ≤ q → ‖R j‖ = 1)
    (hbad : ((q : ℝ) + 1) * δ ≤ |(R q * star (R 0)).im|) :
    ∃ j ∈ range q, δ ≤ |(R (j + 1) * star (R j)).im| := by
  by_contra hn
  push Not at hn
  have hh := unit_frame_chain_sine_le q R hR
  have hsum : (∑ j ∈ range q, |(R (j + 1) * star (R j)).im|) ≤ (q : ℝ) * δ := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      sum_le_sum (fun j hj => (hn j hj).le)
  nlinarith only [hh, hsum, hbad, hδ]

/-- The endpoint exceptional mass is bounded by the sum of the finitely
many adjacent exceptional masses on the SAME current sample law. -/
theorem finite_chain_angle_event_mass {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (q : ℕ) (R : ℕ → Ω → ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hR : ∀ ω, 0 < p ω → ∀ j, j ≤ q → ‖R j ω‖ = 1) :
    (∑ ω, if ((q : ℝ) + 1) * δ ≤ |(R q ω * star (R 0 ω)).im| then p ω else 0) ≤
      ∑ j ∈ range q, ∑ ω, if δ ≤ |(R (j + 1) ω * star (R j ω)).im| then p ω else 0 := by
  classical
  calc
    _ ≤ ∑ ω, ∑ j ∈ range q, if δ ≤ |(R (j + 1) ω * star (R j ω)).im| then p ω else 0 := by
      apply sum_le_sum
      intro ω _
      by_cases hω : 0 < p ω
      · by_cases hb : ((q : ℝ) + 1) * δ ≤ |(R q ω * star (R 0 ω)).im|
        · obtain ⟨j, hj, hbad⟩ := unit_frame_chain_bad_edge q (fun j => R j ω) hδ (hR ω hω) hb
          rw [ite_eq_left hb]
          have hh := single_le_sum (f := fun j => if δ ≤ |(R (j + 1) ω * star (R j ω)).im| then p ω else 0)
            (fun j _ => by split_ifs <;> positivity) hj
          simpa only [ite_eq_left hbad] using hh
        · rw [ite_eq_right hb]
          exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
      · have hz : p ω = 0 := le_antisymm (le_of_not_gt hω) (hp ω)
        simp [hz]
    _ = _ := sum_comm

/-- Finitely many adjacent coherence limits give endpoint coherence at
every slightly smaller depth. The chain is fixed at this inner limit;
its length does not diminish the resulting depth. -/
theorem finite_chain_angle_event_tendsto_zero {Ω : ℕ → Type*} [∀ l, Fintype (Ω l)] {d ν : ℝ}
    (q : ℕ) (ρ : ℕ → ℝ) (hρ : ∀ l, 0 < ρ l) (hρlim : Tendsto ρ atTop (𝓝 0)) (hν : 0 < ν)
    (p : ∀ l, Ω l → ℝ) (hp : ∀ l ω, 0 ≤ p l ω)
    (R : ∀ l, ℕ → Ω l → ℂ)
    (hR : ∀ l ω, 0 < p l ω → ∀ j, j ≤ q → ‖R l j ω‖ = 1)
    (hpair : ∀ j ∈ range q, Tendsto (fun l =>
      ∑ ω, if (ρ l) ^ (d + ν) ≤ |(R l (j + 1) ω * star (R l j ω)).im| then p l ω else 0)
      atTop (𝓝 0)) :
    Tendsto (fun l => ∑ ω, if (ρ l) ^ d ≤ |(R l q ω * star (R l 0 ω)).im| then p l ω else 0)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun l => (ρ l) ^ ν) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hν.ne', Function.comp_def] using
      ((Real.continuous_rpow_const hν.le).tendsto 0).comp hρlim
  have hsmall : ∀ᶠ l in atTop, ((q : ℝ) + 1) * (ρ l) ^ ν ≤ 1 := by
    have hmul : Tendsto (fun l => ((q : ℝ) + 1) * (ρ l) ^ ν) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hpow
    have hh := hmul.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hh] with l hl
    exact hl.le
  have hbound : ∀ᶠ l in atTop,
      (∑ ω, if (ρ l) ^ d ≤ |(R l q ω * star (R l 0 ω)).im| then p l ω else 0) ≤
        ∑ j ∈ range q, ∑ ω, if (ρ l) ^ (d + ν) ≤ |(R l (j + 1) ω * star (R l j ω)).im| then p l ω else 0 := by
    filter_upwards [hsmall] with l hl
    have hscale : ((q : ℝ) + 1) * (ρ l) ^ (d + ν) ≤ (ρ l) ^ d := by
      rw [Real.rpow_add (hρ l)]
      have hh := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg (hρ l).le d)
      nlinarith only [hh]
    calc
      _ ≤ ∑ ω, if ((q : ℝ) + 1) * (ρ l) ^ (d + ν) ≤ |(R l q ω * star (R l 0 ω)).im| then p l ω else 0 := by
        apply sum_le_sum
        intro ω _
        by_cases hb : (ρ l) ^ d ≤ |(R l q ω * star (R l 0 ω)).im|
        · simp only [ite_eq_left hb, ite_eq_left (hscale.trans hb), le_refl]
        · simp only [ite_eq_right hb]
          split_ifs
          · exact hp l ω
          · exact le_rfl
      _ ≤ _ := finite_chain_angle_event_mass (p l) (hp l) q (R l)
        (Real.rpow_pos_of_pos (hρ l) _) (hR l)
  have hsum : Tendsto (fun l => ∑ j ∈ range q, ∑ ω,
      if (ρ l) ^ (d + ν) ≤ |(R l (j + 1) ω * star (R l j ω)).im| then p l ω else 0)
      atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum (range q) hpair
  have hnonneg : ∀ᶠ l in atTop, 0 ≤
      ∑ ω, if (ρ l) ^ d ≤ |(R l q ω * star (R l 0 ω)).im| then p l ω else 0 := by
    apply Eventually.of_forall
    intro l
    apply sum_nonneg
    intro ω _
    split_ifs
    · exact hp l ω
    · exact le_rfl
  exact squeeze_zero' hnonneg hbound hsum

end Submission.Obl.br3_selected_profile_affine_block_laws
