import Submission.Obl.br3_eps_global_normalization.Sampling.Families
import Submission.Obl.br3_eps_global_normalization.Sampling.Mass
import Submission.Obl.br3_eps_global_normalization.Sampling.Packing

/-! Adapted from: here:o005, session x0114, branch x0114-sampling_lib, commit 537c091, Submission/Lib/BR3Sampling/Population.lean -/

namespace Submission.Obl.br3_eps_global_normalization.Sampling

open Submission.Lib.BR3Incidence

/-- A single planar Frostman population can be sampled to near its dimension,
with explicit absolute counts and a retained mass lower bound. -/
theorem sample_planar_population {d h : ℝ} (hd : 0 < d) (hd2 : d ≤ 2) (hh : 0 < h) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ η : ℝ, 0 < ρ → ρ < D → 0 ≤ η → η ≤ h / 2 →
      ∀ P : Finset Plane, P.Nonempty →
        (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
        (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
        Nonconcentrated ρ d (ρ ^ (-η)) P →
        ∃ Q ⊆ P, Q.Nonempty ∧ (Q.card : ℝ) ≤ 4 * ρ ^ (-d) ∧
          ρ ^ (η - d) / 8 ≤ (Q.card : ℝ) ∧
          ∀ (z : Plane) (r : ℝ), ρ ≤ r →
            ((Q.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ 2 * ρ ^ (-d - h) * r ^ d := by
  classical
  obtain ⟨D, hD, hsamp⟩ := sample_planar_families hd hd2 hh
  refine ⟨min 1 D, lt_min zero_lt_one hD, ?_⟩
  intro ρ η hρ hρD hη hηh P hP hb hsep hNC
  have hρ1 : ρ ≤ 1 := (hρD.trans_le (min_le_left _ _)).le
  have hcard : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hPbound : (P.card : ℝ) ≤ 64 * ρ ^ (-2 : ℝ) := by
    simpa [Real.rpow_neg hρ.le, Real.rpow_ofNat, div_eq_mul_inv] using
      plane_card_le hρ hρ1 P hb hsep
  have hp2 : 1 ≤ ρ ^ (-2 : ℝ) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by norm_num : (-2 : ℝ) ≤ 0)
  have hp24 : ρ ^ (-2 : ℝ) ≤ ρ ^ (-4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by norm_num)
  have hGbound : (P.card : ℝ) ≤ 4096 * ρ ^ (-4 : ℝ) := by
    nlinarith [Real.rpow_pos_of_pos hρ (-4)]
  have hunit : ((({()} : Finset Unit).card : ℕ) : ℝ) ≤ 64 * ρ ^ (-2 : ℝ) := by
    norm_num only [Finset.card_singleton, Nat.cast_one]
    linarith
  obtain ⟨Q, hQP, hsize, hmass, hcounts⟩ := hsamp ρ η P.card hρ
    (hρD.trans_le (min_le_right _ _)) hη hηh hcard ({()} : Finset Unit) P
    (fun _ => P) (by simp) hunit hGbound (by
      intro x hx
      exact ⟨Finset.Subset.refl _, le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) P.card], hNC⟩)
  have hmass' : ρ ^ (η - d) / 8 ≤ (Q.card : ℝ) := by
    simpa only [Finset.inter_eq_left.mpr hQP] using hmass () (by simp)
  refine ⟨Q, hQP, Finset.card_pos.mp ?_, ?_, hmass', ?_⟩
  · exact_mod_cast (show 0 < (Q.card : ℝ) from (by positivity : 0 < ρ ^ (η - d) / 8).trans_le hmass')
  · simpa only [div_mul_cancel₀ _ hcard.ne'] using hsize
  · intro z r hr
    simpa only [Finset.inter_eq_left.mpr hQP] using hcounts () (by simp) z r hr

end Submission.Obl.br3_eps_global_normalization.Sampling
