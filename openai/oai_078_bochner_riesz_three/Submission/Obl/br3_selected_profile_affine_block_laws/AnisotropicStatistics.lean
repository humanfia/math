/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnisotropicStatistics.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicKernels
import Submission.Obl.br3_selected_profile_affine_block_laws.CoarseStatistics
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteLocalization
import Submission.Obl.br3_selected_profile_affine_block_laws.AngularScoreSplitting

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum
open Submission.Obl.br3_isotropic_uniform_rate_gap

attribute [local instance] anisotropicObservationDecidableEq

/-- The coarse information in the composed predecessor is exactly the
information of its actual coarse label on the unchanged endpoint law. -/
theorem anisoParticleLaw_information {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ) :
    tableInformation (fun i q => anisoMass F N d q * anisoParticleLaw F N d q i) =
      Obs.mutInf (Function.uncurry F.p) Prod.fst
        (anisoObservation F N d) := by
  classical
  rw [tableInformation_eq_obs]
  · rw [anisoParticleLaw_joint, Obs.mutInf_push]
  · exact fun i q => mul_nonneg (anisoMass_nonneg F N d q) (anisoParticleLaw_nonneg F N d q i)
  · simp_rw [anisoParticleLaw_mixture]
    simpa only [F.row] using F.prob

/-- The time contribution in root composition is exactly the original
coarse-time entropy, even when endpoint labels have repeated times. -/
theorem anisoParticleLaw_time {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ) :
    -(∑ i, ∑ q, (anisoMass F N d q * anisoParticleLaw F N d q i) *
        Real.log (fiberMass (fun q => anisoMass F N d q * anisoParticleLaw F N d q i)
          (anisoTimeCenter F N d) (anisoTimeCenter F N d q) / F.μ i)) =
      Obs.condEnt (Function.uncurry F.p)
        (fun ω => dyadicTimeCell N (F.c ω.2)) Prod.fst := by
  classical
  rw [table_time_log_sum _
    (fun i q => mul_nonneg (anisoMass_nonneg F N d q) (anisoParticleLaw_nonneg F N d q i))
    F.μ (anisoParticleLaw_mixture F N d), neg_neg, anisoParticleLaw_joint, Obs.condEnt_push]
  apply Obs.condEnt_congr
  · intro ω ω'
    change (dyadicTimeCell N (F.c ω'.2) : ℝ) / (2 : ℝ) ^ N =
      (dyadicTimeCell N (F.c ω.2) : ℝ) / (2 : ℝ) ^ N ↔
        coarseTimeValue N F.c ω'.2 = dyadicTimeCell N (F.c ω.2)
    rw [div_left_inj' (by positivity : (2 : ℝ) ^ N ≠ 0), Int.cast_inj]
    rfl
  · intro ω ω'
    rfl

/-- Average the scores of the ACTUAL conditional tables, keeping zero
cells with zero weight. -/
theorem anisoConditional_score_average {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ) :
    (∑ q, anisoMass F N d q * apertureTableScore γ ρ (fun _ => b) (fun _ => a) F.c
      (anisoConditionalTable F N d q)) =
      apertureWeight γ b a + (2 * Obs.condEnt (Function.uncurry F.p) (fun ω => F.c ω.2)
        (fun ω => (ω.1, anisoObservation F N d ω)) -
        Obs.condMutInf (Function.uncurry F.p) Prod.fst Prod.snd (anisoObservation F N d)) /
        Real.log (1 / ρ) := by
  classical
  let p := Function.uncurry F.p
  let C := anisoObservation F N d
  have hpoint (q : AnisoCell F N d) :
      anisoMass F N d q * apertureTableScore γ ρ (fun _ => b) (fun _ => a) F.c
        (anisoConditionalTable F N d q) =
      anisoMass F N d q * (apertureWeight γ b a +
        (2 * Obs.condEnt (Obs.condLaw p C q) (fun ω => F.c ω.2) Prod.fst -
          Obs.mutInf (Obs.condLaw p C q) Prod.fst Prod.snd) / Real.log (1 / ρ)) := by
    by_cases hq : 0 < anisoMass F N d q
    · rw [apertureTableScore_constant γ ρ b a F.c (anisoConditionalTable F N d q)
        (anisoConditionalTable_nonneg F N d q) (anisoConditionalTable_prob F N d q hq)]
      rfl
    · rw [anisoMass_eq_zero F N d q hq, zero_mul, zero_mul]
  simp_rw [hpoint]
  have hh := conditional_aperture_score_average p (fun ω => F.nonneg ω.1 ω.2)
    (by rw [Fintype.sum_prod_type]; exact F.prob) Prod.fst Prod.snd
    (fun ω => F.c ω.2) C (apertureWeight γ b a) (Real.log (1 / ρ))
  have hsurj : Function.Surjective C := by
    intro q
    obtain ⟨ω, _, hω⟩ := mem_image.mp q.property
    exact ⟨ω, Subtype.ext hω⟩
  have himage : univ.image C = univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨ω, rfl⟩ := hsurj q
    exact mem_image_of_mem _ (mem_univ _)
  rw [himage] at hh
  exact hh

/-- Finite anisotropic localization with its actual angular information
cost. No independence or conditional score comparison is assumed. -/
theorem anisoLocalization_score {γ ρ t L b a d : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 ≤ d) (hde : d ≤ a - b)
    (hwidth : ρ ^ t ≤ dyadicTimeWidth N) :
    F.score ≤
      (2 * Obs.condEnt (Function.uncurry F.p) (fun ω => dyadicTimeCell N (F.c ω.2)) Prod.fst -
        Obs.mutInf (Function.uncurry F.p) Prod.fst (anisoObservation F N d)) / Real.log (1 / ρ) +
      (∑ q, anisoMass F N d q * apertureTableScore γ ρ (fun _ => b) (fun _ => a) F.c
        (anisoConditionalTable F N d q)) +
      (2 * Obs.condEnt (Function.uncurry F.p) (fun ω =>
        Submission.Obl.br3_fixed_shape_cap_standardization.gridIndex (16 * ρ ^ d) (F.r ω.2))
        (fun ω => (ω.1, dyadicTimeCell N (F.c ω.2))) + Real.log (515 ^ 4 : ℕ)) / Real.log (1 / ρ) := by
  classical
  let p := Function.uncurry F.p
  let C := anisoObservation F N d
  have hp : ∀ ω, 0 ≤ p ω := fun ω => F.nonneg ω.1 ω.2
  have hp1 : ∑ ω, p ω = 1 := by rw [Fintype.sum_prod_type]; exact F.prob
  have hYX : ρ ^ a ≤ ρ ^ b * ρ ^ d := by
    rw [← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  have hlist := anisotropicObservation_condEnt_le (Real.rpow_pos_of_pos hρ d)
    (Real.rpow_le_one hρ.le hρ1.le hd)
    (Real.rpow_pos_of_pos hρ b) N F.V F.A₀ F.c F.r F.z F.w
    (fun j => (F.time j).2) hYX hwidth p hp hp1 (fun ω hω => by
      simpa only [Real.rpow_add hρ] using F.width ω.1 ω.2 hω)
  have ht : ∀ ω ω', C ω' = C ω → dyadicTimeCell N (F.c ω'.2) = dyadicTimeCell N (F.c ω.2) := by
    intro ω ω' h
    exact congrArg (fun q => q.val.1.1) h
  have hh := angular_localization_score_le p hp Prod.fst Prod.snd C
    (fun ω => F.c ω.2) (fun ω => dyadicTimeCell N (F.c ω.2)) ht
    (Real.log_pos ((one_lt_div hρ).mpr hρ1)) hlist 0 (apertureWeight γ b a)
  rw [F.score_eq_obs, anisoConditional_score_average F N d]
  have hang := anisotropicObservation_condEnt_eq N (ρ ^ d) (ρ ^ b) F.V F.A₀ F.c F.r p
  change Obs.condEnt p C _ = _ at hang
  rw [hang] at hh
  simpa only [zero_add, sub_zero] using hh

end Submission.Obl.br3_selected_profile_affine_block_laws
