/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteLocalization.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.LocalScores
import Submission.Obl.br3_selected_profile_affine_block_laws.EntropyBridge
import Submission.Obl.br3_selected_profile_affine_block_laws.ConcreteLocalization

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_isotropic_uniform_rate_gap

theorem ApertureTable.score_eq_obs {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) :
    F.score = apertureWeight γ b a +
      (2 * Obs.condEnt (Function.uncurry F.p) (fun ω => F.c ω.2) Prod.fst -
        Obs.mutInf (Function.uncurry F.p) Prod.fst Prod.snd) / Real.log (1 / ρ) := by
  have heq := Obs.frozen_score_sum_eq F.p F.μ F.ν F.c F.nonneg F.row F.col
  change apertureWeight γ b a - logTransport F.p F.μ F.ν F.c / Real.log (1 / ρ) = _
  unfold logTransport
  rw [heq, show Obs.tableLaw F.p = Function.uncurry F.p from rfl]
  ring

/-- The canonical finite localization split in one entropy convention,
with the actual conditional residual score and original endpoint law. -/
theorem finite_localization_score {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hba : b ≤ a) (N : ℕ) (hwidth : ρ ^ t ≤ dyadicTimeWidth N) :
    let p := Function.uncurry F.p
    let J₀ := coarseObservation N (ρ ^ b) F.V F.A₀ F.c
    let Cr : Fin F.n × Fin F.m → CoarseTimeCell N F.c :=
      fun ω => coarseTimeValue N F.c ω.2
    F.score ≤
      (2 * b + (2 * Obs.condEnt p Cr Prod.fst - Obs.mutInf p Prod.fst J₀) /
        Real.log (1 / ρ)) +
      (apertureWeight γ 0 (a - b) +
        (2 * Obs.condEnt p (fun ω => F.c ω.2) (fun ω => (ω.1, J₀ ω)) -
          Obs.condMutInf p Prod.fst Prod.snd J₀) / Real.log (1 / ρ)) +
      Real.log 14641 / Real.log (1 / ρ) := by
  classical
  dsimp only
  let p := Function.uncurry F.p
  have hp : ∀ ω, 0 ≤ p ω := fun ω => F.nonneg ω.1 ω.2
  have hp1 : ∑ ω, p ω = 1 := by
    rw [Fintype.sum_prod_type]
    exact F.prob
  have := tableMeasure_probability p hp hp1
  have hcompat : ∀ᵐ ω ∂tableMeasure p,
      InRectangle (F.V ω.1) (F.z ω.2) (F.r ω.2) (ρ ^ b) (ρ ^ a) ∧
      InRectangle (F.A₀ ω.1 + F.c ω.2 • F.V ω.1) (F.w ω.2) (F.r ω.2)
        (ρ ^ b * ρ ^ t) (ρ ^ a * ρ ^ t) := by
    rw [ae_iff, tableMeasure_apply p hp]
    have hpoint (ω : Fin F.n × Fin F.m) (hω : 0 < p ω) :
        InRectangle (F.V ω.1) (F.z ω.2) (F.r ω.2) (ρ ^ b) (ρ ^ a) ∧
        InRectangle (F.A₀ ω.1 + F.c ω.2 • F.V ω.1) (F.w ω.2) (F.r ω.2)
          (ρ ^ b * ρ ^ t) (ρ ^ a * ρ ^ t) := by
      simpa only [Real.rpow_add hρ] using F.width ω.1 ω.2 hω
    simp only [Set.mem_ofPred_eq]
    apply ENNReal.ofReal_eq_zero.mpr
    apply le_of_eq
    apply sum_eq_zero
    intro ω _
    split_ifs with hω
    · rfl
    · by_contra hn
      exact hω (hpoint ω (lt_of_le_of_ne (hp ω) (Ne.symm hn)))
  have H := canonical_localization_score_le (Real.rpow_pos_of_pos hρ b)
    N F.V F.A₀ F.c F.r F.z F.w (tableMeasure p)
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hba) hwidth
    (fun j => (F.time j).2) hcompat
    (Real.log_pos ((one_lt_div hρ).mpr hρ1)) (apertureWeight γ b a) b
  simp only [conditional_tableMeasure_eq_obs p hp hp1,
    mutualInformation_tableMeasure_eq_obs p hp hp1,
    information_tableMeasure_eq_obs p hp hp1] at H
  have htime (Y : (Fin F.n × Fin F.m) → Fin F.n ×
      CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) :
      Obs.condEnt p (fun ω => actualTimeValue F.c ω.2) Y =
        Obs.condEnt p (fun ω => F.c ω.2) Y := by
    apply Obs.condEnt_congr
    · intro ω ω'
      exact Subtype.ext_iff
    · intro ω ω'
      rfl
  have htime0 : Obs.condEnt p (fun ω => actualTimeValue F.c ω.2) Prod.fst =
      Obs.condEnt p (fun ω => F.c ω.2) Prod.fst := by
    apply Obs.condEnt_congr
    · intro ω ω'
      exact Subtype.ext_iff
    · intro ω ω'
      rfl
  rw [htime0, htime] at H
  rw [F.score_eq_obs]
  convert H using 1 <;> unfold apertureWeight <;> ring

end Submission.Obl.br3_selected_profile_affine_block_laws
