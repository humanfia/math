/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CoarseStatistics.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.RootPredecessor

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3PacketFinite.Information (tableMeasure mutual_product_table_eq)
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Conditional entropy in logarithmic fiber-ratio form on an arbitrary
finite weighted space; observation alphabets need not be finite. -/
theorem conditional_entropy_log_ratio {Ω A B : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → A) (Y : Ω → B) :
    -Obs.condEnt p X Y = ∑ ω, p ω * Real.log
      (fiberMass p (fun v => (X v, Y v)) (X ω, Y ω) / fiberMass p Y (Y ω)) := by
  have hpoint (ω : Ω) : p ω * Real.log
      (fiberMass p (fun v => (X v, Y v)) (X ω, Y ω) / fiberMass p Y (Y ω)) =
      p ω * (Real.log (fiberMass p (fun v => (X v, Y v)) (X ω, Y ω)) -
        Real.log (fiberMass p Y (Y ω))) := by
    rcases (hp ω).eq_or_lt with hz | hpos
    · simp only [← hz, zero_mul]
    · rw [Real.log_div (Obs.fiberMass_pos hp _ hpos).ne'
        (Obs.fiberMass_pos hp _ hpos).ne']
  simp_rw [hpoint, mul_sub, sum_sub_distrib]
  unfold Obs.condEnt Obs.ent
  simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg]
  ring

theorem table_time_log_sum {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j) (μ : I → ℝ)
    (hrow : ∀ i, ∑ j, p i j = μ i) (c : J → ℝ) :
    (∑ i, ∑ j, p i j * Real.log (fiberMass (p i) c (c j) / μ i)) =
      -Obs.condEnt (Function.uncurry p) (fun ω => c ω.2) Prod.fst := by
  classical
  have hfst (i : I) : fiberMass (Function.uncurry p) Prod.fst i = μ i := by
    unfold fiberMass
    rw [Fintype.sum_prod_type, sum_eq_single i]
    · simpa using hrow i
    · intro k _ hki
      simp [hki]
    · simp
  have hpair (i : I) (j : J) :
      fiberMass (Function.uncurry p) (fun ω => (c ω.2, ω.1)) (c j, i) =
        fiberMass (p i) c (c j) := by
    unfold fiberMass
    rw [Fintype.sum_prod_type, sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · simp
  rw [conditional_entropy_log_ratio (Function.uncurry p) (fun ω => hp ω.1 ω.2)]
  simp only [Fintype.sum_prod_type, Function.uncurry_apply_pair, hfst, hpair]

theorem tableInformation_eq_obs {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hp1 : (∑ i, ∑ j, p i j) = 1) :
    tableInformation p = Obs.mutInf (Function.uncurry p) Prod.fst Prod.snd := by
  classical
  rw [tableInformation_eq_sum p hp]
  exact (mutual_product_table_eq p hp hp1).symm.trans
    (mutualInformation_tableMeasure_eq_obs (Function.uncurry p)
      (fun ω => hp ω.1 ω.2) (by rw [Fintype.sum_prod_type]; exact hp1) Prod.fst Prod.snd)

/-- The coarse information in the composed predecessor is exactly the
information of its actual coarse label on the unchanged endpoint law. -/
theorem coarseParticleLaw_information {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) :
    tableInformation (fun i q => coarseMass F N q * coarseParticleLaw F N q i) =
      Obs.mutInf (Function.uncurry F.p) Prod.fst
        (coarseObservation N (ρ ^ b) F.V F.A₀ F.c) := by
  classical
  rw [tableInformation_eq_obs]
  · rw [coarseParticleLaw_joint, Obs.mutInf_push]
  · exact fun i q => mul_nonneg (coarseMass_nonneg F N q) (coarseParticleLaw_nonneg F N q i)
  · simp_rw [coarseParticleLaw_mixture]
    simpa only [F.row] using F.prob

/-- The time contribution in root composition is exactly the original
coarse-time entropy, even when endpoint labels have repeated times. -/
theorem coarseParticleLaw_time {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) :
    -(∑ i, ∑ q, (coarseMass F N q * coarseParticleLaw F N q i) *
        Real.log (fiberMass (fun q => coarseMass F N q * coarseParticleLaw F N q i)
          (coarseTimeCenter F N) (coarseTimeCenter F N q) / F.μ i)) =
      Obs.condEnt (Function.uncurry F.p)
        (fun ω => coarseTimeValue N F.c ω.2) Prod.fst := by
  classical
  rw [table_time_log_sum _
    (fun i q => mul_nonneg (coarseMass_nonneg F N q) (coarseParticleLaw_nonneg F N q i))
    F.μ (coarseParticleLaw_mixture F N), neg_neg, coarseParticleLaw_joint, Obs.condEnt_push]
  apply Obs.condEnt_congr
  · intro ω ω'
    change (dyadicTimeCell N (F.c ω'.2) : ℝ) / (2 : ℝ) ^ N =
      (dyadicTimeCell N (F.c ω.2) : ℝ) / (2 : ℝ) ^ N ↔
        coarseTimeValue N F.c ω'.2 = coarseTimeValue N F.c ω.2
    rw [div_left_inj' (by positivity : (2 : ℝ) ^ N ≠ 0), Int.cast_inj]
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg Subtype.val h
  · intro ω ω'
    rfl

theorem coarseRootPredecessor_score_obs {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (N : ℕ) (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2)
    (O : CoarseRootFamily F N) :
    (coarseRootPredecessor F hρ hρ1 hb N hnorm O).score γ =
      (2 * b + (2 * Obs.condEnt (Function.uncurry F.p)
          (fun ω => coarseTimeValue N F.c ω.2) Prod.fst -
        Obs.mutInf (Function.uncurry F.p) Prod.fst
          (coarseObservation N (ρ ^ b) F.V F.A₀ F.c)) / Real.log (1 / ρ)) +
      ∑ q, coarseMass F N q * (O q).score := by
  rw [coarseRootPredecessor_score, coarseParticleLaw_information]
  have htime := coarseParticleLaw_time F N
  linear_combination (norm := ring_nf) (2 / Real.log (1 / ρ)) * htime

end Submission.Obl.br3_selected_profile_affine_block_laws
