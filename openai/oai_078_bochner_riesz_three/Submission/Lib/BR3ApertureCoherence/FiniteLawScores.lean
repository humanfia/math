/-
Adapted from: here:o063
Finite observations, exact same-time replicas, and scores on the original law.
Written by x0237; canonical accepted BR3PacketAssembly APIs are imported.
-/

import Submission.Lib.BR3ApertureCoherence.FiniteObservations
import Submission.Lib.BR3PacketScore.TransportBridge
import Submission.Lib.BR3PacketAssembly.TransportInformation

namespace Submission.Lib.BR3ApertureCoherence

open scoped Classical

open Finset MeasureTheory
open Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore

/-- Embedding a finite time alphabet into its actual real times has exactly
zero effect on the frozen transport score. -/
theorem transportScore_time_embedding {I D C X : Type*} [Fintype I] [Fintype D]
    [decC : DecidableEq C] [DecidableEq X] (ρ : ℝ) (weight : D → ℝ) (p : I → D → ℝ)
    (μ : I → ℝ) (time : D → C) (f : C → X) (hf : Function.Injective f) :
    Submission.Lib.BR3Transport.transportScore ρ weight p μ (f ∘ time) =
      Submission.Lib.BR3Transport.transportScore ρ weight p μ time := by
  have hdec : decC =
      (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [hdec]
  exact Submission.Lib.BR3PacketAssembly.Information.transportScore_time_comp_injective
    p μ ρ weight time f hf

/-- The pushforward and entropy APIs use the same finite fibers, even when
one carries an explicit equality decider. -/
theorem pushTable_eq_fiberMass {Ω D : Type*} [Fintype Ω] [DecidableEq D]
    (p : Ω → ℝ) (obs : Ω → D) (d : D) :
    pushTable p obs d = fiberMass p obs d := by
  classical
  unfold pushTable fiberMass
  apply sum_congr rfl
  intro ω _
  by_cases h : obs ω = d <;> simp [h]

/-- The frozen score of a stochastic finite observation is computed on the
ORIGINAL common sample law, with its actual particle and time statistics. -/
theorem finiteLaw_transportScore_entropy {Ω I D C : Type*}
    [Fintype Ω] [Fintype I] [Fintype D] [Fintype C] [DecidableEq I] [DecidableEq D] [DecidableEq C]
    [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace D] [MeasurableSpace C]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass I]
    [MeasurableSingletonClass D] [MeasurableSingletonClass C]
    (p : Ω → ℝ) (T : Ω → I) (obs : Ω → D) (time : D → C) (weight : D → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : (∑ ω, p ω) = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    let q := fun i j => pushTable p (fun ω => (T ω, obs ω)) (i, j)
    Real.log (1 / ρ) * Submission.Lib.BR3Transport.transportScore ρ weight q
        (fun i => ∑ j, q i j) time + Submission.Lib.BR3Transport.massEntropy (fun i => ∑ j, q i j) =
      Real.log (1 / ρ) * (∑ ω, p ω * weight (obs ω)) +
        conditional (tableMeasure p) T obs +
        2 * conditional (tableMeasure p) (time ∘ obs) T := by
  classical
  let φ := fun ω => (T ω, obs ω)
  let q := fun i j => pushTable p φ (i, j)
  have hq (i : I) (j : D) : 0 ≤ q i j := pushTable_nonneg hp _ _
  have hqprob : (∑ i, ∑ j, q i j) = 1 := by
    rw [← Fintype.sum_prod_type]
    exact (pushTable_sum p φ).trans hprob
  have hmean : (∑ i, ∑ j, q i j * weight j) = ∑ ω, p ω * weight (obs ω) := by
    rw [← Fintype.sum_prod_type (fun y : I × D => q y.1 y.2 * weight y.2)]
    simp only [q, pushTable_eq_fiberMass]
    exact fiber_sum_mul p φ (fun y => weight y.2)
  have hobs := conditional_comp_push p hp φ Prod.fst Prod.snd
    Measurable.of_discrete Measurable.of_discrete
  have htime := conditional_comp_push p hp φ (fun y => time y.2) Prod.fst
    Measurable.of_discrete Measurable.of_discrete
  have hbridge := transportScore_eq_entropy q hq hqprob (fun i => ∑ j, q i j)
    (fun _ => rfl) time weight hρ hρ1
  change Real.log (1 / ρ) * Submission.Lib.BR3Transport.transportScore ρ weight q
      (fun i => ∑ j, q i j) time + _ = _ +
      conditional (tableMeasure (pushTable p φ)) Prod.fst Prod.snd +
      2 * conditional (tableMeasure (pushTable p φ)) (fun y => time y.2) Prod.fst at hbridge
  rw [hmean, ← hobs, ← htime] at hbridge
  exact hbridge


/-- The raw finite transport score is exactly the information/time score
of the observation on its original sample law. -/
theorem finiteLaw_transportScore_eq_information {Ω I D C : Type*}
    [Fintype Ω] [Fintype I] [Fintype D] [Fintype C] [DecidableEq I]
    [DecidableEq D] [DecidableEq C]
    [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace D] [MeasurableSpace C]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass I]
    [MeasurableSingletonClass D] [MeasurableSingletonClass C]
    (p : Ω → ℝ) (T : Ω → I) (obs : Ω → D) (time : D → C) (weight : D → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : (∑ ω, p ω) = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    let q := fun i j => pushTable p (fun ω => (T ω, obs ω)) (i, j)
    Submission.Lib.BR3Transport.transportScore ρ weight q (fun i => ∑ j, q i j) time =
      (∑ ω, p ω * weight (obs ω)) - mutualInformation (tableMeasure p) T obs / Real.log (1 / ρ) +
        2 * conditional (tableMeasure p) (time ∘ obs) T / Real.log (1 / ρ) := by
  classical
  have hbridge := finiteLaw_transportScore_entropy p T obs time weight hp hprob hρ hρ1
  have hmass : Submission.Lib.BR3Transport.massEntropy
      (fun i => ∑ j, pushTable p (fun ω => (T ω, obs ω)) (i, j)) =
      entropy (tableMeasure p) T := by
    simp_rw [pushTable_particle_marginal p T obs]
    rw [massEntropy_eq_neg_sum, ← sum_neg_distrib, entropy_table p hp hprob T]
    rfl
  have hinfo : conditional (tableMeasure p) T obs =
      entropy (tableMeasure p) T - mutualInformation (tableMeasure p) T obs := by
    unfold conditional mutualInformation
    ring
  dsimp only at hbridge ⊢
  rw [hmass, hinfo] at hbridge
  have hell : Real.log (1 / ρ) ≠ 0 := (Real.log_pos ((one_lt_div hρ).mpr hρ1)).ne'
  apply mul_left_cancel₀ hell
  rw [mul_add, mul_sub, mul_div_cancel₀ _ hell, mul_div_cancel₀ _ hell]
  linarith only [hbridge]


/-- The constructed aperture's frozen score is exactly the information
score on the SAME original finite law. The finite time code is required to
embed injectively into actual real time. -/
theorem apertureOfFiniteLaw_information_score {Ω D C : Type*}
    [Fintype Ω] [Fintype D] [Fintype C]
    [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace C]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass D] [MeasurableSingletonClass C]
    {n : ℕ} {ρ t L γ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (p : Ω → ℝ) (T : Ω → Fin n) (obs : Ω → D)
    (time : D → C) (physical : C → ℝ) (hinj : Function.Injective physical)
    (V A₀ : Fin n → ℂ) (b a : D → ℝ) (r z w : D → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : (∑ ω, p ω) = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
      physical (time j) ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1)
    (hsep : ∀ j k, physical (time j) ≠ physical (time k) →
      ρ ^ t ≤ |physical (time j) - physical (time k)|)
    (hcompat : ∀ ω, 0 < p ω →
      Submission.Lib.BR3Transport.InRectangle (V (T ω)) (z (obs ω)) (r (obs ω))
        (ρ ^ b (obs ω)) (ρ ^ a (obs ω)) ∧
      Submission.Lib.BR3Transport.InRectangle
        (A₀ (T ω) + physical (time (obs ω)) • V (T ω)) (w (obs ω)) (r (obs ω))
        (ρ ^ (b (obs ω) + t)) (ρ ^ (a (obs ω) + t))) :
    (apertureOfFiniteLaw p T obs V A₀ b a (physical ∘ time) r z w hp hprob hnorm
      hshape hsep hcompat).score γ =
      (∑ ω, p ω * Submission.Lib.BR3Transport.apertureWeight γ (b (obs ω)) (a (obs ω))) -
        mutualInformation (tableMeasure p) T obs / Real.log (1 / ρ) +
        2 * conditional (tableMeasure p) (time ∘ obs) T / Real.log (1 / ρ) := by
  rw [apertureOfFiniteLaw_score]
  rw [transportScore_time_embedding ρ
    (fun j => Submission.Lib.BR3Transport.apertureWeight γ (b j) (a j))
    (fun i j => pushTable p (fun ω => (T ω, obs ω)) (i, j))
    (fun i => ∑ j, pushTable p (fun ω => (T ω, obs ω)) (i, j)) time physical hinj]
  exact finiteLaw_transportScore_eq_information p T obs time
    (fun j => Submission.Lib.BR3Transport.apertureWeight γ (b j) (a j)) hp hprob hρ hρ1

end Submission.Lib.BR3ApertureCoherence
