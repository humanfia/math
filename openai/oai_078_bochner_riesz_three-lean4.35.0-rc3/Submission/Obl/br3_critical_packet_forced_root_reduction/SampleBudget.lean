/-
Adapted from this LOT tree, obligation o149, session x0543, branch x0543,
commit d195db760feaf0a15d07347ae4e7822371525e6c, file Submission/Obl/br3_forced_root_gap_rate_improvement/SampleBudget.lean.
Earlier attribution, if present, is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.SampleSplit
import Submission.Obl.br3_critical_packet_forced_root_reduction.Metrics
import Submission.Lib.BR3PacketFinite.CoarseLabels

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information

namespace ExtendedLaw

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
  {Ω : Type*} [Fintype Ω] (p : ExtendedLaw S D Ω)

/-- The physical score of a conditional event, also defined at zero mass. -/
noncomputable def eventScore (A : Ω → Prop) [DecidablePred A] (γ : ℝ) : ℝ :=
  S.scoreNat γ (FiniteObservations.table
    (fun ω => if A ω then p.probability ω / p.eventMass A else 0) p.site p.label) D

theorem eventScore_eq_condition (A : Ω → Prop) [DecidablePred A]
    (hA : 0 < p.eventMass A) (γ : ℝ) : p.eventScore A γ = (p.condition A hA).score γ := rfl

theorem eventMass_add_compl (A : Ω → Prop) [DecidablePred A] :
    p.eventMass A + p.eventMass (fun ω => ¬ A ω) = 1 := by
  rw [← p.total]
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : A ω <;> simp [h]

/-- Binary score splitting for an event of the full sample, including
stochastic incoming labels, on the unchanged physical site/aperture maps. -/
theorem binary_score_split [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (A : Ω → Prop) [DecidablePred A] (γ : ℝ) :
    p.score γ ≤ (3 / 2 : ℝ) * Real.log 2 +
      p.eventMass A * p.eventScore A γ +
      p.eventMass (fun ω => ¬ A ω) * p.eventScore (fun ω => ¬ A ω) γ := by
  classical
  let tag : Ω → Bool := fun ω => if A ω then true else false
  have htrue : fiberMass p.probability tag true = p.eventMass A := by
    unfold fiberMass eventMass
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : A ω <;> simp [tag, h]
  have hfalse : fiberMass p.probability tag false = p.eventMass (fun ω => ¬ A ω) := by
    unfold fiberMass eventMass
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : A ω <;> simp [tag, h]
  have hrawtrue : (fun ω => if tag ω = true then
      p.probability ω / fiberMass p.probability tag true else 0) =
      (fun ω => if A ω then p.probability ω / p.eventMass A else 0) := by
    funext ω
    rw [htrue]
    by_cases h : A ω <;> simp [tag, h]
  have hrawfalse : (fun ω => if tag ω = false then
      p.probability ω / fiberMass p.probability tag false else 0) =
      (fun ω => if ¬ A ω then p.probability ω / p.eventMass (fun ω => ¬ A ω) else 0) := by
    funext ω
    rw [hfalse]
    by_cases h : A ω <;> simp [tag, h]
  have hsplit := frozenScore_sample_split_le p.probability p.nonneg p.total p.site p.label tag
    S.mass (fun j => apWeight γ (D j).b (D j).a) S.ℓ
  simp only [Fintype.sum_bool, hrawtrue, hrawfalse] at hsplit
  rw [htrue, hfalse] at hsplit
  have hentropy : entropy (tableMeasure p.probability) tag ≤ Real.log 2 := by
    simpa only [Fintype.card_bool, Nat.cast_ofNat] using
      entropy_le_log_card (tableMeasure p.probability) tag
  change p.score γ ≤ (3 / 2 : ℝ) * entropy (tableMeasure p.probability) tag +
    (p.eventMass A * p.eventScore A γ +
      p.eventMass (fun ω => ¬ A ω) * p.eventScore (fun ω => ¬ A ω) γ) at hsplit
  linarith

/-- An upper bound on all physical conditional laws controls the
complementary term, including a complement of zero probability. -/
theorem conditioned_score_budget [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (A : Ω → Prop) [DecidablePred A] (γ R : ℝ)
    (hupper : ∀ q : ExtendedLaw S D Ω, q.score γ ≤ R) :
    p.score γ ≤ (3 / 2 : ℝ) * Real.log 2 + p.eventMass A * p.eventScore A γ +
      p.eventMass (fun ω => ¬ A ω) * R := by
  have hsplit := p.binary_score_split A γ
  have hcomp : p.eventMass (fun ω => ¬ A ω) * p.eventScore (fun ω => ¬ A ω) γ ≤
      p.eventMass (fun ω => ¬ A ω) * R := by
    rcases (p.eventMass_nonneg (fun ω => ¬ A ω)).eq_or_lt with hz | hpos
    · simp only [← hz, zero_mul, le_refl]
    · rw [p.eventScore_eq_condition _ hpos]
      exact mul_le_mul_of_nonneg_left (hupper _) hpos.le
  linarith

/-- Each stochastic preparation event is charged by its actual probability.
The precision threshold precedes every sample extension and event. -/
theorem condition_deficit_le {γ β : ℝ} (hG : PacketGrowth γ β)
    {B : ClassBounds} (hB : B.Valid) {ν : ℝ} (hν : 0 < ν) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (S : PacketSystem), S.InClass B → S.ε < ε₀ →
      ∀ K : ℝ, S.RootBoundedS γ K →
      ∀ (k : ℕ) (D : Fin k → Aperture) (Ω : Type) [Fintype Ω]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : ExtendedLaw S D Ω)
        (A : Ω → Prop) [DecidablePred A] (hA : 0 < p.eventMass A),
      ((p.condition A hA).toTest K).deficit γ β ≤
        (((p.toTest K).deficit γ β + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) /
          p.eventMass A) := by
  obtain ⟨ε₀, hε₀, hupper⟩ := hG B hB ν hν
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hS hε K hK k D Ω _ _ _ p A _ hA
  have hℓ := PacketSystem.ℓ_pos_of_inClass hS
  have ht := PacketSystem.t_pos_of_inClass hB hS
  have hbudget := p.conditioned_score_budget A γ ((K + (β + ν) * S.t) * S.ℓ)
    (fun q => hupper S hS hε K hK k q.physicalTable D q.physical_endpointLaw)
  have hsplit := p.eventMass_add_compl A
  have hmass := p.eventMass_nonneg (fun ω => ¬ A ω)
  have hmass1 := p.eventMass_le_one (fun ω => ¬ A ω)
  rw [p.eventScore_eq_condition A hA γ] at hbudget
  rw [le_div_iff₀ hA]
  change (K + β * S.t - (p.condition A hA).score γ / S.ℓ) * p.eventMass A ≤
    K + β * S.t - p.score γ / S.ℓ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t
  apply (mul_le_mul_iff_right₀ hℓ).mp
  have herror : p.eventMass (fun ω => ¬ A ω) * (ν * S.t) ≤ ν * S.t :=
    mul_le_of_le_one_left (mul_nonneg hν.le ht.le) hmass1
  have herror' := mul_le_mul_of_nonneg_right herror hℓ.le
  have hcomp : p.eventMass (fun ω => ¬ A ω) = 1 - p.eventMass A := by linarith
  rw [hcomp] at hbudget herror'
  field_simp [hℓ.ne']
  nlinarith only [hbudget, herror']

end ExtendedLaw

end Submission.Obl.br3_critical_packet_forced_root_reduction
