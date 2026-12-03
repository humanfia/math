/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/SelfReplica.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CoherenceLimit
import Submission.Obl.br3_selected_profile_affine_block_laws.ConcreteLocalization
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteLocalization
import Submission.Obl.br3_selected_profile_affine_block_laws.SupportPartitions
import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationExtension
import Submission.Lib.BR3ApertureCoherence.SharedTimeReplicas

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Lib.BR3ApertureCoherence
open Submission.Obl.br3_isotropic_uniform_rate_gap

variable {γ ρ t L b a : ℝ}

noncomputable def apertureTimeCode (F : ApertureTable γ ρ t L b a) :
    Fin F.m → Fin (Fintype.card (ActualTimeCell F.c)) :=
  fun j => (Fintype.equivFin _) (actualTimeValue F.c j)

noncomputable def apertureTimeClock (F : ApertureTable γ ρ t L b a) :
    Fin (Fintype.card (ActualTimeCell F.c)) → ℝ :=
  fun c => ((Fintype.equivFin (ActualTimeCell F.c)).symm c).val

theorem apertureTimeClock_code (F : ApertureTable γ ρ t L b a) (j : Fin F.m) :
    apertureTimeClock F (apertureTimeCode F j) = F.c j := by
  unfold apertureTimeClock apertureTimeCode
  rw [Equiv.symm_apply_apply]
  rfl

theorem apertureTimeClock_injective (F : ApertureTable γ ρ t L b a) :
    Function.Injective (apertureTimeClock F) := by
  intro c c' h
  apply (Fintype.equivFin (ActualTimeCell F.c)).symm.injective
  exact Subtype.ext h

theorem apertureTimeCode_eq_iff (F : ApertureTable γ ρ t L b a) (j k : Fin F.m) :
    apertureTimeCode F j = apertureTimeCode F k ↔ F.c j = F.c k := by
  rw [← (apertureTimeClock_injective F).eq_iff, apertureTimeClock_code, apertureTimeClock_code]

theorem apertureTimeClock_mem (F : ApertureTable γ ρ t L b a)
    (c : Fin (Fintype.card (ActualTimeCell F.c))) : ∃ j, F.c j = apertureTimeClock F c := by
  obtain ⟨j, _, hj⟩ := mem_image.mp ((Fintype.equivFin (ActualTimeCell F.c)).symm c).property
  exact ⟨j, hj⟩

abbrev SelfReplicaSample (F : ApertureTable γ ρ t L b a) :=
  ((Fin F.n × Fin (Fintype.card (ActualTimeCell F.c))) × Fin F.m) × Fin F.m

noncomputable def selfReplicaLaw (F : ApertureTable γ ρ t L b a) : SelfReplicaSample F → ℝ :=
  sharedTimeReplicaLaw F.p (apertureTimeCode F)

theorem selfReplicaLaw_left_push (F : ApertureTable γ ρ t L b a) :
    Obs.push (selfReplicaLaw F) (fun ω => (ω.1.1.1, ω.1.2)) = Function.uncurry F.p := by
  classical
  ext ⟨i, j⟩
  unfold Obs.push fiberMass
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  rw [sum_eq_single i]
  · simp only [true_and]
    simpa only [sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true,
      Function.uncurry_apply_pair, selfReplicaLaw] using
      (sharedTimeReplicaLaw_marginals F.p (apertureTimeCode F) F.nonneg i j).1
  · intro i' _ hi'
    simp only [hi', false_and, ite_false, sum_const_zero]
  · simp

theorem selfReplicaLaw_right_push (F : ApertureTable γ ρ t L b a) :
    Obs.push (selfReplicaLaw F) (fun ω => (ω.1.1.1, ω.2)) = Function.uncurry F.p := by
  classical
  ext ⟨i, j⟩
  unfold Obs.push fiberMass
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  rw [sum_eq_single i]
  · simp only [true_and]
    simpa only [sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true,
      Function.uncurry_apply_pair, selfReplicaLaw] using
      (sharedTimeReplicaLaw_marginals F.p (apertureTimeCode F) F.nonneg i j).2
  · intro i' _ hi'
    simp only [hi', false_and, ite_false, sum_const_zero]
  · simp

/-- The two aperture labels are sampled at the SAME original particle
and actual time. Every repeated time fiber is kept exactly. -/
noncomputable def selfReplicaPair (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ)
    (hb : 0 ≤ b) (hba : b ≤ a) (hhor : a + t ≤ L)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2) :
    PhysicalCoherencePair γ ρ b (a - b) t L (SelfReplicaSample F) := by
  classical
  let q := selfReplicaLaw F
  have hq : ∀ ω, 0 ≤ q ω := sharedTimeReplicaLaw_nonneg F.p (apertureTimeCode F) F.nonneg
  have hq1 : ∑ ω, q ω = 1 := sharedTimeReplicaLaw_probability F.p (apertureTimeCode F) F.nonneg F.prob
  have hs (ω : SelfReplicaSample F) (hω : 0 < q ω) :=
    sharedTimeReplicaLaw_support F.p (apertureTimeCode F) F.nonneg ω hω
  let P : SameTimePair ρ b (a - b) t (SelfReplicaSample F) := {
    particleCount := F.n
    leftCount := F.m
    rightCount := F.m
    timeCount := Fintype.card (ActualTimeCell F.c)
    p := q
    nonneg := hq
    prob := hq1
    particle := fun ω => ω.1.1.1
    left := fun ω => ω.1.2
    right := Prod.snd
    time := fun ω => ω.1.1.2
    leftTime := apertureTimeCode F
    rightTime := apertureTimeCode F
    leftFrame := F.r
    rightFrame := F.r
    leftV := F.z
    leftX := F.w
    rightV := F.z
    rightX := F.w
    V := fun ω => F.V ω.1.1.1
    X := fun ω => F.A₀ ω.1.1.1 + apertureTimeClock F ω.1.1.2 • F.V ω.1.1.1
    left_unit := fun j => (F.time j).2
    right_unit := fun j => (F.time j).2
    times := fun ω hω => ⟨(hs ω hω).2.2.1.symm, (hs ω hω).2.2.2.symm⟩
    compat := by
      intro ω hω
      have hl := F.width ω.1.1.1 ω.1.2 (hs ω hω).1
      have hr := F.width ω.1.1.1 ω.2 (hs ω hω).2.1
      have hcl : F.c ω.1.2 = apertureTimeClock F ω.1.1.2 := by
        rw [← apertureTimeClock_code F, (hs ω hω).2.2.1]
      have hcr : F.c ω.2 = apertureTimeClock F ω.1.1.2 := by
        rw [← apertureTimeClock_code F, (hs ω hω).2.2.2]
      rw [hcl] at hl
      rw [hcr] at hr
      have hrect := And.intro hl.1 (And.intro hl.2 (And.intro hr.1 hr.2))
      simpa only [show b + (a - b) = a by ring, Real.rpow_add hρ] using hrect }
  have hμ : fiberMass q P.particle = F.μ := by
    funext i
    have hp := Obs.fiberMass_push q (fun ω => (ω.1.1.1, ω.1.2)) Prod.fst i
    rw [selfReplicaLaw_left_push] at hp
    have hm : fiberMass (Function.uncurry F.p) Prod.fst i = F.μ i := by
      unfold fiberMass
      rw [Fintype.sum_prod_type, sum_eq_single i]
      · simpa only [ite_true, Function.uncurry_apply_pair] using (F.row i).symm
      · intro k _ hki
        simp [hki]
      · simp
    exact hp.symm.trans hm
  refine {
    pair := P
    V := F.V
    A := F.A₀
    clock := apertureTimeClock F
    clock_injective := apertureTimeClock_injective F
    clock_range := ?_
    clock_sep := ?_
    norm := hnorm
    velocity := fun _ _ => rfl
    position := fun _ _ => rfl
    level := F.level
    cap := by rw [hμ]; exact F.cap
    shape := ⟨hb, sub_nonneg.mpr hba, by linarith⟩ }
  · intro c
    obtain ⟨j, hj⟩ := apertureTimeClock_mem F c
    rw [← hj]
    exact (F.time j).1
  · intro c c' hne
    obtain ⟨j, hj⟩ := apertureTimeClock_mem F c
    obtain ⟨k, hk⟩ := apertureTimeClock_mem F c'
    rw [← hj, ← hk] at hne ⊢
    exact F.sep j k hne

theorem selfReplicaPair_level (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ)
    (hb : 0 ≤ b) (hba : b ≤ a) (hhor : a + t ≤ L)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2) :
    (selfReplicaPair F hρ hb hba hhor hnorm).level = F.level := rfl

theorem selfReplicaPair_law (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ)
    (hb : 0 ≤ b) (hba : b ≤ a) (hhor : a + t ≤ L)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2) :
    (selfReplicaPair F hρ hb hba hhor hnorm).pair.p = selfReplicaLaw F := rfl

theorem ApertureTable.score_eq_observationScore (F : ApertureTable γ ρ t L b a) :
    F.score = observationScore (Function.uncurry F.p) Prod.fst Prod.snd (fun ω => F.c ω.2)
      (fun _ => apertureWeight γ b a) (Real.log (1 / ρ)) := by
  rw [F.score_eq_obs]
  unfold observationScore Obs.score
  rw [← sum_mul, Fintype.sum_prod_type]
  simp only [Function.uncurry_apply_pair, F.prob, one_mul]

/-- Any replica marginal with the actual time fiber has exactly the
original aperture score. -/
theorem selfReplica_score_of_marginal (F : ApertureTable γ ρ t L b a)
    (label : SelfReplicaSample F → Fin F.m)
    (hpush : Obs.push (selfReplicaLaw F) (fun ω => (ω.1.1.1, label ω)) = Function.uncurry F.p)
    (htime : ∀ ω, 0 < selfReplicaLaw F ω → apertureTimeCode F (label ω) = ω.1.1.2) :
    observationScore (selfReplicaLaw F) (fun ω => ω.1.1.1) label (fun ω => ω.1.1.2)
      (fun _ => apertureWeight γ b a) (Real.log (1 / ρ)) = F.score := by
  classical
  have hp := sharedTimeReplicaLaw_nonneg F.p (apertureTimeCode F) F.nonneg
  have hpart : SamePositivePartition (selfReplicaLaw F) (fun ω => ω.1.1.2) (fun ω => F.c (label ω)) := by
    intro ω ω' hω hω'
    dsimp only
    rw [← htime ω hω, ← htime ω' hω']
    exact apertureTimeCode_eq_iff F _ _
  have hbase : SamePositivePartition (selfReplicaLaw F) (fun ω => ω.1.1.1) (fun ω => ω.1.1.1) :=
    fun _ _ _ _ => Iff.rfl
  have ht : Obs.condEnt (selfReplicaLaw F) (fun ω => ω.1.1.2) (fun ω => ω.1.1.1) =
      Obs.condEnt (selfReplicaLaw F) (fun ω => F.c (label ω)) (fun ω => ω.1.1.1) := by
    simpa only [selfReplicaLaw] using
      obs_condEnt_congr_positive_partitions hp _ _ _ _ hpart hbase
  have hs : observationScore (selfReplicaLaw F) (fun ω => ω.1.1.1) label (fun ω => ω.1.1.2)
      (fun _ => apertureWeight γ b a) (Real.log (1 / ρ)) =
      observationScore (selfReplicaLaw F) (fun ω => ω.1.1.1) label (fun ω => F.c (label ω))
        (fun _ => apertureWeight γ b a) (Real.log (1 / ρ)) := by
    unfold observationScore Obs.score
    rw [ht]
  rw [hs]
  have hscore := observationScore_push (selfReplicaLaw F) (fun ω => (ω.1.1.1, label ω)) Prod.fst Prod.snd
    (fun ω => F.c ω.2) (fun _ => apertureWeight γ b a) (Real.log (1 / ρ))
  rw [hpush] at hscore
  exact hscore.symm.trans F.score_eq_observationScore.symm

theorem selfReplicaPair_leftScore (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ)
    (hb : 0 ≤ b) (hba : b ≤ a) (hhor : a + t ≤ L)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2) :
    (selfReplicaPair F hρ hb hba hhor hnorm).leftScore = F.score := by
  rw [PhysicalCoherencePair.leftScore_eq_obs]
  change observationScore (selfReplicaLaw F) (fun ω => ω.1.1.1) (fun ω => ω.1.2) (fun ω => ω.1.1.2)
    (fun _ => apertureWeight γ b (b + (a - b))) (Real.log (1 / ρ)) = _
  rw [show b + (a - b) = a by ring]
  exact selfReplica_score_of_marginal F _ (selfReplicaLaw_left_push F)
    (fun ω hω => (sharedTimeReplicaLaw_support F.p (apertureTimeCode F) F.nonneg ω hω).2.2.1)

theorem selfReplicaPair_rightScore (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ)
    (hb : 0 ≤ b) (hba : b ≤ a) (hhor : a + t ≤ L)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2) :
    (selfReplicaPair F hρ hb hba hhor hnorm).rightScore = F.score := by
  rw [PhysicalCoherencePair.rightScore_eq_obs]
  change observationScore (selfReplicaLaw F) (fun ω => ω.1.1.1) (fun ω => ω.2) (fun ω => ω.1.1.2)
    (fun _ => apertureWeight γ b (b + (a - b))) (Real.log (1 / ρ)) = _
  rw [show b + (a - b) = a by ring]
  exact selfReplica_score_of_marginal F _ (selfReplicaLaw_right_push F)
    (fun ω hω => (sharedTimeReplicaLaw_support F.p (apertureTimeCode F) F.nonneg ω hω).2.2.2)

/-- The actual band restriction has exactly the logarithmic dependence
cost used by coherence. This follows from the original same-time product
law and does not assert independence of the restricted law. -/
theorem selfReplicaPair_condition_dependence (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hb : 0 ≤ b) (hba : b ≤ a) (hhor : a + t ≤ L)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2)
    {J : Type*} [DecidableEq J] (tag : SelfReplicaSample F → J) (j : J)
    (hj : 0 < fiberMass (selfReplicaLaw F) tag j) :
    ((selfReplicaPair F hρ hb hba hhor hnorm).condition tag j hρ hρ1 hj).dependence ≤
      Real.log (1 / fiberMass (selfReplicaLaw F) tag j) := by
  classical
  let event := fun ω => tag ω = j
  have hmass : (∑ ω, if event ω then sharedTimeReplicaLaw F.p (apertureTimeCode F) ω else 0) =
      fiberMass (selfReplicaLaw F) tag j := by
    unfold fiberMass
    apply sum_congr rfl
    intro ω _
    by_cases hω : tag ω = j <;> simp only [event, selfReplicaLaw, hω, ite_true, ite_false]
  have hh := sharedTimeReplicaLaw_event_information F.p (apertureTimeCode F) F.nonneg F.prob event hj hmass
  have hlaw : (fun ω => if event ω then sharedTimeReplicaLaw F.p (apertureTimeCode F) ω /
      fiberMass (selfReplicaLaw F) tag j else 0) = Obs.condLaw (selfReplicaLaw F) tag j := by
    funext ω
    by_cases hω : tag ω = j <;> simp only [event, selfReplicaLaw, Obs.condLaw, hω, ite_true, ite_false]
  dsimp only at hh
  rw [hlaw] at hh
  change Submission.Lib.BR3PacketFinite.Information.information
      (Submission.Lib.BR3PacketFinite.Information.tableMeasure (Obs.condLaw (selfReplicaLaw F) tag j))
      (fun ω => ω.1.2) Prod.snd (fun ω => ω.1.1.1) -
      Submission.Lib.BR3PacketFinite.Information.conditional
        (Submission.Lib.BR3PacketFinite.Information.tableMeasure (Obs.condLaw (selfReplicaLaw F) tag j))
        (fun ω => ω.1.1.2) (fun ω => ω.1.1.1) ≤ _
  linarith only [hh]

end Submission.Obl.br3_selected_profile_affine_block_laws
