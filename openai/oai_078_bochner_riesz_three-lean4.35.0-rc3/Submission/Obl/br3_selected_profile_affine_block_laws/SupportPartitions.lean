/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/SupportPartitions.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/SupportPartitions.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsCongruence

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap

def SamePositivePartition {Ω A B : Type*} (p : Ω → ℝ) (X : Ω → A) (Y : Ω → B) : Prop :=
  ∀ ω ω', 0 < p ω → 0 < p ω' → (X ω' = X ω ↔ Y ω' = Y ω)

theorem SamePositivePartition.prod {Ω A A' B B' : Type*} {p : Ω → ℝ}
    {X : Ω → A} {X' : Ω → A'} {Y : Ω → B} {Y' : Ω → B'}
    (hX : SamePositivePartition p X X') (hY : SamePositivePartition p Y Y') :
    SamePositivePartition p (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y' ω)) := by
  intro ω ω' hω hω'
  change ((X ω', Y ω') = (X ω, Y ω) ↔ (X' ω', Y' ω') = (X' ω, Y' ω))
  simp only [Prod.mk.injEq]
  exact and_congr (hX ω ω' hω hω') (hY ω ω' hω hω')

/-- Finite entropy depends only on the partition of positive samples.
Unused labels and their values can differ arbitrarily. -/
theorem obs_ent_congr_positive_partitions {Ω A B : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → A) (Y : Ω → B) (h : SamePositivePartition p X Y) :
    Obs.ent p X = Obs.ent p Y := by
  unfold Obs.ent
  apply sum_congr rfl
  intro ω _
  by_cases hω : p ω = 0
  · simp only [hω, zero_mul]
  · have hωp : 0 < p ω := lt_of_le_of_ne (hp ω) (Ne.symm hω)
    have hmass : fiberMass p X (X ω) = fiberMass p Y (Y ω) := by
      unfold fiberMass
      apply sum_congr rfl
      intro v _
      by_cases hv : p v = 0
      · simp only [hv, ite_self]
      · have hvp : 0 < p v := lt_of_le_of_ne (hp v) (Ne.symm hv)
        simp only [h ω v hωp hvp]
    rw [hmass]

/-- Conditional entropy also depends only on the partitions of the
positive samples; both the child and the conditioning alphabet may change. -/
theorem obs_condEnt_congr_positive_partitions {Ω A A' B B' : Type*}
    [Fintype Ω] [DecidableEq A] [DecidableEq A'] [DecidableEq B] [DecidableEq B']
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (X : Ω → A) (X' : Ω → A') (Y : Ω → B) (Y' : Ω → B')
    (hX : SamePositivePartition p X X') (hY : SamePositivePartition p Y Y') :
    Obs.condEnt p X Y = Obs.condEnt p X' Y' := by
  unfold Obs.condEnt
  rw [obs_ent_congr_positive_partitions hp _ _ (hX.prod hY), obs_ent_congr_positive_partitions hp _ _ hY]

theorem obs_condMutInf_congr_positive_partitions {Ω A A' B B' C C' : Type*}
    [Fintype Ω] [DecidableEq A] [DecidableEq A'] [DecidableEq B] [DecidableEq B']
    [DecidableEq C] [DecidableEq C'] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → A) (X' : Ω → A') (Y : Ω → B) (Y' : Ω → B')
    (Z : Ω → C) (Z' : Ω → C')
    (hX : SamePositivePartition p X X') (hY : SamePositivePartition p Y Y')
    (hZ : SamePositivePartition p Z Z') :
    Obs.condMutInf p X Y Z = Obs.condMutInf p X' Y' Z' := by
  unfold Obs.condMutInf
  rw [obs_ent_congr_positive_partitions hp _ _ (hX.prod hZ),
    obs_ent_congr_positive_partitions hp _ _ (hY.prod hZ),
    obs_ent_congr_positive_partitions hp _ _ hZ,
    obs_ent_congr_positive_partitions hp _ _ (hX.prod (hY.prod hZ))]

theorem obs_condMutInf_comp_right_le {Ω A B B' C : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] [DecidableEq B'] [DecidableEq C]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (X : Ω → A) (Y : Ω → B) (Z : Ω → C) (f : B → B') :
    Obs.condMutInf p X (fun ω => f (Y ω)) Z ≤ Obs.condMutInf p X Y Z := by
  have hpair : Obs.condMutInf p X (fun ω => (f (Y ω), Y ω)) Z = Obs.condMutInf p X Y Z := by
    apply Obs.condMutInf_congr
    · intro _ _
      rfl
    · intro ω ω'
      constructor
      · exact fun h => congrArg Prod.snd h
      · intro h
        simp only [h]
    · intro _ _
      rfl
  have hh := Obs.condMutInf_pair p X (fun ω => f (Y ω)) Y Z
  have hn := Obs.condMutInf_nonneg hp hp1 X Y (fun ω => (f (Y ω), Z ω))
  rw [hpair] at hh
  linarith only [hh, hn]

/-- Forgetting a time cell from the conditioning costs at most the
CURRENT conditional entropy of that cell. -/
theorem obs_condMutInf_le_prefix_entropy {Ω A B C D : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (X : Ω → A) (Y : Ω → B) (particle : Ω → C) (cell : Ω → D) :
    Obs.condMutInf p X Y particle ≤ Obs.condEnt p cell particle +
      Obs.condMutInf p X Y (fun ω => (particle ω, cell ω)) := by
  have h₁ := Obs.condMutInf_pair p X cell Y particle
  have h₂ := Obs.condMutInf_pair p X Y cell particle
  have hperm : Obs.condMutInf p X (fun ω => (cell ω, Y ω)) particle =
      Obs.condMutInf p X (fun ω => (Y ω, cell ω)) particle := by
    apply Obs.condMutInf_congr
    · intro _ _
      rfl
    · intro ω ω'
      simp only [Prod.mk.injEq]
      exact and_comm
    · intro _ _
      rfl
  have hcond : Obs.condMutInf p X Y (fun ω => (cell ω, particle ω)) =
      Obs.condMutInf p X Y (fun ω => (particle ω, cell ω)) := by
    apply Obs.condMutInf_congr
    · intro _ _
      rfl
    · intro _ _
      rfl
    · intro ω ω'
      simp only [Prod.mk.injEq]
      exact and_comm
  have hn := Obs.condMutInf_nonneg hp hp1 X cell (fun ω => (Y ω, particle ω))
  have hc := Obs.condMutInf_le_condEnt hp X cell particle
  rw [hperm, hcond] at h₁
  linarith only [h₁, h₂, hn, hc]

end Submission.Obl.br3_selected_profile_affine_block_laws
