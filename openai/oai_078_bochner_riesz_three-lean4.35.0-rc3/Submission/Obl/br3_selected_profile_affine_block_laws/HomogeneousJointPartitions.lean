/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousJointPartitions.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit e0a9c6f12163d1c35162abf2c26c803b00451cc8.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/HomogeneousJointPartitions.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousPartitions

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.FiniteObservations
open Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Classical

/-- A conditional surprise depends on its parent partition and its
joint parent/child partition. The child need not have the same partition
by itself; it may include symbols already present in the parent. -/
theorem surprise_congr_joint_partitions {Ω A B A' B' : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (e : ℝ) (p : Ω → ℝ) (X : Ω → A) (Y : Ω → B) (X' : Ω → A') (Y' : Ω → B')
    (hX : ∀ ω ω', X ω' = X ω ↔ X' ω' = X' ω)
    (hXY : ∀ ω ω', (X ω', Y ω') = (X ω, Y ω) ↔
      (X' ω', Y' ω') = (X' ω, Y' ω)) (ω : Ω) :
    surprise e p X Y ω = surprise e p X' Y' ω := by
  have hp : Submission.Lib.BR3PacketFinite.Information.fiberMass p X (X ω) =
      Submission.Lib.BR3PacketFinite.Information.fiberMass p X' (X' ω) := by
    unfold Submission.Lib.BR3PacketFinite.Information.fiberMass
    apply sum_congr rfl
    intro ω' _
    simp only [hX ω ω']
  have hj : table p X Y (X ω) (Y ω) = table p X' Y' (X' ω) (Y' ω) := by
    unfold table Submission.Lib.BR3PacketFinite.Information.fiberMass
    apply sum_congr rfl
    intro ω' _
    simp only [hXY ω ω']
    split_ifs <;> rfl
  simp only [surprise, Submission.Lib.BR3Homogenization.Homogenization.conditionalSurprise,
    table_row, hp, hj]

/-- Exact relabeling of parent and joint partitions preserves both the
entropy limit and every sampled-surprise concentration estimate. -/
theorem homogeneous_congr_joint_partitions {Ω A B A' B' : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    [∀ n, Fintype (A' n)] [∀ n, Fintype (B' n)]
    (e : ℕ → ℝ) (p : ∀ n, Ω n → ℝ)
    (X : ∀ n, Ω n → A n) (Y : ∀ n, Ω n → B n)
    (X' : ∀ n, Ω n → A' n) (Y' : ∀ n, Ω n → B' n)
    (hX : ∀ n ω ω', X n ω' = X n ω ↔ X' n ω' = X' n ω)
    (hXY : ∀ n ω ω', (X n ω', Y n ω') = (X n ω, Y n ω) ↔
      (X' n ω', Y' n ω') = (X' n ω, Y' n ω)) {d : ℝ}
    (H : Homogeneous e p X Y d) : Homogeneous e p X' Y' d := by
  constructor
  · have hh := H.1
    simp only [entropy_eq_expectation] at hh ⊢
    exact hh.congr (fun n => by
      apply sum_congr rfl
      intro ω _
      rw [surprise_congr_joint_partitions (e n) (p n) (X n) (Y n) (X' n) (Y' n) (hX n) (hXY n)])
  · intro δ hδ
    exact (H.2 δ hδ).congr (fun n => by
      apply sum_congr rfl
      intro ω _
      rw [surprise_congr_joint_partitions (e n) (p n) (X n) (Y n) (X' n) (Y' n) (hX n) (hXY n)])

end Submission.Obl.br3_selected_profile_affine_block_laws
