/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/RawObservationSurprise.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/RawObservationSurprise.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit da27b5af5206a058c799239a7ad1481cef0c0847.
Source: Submission/Obl/br3_transport_of_cap_bounds/RawObservationSurprise.lean.
Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteCoreCoordinateCode
import Submission.Lib.BR3Homogenization.FiniteObservations

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Homogenization.FiniteObservations (surprise)
open scoped Classical

variable {Ω P Q : Type*} [Fintype Ω] [Fintype P] [DecidableEq Q]

/-- An arbitrary observation recoded on its actual finite image. -/
noncomputable def rawObservationCode (f : Ω → Q) :=
  finiteCoreCoordinateCode (fun _ : Fin 1 => f) 0

/-- Sampled surprise for a possibly infinite raw child alphabet. Its
finite coding is supplied internally, and preserves every fiber. -/
noncomputable def rawObservationSurprise (ε : ℝ) (p : Ω → ℝ)
    (parent : Ω → P) (child : Ω → Q) (ω : Ω) : ℝ :=
  surprise ε p parent (rawObservationCode child) ω

lemma rawObservationCode_table (p : Ω → ℝ) (parent : Ω → P) (child : Ω → Q) (ω : Ω) :
    Submission.Lib.BR3Homogenization.FiniteObservations.table p parent (rawObservationCode child)
      (parent ω) (rawObservationCode child ω) =
      fiberMass p (fun v => (parent v, child v)) (parent ω, child ω) := by
  have h := finiteCoreCoordinateCode_joint_fiber p univ parent (fun _ : Fin 1 => child)
    0 (parent ω) (rawObservationCode child ω)
  simp only [finiteCore_fiberIn_eq_information] at h
  exact h

theorem rawObservationSurprise_eq (ε : ℝ) (p : Ω → ℝ)
    (parent : Ω → P) (child : Ω → Q) (ω : Ω) :
    rawObservationSurprise ε p parent child ω =
      -Real.log (fiberMass p (fun v => (parent v, child v)) (parent ω, child ω) /
        fiberMass p parent (parent ω)) / Real.log (1 / ε) := by
  unfold rawObservationSurprise surprise Submission.Lib.BR3Homogenization.Homogenization.conditionalSurprise
  rw [Submission.Lib.BR3Homogenization.FiniteObservations.table_row, rawObservationCode_table]

omit [Fintype P] [DecidableEq Q] in
private lemma fiberMass_same_partition {S T : Type*} (p : Ω → ℝ) (x : Ω → S) (y : Ω → T)
    (h : ∀ ω ω', x ω' = x ω ↔ y ω' = y ω) (ω : Ω) :
    fiberMass p x (x ω) = fiberMass p y (y ω) := by
  unfold fiberMass
  apply sum_congr rfl
  intro v _
  by_cases hx : x v = x ω
  · simp only [hx, (h ω v).mp hx, ite_true]
  · have hy : ¬y v = y ω := fun hy => hx ((h ω v).mpr hy)
    simp only [hx, hy, ite_false]

/-- Raw sampled surprise depends on the observation partitions alone,
including when the finite codes and their alphabets are different. -/
theorem rawObservationSurprise_congr_partitions {P' Q' : Type*} [Fintype P'] [DecidableEq Q']
    (ε : ℝ) (p : Ω → ℝ) (parent : Ω → P) (child : Ω → Q)
    (parent' : Ω → P') (child' : Ω → Q')
    (hparent : ∀ ω ω', parent ω' = parent ω ↔ parent' ω' = parent' ω)
    (hchild : ∀ ω ω', child ω' = child ω ↔ child' ω' = child' ω) (ω : Ω) :
    rawObservationSurprise ε p parent child ω = rawObservationSurprise ε p parent' child' ω := by
  rw [rawObservationSurprise_eq, rawObservationSurprise_eq,
    fiberMass_same_partition p parent parent' hparent ω,
    fiberMass_same_partition p (fun v => (parent v, child v)) (fun v => (parent' v, child' v))
      (fun ω ω' => by simp only [Prod.mk.injEq]; exact and_congr (hparent ω ω') (hchild ω ω')) ω]

/-- Uniform raw surprise bins give both ORIGINAL mass bounds, including
when the child alphabet consists of unrestricted integer grid symbols. -/
theorem rawObservationSurprise_mass_bounds (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {ε a η : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (parent : Ω → P) (child : Ω → Q) (ω : Ω) (hω : 0 < p ω)
    (hbin : |rawObservationSurprise ε p parent child ω - a| ≤ η) :
    ε ^ (a + η) * fiberMass p parent (parent ω) ≤
        fiberMass p (fun v => (parent v, child v)) (parent ω, child ω) ∧
      fiberMass p (fun v => (parent v, child v)) (parent ω, child ω) ≤
        ε ^ (a - η) * fiberMass p parent (parent ω) := by
  have hb := abs_le.mp hbin
  dsimp only [rawObservationSurprise] at hb
  have hbounds := Submission.Lib.BR3Homogenization.FiniteObservations.probability_bounds_of_surprise_bin
    hp hε hε1 parent (rawObservationCode child) hω
    (d := a - η) (a := 2 * η) ⟨by linarith only [hb.1], by linarith only [hb.2]⟩
  rw [Submission.Lib.BR3Homogenization.FiniteObservations.table_row, rawObservationCode_table] at hbounds
  have hparent := fiber_mass_pos p hp parent ω hω
  have heq : a - η + 2 * η = a + η := by ring
  rw [heq] at hbounds
  exact ⟨(le_div_iff₀ hparent).mp hbounds.1, (div_le_iff₀ hparent).mp hbounds.2⟩

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
