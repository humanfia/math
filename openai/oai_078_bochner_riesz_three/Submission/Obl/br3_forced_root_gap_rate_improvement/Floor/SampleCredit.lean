/-
Adapted from this LOT tree, obligation o060, session x0568, branch x0568 at
c3daf35, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Direct/SampleCredit.lean.
Only the namespace and the module paths were changed.
-/
import Submission.Lib.BR3Homogenization.FiniteObservations

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Floor

open scoped BigOperators Classical
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information

/-- The two orders of the coarse/fine joint fiber are the same mass. -/
theorem sample_table_swap_fiber {Ω P W : Type*} [Fintype Ω] [Fintype P] [Fintype W]
    (p : Ω → ℝ) (key : Ω → P) (fine : Ω → W) (κ : P) (w : W) :
    FiniteObservations.table p key fine κ w =
      fiberMass p (fun ω => (fine ω, key ω)) (w, κ) := by
  unfold FiniteObservations.table fiberMass
  apply Finset.sum_congr rfl
  intro ω _
  simp only [Prod.mk.injEq, and_comm]

/-- The chain state's positive-support credit and the all-cell table
credit used by retention are equivalent. Empty joint fibers are included. -/
theorem sample_credit_iff_pointwise {Ω P W : Type*}
    [Fintype Ω] [Fintype P] [Fintype W]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (key : Ω → P) (fine : Ω → W)
    {u : ℝ} (hu : 0 ≤ u) :
    (∀ κ w, FiniteObservations.table p key fine κ w ≤
      u * ∑ v, FiniteObservations.table p key fine κ v) ↔
    (∀ ω, 0 < p ω →
      fiberMass p (fun v => (fine v, key v)) (fine ω, key ω) ≤
        u * fiberMass p key (key ω)) := by
  have hrow (κ : P) : (∑ v, FiniteObservations.table p key fine κ v) = fiberMass p key κ :=
    FiniteObservations.table_row p key fine κ
  constructor
  · intro H ω _
    have h := H (key ω) (fine ω)
    rwa [sample_table_swap_fiber, hrow] at h
  · intro H κ w
    by_cases hz : FiniteObservations.table p key fine κ w = 0
    · rw [hz]
      exact mul_nonneg hu (Finset.sum_nonneg fun v _ =>
        FiniteObservations.table_nonneg hp key fine κ v)
    have hpos : 0 < FiniteObservations.table p key fine κ w :=
      lt_of_le_of_ne (FiniteObservations.table_nonneg hp key fine κ w) (Ne.symm hz)
    obtain ⟨ω, hkey, hfine, hω⟩ := (FiniteObservations.table_pos_iff hp key fine κ w).mp hpos
    rw [sample_table_swap_fiber, hrow]
    simpa only [hkey, hfine] using H ω hω

end Submission.Obl.br3_forced_root_gap_rate_improvement.Floor
