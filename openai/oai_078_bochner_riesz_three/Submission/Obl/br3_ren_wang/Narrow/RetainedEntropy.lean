-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/RetainedEntropy.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/RetainedEntropy.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.PencilEntropy
import Submission.Lib.BR3Homogenization.FiniteObservations

/-!
Exact uniform conditional atoms survive pruning with an additive `log K`
loss under a density bound `q ≤ K p`. The parent marginal is allowed to
change. The quantitative conditioning theorem is imported from the
accepted homogenization library.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Homogenization

section FiniteLaw

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
  [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass α]
  [MeasurableSingletonClass β]

/-- Adapter between the two accepted finite conditional entropy APIs.
`FiniteObservations` puts the conditioning variable first. -/
theorem conditional_eq_observation_entropy (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (X : Ω → α) (Y : Ω → β) :
    conditional (tableMeasure p) X Y = FiniteObservations.entropy p Y X := by
  classical
  rw [conditional_table_eq_sum p hp hp1]
  unfold FiniteObservations.entropy
  rw [FiniteConditioning.conditionalEntropy_eq_sum
    (FiniteObservations.table_nonneg hp Y X),
    FiniteObservations.table_expectation]
  apply sum_congr rfl
  intro ω _
  rw [FiniteObservations.table_row]
  congr 3
  unfold FiniteObservations.table fiberMass
  apply sum_congr rfl
  intro v _
  simp only [Prod.mk.injEq, and_comm]

/-- A common original conditional atom bounds the new entropy after
any dominated change of law, even if its parent law changes. -/
theorem conditional_bounds_of_uniform_atoms
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1)
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hdom : ∀ ω, q ω ≤ K * p ω) (X : Ω → α) (Y : Ω → β)
    (hatom : ∀ ω, 0 < q ω →
      fiberMass p (fun v => (Y v, X v)) (Y ω, X ω) /
        fiberMass p Y (Y ω) = δ) :
    -Real.log δ - Real.log K ≤ conditional (tableMeasure q) X Y ∧
      conditional (tableMeasure q) X Y ≤ -Real.log δ := by
  rw [conditional_eq_observation_entropy q hq hq1]
  apply FiniteConditioning.entropy_bounds_of_conditional_bin
    (FiniteObservations.table_nonneg hp Y X)
    (FiniteObservations.table_nonneg hq Y X)
    (by rw [FiniteObservations.table_total, hp1])
    (by rw [FiniteObservations.table_total, hq1]) hK hδ
    (FiniteObservations.table_domination hdom Y X)
  apply FiniteObservations.table_property_of_support hq Y X
  intro ω hω
  rw [FiniteObservations.table_row]
  change δ ≤ fiberMass p (fun v => (Y v, X v)) (Y ω, X ω) /
      fiberMass p Y (Y ω) ∧
    fiberMass p (fun v => (Y v, X v)) (Y ω, X ω) /
      fiberMass p Y (Y ω) ≤ δ
  rw [hatom ω hω]
  exact ⟨le_rfl, le_rfl⟩

/-- Logarithmic form, convenient for exact original grid entropies. -/
theorem conditional_bounds_of_exact_surprise
    (p q : Ω → ℝ) (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1)
    {K h : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * p ω)
    (X : Ω → α) (Y : Ω → β)
    (hatom : ∀ ω,
      fiberMass p (fun v => (Y v, X v)) (Y ω, X ω) =
        Real.exp (-h) * fiberMass p Y (Y ω)) :
    h - Real.log K ≤ conditional (tableMeasure q) X Y ∧
      conditional (tableMeasure q) X Y ≤ h := by
  have hb := conditional_bounds_of_uniform_atoms p q (fun ω => (hp ω).le) hq
    hp1 hq1 hK (Real.exp_pos (-h)) hdom X Y (fun ω _ => by
      rw [hatom ω]
      exact mul_div_cancel_right₀ _
        (fiber_mass_pos p (fun ω => (hp ω).le) Y ω (hp ω)).ne')
  simpa only [Real.log_exp, neg_neg] using hb

end FiniteLaw

end Submission.Obl.br3_ren_wang.Narrow
