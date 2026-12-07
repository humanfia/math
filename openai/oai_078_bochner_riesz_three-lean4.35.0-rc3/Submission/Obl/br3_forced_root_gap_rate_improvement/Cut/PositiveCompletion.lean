-- Adapted from this LOT tree, obligation o139, session x0595, commit 1b059864c7362e80f1f5156cd114e18b1050bda4
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/PositiveCompletion.lean
-- Earlier attributions retained; accepted positive partitioning is imported.

import Submission.Obl.br3_scalar_cap_partition.Positive
import Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information (fiberMass)

/-- A positive finite partition of the same full stochastic sample,
with globally completed dependent observations. Unused original labels
may have empty observation types. No probability is discarded. -/
structure PositiveCompletion {Ω J : Type} [Fintype Ω]
    (p : Ω → ℝ) (tag : Ω → J) (α : J → Type)
    (value : ∀ ω, 0 < p ω → α (tag ω)) where
  count : ℕ
  label : Ω → Fin count
  decode : Fin count → J
  injective : Function.Injective decode
  weight : Fin count → ℝ
  weight_pos : ∀ j, 0 < weight j
  weight_sum : ∑ j, weight j = 1
  weight_eq : ∀ j, weight j = fiberMass p tag (decode j)
  row_eq : ∀ ω j, (if label ω = j then p ω else 0) =
    (if tag ω = decode j then p ω else 0)
  observation : ∀ j, Ω → α (decode j)
  support : ∀ ω (hω : 0 < p ω),
    (⟨decode (label ω), observation (label ω) ω⟩ : Σ j, α j) = ⟨tag ω, value ω hω⟩

/-- Remove zero-mass labels using accepted scalar positive partitioning,
then complete each used label's dependent observations from one positive
sample. All original randomness and weights stay on the same carrier. -/
theorem exists_positive_completion {Ω J : Type} [Fintype Ω] [Fintype J]
    (p : Ω → ℝ) (tag : Ω → J) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (α : J → Type) (value : ∀ ω, 0 < p ω → α (tag ω)) :
    Nonempty (PositiveCompletion p tag α value) := by
  classical
  let eΩ := Fintype.equivFin Ω
  let eJ := Fintype.equivFin J
  let μ : Fin (Fintype.card Ω) → ℝ := fun i => p (eΩ.symm i)
  let f : Fin (Fintype.card Ω) → Fin (Fintype.card J) := fun i => eJ (tag (eΩ.symm i))
  have hμ : ∀ i, 0 ≤ μ i := fun i => hp _
  have hμsum : ∑ i, μ i = 1 := (eΩ.symm.sum_comp p).trans hsum
  obtain ⟨k, d, π, b, hπ, hπsum, hmass, hind, -⟩ :=
    Submission.Obl.br3_scalar_cap_partition.positive_partition μ hμ hμsum f
  let label : Ω → Fin k := fun ω => d (eΩ ω)
  let decode : Fin k → J := fun j => eJ.symm (b j)
  have heq (ω : Ω) (j : Fin k) : f (eΩ ω) = b j ↔ tag ω = decode j := by
    change eJ (tag (eΩ.symm (eΩ ω))) = b j ↔ tag ω = eJ.symm (b j)
    rw [eΩ.symm_apply_apply]
    exact eJ.eq_symm_apply.symm
  have hrow (ω : Ω) (j : Fin k) : (if label ω = j then p ω else 0) =
      (if tag ω = decode j then p ω else 0) := by
    have hh := hind (eΩ ω) j
    simpa only [label, μ, eΩ.symm_apply_apply, heq] using hh
  have htagiff (ω : Ω) (hω : 0 < p ω) (j : Fin k) :
      label ω = j ↔ tag ω = decode j := by
    constructor
    · intro hl
      have hh := hrow ω j
      rw [ite_eq_left hl] at hh
      by_contra ht
      rw [ite_eq_right ht] at hh
      exact hω.ne' hh
    · intro ht
      have hh := hrow ω j
      rw [ite_eq_left ht] at hh
      by_contra hl
      rw [ite_eq_right hl] at hh
      exact hω.ne' hh.symm
  have hmass' (j : Fin k) : π j = fiberMass p tag (decode j) := by
    have hh := hmass j
    unfold Submission.Obl.br3_scalar_cap_partition.mass at hh
    rw [Finset.sum_filter] at hh
    have hr : (∑ i : Fin (Fintype.card Ω), if f i = b j then μ i else 0) =
        ∑ ω, if tag ω = decode j then p ω else 0 := by
      rw [← eΩ.sum_comp (fun i => if f i = b j then μ i else 0)]
      apply Finset.sum_congr rfl
      intro ω _
      simp only [μ, eΩ.symm_apply_apply, heq]
    exact hh.trans hr
  have hwitness (j : Fin k) : ∃ ω, 0 < p ω ∧ tag ω = decode j := by
    have hpos : 0 < ∑ ω, if tag ω = decode j then p ω else 0 := by
      change 0 < fiberMass p tag (decode j)
      rw [← hmass' j]
      exact hπ j
    obtain ⟨ω, -, hω⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => by
      split_ifs <;> first | exact hp ω | exact le_rfl)).mp hpos
    by_cases ht : tag ω = decode j
    · rw [ite_eq_left ht] at hω
      exact ⟨ω, hω, ht⟩
    · rw [ite_eq_right ht] at hω
      exact False.elim (lt_irrefl _ hω)
  have hinj : Function.Injective decode := by
    intro j j' he
    obtain ⟨ω, hω, ht⟩ := hwitness j
    have hj := (htagiff ω hω j).mpr ht
    have hj' := (htagiff ω hω j').mpr (ht.trans he)
    exact hj.symm.trans hj'
  choose witness hwitness using hwitness
  let fallback : ∀ j, α (decode j) := fun j => (hwitness j).2 ▸ value (witness j) (hwitness j).1
  let observation : ∀ j, Ω → α (decode j) := fun j ω =>
    if h : 0 < p ω ∧ tag ω = decode j then h.2 ▸ value ω h.1 else fallback j
  refine ⟨⟨k, label, decode, hinj, π, hπ, hπsum, hmass', hrow, observation, ?_⟩⟩
  intro ω hω
  have ht : tag ω = decode (label ω) := (htagiff ω hω (label ω)).mp rfl
  apply Sigma.ext ht.symm
  dsimp only [observation]
  rw [dite_eq_left ⟨hω, ht⟩]
  exact eqRec_heq _ _

namespace PositiveCompletion

variable {Ω J : Type} [Fintype Ω] {p : Ω → ℝ} {tag : Ω → J} {α : J → Type}
  {value : ∀ ω, 0 < p ω → α (tag ω)} (C : PositiveCompletion p tag α value)

/-- The new numerical label alphabet has no more values than the old one. -/
theorem count_le [Fintype J] : C.count ≤ Fintype.card J := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective C.decode C.injective

/-- Literal injective decoding of each completed dependent observation. -/
def sigmaEmbedding : (Σ j, α (C.decode j)) ↪ Σ j, α j :=
  Function.Embedding.sigmaMap ⟨C.decode, C.injective⟩ (fun _ => Function.Embedding.refl _)

/-- Reindexing used localizers preserves every old label statistic on
all positive samples. -/
theorem tag_on_support (ω : Ω) (hω : 0 < p ω) : C.decode (C.label ω) = tag ω :=
  congrArg Sigma.fst (C.support ω hω)

/-- A support property of the actual dependent observation transfers to
its completed map on the same positive sample and matching used label. -/
theorem transfer_on_label (P : Ω → ∀ j, α j → Prop)
    (hP : ∀ ω (hω : 0 < p ω), P ω (tag ω) (value ω hω))
    (j : Fin C.count) (ω : Ω) (hω : 0 < p ω) (hj : C.label ω = j) :
    P ω (C.decode j) (C.observation j ω) := by
  have hh := congrArg (fun z : Σ j, α j => P ω z.1 z.2) (C.support ω hω)
  rw [hj] at hh
  exact hh.mpr (hP ω hω)

/-- Global averages keep the original current localizer marginal. -/
theorem expectation_eq (hp : ∀ ω, 0 ≤ p ω) (g : J → ℝ) :
    (∑ ω, p ω * g (C.decode (C.label ω))) = ∑ ω, p ω * g (tag ω) := by
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : 0 < p ω
  · rw [C.tag_on_support ω hω]
  · have hz : p ω = 0 := le_antisymm (le_of_not_gt hω) (hp ω)
    simp only [hz, zero_mul]

end PositiveCompletion

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
