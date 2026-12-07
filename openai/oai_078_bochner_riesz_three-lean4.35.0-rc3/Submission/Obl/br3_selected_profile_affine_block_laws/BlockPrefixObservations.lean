/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/BlockPrefixObservations.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/BlockPrefixObservations.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit da27b5af5206a058c799239a7ad1481cef0c0847.
Source: Submission/Obl/br3_transport_of_cap_bounds/BlockPrefixObservations.lean.
Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteBlockFromSurprises
import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalPairSurpriseEvents

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

abbrev BlockPrefixTest (N : ℕ) := (Fin 4 × Fin (N + 1)) ⊕ (Fin 2 × Fin (N + 1))

/-- Reserve one parent symbol for parameter tests; all other symbols are
the actual labels. The recoding introduces no probabilistic cost. -/
def blockPrefixTestParent {np nl N : ℕ} (test : BlockPrefixTest N) (u : Fin np × Fin nl) : Fin (nl + 1) :=
  match test with
  | .inl _ => u.2.succ
  | .inr _ => 0

noncomputable def blockPrefixTestChild {np nl N : ℕ} (ρ : ℝ)
    (Q : Fin np → Fin nl → Fin 4 → ℝ) (parameter : Fin 2 → Fin nl → ℝ)
    (test : BlockPrefixTest N) (u : Fin np × Fin nl) : ℤ :=
  match test with
  | .inl jk => bin (blockPrefixRadius ρ N jk.2) (Q u.1 u.2 jk.1)
  | .inr jk => bin (blockPrefixRadius ρ N jk.2) (parameter jk.1 u.2)

noncomputable def blockPrefixTestCenter {N : ℕ} (rate : Fin 4 → ℝ) (dimension : Fin 2 → ℝ)
    (test : BlockPrefixTest N) : ℝ :=
  match test with
  | .inl jk => rate jk.1 * blockPrefixDepth N jk.2
  | .inr jk => dimension jk.1 * blockPrefixDepth N jk.2

lemma blockPrefixTestSurprise_coordinate {np nl N : ℕ} (p : Fin np → Fin nl → ℝ) (ρ : ℝ)
    (Q : Fin np → Fin nl → Fin 4 → ℝ) (parameter : Fin 2 → Fin nl → ℝ)
    (j : Fin 4) (k : Fin (N + 1)) (ω : Fin np × Fin nl) :
    rawObservationSurprise ρ (Function.uncurry p) (blockPrefixTestParent (.inl (j, k)))
      (blockPrefixTestChild ρ Q parameter (.inl (j, k))) ω =
      rawObservationSurprise ρ (Function.uncurry p) Prod.snd
        (fun u => bin (blockPrefixRadius ρ N k) (Q u.1 u.2 j)) ω := by
  apply rawObservationSurprise_congr_partitions
  · intro a b
    simp only [blockPrefixTestParent, Fin.succ_inj]
  · intro a b
    rfl

lemma blockPrefixTestSurprise_parameter {np nl N : ℕ} (p : Fin np → Fin nl → ℝ) (ρ : ℝ)
    (Q : Fin np → Fin nl → Fin 4 → ℝ) (parameter : Fin 2 → Fin nl → ℝ)
    (j : Fin 2) (k : Fin (N + 1)) (ω : Fin np × Fin nl) :
    rawObservationSurprise ρ (Function.uncurry p) (blockPrefixTestParent (.inr (j, k)))
      (blockPrefixTestChild ρ Q parameter (.inr (j, k))) ω =
      rawObservationSurprise ρ (Function.uncurry p) (fun _ => ())
        (fun u => bin (blockPrefixRadius ρ N k) (parameter j u.2)) ω := by
  apply rawObservationSurprise_congr_partitions
  · intro a b
    simp only [blockPrefixTestParent]
  · intro a b
    rfl

variable {Ω J : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J] {np nl N : ℕ}

/-- Every conditional prefix event supplies the original bands on that
same conditional pair law, BEFORE the event is normalized or restricted. -/
theorem conditionalPairPrefixEvent_originalBands
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hN : 0 < N)
    (Q : Fin np → Fin nl → Fin 4 → ℝ) (parameter : Fin 2 → Fin nl → ℝ)
    (rate : Fin 4 → ℝ) (dimension : Fin 2 → ℝ) (η : ℝ) (e : J) :
    let q := completeFiberTable p base particle label e
    let H := conditionalPairSurpriseEvent p base particle label ρ (blockPrefixTestParent (N := N))
      (blockPrefixTestChild ρ Q parameter) (blockPrefixTestCenter rate dimension) (fun _ => η) e
    OriginalBlockPrefixBands q ρ Q H rate parameter dimension N (ρ ^ (-η)) η := by
  intro q H
  have hq := observationTransportTable_nonneg (completeFiberLaw p base e)
    (completeFiberLaw_nonneg p hp base e) particle label
  have hq1 := observationTransportTable_prob (completeFiberLaw p base e)
    (completeFiberLaw_prob p hp1 base e) particle label
  apply originalBlockPrefixBands_of_surprises q hq hq1 hρ hρ1 hN Q H rate parameter dimension
  · intro j k ω hH hω
    have ht := (mem_filter.mp hH).2 (Sum.inl (j, k))
    simpa only [blockPrefixTestSurprise_coordinate, blockPrefixTestCenter] using ht
  · intro j k ω hH hω
    have ht := (mem_filter.mp hH).2 (Sum.inr (j, k))
    simpa only [blockPrefixTestSurprise_parameter, blockPrefixTestCenter] using ht

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks
