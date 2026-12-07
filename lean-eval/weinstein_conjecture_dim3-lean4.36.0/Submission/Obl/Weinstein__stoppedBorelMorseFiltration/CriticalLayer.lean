-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, CriticalLayer.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, CriticalLayer.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseLocalization

/-! From a critical action layer to the punctured normal chart. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseFiltration

open Set Topology CellHomology
open Submission.Lib.ModTwoRectangleHomology.BoxShell

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- Deforming an upper sublevel into a smaller one preserves relative
homology provided the deformation also stays in the smaller sublevel on it. -/
theorem deform_upper {A S U : Set X} (hSU : S ⊆ U) {f : C(X,X)}
    (hf : MapsTo f U S) (H : (ContinuousMap.id X).Homotopy f)
    (hU : ∀ t x, x ∈ U → H (t,x) ∈ U) (hS : ∀ t x, x ∈ S → H (t,x) ∈ S)
    (hA : ∀ t x, x ∈ A → H (t,x) ∈ A) (n : ℕ) :
    ExactPair U A (n+1) ↔ ExactPair S A (n+1) := by
  have hfa : MapsTo f A A := fun x hx => (H.map_one_left x) ▸ hA 1 x hx
  constructor
  · apply Submission.Lib.IsolatedRampIndex.Prism.exact_of_retraction (.id X) f hSU (fun _ h => h) hf hfa
      (H.cast rfl rfl) hS hA n
  · apply Submission.Lib.IsolatedRampIndex.Prism.exact_of_retraction f (.id X) hf hfa hSU (fun _ h => h)
      (H.cast rfl rfl) hU hA n

/-- The relative homology of a narrow action layer is calculated in an
open local chart of the critical locus. Points below the critical value
only have to move below the lower level on each individual compact set. -/
theorem critical_layer {A P S U : Set X} (ha : A ⊆ P) (hp : P ⊆ S) (hs : S ⊆ U)
    (hn : IsOpen ((Subtype.val : S → X) ⁻¹' P))
    (f : C(X,X)) (hf : MapsTo f U S) (H : (ContinuousMap.id X).Homotopy f)
    (hU : ∀ t x, x ∈ U → H (t,x) ∈ U) (hS : ∀ t x, x ∈ S → H (t,x) ∈ S)
    (hA : ∀ t x, x ∈ A → H (t,x) ∈ A)
    (hdown : ∀ C ⊆ P, IsCompact C → ∃ g : C(X,X), ∃ H : (ContinuousMap.id X).Homotopy g,
      (∀ t x, x ∈ P → H (t,x) ∈ P) ∧ (∀ t x, x ∈ A → H (t,x) ∈ A) ∧ MapsTo g C A)
    (j : C(Z,S)) (hj : IsOpenEmbedding j)
    (cover : ∀ x : S, x ∈ range j ∨ x.val ∈ P) (n : ℕ) :
    ExactPair U A (n+2) ↔ ExactMod (j ⁻¹' (Subtype.val : S → X) ⁻¹' P) (n+1) := by
  rw [deform_upper hs hf H hU hS hA, enlarge_lower ha hp (n+1)
    (exact_of_compact_deformation hdown) (exact_of_compact_deformation hdown),exactPair_iff]
  exact exactMod_excision j hj hn Subset.rfl cover _

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseFiltration
