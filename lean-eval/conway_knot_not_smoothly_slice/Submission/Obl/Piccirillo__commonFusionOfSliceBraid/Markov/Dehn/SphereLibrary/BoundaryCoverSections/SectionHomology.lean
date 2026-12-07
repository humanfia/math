-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections/SectionHomology.lean.
-- Adapted from: here:o022
module
public import Mathlib
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.TerminalParity
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.CharacterCover
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.CoverSections

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections

open BoundaryHomology.CoverCriterion

/-- On a path-connected space with a contractible neighborhood basis, all
double covers have sections exactly when first mod-two singular homology vanishes. -/
public theorem sections_iff_homology_zero (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] :
    (∀ (W : Type) [TopologicalSpace W] (p : W → X), IsCoveringMap p →
      (∀ x, Nat.card (p ⁻¹' {x}) = 2) → ∃ s : X → W, Continuous s ∧ ∀ x, p (s x) = x) ↔
    Subsingleton ((TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of ℤ (ZMod 2)) 1 : ModuleCat.{0} ℤ) := by
  constructor
  · intro split
    let x : X := Classical.choice inferInstance
    exact homology_zero_of_even X (first_homology_even_of_characters x
      (DoubleCoverCharacter.character_trivial split x (K := Multiplicative (ZMod 2)) (by change Nat.card (ZMod 2) = 2; simp)))
  · intro zero W _ p hp card
    let := zero
    exact doubleCover_section_of_characters_trivial hp card (fun x =>
      character_trivial_of_first_homology_even x (first_homology_even_of_modTwo_subsingleton X))

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections
