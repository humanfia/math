import Submission.ProductionMorseSaddleSupply

/-!
# Cardinality completion for production saddle exterior flow

The production saddle flow already gives an injective map on exterior orbit
components.  Consequently its residual surjectivity field is forced by a
finite cardinality equality.  This file packages that reduction for both
chronological merge and split events: callers provide only the relevant local
noncollision statement(s) and equality of the two exterior component counts.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

open Set Function

namespace Submission

variable {n : ℕ}

local notation "E₁" => EuclideanSpace ℝ (Fin (n + 1))

variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-! ## Merge balance -/

/-- The exact residual data needed to complete a merge exterior flow once
midpoint capture is fixed.  Surjectivity is deliberately absent. -/
structure ChronologicalSaddleMergeExteriorComponentBalance
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (hmidpoint : D.ChronologicalSaddleMergeExteriorMidpointCapture
      t ht hindex) : Type where
  target_ne_outgoing : ∀
      O : {O // O ∈ (D.chronologicalBeforeField t ht).selectedOrbitFinset
        (D.chronologicalSaddleMergeExteriorSourceFamily t ht hindex)},
    (((D.chronologicalSaddleMergeExteriorFlowCore t ht hindex
      (D.chronologicalWindowRadius_sq_le_safeTime t ht) hmidpoint).targetOrbit O :
        (D.chronologicalAfterField t ht).OrbitIndex) : Set E₁) ≠
      ((D.chronologicalSaddlePositiveOrbit t ht hindex .negative :
        (D.chronologicalAfterField t ht).OrbitIndex) : Set E₁)
  card_eq :
    ((D.chronologicalBeforeField t ht).selectedOrbitFinset
      (D.chronologicalSaddleMergeExteriorSourceFamily t ht hindex)).card =
    ((D.chronologicalAfterField t ht).selectedOrbitFinset
      (D.chronologicalSaddleMergeExteriorTargetFamily t ht hindex)).card

namespace ChronologicalSaddleMergeExteriorComponentBalance

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hindex : (D.position.eventModel t ht).index = .saddle}
variable {hmidpoint : D.ChronologicalSaddleMergeExteriorMidpointCapture
  t ht hindex}

/-- The forced target orbit, now regarded as an element of the requested
merge exterior target family. -/
def targetMap
    (K : D.ChronologicalSaddleMergeExteriorComponentBalance
      t ht hindex hmidpoint) :
    {O // O ∈ (D.chronologicalBeforeField t ht).selectedOrbitFinset
      (D.chronologicalSaddleMergeExteriorSourceFamily t ht hindex)} →
    {Q // Q ∈ (D.chronologicalAfterField t ht).selectedOrbitFinset
      (D.chronologicalSaddleMergeExteriorTargetFamily t ht hindex)} := by
  intro O
  let H := D.chronologicalSaddleMergeExteriorFlowCore t ht hindex
    (D.chronologicalWindowRadius_sq_le_safeTime t ht) hmidpoint
  refine ⟨H.targetOrbit O, ?_⟩
  apply ((D.chronologicalAfterField t ht).mem_selectedOrbitFinset _).mpr
  constructor
  · have hsource : (O.1 : Set E₁) ∈
        D.chronologicalSaddleNegativeCollection t ht :=
      ((D.chronologicalBeforeField t ht).mem_selectedOrbitFinset O.1).mp
        O.2 |>.1.1
    exact ((D.chronologicalAfterField t ht).mem_selectedOrbitFinset _).mp
      (D.chronologicalSaddleTargetOrbit_mem_positive t ht _
        (D.chronologicalWindowRadius_sq_le_safeTime t ht)
        hmidpoint O hsource)
  · simpa [H] using K.target_ne_outgoing O

theorem targetMap_injective
    (K : D.ChronologicalSaddleMergeExteriorComponentBalance
      t ht hindex hmidpoint) :
    Function.Injective K.targetMap := by
  intro O P hOP
  apply (D.chronologicalSaddleMergeExteriorFlowCore t ht hindex
    (D.chronologicalWindowRadius_sq_le_safeTime t ht)
    hmidpoint).targetOrbit_injective
  exact congrArg Subtype.val hOP

theorem targetMap_surjective
    (K : D.ChronologicalSaddleMergeExteriorComponentBalance
      t ht hindex hmidpoint) :
    Function.Surjective K.targetMap := by
  have hcard : Fintype.card
      {O // O ∈ (D.chronologicalBeforeField t ht).selectedOrbitFinset
        (D.chronologicalSaddleMergeExteriorSourceFamily t ht hindex)} =
      Fintype.card
      {Q // Q ∈ (D.chronologicalAfterField t ht).selectedOrbitFinset
        (D.chronologicalSaddleMergeExteriorTargetFamily t ht hindex)} := by
    simpa only [Fintype.card_coe] using K.card_eq
  exact ((Fintype.bijective_iff_injective_and_card K.targetMap).mpr
    ⟨K.targetMap_injective, hcard⟩).surjective

/-- Fill the old merge completion contract, including its formerly explicit
surjectivity field. -/
def toCompletion
    (K : D.ChronologicalSaddleMergeExteriorComponentBalance
      t ht hindex hmidpoint) :
    D.ChronologicalSaddleMergeExteriorCompletion t ht hindex
      (D.chronologicalWindowRadius_sq_le_safeTime t ht) hmidpoint where
  target_ne_outgoing := K.target_ne_outgoing
  target_surjective Q := by
    obtain ⟨O, hO⟩ := K.targetMap_surjective Q
    exact ⟨O, congrArg Subtype.val hO⟩

/-- Package the fixed midpoint and cardinal completion as the exact flow
supply consumed by the production saddle adapter. -/
def toFlowSupply
    (K : D.ChronologicalSaddleMergeExteriorComponentBalance
      t ht hindex hmidpoint) :
    D.ChronologicalSaddleMergeFlowSupply t ht hindex :=
  ⟨hmidpoint, K.toCompletion⟩

end ChronologicalSaddleMergeExteriorComponentBalance

/-! ## Split balance -/

/-- Split analogue: both distinguished positive-side branch components must
be avoided, and cardinality then forces exhaustion of their complement. -/
structure ChronologicalSaddleSplitExteriorComponentBalance
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (hmidpoint : D.ChronologicalSaddleSplitExteriorMidpointCapture
      t ht hindex) : Type where
  target_ne_negative : ∀
      O : {O // O ∈ (D.chronologicalBeforeField t ht).selectedOrbitFinset
        (D.chronologicalSaddleSplitExteriorSourceFamily t ht hindex)},
    (((D.chronologicalSaddleSplitExteriorFlowCore t ht hindex
      (D.chronologicalWindowRadius_sq_le_safeTime t ht) hmidpoint).targetOrbit O :
        (D.chronologicalAfterField t ht).OrbitIndex) : Set E₁) ≠
      ((D.chronologicalSaddlePositiveOrbit t ht hindex .negative :
        (D.chronologicalAfterField t ht).OrbitIndex) : Set E₁)
  target_ne_positive : ∀
      O : {O // O ∈ (D.chronologicalBeforeField t ht).selectedOrbitFinset
        (D.chronologicalSaddleSplitExteriorSourceFamily t ht hindex)},
    (((D.chronologicalSaddleSplitExteriorFlowCore t ht hindex
      (D.chronologicalWindowRadius_sq_le_safeTime t ht) hmidpoint).targetOrbit O :
        (D.chronologicalAfterField t ht).OrbitIndex) : Set E₁) ≠
      ((D.chronologicalSaddlePositiveOrbit t ht hindex .positive :
        (D.chronologicalAfterField t ht).OrbitIndex) : Set E₁)
  card_eq :
    ((D.chronologicalBeforeField t ht).selectedOrbitFinset
      (D.chronologicalSaddleSplitExteriorSourceFamily t ht hindex)).card =
    ((D.chronologicalAfterField t ht).selectedOrbitFinset
      (D.chronologicalSaddleSplitExteriorTargetFamily t ht hindex)).card

namespace ChronologicalSaddleSplitExteriorComponentBalance

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hindex : (D.position.eventModel t ht).index = .saddle}
variable {hmidpoint : D.ChronologicalSaddleSplitExteriorMidpointCapture
  t ht hindex}

def targetMap
    (K : D.ChronologicalSaddleSplitExteriorComponentBalance
      t ht hindex hmidpoint) :
    {O // O ∈ (D.chronologicalBeforeField t ht).selectedOrbitFinset
      (D.chronologicalSaddleSplitExteriorSourceFamily t ht hindex)} →
    {Q // Q ∈ (D.chronologicalAfterField t ht).selectedOrbitFinset
      (D.chronologicalSaddleSplitExteriorTargetFamily t ht hindex)} := by
  intro O
  let H := D.chronologicalSaddleSplitExteriorFlowCore t ht hindex
    (D.chronologicalWindowRadius_sq_le_safeTime t ht) hmidpoint
  refine ⟨H.targetOrbit O, ?_⟩
  apply ((D.chronologicalAfterField t ht).mem_selectedOrbitFinset _).mpr
  constructor
  · constructor
    · have hsource : (O.1 : Set E₁) ∈
          D.chronologicalSaddleNegativeCollection t ht :=
        ((D.chronologicalBeforeField t ht).mem_selectedOrbitFinset O.1).mp
          O.2 |>.1
      exact ((D.chronologicalAfterField t ht).mem_selectedOrbitFinset _).mp
        (D.chronologicalSaddleTargetOrbit_mem_positive t ht _
          (D.chronologicalWindowRadius_sq_le_safeTime t ht)
          hmidpoint O hsource)
    · simpa [H] using K.target_ne_negative O
  · simpa [H] using K.target_ne_positive O

theorem targetMap_injective
    (K : D.ChronologicalSaddleSplitExteriorComponentBalance
      t ht hindex hmidpoint) :
    Function.Injective K.targetMap := by
  intro O P hOP
  apply (D.chronologicalSaddleSplitExteriorFlowCore t ht hindex
    (D.chronologicalWindowRadius_sq_le_safeTime t ht)
    hmidpoint).targetOrbit_injective
  exact congrArg Subtype.val hOP

theorem targetMap_surjective
    (K : D.ChronologicalSaddleSplitExteriorComponentBalance
      t ht hindex hmidpoint) :
    Function.Surjective K.targetMap := by
  have hcard : Fintype.card
      {O // O ∈ (D.chronologicalBeforeField t ht).selectedOrbitFinset
        (D.chronologicalSaddleSplitExteriorSourceFamily t ht hindex)} =
      Fintype.card
      {Q // Q ∈ (D.chronologicalAfterField t ht).selectedOrbitFinset
        (D.chronologicalSaddleSplitExteriorTargetFamily t ht hindex)} := by
    simpa only [Fintype.card_coe] using K.card_eq
  exact ((Fintype.bijective_iff_injective_and_card K.targetMap).mpr
    ⟨K.targetMap_injective, hcard⟩).surjective

def toCompletion
    (K : D.ChronologicalSaddleSplitExteriorComponentBalance
      t ht hindex hmidpoint) :
    D.ChronologicalSaddleSplitExteriorCompletion t ht hindex
      (D.chronologicalWindowRadius_sq_le_safeTime t ht) hmidpoint where
  target_ne_negative := K.target_ne_negative
  target_ne_positive := K.target_ne_positive
  target_surjective Q := by
    obtain ⟨O, hO⟩ := K.targetMap_surjective Q
    exact ⟨O, congrArg Subtype.val hO⟩

def toFlowSupply
    (K : D.ChronologicalSaddleSplitExteriorComponentBalance
      t ht hindex hmidpoint) :
    D.ChronologicalSaddleSplitFlowSupply t ht hindex :=
  ⟨hmidpoint, K.toCompletion⟩

end ChronologicalSaddleSplitExteriorComponentBalance

end ValueSeparatedSignedMorsePackage

end Submission
