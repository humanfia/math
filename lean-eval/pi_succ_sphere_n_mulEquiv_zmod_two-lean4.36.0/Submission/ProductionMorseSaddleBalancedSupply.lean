import Submission.ProductionMorseSaddleHalfCoreAdapter
import Submission.ProductionMorseSaddleCompletionBalance

/-!
# Reduced balanced supplies for production saddles

The half-core estimate makes chronological midpoint capture automatic.  The
component-balance adapter then turns noncollision plus a finite exterior-card
equality into the formerly explicit target-surjectivity field.  This file
combines those reductions into the small merge/split records that remain
before reverse transport and the actual frame splice are supplied.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- Merge supply after deleting automatic midpoint capture and automatic
finite-map surjectivity from the input surface. -/
structure ChronologicalSaddleMergeBalancedSupply
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) where
  topology : D.ChronologicalSaddleMergeTopology t ht hindex
  exterior : D.ChronologicalSaddleMergeExteriorComponentBalance
    t ht hindex (D.chronologicalSaddleMergeExteriorMidpointCapture t ht hindex)
  frame : D.ChronologicalSaddleMergeActualFrameClassSupply t ht hindex

namespace ChronologicalSaddleMergeBalancedSupply

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hindex : (D.position.eventModel t ht).index = .saddle}

/-- Expand the reduced balanced merge supply into the exact legacy production
supply. -/
def toSupply
    (P : D.ChronologicalSaddleMergeBalancedSupply t ht hindex) :
    D.ChronologicalSaddleMergeSupply t ht hindex where
  topology := P.topology
  exterior := P.exterior.toFlowSupply
  frame := P.frame

end ChronologicalSaddleMergeBalancedSupply

/-- Split supply in the same reduced form.  Its automatic midpoint theorem
uses the negative-branch equality already stored in `topology`. -/
structure ChronologicalSaddleSplitBalancedSupply
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) where
  topology : D.ChronologicalSaddleSplitTopology t ht hindex
  exterior : D.ChronologicalSaddleSplitExteriorComponentBalance
    t ht hindex
      (D.chronologicalSaddleSplitExteriorMidpointCapture
        t ht hindex topology)
  frame : D.ChronologicalSaddleSplitActualFrameClassSupply t ht hindex

namespace ChronologicalSaddleSplitBalancedSupply

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hindex : (D.position.eventModel t ht).index = .saddle}

def toSupply
    (P : D.ChronologicalSaddleSplitBalancedSupply t ht hindex) :
    D.ChronologicalSaddleSplitSupply t ht hindex where
  topology := P.topology
  exterior := P.exterior.toFlowSupply
  frame := P.frame

end ChronologicalSaddleSplitBalancedSupply

end ValueSeparatedSignedMorsePackage

/-- Dimension-uniform balanced saddle family.  Compared with
`ProductionMorseSaddleSupplies`, midpoint capture and target-surjectivity have
been removed as caller obligations. -/
abbrev ProductionMorseSaddleBalancedSupplies (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)}
    {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (_hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle),
      Nonempty
        (D.ChronologicalSaddleMergeBalancedSupply t ht hindex ⊕
          D.ChronologicalSaddleSplitBalancedSupply t ht hindex)

/-- Balanced supplies feed the unchanged final production frontier. -/
theorem saddleSupplies_of_balancedSupplies {a : ℕ}
    (P : ProductionMorseSaddleBalancedSupplies a) :
    ProductionMorseSaddleSupplies a := by
  intro X Y S T C D t ht hpositive hindex
  obtain ⟨P⟩ := P C D t ht hpositive hindex
  exact ⟨P.map
    (fun H => H.toSupply)
    (fun H => H.toSupply)⟩

end Submission
