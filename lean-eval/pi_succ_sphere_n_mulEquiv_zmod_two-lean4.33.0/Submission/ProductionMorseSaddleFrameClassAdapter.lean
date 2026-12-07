import Submission.ProductionMorseInvariantAssembly

/-!
# Class-level production saddle adapters

The global part of a saddle orbit is not determined by the embedded Morse
chart.  The genuinely remaining frame input is therefore the decomposition of
the three *actual* orbit classes into two common exterior classes and the
three classes of one local saddle model.  This file records that minimal
input directly in `ZMod 2`.

Unlike `SaddleRelativeFrameSpliceData`, the class-level record below contains
no loop parameter, no chosen homotopy, and no closedness proof.  The already
computed winding identity of `SaddleModelContract` immediately gives the
actual splice equation.  We then specialize this calculation to the
chronological orbits selected from the production `EmbeddedShrink` and package
the result as the canonical merge/split geometry used by the final event kit.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

/-! ## The minimal exterior-relative class calculation -/

/-- Exterior-relative saddle data after passing completely to stable frame
classes.  The two exterior classes are the only global frame contributions;
the local contribution is an explicit `SaddleModelContract`.

This is the class-level counterpart of the three relative closed homotopies
used by the older installed-saddle interface. -/
structure SaddleRelativeFrameClassData {n : ℕ}
    {Xbefore Xafter : FramedLevelSet n}
    (Vbefore : TamedField Xbefore) (Vafter : TamedField Xafter)
    (O₁ O₂ : Vbefore.OrbitIndex) (Ohat : Vafter.OrbitIndex) where
  exterior₁ : ZMod 2
  exterior₂ : ZMod 2
  model : SaddleModelContract
  incoming₁_class :
    Vbefore.orbitFrameClass O₁ =
      exterior₁ +
        loopClassZ2 (model.incoming₁.frame (n + 1))
          (model.incoming₁.frame_closed (n + 1))
  incoming₂_class :
    Vbefore.orbitFrameClass O₂ =
      exterior₂ +
        loopClassZ2 (model.incoming₂.frame (n + 1))
          (model.incoming₂.frame_closed (n + 1))
  outgoing_class :
    Vafter.orbitFrameClass Ohat =
      exterior₁ + exterior₂ +
        loopClassZ2 (model.outgoing.frame (n + 1))
          (model.outgoing.frame_closed (n + 1))

namespace SaddleRelativeFrameClassData

variable {n : ℕ}
variable {Xbefore Xafter : FramedLevelSet n}
variable {Vbefore : TamedField Xbefore} {Vafter : TamedField Xafter}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- The standard local saddle winding calculation, with the two exterior
classes cancelled, gives the splice for the three complete actual orbits. -/
theorem orbitFrameClass_splice
    (F : SaddleRelativeFrameClassData Vbefore Vafter O₁ O₂ Ohat)
    (hn : 2 ≤ n) :
    Vafter.orbitFrameClass Ohat =
      Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1 := by
  have hm : 3 ≤ n + 1 := by omega
  calc
    Vafter.orbitFrameClass Ohat =
        F.exterior₁ + F.exterior₂ +
          loopClassZ2 (F.model.outgoing.frame (n + 1))
            (F.model.outgoing.frame_closed (n + 1)) := F.outgoing_class
    _ = F.exterior₁ + F.exterior₂ +
          (loopClassZ2 (F.model.incoming₁.frame (n + 1))
              (F.model.incoming₁.frame_closed (n + 1)) +
            loopClassZ2 (F.model.incoming₂.frame (n + 1))
              (F.model.incoming₂.frame_closed (n + 1)) + 1) := by
      rw [F.model.frame_class_splice hm]
    _ = (F.exterior₁ +
            loopClassZ2 (F.model.incoming₁.frame (n + 1))
              (F.model.incoming₁.frame_closed (n + 1))) +
          (F.exterior₂ +
            loopClassZ2 (F.model.incoming₂.frame (n + 1))
              (F.model.incoming₂.frame_closed (n + 1))) + 1 := by
      abel
    _ = Vbefore.orbitFrameClass O₁ +
          Vbefore.orbitFrameClass O₂ + 1 := by
      rw [← F.incoming₁_class, ← F.incoming₂_class]

end SaddleRelativeFrameClassData

/-! ## Actual chronological production kits -/

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- Class-level relative frame data on the three actual chronological orbits
of a merge.  Those orbits are the ones canonically selected from the
production embedded shrink. -/
abbrev ChronologicalSaddleMergeRelativeFrameClasses
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) :=
  SaddleRelativeFrameClassData
    (D.chronologicalBeforeField t ht)
    (D.chronologicalAfterField t ht)
    (D.chronologicalSaddleNegativeOrbit t ht hindex .negative)
    (D.chronologicalSaddleNegativeOrbit t ht hindex .positive)
    (D.chronologicalSaddlePositiveOrbit t ht hindex .negative)

/-- The same class-level data read from the two-component positive side toward
the one-component negative side of a chronological split. -/
abbrev ChronologicalSaddleSplitRelativeFrameClasses
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) :=
  SaddleRelativeFrameClassData
    (D.chronologicalAfterField t ht)
    (D.chronologicalBeforeField t ht)
    (D.chronologicalSaddlePositiveOrbit t ht hindex .negative)
    (D.chronologicalSaddlePositiveOrbit t ht hindex .positive)
    (D.chronologicalSaddleNegativeOrbit t ht hindex .negative)

/-- All genuinely global inputs for a production saddle merge.  The embedded
shrink already fixes the four branch orbit indices; this kit only states which
side has two components, pairs the untouched exterior components, and gives
the class-level exterior decomposition of the three distinguished orbits. -/
structure ChronologicalSaddleMergeFrameClassKit
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle) where
  incoming_ne :
    D.chronologicalSaddleNegativeSelectedOrbit
        t ht hpositive hindex .negative ≠
      D.chronologicalSaddleNegativeSelectedOrbit
        t ht hpositive hindex .positive
  outgoing_eq :
    D.chronologicalSaddlePositiveOrbit t ht hindex .negative =
      D.chronologicalSaddlePositiveOrbit t ht hindex .positive
  exteriorPairing :
    D.ChronologicalSaddleMergeExteriorCanonicalPairing
      t ht hpositive hindex
  frameClasses :
    D.ChronologicalSaddleMergeRelativeFrameClasses t ht hindex

/-- Global class-level inputs for the reverse, chronological split. -/
structure ChronologicalSaddleSplitFrameClassKit
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle) where
  incoming_ne :
    D.chronologicalSaddlePositiveSelectedOrbit
        t ht hpositive hindex .negative ≠
      D.chronologicalSaddlePositiveSelectedOrbit
        t ht hpositive hindex .positive
  outgoing_eq :
    D.chronologicalSaddleNegativeOrbit t ht hindex .negative =
      D.chronologicalSaddleNegativeOrbit t ht hindex .positive
  exteriorPairing :
    D.ChronologicalSaddleSplitExteriorCanonicalPairing
      t ht hpositive hindex
  frameClasses :
    D.ChronologicalSaddleSplitRelativeFrameClasses t ht hindex

namespace ChronologicalSaddleMergeFrameClassKit

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hpositive : D.position.eventCenter t ht ∈
  (D.signedOutput.labelMorsePosition D.position).positiveCenters}
variable {hindex : (D.position.eventModel t ht).index = .saddle}

/-- Automatically compute `frame_splice` and assemble the canonical merge
geometry.  No loop or homotopy is selected here. -/
def toCanonicalGeometry
    (K : ChronologicalSaddleMergeFrameClassKit
      D t ht hpositive hindex)
    (hn : 2 ≤ n) :
    D.ChronologicalSaddleMergeCanonicalGeometry
      t ht hpositive hindex where
  incoming_ne := K.incoming_ne
  outgoing_eq := K.outgoing_eq
  exteriorPairing := K.exteriorPairing
  frame_splice := K.frameClasses.orbitFrameClass_splice hn

end ChronologicalSaddleMergeFrameClassKit

namespace ChronologicalSaddleSplitFrameClassKit

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hpositive : D.position.eventCenter t ht ∈
  (D.signedOutput.labelMorsePosition D.position).positiveCenters}
variable {hindex : (D.position.eventModel t ht).index = .saddle}

/-- Automatically compute the reverse splice and assemble the canonical split
geometry. -/
def toCanonicalGeometry
    (K : ChronologicalSaddleSplitFrameClassKit
      D t ht hpositive hindex)
    (hn : 2 ≤ n) :
    D.ChronologicalSaddleSplitCanonicalGeometry
      t ht hpositive hindex where
  incoming_ne := K.incoming_ne
  outgoing_eq := K.outgoing_eq
  exteriorPairing := K.exteriorPairing
  frame_splice := K.frameClasses.orbitFrameClass_splice hn

end ChronologicalSaddleSplitFrameClassKit

/-- A merge-or-split class kit directly supplies the canonical saddle geometry
expected by the production event dispatcher. -/
theorem nonempty_saddleCanonicalGeometry_of_frameClassKit
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (hn : 2 ≤ n)
    (K : Nonempty
      (D.ChronologicalSaddleMergeFrameClassKit
          t ht hpositive hindex ⊕
        D.ChronologicalSaddleSplitFrameClassKit
          t ht hpositive hindex)) :
    Nonempty
      (D.ChronologicalSaddleMergeCanonicalGeometry
          t ht hpositive hindex ⊕
        D.ChronologicalSaddleSplitCanonicalGeometry
          t ht hpositive hindex) := by
  obtain ⟨K⟩ := K
  exact ⟨K.map
    (fun H => H.toCanonicalGeometry hn)
    (fun H => H.toCanonicalGeometry hn)⟩

end ValueSeparatedSignedMorsePackage

/-! ## Direct adapter to the final production geometry kit -/

/-- A family of the reduced class-level saddle kits in the exact dimensions
and quantifier order used by `ProductionMorseEventGeometryKit.saddle`. -/
abbrev ProductionMorseSaddleFrameClassKits (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)}
    {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle),
      Nonempty
        (D.ChronologicalSaddleMergeFrameClassKit
            t ht hpositive hindex ⊕
          D.ChronologicalSaddleSplitFrameClassKit
            t ht hpositive hindex)

/-- The reduced class kits produce exactly the `saddle` field of a
`ProductionMorseEventGeometryKit`.  Thus a caller can write
`saddle := saddleGeometry_of_frameClassKits K` without exposing any frame
homotopy. -/
theorem saddleGeometry_of_frameClassKits {a : ℕ}
    (K : ProductionMorseSaddleFrameClassKits a) :
    ∀ {X Y : FramedLevelSet (a + 2)}
      {S : FiberSign X} {T : FiberSign Y}
      (C : SignedFramedLevelCobordism S T)
      (D : ValueSeparatedSignedMorsePackage C)
      (t : ℝ) (ht : t ∈ D.position.eventTimes)
      (hpositive : D.position.eventCenter t ht ∈
        (D.signedOutput.labelMorsePosition D.position).positiveCenters)
      (hindex : (D.position.eventModel t ht).index = .saddle),
        Nonempty
          (D.ChronologicalSaddleMergeCanonicalGeometry
              t ht hpositive hindex ⊕
            D.ChronologicalSaddleSplitCanonicalGeometry
              t ht hpositive hindex) := by
  intro X Y S T C D t ht hpositive hindex
  exact D.nonempty_saddleCanonicalGeometry_of_frameClassKit
    t ht hpositive hindex (by omega)
      (K C D t ht hpositive hindex)

end Submission
