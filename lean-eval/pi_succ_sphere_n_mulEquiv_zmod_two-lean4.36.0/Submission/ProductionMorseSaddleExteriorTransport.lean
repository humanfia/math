import Submission.ProductionMorseDefiniteExteriorTransport
import Submission.ProductionMorseSaddleSignControl
import Submission.ProductionMorseRegularWindowTransport
import Submission.FramedMorseEventExcision

/-!
# Exterior transport for production saddle events

This file puts the actual value-separated production saddle into the
tail-aware ledger interface.  The local distinguished components are defined
from the chronological `StandardMorseEventAt.EmbeddedShrink`, rather than from
the obsolete `ExactFiniteMorseJetInstallation` route.  A compact critical
exterior capture is then converted to the literal across-critical
`SelectedDeltaTransport` and composed with the two regular chronological
windows.

The only data retained as a geometric contract are the genuinely global
facts which are not fields of `StandardMorseEventAt`: which critical-exterior
pairing occurs, the exterior-relative frame splice, and capture of all
non-distinguished components by the compact critical-slice flow.  In
particular the caller no longer supplies the ledger's `hcross` transport.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open Set Function Metric
open scoped RealInnerProductSpace Topology unitInterval

namespace Submission

variable {n : ℕ}

local notation "E₁" => EuclideanSpace ℝ (Fin (n + 1))
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E'" => EuclideanSpace ℝ (Fin (n + 2))

/-! ## Exterior-relative frame data

The splice equation is not stored as an assumption.  Instead this record
stores the three closed homotopies which split the complete orbit loops into
their exterior and standard local factors; the existing saddle theorem then
computes the equation.
-/

structure SaddleRelativeFrameSpliceData
    {Xbefore Xafter : FramedLevelSet n}
    (Vbefore : TamedField Xbefore) (Vafter : TamedField Xafter)
    (O₁ O₂ : Vbefore.OrbitIndex) (Ohat : Vafter.OrbitIndex) where
  exterior₁ : C(I, SOGroup (n + 1))
  exterior₂ : C(I, SOGroup (n + 1))
  exterior₁_closed : exterior₁ 0 = exterior₁ 1
  exterior₂_closed : exterior₂ 0 = exterior₂ 1
  model : SaddleModelContract
  incoming₁Homotopy : ContinuousMap.Homotopy (Vbefore.orbitFrameLoop O₁)
    (exterior₁ * model.incoming₁.frame (n + 1))
  incoming₂Homotopy : ContinuousMap.Homotopy (Vbefore.orbitFrameLoop O₂)
    (exterior₂ * model.incoming₂.frame (n + 1))
  outgoingHomotopy : ContinuousMap.Homotopy (Vafter.orbitFrameLoop Ohat)
    ((exterior₁ * exterior₂) * model.outgoing.frame (n + 1))
  incoming₁_closed : ∀ s : I,
    incoming₁Homotopy (s, 0) = incoming₁Homotopy (s, 1)
  incoming₂_closed : ∀ s : I,
    incoming₂Homotopy (s, 0) = incoming₂Homotopy (s, 1)
  outgoing_closed : ∀ s : I,
    outgoingHomotopy (s, 0) = outgoingHomotopy (s, 1)

namespace SaddleRelativeFrameSpliceData

variable {Xbefore Xafter : FramedLevelSet n}
variable {Vbefore : TamedField Xbefore} {Vafter : TamedField Xafter}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- The genuine exterior-relative homotopies compute the actual orbit-class
splice; the equality is not a field of the data. -/
theorem orbitFrameClass_splice
    (F : SaddleRelativeFrameSpliceData Vbefore Vafter O₁ O₂ Ohat)
    (hn : 2 ≤ n) :
    Vafter.orbitFrameClass Ohat =
      Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1 := by
  exact TamedField.orbitFrameClass_relative_saddle_splice (by omega)
    Vbefore Vafter O₁ O₂ Ohat
    F.exterior₁ F.exterior₂ F.exterior₁_closed F.exterior₂_closed
    F.model F.incoming₁Homotopy F.incoming₂Homotopy F.outgoingHomotopy
    F.incoming₁_closed F.incoming₂_closed F.outgoing_closed

end SaddleRelativeFrameSpliceData

/-! ## Route-independent local saddle components -/

namespace StandardMorseEventAt.EmbeddedShrink

variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- The actual regular slice below an embedded saddle. -/
@[reducible] def saddleNegativeSlice (T : M.EmbeddedShrink) (a : ℝ)
    (hreg : sliceRegular C.G (tcoord center - a ^ 2)) : FramedLevelSet n :=
  SlabTamedField.sliceFLSAt C.toLevelCobordismData
    (tcoord center - a ^ 2) hreg

/-- The actual regular slice above an embedded saddle. -/
@[reducible] def saddlePositiveSlice (T : M.EmbeddedShrink) (a : ℝ)
    (hreg : sliceRegular C.G (tcoord center + a ^ 2)) : FramedLevelSet n :=
  SlabTamedField.sliceFLSAt C.toLevelCobordismData
    (tcoord center + a ^ 2) hreg

/-- A canonical local point on a negative-level saddle branch. -/
def saddleNegativeBranchBase (T : M.EmbeddedShrink)
    (b : SaddleBranch) (ρ a : ℝ) : E' :=
  M.saddleNegativeBoundaryEnd b .negative ρ a

/-- A canonical local point on a positive-level saddle branch. -/
def saddlePositiveBranchBase (T : M.EmbeddedShrink)
    (b : SaddleBranch) (ρ a : ℝ) : E' :=
  M.saddlePositiveBoundaryEnd b .negative ρ a

theorem saddleNegativeBranchBase_mem_fiber
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (b : SaddleBranch) {ρ a : ℝ}
    (hρ : 0 < ρ) (ha : a ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hreg : sliceRegular C.G (tcoord center - a ^ 2)) :
    spacePart (T.saddleNegativeBranchBase b ρ a) ∈
      (T.saddleNegativeSlice a hreg).fiber := by
  rw [saddleNegativeSlice, SlabTamedField.sliceFLSAt_fiber]
  change C.G (cobSpaceTime
    (spacePart (M.saddleNegativeBoundaryEnd b .negative ρ a))
    (tcoord center - a ^ 2)) = 0
  rw [← M.saddleNegativeBoundaryEnd_time hindex b .negative hρ ha
      (hρrad.trans_le T.radius_le), spaceTime_spacePart]
  exact M.saddleNegativeBoundaryEnd_fiber b .negative hρ ha
    (hρrad.trans_le T.radius_le)

theorem saddlePositiveBranchBase_mem_fiber
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (b : SaddleBranch) {ρ a : ℝ}
    (hρ : 0 < ρ) (ha : a ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hreg : sliceRegular C.G (tcoord center + a ^ 2)) :
    spacePart (T.saddlePositiveBranchBase b ρ a) ∈
      (T.saddlePositiveSlice a hreg).fiber := by
  rw [saddlePositiveSlice, SlabTamedField.sliceFLSAt_fiber]
  change C.G (cobSpaceTime
    (spacePart (M.saddlePositiveBoundaryEnd b .negative ρ a))
    (tcoord center + a ^ 2)) = 0
  rw [← M.saddlePositiveBoundaryEnd_time hindex b .negative hρ ha
      (hρrad.trans_le T.radius_le), spaceTime_spacePart]
  exact M.saddlePositiveBoundaryEnd_fiber b .negative hρ ha
    (hρrad.trans_le T.radius_le)

/-- The actual negative-slice component containing a local saddle branch. -/
def saddleNegativeBranchOrbitIndex
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (b : SaddleBranch) (ρ a : ℝ)
    (hρ : 0 < ρ) (ha : a ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hreg : sliceRegular C.G (tcoord center - a ^ 2))
    (V : TamedField (T.saddleNegativeSlice a hreg)) : V.OrbitIndex :=
  ⟨V.orbit (spacePart (T.saddleNegativeBranchBase b ρ a)),
    V.mem_orbitFinset.mpr ⟨_,
      T.saddleNegativeBranchBase_mem_fiber hindex b hρ ha hρrad hreg,
      rfl⟩⟩

/-- The actual positive-slice component containing a local saddle branch. -/
def saddlePositiveBranchOrbitIndex
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (b : SaddleBranch) (ρ a : ℝ)
    (hρ : 0 < ρ) (ha : a ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hreg : sliceRegular C.G (tcoord center + a ^ 2))
    (V : TamedField (T.saddlePositiveSlice a hreg)) : V.OrbitIndex :=
  ⟨V.orbit (spacePart (T.saddlePositiveBranchBase b ρ a)),
    V.mem_orbitFinset.mpr ⟨_,
      T.saddlePositiveBranchBase_mem_fiber hindex b hρ ha hρrad hreg,
      rfl⟩⟩

@[simp] theorem saddleNegativeBranchOrbitIndex_coe
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (b : SaddleBranch) (ρ a : ℝ)
    (hρ : 0 < ρ) (ha : a ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hreg : sliceRegular C.G (tcoord center - a ^ 2))
    (V : TamedField (T.saddleNegativeSlice a hreg)) :
    ((T.saddleNegativeBranchOrbitIndex hindex b ρ a hρ ha hρrad hreg V :
      V.OrbitIndex) : Set E₁) =
      V.orbit (spacePart (T.saddleNegativeBranchBase b ρ a)) := rfl

@[simp] theorem saddlePositiveBranchOrbitIndex_coe
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (b : SaddleBranch) (ρ a : ℝ)
    (hρ : 0 < ρ) (ha : a ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hreg : sliceRegular C.G (tcoord center + a ^ 2))
    (V : TamedField (T.saddlePositiveSlice a hreg)) :
    ((T.saddlePositiveBranchOrbitIndex hindex b ρ a hρ ha hρrad hreg V :
      V.OrbitIndex) : Set E₁) =
      V.orbit (spacePart (T.saddlePositiveBranchBase b ρ a)) := rfl

end StandardMorseEventAt.EmbeddedShrink

/-! ## The actual chronological production saddle -/

variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- A chart-boundary radius strictly between the chronological level radius
and the embedded-chart radius. -/
def chronologicalSaddleBoundaryRadius
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) : ℝ :=
  (D.chronologicalWindowRadius t ht +
    (D.chronologicalEventEmbeddedShrink t ht).radius) / 2

theorem chronologicalWindowRadius_lt_saddleBoundaryRadius
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalWindowRadius t ht <
      D.chronologicalSaddleBoundaryRadius t ht := by
  unfold chronologicalSaddleBoundaryRadius
  linarith [D.chronologicalWindowRadius_lt_embedded t ht]

theorem chronologicalSaddleBoundaryRadius_lt_embedded
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalSaddleBoundaryRadius t ht <
      (D.chronologicalEventEmbeddedShrink t ht).radius := by
  unfold chronologicalSaddleBoundaryRadius
  linarith [D.chronologicalWindowRadius_lt_embedded t ht]

theorem chronologicalSaddleBoundaryRadius_pos
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    0 < D.chronologicalSaddleBoundaryRadius t ht :=
  (D.chronologicalWindowRadius_pos t ht).trans
    (D.chronologicalWindowRadius_lt_saddleBoundaryRadius t ht)

theorem chronologicalWindowRadius_sq_lt_saddleBoundaryRadius_sq
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalWindowRadius t ht ^ 2 <
      D.chronologicalSaddleBoundaryRadius t ht ^ 2 := by
  exact (sq_lt_sq₀ (D.chronologicalWindowRadius_pos t ht).le
    (D.chronologicalSaddleBoundaryRadius_pos t ht).le).2
      (D.chronologicalWindowRadius_lt_saddleBoundaryRadius t ht)

/-- The distinguished branch component on the inner negative slice. -/
def chronologicalSaddleNegativeOrbit
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (b : SaddleBranch) : (D.chronologicalBeforeField t ht).OrbitIndex := by
  exact (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
    hindex b (D.chronologicalSaddleBoundaryRadius t ht)
      (D.chronologicalWindowRadius t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalWindowRadius_sq_lt_saddleBoundaryRadius_sq t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
      (D.chronologicalBeforeTime_regular t ht)
      (D.chronologicalBeforeField t ht)

/-- The distinguished branch component on the inner positive slice. -/
def chronologicalSaddlePositiveOrbit
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (b : SaddleBranch) : (D.chronologicalAfterField t ht).OrbitIndex := by
  exact (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
    hindex b (D.chronologicalSaddleBoundaryRadius t ht)
      (D.chronologicalWindowRadius t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalWindowRadius_sq_lt_saddleBoundaryRadius_sq t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
      (D.chronologicalAfterTime_regular t ht)
      (D.chronologicalAfterField t ht)

theorem chronologicalSaddleNegativeOrbit_mem_positive
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (b : SaddleBranch) :
    ((D.chronologicalSaddleNegativeOrbit t ht hindex b :
      (D.chronologicalBeforeField t ht).OrbitIndex) : Set E₁) ∈
      (D.signedOutput.sliceSign (D.chronologicalBeforeTime t ht)
        (D.chronologicalBeforeTime_regular t ht)).positiveOrbitCollection
          (D.chronologicalBeforeField t ht) := by
  let T := D.chronologicalEventEmbeddedShrink t ht
  let ρ := D.chronologicalSaddleBoundaryRadius t ht
  let a := D.chronologicalWindowRadius t ht
  let V := D.chronologicalBeforeField t ht
  let O := D.chronologicalSaddleNegativeOrbit t ht hindex b
  let S := D.signedOutput.sliceSign (D.chronologicalBeforeTime t ht)
    (D.chronologicalBeforeTime_regular t ht)
  apply (S.mem_positiveOrbitCollection_iff V O).2
  have hbasePositive : 0 < S
      (spacePart (T.saddleNegativeBranchBase b ρ a)) := by
    change 0 < D.signedOutput (cobSpaceTime
      (spacePart ((D.position.eventModel t ht).saddleNegativeBoundaryEnd
        b .negative ρ a)) (D.chronologicalBeforeTime t ht))
    rw [chronologicalBeforeTime]
    rw [← (D.position.eventModel t ht).saddleNegativeBoundaryEnd_time
      hindex b .negative
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalWindowRadius_sq_lt_saddleBoundaryRadius_sq t ht)
      ((D.chronologicalSaddleBoundaryRadius_lt_embedded t ht).trans_le
        T.radius_le), spaceTime_spacePart]
    exact T.saddleNegativeBoundaryEnd_positive_of_center
      (D.chronologicalEventCenter_positive t ht hpositive) b .negative
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalWindowRadius_sq_lt_saddleBoundaryRadius_sq t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
  have hbaseFiber : spacePart (T.saddleNegativeBranchBase b ρ a) ∈
      (T.saddleNegativeSlice a
        (D.chronologicalBeforeTime_regular t ht)).fiber :=
    T.saddleNegativeBranchBase_mem_fiber hindex b
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalWindowRadius_sq_lt_saddleBoundaryRadius_sq t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
      (D.chronologicalBeforeTime_regular t ht)
  have hmem : V.orbitPoint O ∈
      V.orbit (spacePart (T.saddleNegativeBranchBase b ρ a)) := by
    change V.orbitPoint O ∈ (O : Set E₁)
    rw [V.orbitPoint_orbit O]
    exact V.mem_orbit_self _
  exact (S.pos_iff_of_mem_orbit V hbaseFiber hmem).mp hbasePositive

theorem chronologicalSaddlePositiveOrbit_mem_positive
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (b : SaddleBranch) :
    ((D.chronologicalSaddlePositiveOrbit t ht hindex b :
      (D.chronologicalAfterField t ht).OrbitIndex) : Set E₁) ∈
      (D.signedOutput.sliceSign (D.chronologicalAfterTime t ht)
        (D.chronologicalAfterTime_regular t ht)).positiveOrbitCollection
          (D.chronologicalAfterField t ht) := by
  let T := D.chronologicalEventEmbeddedShrink t ht
  let ρ := D.chronologicalSaddleBoundaryRadius t ht
  let a := D.chronologicalWindowRadius t ht
  let V := D.chronologicalAfterField t ht
  let O := D.chronologicalSaddlePositiveOrbit t ht hindex b
  let S := D.signedOutput.sliceSign (D.chronologicalAfterTime t ht)
    (D.chronologicalAfterTime_regular t ht)
  apply (S.mem_positiveOrbitCollection_iff V O).2
  have hbasePositive : 0 < S
      (spacePart (T.saddlePositiveBranchBase b ρ a)) := by
    change 0 < D.signedOutput (cobSpaceTime
      (spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd
        b .negative ρ a)) (D.chronologicalAfterTime t ht))
    rw [chronologicalAfterTime]
    rw [← (D.position.eventModel t ht).saddlePositiveBoundaryEnd_time
      hindex b .negative
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalWindowRadius_sq_lt_saddleBoundaryRadius_sq t ht)
      ((D.chronologicalSaddleBoundaryRadius_lt_embedded t ht).trans_le
        T.radius_le), spaceTime_spacePart]
    exact T.saddlePositiveBoundaryEnd_positive_of_center
      (D.chronologicalEventCenter_positive t ht hpositive) b .negative
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalWindowRadius_sq_lt_saddleBoundaryRadius_sq t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
  have hbaseFiber : spacePart (T.saddlePositiveBranchBase b ρ a) ∈
      (T.saddlePositiveSlice a
        (D.chronologicalAfterTime_regular t ht)).fiber :=
    T.saddlePositiveBranchBase_mem_fiber hindex b
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalWindowRadius_sq_lt_saddleBoundaryRadius_sq t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
      (D.chronologicalAfterTime_regular t ht)
  have hmem : V.orbitPoint O ∈
      V.orbit (spacePart (T.saddlePositiveBranchBase b ρ a)) := by
    change V.orbitPoint O ∈ (O : Set E₁)
    rw [V.orbitPoint_orbit O]
    exact V.mem_orbit_self _
  exact (S.pos_iff_of_mem_orbit V hbaseFiber hmem).mp hbasePositive

/-- The complete positive family on the inner negative saddle slice. -/
def chronologicalSaddleNegativeCollection
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) : Set (Set E₁) :=
  (D.signedOutput.sliceSign (D.chronologicalBeforeTime t ht)
    (D.chronologicalBeforeTime_regular t ht)).positiveOrbitCollection
      (D.chronologicalBeforeField t ht)

/-- The complete positive family on the inner positive saddle slice. -/
def chronologicalSaddlePositiveCollection
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) : Set (Set E₁) :=
  (D.signedOutput.sliceSign (D.chronologicalAfterTime t ht)
    (D.chronologicalAfterTime_regular t ht)).positiveOrbitCollection
      (D.chronologicalAfterField t ht)

/-- A local negative branch, now carrying its proved positive-family
membership. -/
def chronologicalSaddleNegativeSelectedOrbit
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (b : SaddleBranch) :
    (D.chronologicalBeforeField t ht).SelectedOrbitIndex
      (D.chronologicalSaddleNegativeCollection t ht) :=
  ⟨D.chronologicalSaddleNegativeOrbit t ht hindex b,
    D.chronologicalSaddleNegativeOrbit_mem_positive
      t ht hpositive hindex b⟩

/-- A local positive branch, carrying its proved positive-family membership. -/
def chronologicalSaddlePositiveSelectedOrbit
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (b : SaddleBranch) :
    (D.chronologicalAfterField t ht).SelectedOrbitIndex
      (D.chronologicalSaddlePositiveCollection t ht) :=
  ⟨D.chronologicalSaddlePositiveOrbit t ht hindex b,
    D.chronologicalSaddlePositiveOrbit_mem_positive
      t ht hpositive hindex b⟩

/-! ## Exact critical-exterior contracts

Unlike an `hcross` hypothesis, these contracts store geometric loops in the
compact critical-slice core and their two actual flow boundaries.  The
general cylinder theorem computes frame preservation and constructs the
selected transport from those loops.
-/

/-- Exterior capture for a merge: remove the two negative-side local branches
and the single positive-side local component. -/
abbrev ChronologicalSaddleMergeExteriorFlowCapture
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle) :=
  CriticalExteriorFlowCapture
    D.signedOutput.cobordism.toLevelCobordismData
    (D.position.eventCenter t ht)
    (tcoord (D.position.eventCenter t ht))
    ((D.position.eventModel t ht).fiberCoverRadius / 2)
    (D.chronologicalWindowRadius t ht ^ 2)
    (D.chronologicalSaddleCriticalExteriorTimeField t ht)
    (D.chronologicalBeforeTime_regular t ht)
    (D.chronologicalAfterTime_regular t ht)
    (D.chronologicalBeforeField t ht)
    (D.chronologicalAfterField t ht)
    ((D.chronologicalSaddleNegativeCollection t ht \
      {(((D.chronologicalSaddleNegativeSelectedOrbit
        t ht hpositive hindex .negative).1 :
          (D.chronologicalBeforeField t ht).OrbitIndex) : Set E₁)}) \
      {(((D.chronologicalSaddleNegativeSelectedOrbit
        t ht hpositive hindex .positive).1 :
          (D.chronologicalBeforeField t ht).OrbitIndex) : Set E₁)})
    (D.chronologicalSaddlePositiveCollection t ht \
      {(((D.chronologicalSaddlePositiveSelectedOrbit
        t ht hpositive hindex .negative).1 :
          (D.chronologicalAfterField t ht).OrbitIndex) : Set E₁)})

/-- Exterior capture for a split: remove one negative-side local component
and both positive-side local branches. -/
abbrev ChronologicalSaddleSplitExteriorFlowCapture
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle) :=
  CriticalExteriorFlowCapture
    D.signedOutput.cobordism.toLevelCobordismData
    (D.position.eventCenter t ht)
    (tcoord (D.position.eventCenter t ht))
    ((D.position.eventModel t ht).fiberCoverRadius / 2)
    (D.chronologicalWindowRadius t ht ^ 2)
    (D.chronologicalSaddleCriticalExteriorTimeField t ht)
    (D.chronologicalBeforeTime_regular t ht)
    (D.chronologicalAfterTime_regular t ht)
    (D.chronologicalBeforeField t ht)
    (D.chronologicalAfterField t ht)
    (D.chronologicalSaddleNegativeCollection t ht \
      {(((D.chronologicalSaddleNegativeSelectedOrbit
        t ht hpositive hindex .negative).1 :
          (D.chronologicalBeforeField t ht).OrbitIndex) : Set E₁)})
    ((D.chronologicalSaddlePositiveCollection t ht \
      {(((D.chronologicalSaddlePositiveSelectedOrbit
        t ht hpositive hindex .negative).1 :
          (D.chronologicalAfterField t ht).OrbitIndex) : Set E₁)}) \
      {(((D.chronologicalSaddlePositiveSelectedOrbit
        t ht hpositive hindex .positive).1 :
          (D.chronologicalAfterField t ht).OrbitIndex) : Set E₁)})

/-- The actual remaining global geometry in the merge orientation.  The
exterior transport itself is deliberately not a field; it is constructed
from `exteriorCapture`. -/
structure ChronologicalSaddleMergeGeometry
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
  exteriorCapture :
    D.ChronologicalSaddleMergeExteriorFlowCapture
      t ht hpositive hindex
  frame : SaddleRelativeFrameSpliceData
    (D.chronologicalBeforeField t ht) (D.chronologicalAfterField t ht)
    (D.chronologicalSaddleNegativeOrbit t ht hindex .negative)
    (D.chronologicalSaddleNegativeOrbit t ht hindex .positive)
    (D.chronologicalSaddlePositiveOrbit t ht hindex .negative)

/-- The actual remaining global geometry in the split orientation. -/
structure ChronologicalSaddleSplitGeometry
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
  exteriorCapture :
    D.ChronologicalSaddleSplitExteriorFlowCapture
      t ht hpositive hindex
  frame : SaddleRelativeFrameSpliceData
    (D.chronologicalAfterField t ht) (D.chronologicalBeforeField t ht)
    (D.chronologicalSaddlePositiveOrbit t ht hindex .negative)
    (D.chronologicalSaddlePositiveOrbit t ht hindex .positive)
    (D.chronologicalSaddleNegativeOrbit t ht hindex .negative)

namespace ChronologicalSaddleMergeGeometry

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hpositive : D.position.eventCenter t ht ∈
  (D.signedOutput.labelMorsePosition D.position).positiveCenters}
variable {hindex : (D.position.eventModel t ht).index = .saddle}

/-- The capture cylinder and the constructed production branch orbits give a
literal tail-aware decomposition on the two inner chronological slices. -/
def toInnerDecomposition
    (G : ChronologicalSaddleMergeGeometry D t ht hpositive hindex) :
    SaddleOrbitLedgerDecomposition
      (D.chronologicalBeforeField t ht)
      (D.chronologicalAfterField t ht)
      (D.chronologicalSaddleNegativeCollection t ht)
      (D.chronologicalSaddlePositiveCollection t ht) where
  incoming₁ := D.chronologicalSaddleNegativeSelectedOrbit
    t ht hpositive hindex .negative
  incoming₂ := D.chronologicalSaddleNegativeSelectedOrbit
    t ht hpositive hindex .positive
  incoming_ne := G.incoming_ne
  outgoing := D.chronologicalSaddlePositiveSelectedOrbit
    t ht hpositive hindex .negative
  exteriorTransport := G.exteriorCapture.toSelectedDeltaTransport

/-- Assemble the actual bracket event.  Both regular window transports are
used at ledger level, so no cast identifying an inner slice with a bracket
slice and no caller-supplied `hcross` are needed. -/
def toPositiveEventLedgerMove
    (G : ChronologicalSaddleMergeGeometry D t ht hpositive hindex)
    (hn : 2 ≤ n) :
    PositiveEventLedgerMoveData D.signedOutput D.position t ht := by
  let L := G.toInnerDecomposition
  let Tin := D.beforeWindowPositiveTransport t ht
    (D.position.eventBeforeField t ht)
    (D.chronologicalBeforeField t ht)
  let Tout := D.afterWindowPositiveTransport t ht
    (D.chronologicalAfterField t ht)
    (D.position.eventAfterField t ht)
  let tail := (D.chronologicalBeforeField t ht).selectedFrameLedger
    ((D.chronologicalSaddleNegativeCollection t ht \
      {((L.incoming₁.1 :
        (D.chronologicalBeforeField t ht).OrbitIndex) : Set E₁)}) \
      {((L.incoming₂.1 :
        (D.chronologicalBeforeField t ht).OrbitIndex) : Set E₁)})
  refine {
    beforeField := D.position.eventBeforeField t ht
    afterField := D.position.eventAfterField t ht
    move := ?_ }
  rw [hindex]
  simpa only [FiberSign.positiveFrameLedger] using
    IndexedMorseLedgerMove.saddleMerge
      ((D.chronologicalBeforeField t ht).orbitFrameClass L.incoming₁.1)
      ((D.chronologicalBeforeField t ht).orbitFrameClass L.incoming₂.1)
      ((D.chronologicalAfterField t ht).orbitFrameClass L.outgoing.1)
      tail
      (G.frame.orbitFrameClass_splice hn)
      (Tin.selectedFrameLedger_perm.trans L.before_perm)
      (Tout.selectedFrameLedger_perm.symm.trans L.after_perm)

end ChronologicalSaddleMergeGeometry

namespace ChronologicalSaddleSplitGeometry

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hpositive : D.position.eventCenter t ht ∈
  (D.signedOutput.labelMorsePosition D.position).positiveCenters}
variable {hindex : (D.position.eventModel t ht).index = .saddle}

/-- The corresponding inner decomposition, oriented from the two-component
positive slice back to the one-component negative slice. -/
def toInnerDecomposition
    (G : ChronologicalSaddleSplitGeometry D t ht hpositive hindex) :
    SaddleOrbitLedgerDecomposition
      (D.chronologicalAfterField t ht)
      (D.chronologicalBeforeField t ht)
      (D.chronologicalSaddlePositiveCollection t ht)
      (D.chronologicalSaddleNegativeCollection t ht) where
  incoming₁ := D.chronologicalSaddlePositiveSelectedOrbit
    t ht hpositive hindex .negative
  incoming₂ := D.chronologicalSaddlePositiveSelectedOrbit
    t ht hpositive hindex .positive
  incoming_ne := G.incoming_ne
  outgoing := D.chronologicalSaddleNegativeSelectedOrbit
    t ht hpositive hindex .negative
  exteriorTransport :=
    TamedField.SelectedDeltaTransport.symm
      G.exteriorCapture.toSelectedDeltaTransport

/-- Assemble the actual chronological split at the bracket endpoints. -/
def toPositiveEventLedgerMove
    (G : ChronologicalSaddleSplitGeometry D t ht hpositive hindex)
    (hn : 2 ≤ n) :
    PositiveEventLedgerMoveData D.signedOutput D.position t ht := by
  let L := G.toInnerDecomposition
  let Tin := D.beforeWindowPositiveTransport t ht
    (D.position.eventBeforeField t ht)
    (D.chronologicalBeforeField t ht)
  let Tout := D.afterWindowPositiveTransport t ht
    (D.chronologicalAfterField t ht)
    (D.position.eventAfterField t ht)
  let tail := (D.chronologicalAfterField t ht).selectedFrameLedger
    ((D.chronologicalSaddlePositiveCollection t ht \
      {((L.incoming₁.1 :
        (D.chronologicalAfterField t ht).OrbitIndex) : Set E₁)}) \
      {((L.incoming₂.1 :
        (D.chronologicalAfterField t ht).OrbitIndex) : Set E₁)})
  refine {
    beforeField := D.position.eventBeforeField t ht
    afterField := D.position.eventAfterField t ht
    move := ?_ }
  rw [hindex]
  simpa only [FiberSign.positiveFrameLedger] using
    IndexedMorseLedgerMove.saddleSplit
      ((D.chronologicalAfterField t ht).orbitFrameClass L.incoming₁.1)
      ((D.chronologicalAfterField t ht).orbitFrameClass L.incoming₂.1)
      ((D.chronologicalBeforeField t ht).orbitFrameClass L.outgoing.1)
      tail
      (G.frame.orbitFrameClass_splice hn)
      (Tin.selectedFrameLedger_perm.trans L.after_perm)
      (Tout.selectedFrameLedger_perm.symm.trans L.before_perm)

end ChronologicalSaddleSplitGeometry

/-- The production saddle callback obtained after choosing its actual
merge/split exterior geometry. -/
def saddlePositiveLedgerMove_of_geometry
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (hn : 2 ≤ n)
    (G : ChronologicalSaddleMergeGeometry D t ht hpositive hindex ⊕
      ChronologicalSaddleSplitGeometry D t ht hpositive hindex) :
    PositiveEventLedgerMoveData D.signedOutput D.position t ht :=
  G.elim
    (fun H => H.toPositiveEventLedgerMove hn)
    (fun H => H.toPositiveEventLedgerMove hn)

/-- Callback-shaped existence form consumed by the production three-way event
dispatcher. -/
theorem nonempty_saddlePositiveLedgerMove_of_geometry
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (hn : 2 ≤ n)
    (G : ChronologicalSaddleMergeGeometry D t ht hpositive hindex ⊕
      ChronologicalSaddleSplitGeometry D t ht hpositive hindex) :
    Nonempty (PositiveEventLedgerMoveData
      D.signedOutput D.position t ht) :=
  ⟨D.saddlePositiveLedgerMove_of_geometry
    t ht hpositive hindex hn G⟩

end ValueSeparatedSignedMorsePackage

end Submission
