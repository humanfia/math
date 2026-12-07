import Submission.ProductionMorseSaddleGlobalLaw
import Submission.ProductionMorseSaddleExteriorTransport

/-!
# Actual exterior frame classes for production saddles

The class-level saddle record `SaddleRelativeFrameClassData` stores two
exterior `ZMod 2` classes and three class equations.  Its homotopy-level
counterpart `SaddleRelativeFrameSpliceData` stores two exterior loops and
three closed homotopies.  This file constructs the class-level record from
the homotopy-level one: the two exterior classes of the ACTUAL orbits are
the stable `ℤ/2` classes of the two exterior loops, and the three class
equations follow from free-homotopy invariance and additivity of
`loopClassZ2`.  This direction was missing; only the converse (classes to
homotopies, via `SO` completeness) existed.

Specialized to the actual chronological orbits of a production saddle, this
produces `ChronologicalSaddleMergeRelativeFrameClasses` and
`ChronologicalSaddleSplitRelativeFrameClasses` from exterior splice data, and
in particular from the geometric records `ChronologicalSaddleMergeGeometry`
and `ChronologicalSaddleSplitGeometry`, whose connectivity fields also give
the merge/split topology.  Combining both yields the residual global law and
hence the full production saddle supply.

Every construction here is unconditional given its input record; the genuine
global content is exactly the merge-or-split choice of exterior geometry,
packaged at family level as `ProductionMorseSaddleExteriorGeometries`.
-/

set_option autoImplicit false

noncomputable section

open scoped unitInterval

namespace Submission

/-! ## From exterior loops to exterior classes -/

namespace SaddleRelativeFrameSpliceData

variable {n : ℕ}
variable {Xbefore Xafter : FramedLevelSet n}
variable {Vbefore : TamedField Xbefore} {Vafter : TamedField Xafter}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- The stable `ℤ/2` class of the first exterior loop. -/
def exteriorClass₁
    (F : SaddleRelativeFrameSpliceData Vbefore Vafter O₁ O₂ Ohat) :
    ZMod 2 :=
  loopClassZ2 F.exterior₁ F.exterior₁_closed

/-- The stable `ℤ/2` class of the second exterior loop. -/
def exteriorClass₂
    (F : SaddleRelativeFrameSpliceData Vbefore Vafter O₁ O₂ Ohat) :
    ZMod 2 :=
  loopClassZ2 F.exterior₂ F.exterior₂_closed

theorem incoming₁_product_closed
    (F : SaddleRelativeFrameSpliceData Vbefore Vafter O₁ O₂ Ohat) :
    (F.exterior₁ * F.model.incoming₁.frame (n + 1)) 0 =
      (F.exterior₁ * F.model.incoming₁.frame (n + 1)) 1 := by
  simp only [ContinuousMap.mul_apply, F.exterior₁_closed,
    F.model.incoming₁.frame_closed (n + 1)]

theorem incoming₂_product_closed
    (F : SaddleRelativeFrameSpliceData Vbefore Vafter O₁ O₂ Ohat) :
    (F.exterior₂ * F.model.incoming₂.frame (n + 1)) 0 =
      (F.exterior₂ * F.model.incoming₂.frame (n + 1)) 1 := by
  simp only [ContinuousMap.mul_apply, F.exterior₂_closed,
    F.model.incoming₂.frame_closed (n + 1)]

theorem exterior_product_closed
    (F : SaddleRelativeFrameSpliceData Vbefore Vafter O₁ O₂ Ohat) :
    (F.exterior₁ * F.exterior₂) 0 = (F.exterior₁ * F.exterior₂) 1 := by
  simp only [ContinuousMap.mul_apply, F.exterior₁_closed, F.exterior₂_closed]

theorem outgoing_product_closed
    (F : SaddleRelativeFrameSpliceData Vbefore Vafter O₁ O₂ Ohat) :
    ((F.exterior₁ * F.exterior₂) * F.model.outgoing.frame (n + 1)) 0 =
      ((F.exterior₁ * F.exterior₂) * F.model.outgoing.frame (n + 1)) 1 := by
  simp only [ContinuousMap.mul_apply, F.exterior₁_closed, F.exterior₂_closed,
    F.model.outgoing.frame_closed (n + 1)]

/-- First class equation: the actual first incoming orbit class is the first
exterior class plus the local incoming model class. -/
theorem orbitFrameClass_incoming₁
    (F : SaddleRelativeFrameSpliceData Vbefore Vafter O₁ O₂ Ohat) :
    Vbefore.orbitFrameClass O₁ =
      F.exteriorClass₁ +
        loopClassZ2 (F.model.incoming₁.frame (n + 1))
          (F.model.incoming₁.frame_closed (n + 1)) := by
  have hprod := F.incoming₁_product_closed
  have hcongr :
      loopClassZ2 (Vbefore.orbitFrameLoop O₁)
          (Vbefore.orbitFrameLoop_closed O₁) =
        loopClassZ2 (F.exterior₁ * F.model.incoming₁.frame (n + 1)) hprod :=
    loopClassZ2_congr (Vbefore.orbitFrameLoop_closed O₁) hprod
      F.incoming₁Homotopy F.incoming₁_closed
  have hmul :=
    loopClassZ2_mul F.exterior₁ (F.model.incoming₁.frame (n + 1))
      F.exterior₁_closed (F.model.incoming₁.frame_closed (n + 1)) hprod
  exact hcongr.trans hmul

/-- Second class equation, for the second incoming orbit. -/
theorem orbitFrameClass_incoming₂
    (F : SaddleRelativeFrameSpliceData Vbefore Vafter O₁ O₂ Ohat) :
    Vbefore.orbitFrameClass O₂ =
      F.exteriorClass₂ +
        loopClassZ2 (F.model.incoming₂.frame (n + 1))
          (F.model.incoming₂.frame_closed (n + 1)) := by
  have hprod := F.incoming₂_product_closed
  have hcongr :
      loopClassZ2 (Vbefore.orbitFrameLoop O₂)
          (Vbefore.orbitFrameLoop_closed O₂) =
        loopClassZ2 (F.exterior₂ * F.model.incoming₂.frame (n + 1)) hprod :=
    loopClassZ2_congr (Vbefore.orbitFrameLoop_closed O₂) hprod
      F.incoming₂Homotopy F.incoming₂_closed
  have hmul :=
    loopClassZ2_mul F.exterior₂ (F.model.incoming₂.frame (n + 1))
      F.exterior₂_closed (F.model.incoming₂.frame_closed (n + 1)) hprod
  exact hcongr.trans hmul

/-- Third class equation: the actual outgoing orbit class is the sum of both
exterior classes plus the local outgoing model class. -/
theorem orbitFrameClass_outgoing
    (F : SaddleRelativeFrameSpliceData Vbefore Vafter O₁ O₂ Ohat) :
    Vafter.orbitFrameClass Ohat =
      F.exteriorClass₁ + F.exteriorClass₂ +
        loopClassZ2 (F.model.outgoing.frame (n + 1))
          (F.model.outgoing.frame_closed (n + 1)) := by
  have hext := F.exterior_product_closed
  have hprod := F.outgoing_product_closed
  have hcongr :
      loopClassZ2 (Vafter.orbitFrameLoop Ohat)
          (Vafter.orbitFrameLoop_closed Ohat) =
        loopClassZ2 ((F.exterior₁ * F.exterior₂) *
          F.model.outgoing.frame (n + 1)) hprod :=
    loopClassZ2_congr (Vafter.orbitFrameLoop_closed Ohat) hprod
      F.outgoingHomotopy F.outgoing_closed
  have hmulOut :=
    loopClassZ2_mul (F.exterior₁ * F.exterior₂)
      (F.model.outgoing.frame (n + 1))
      hext (F.model.outgoing.frame_closed (n + 1)) hprod
  have hmulExt :=
    loopClassZ2_mul F.exterior₁ F.exterior₂
      F.exterior₁_closed F.exterior₂_closed hext
  calc
    Vafter.orbitFrameClass Ohat =
        loopClassZ2 ((F.exterior₁ * F.exterior₂) *
          F.model.outgoing.frame (n + 1)) hprod := hcongr
    _ = loopClassZ2 (F.exterior₁ * F.exterior₂) hext +
          loopClassZ2 (F.model.outgoing.frame (n + 1))
            (F.model.outgoing.frame_closed (n + 1)) := hmulOut
    _ = F.exteriorClass₁ + F.exteriorClass₂ +
          loopClassZ2 (F.model.outgoing.frame (n + 1))
            (F.model.outgoing.frame_closed (n + 1)) := by
      rw [hmulExt]; rfl

/-- **Class-level collapse of exterior splice data.**  The two exterior
classes of the actual orbits are the stable classes of the two exterior
loops; all three class equations are computed, not assumed.  This is the
missing forward direction complementing
`SaddleRelativeFrameSpliceData.ofOrbitFrameClassSplice`. -/
def toRelativeFrameClassData
    (F : SaddleRelativeFrameSpliceData Vbefore Vafter O₁ O₂ Ohat) :
    SaddleRelativeFrameClassData Vbefore Vafter O₁ O₂ Ohat where
  exterior₁ := F.exteriorClass₁
  exterior₂ := F.exteriorClass₂
  model := F.model
  incoming₁_class := F.orbitFrameClass_incoming₁
  incoming₂_class := F.orbitFrameClass_incoming₂
  outgoing_class := F.orbitFrameClass_outgoing

@[simp] theorem toRelativeFrameClassData_exterior₁
    (F : SaddleRelativeFrameSpliceData Vbefore Vafter O₁ O₂ Ohat) :
    F.toRelativeFrameClassData.exterior₁ = F.exteriorClass₁ := rfl

@[simp] theorem toRelativeFrameClassData_exterior₂
    (F : SaddleRelativeFrameSpliceData Vbefore Vafter O₁ O₂ Ohat) :
    F.toRelativeFrameClassData.exterior₂ = F.exteriorClass₂ := rfl

end SaddleRelativeFrameSpliceData

namespace SaddleRelativeFrameClassData

variable {n : ℕ}
variable {Xbefore Xafter : FramedLevelSet n}
variable {Vbefore : TamedField Xbefore} {Vafter : TamedField Xafter}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- In the stable range the class-level exterior record carries exactly the
single actual splice equation: it exists if and only if the equation holds. -/
theorem nonempty_iff_orbitFrameClass_splice (hn : 2 ≤ n) :
    Nonempty (SaddleRelativeFrameClassData Vbefore Vafter O₁ O₂ Ohat) ↔
      Vafter.orbitFrameClass Ohat =
        Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1 := by
  constructor
  · rintro ⟨F⟩
    exact F.orbitFrameClass_splice hn
  · intro h
    exact ⟨SaddleActualFrameClassSupply.toRelativeFrameClassData ⟨h⟩ hn⟩

end SaddleRelativeFrameClassData

/-! ## Actual chronological exterior splice data -/

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- Homotopy-level exterior splice data on the three actual chronological
merge orbits; the class-level counterpart is
`ChronologicalSaddleMergeRelativeFrameClasses`. -/
abbrev ChronologicalSaddleMergeRelativeFrameSpliceData
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) :=
  SaddleRelativeFrameSpliceData
    (D.chronologicalBeforeField t ht)
    (D.chronologicalAfterField t ht)
    (D.chronologicalSaddleNegativeOrbit t ht hindex .negative)
    (D.chronologicalSaddleNegativeOrbit t ht hindex .positive)
    (D.chronologicalSaddlePositiveOrbit t ht hindex .negative)

/-- Homotopy-level exterior splice data on the three actual chronological
split orbits, read from the two-component positive side. -/
abbrev ChronologicalSaddleSplitRelativeFrameSpliceData
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) :=
  SaddleRelativeFrameSpliceData
    (D.chronologicalAfterField t ht)
    (D.chronologicalBeforeField t ht)
    (D.chronologicalSaddlePositiveOrbit t ht hindex .negative)
    (D.chronologicalSaddlePositiveOrbit t ht hindex .positive)
    (D.chronologicalSaddleNegativeOrbit t ht hindex .negative)

/-- The actual merge frame-class splice: exterior loops on the actual
chronological orbits determine the two exterior classes and all three class
equations. -/
def chronologicalSaddleMergeRelativeFrameClasses_of_spliceData
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (F : D.ChronologicalSaddleMergeRelativeFrameSpliceData t ht hindex) :
    D.ChronologicalSaddleMergeRelativeFrameClasses t ht hindex :=
  F.toRelativeFrameClassData

/-- Split counterpart of
`chronologicalSaddleMergeRelativeFrameClasses_of_spliceData`. -/
def chronologicalSaddleSplitRelativeFrameClasses_of_spliceData
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (F : D.ChronologicalSaddleSplitRelativeFrameSpliceData t ht hindex) :
    D.ChronologicalSaddleSplitRelativeFrameClasses t ht hindex :=
  F.toRelativeFrameClassData

/-- The one required `ZMod 2` supply equation for an actual merge, computed
from exterior splice data. -/
theorem chronologicalSaddleMergeActualFrameClassSupply_of_spliceData
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (F : D.ChronologicalSaddleMergeRelativeFrameSpliceData t ht hindex)
    (hn : 2 ≤ n) :
    D.ChronologicalSaddleMergeActualFrameClassSupply t ht hindex :=
  ⟨F.orbitFrameClass_splice hn⟩

/-- The one required `ZMod 2` supply equation for an actual split. -/
theorem chronologicalSaddleSplitActualFrameClassSupply_of_spliceData
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (F : D.ChronologicalSaddleSplitRelativeFrameSpliceData t ht hindex)
    (hn : 2 ≤ n) :
    D.ChronologicalSaddleSplitActualFrameClassSupply t ht hindex :=
  ⟨F.orbitFrameClass_splice hn⟩

/-! ## From the geometric exterior records -/

namespace ChronologicalSaddleMergeGeometry

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hpositive : D.position.eventCenter t ht ∈
  (D.signedOutput.labelMorsePosition D.position).positiveCenters}
variable {hindex : (D.position.eventModel t ht).index = .saddle}

/-- The connectivity fields of a merge exterior geometry are exactly the
global merge topology. -/
theorem toMergeTopology
    (G : ChronologicalSaddleMergeGeometry D t ht hpositive hindex) :
    D.ChronologicalSaddleMergeTopology t ht hindex where
  negative_ne := fun h => G.incoming_ne (Subtype.ext h)
  positive_eq := G.outgoing_eq

/-- The class-level exterior splice of a merge exterior geometry, on the
actual chronological orbits. -/
def toRelativeFrameClasses
    (G : ChronologicalSaddleMergeGeometry D t ht hpositive hindex) :
    D.ChronologicalSaddleMergeRelativeFrameClasses t ht hindex :=
  G.frame.toRelativeFrameClassData

/-- The single residual merge supply equation of a merge exterior geometry. -/
theorem toActualFrameClassSupply
    (G : ChronologicalSaddleMergeGeometry D t ht hpositive hindex)
    (hn : 2 ≤ n) :
    D.ChronologicalSaddleMergeActualFrameClassSupply t ht hindex :=
  ⟨G.frame.orbitFrameClass_splice hn⟩

end ChronologicalSaddleMergeGeometry

namespace ChronologicalSaddleSplitGeometry

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hpositive : D.position.eventCenter t ht ∈
  (D.signedOutput.labelMorsePosition D.position).positiveCenters}
variable {hindex : (D.position.eventModel t ht).index = .saddle}

/-- The connectivity fields of a split exterior geometry are exactly the
global split topology. -/
theorem toSplitTopology
    (G : ChronologicalSaddleSplitGeometry D t ht hpositive hindex) :
    D.ChronologicalSaddleSplitTopology t ht hindex where
  positive_ne := fun h => G.incoming_ne (Subtype.ext h)
  negative_eq := G.outgoing_eq

/-- The class-level exterior splice of a split exterior geometry. -/
def toRelativeFrameClasses
    (G : ChronologicalSaddleSplitGeometry D t ht hpositive hindex) :
    D.ChronologicalSaddleSplitRelativeFrameClasses t ht hindex :=
  G.frame.toRelativeFrameClassData

/-- The single residual split supply equation of a split exterior geometry. -/
theorem toActualFrameClassSupply
    (G : ChronologicalSaddleSplitGeometry D t ht hpositive hindex)
    (hn : 2 ≤ n) :
    D.ChronologicalSaddleSplitActualFrameClassSupply t ht hindex :=
  ⟨G.frame.orbitFrameClass_splice hn⟩

end ChronologicalSaddleSplitGeometry

end ValueSeparatedSignedMorsePackage

/-! ## The residual global law from exterior data -/

variable {d : ℕ}
variable {Y₀ Y₁ : FramedLevelSet (d + 2)}
variable {T₀ : FiberSign Y₀} {T₁ : FiberSign Y₁}
variable {TC : SignedFramedLevelCobordism T₀ T₁}

namespace ValueSeparatedSignedMorsePackage

namespace ChronologicalSaddleGlobalLaw

variable {D : ValueSeparatedSignedMorsePackage TC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hindex : (D.position.eventModel t ht).index = .saddle}

/-- Merge topology plus homotopy-level exterior splice data give the global
law; the class equations and the splice are computed. -/
theorem ofMergeSpliceData
    (Htop : D.ChronologicalSaddleMergeTopology t ht hindex)
    (F : D.ChronologicalSaddleMergeRelativeFrameSpliceData t ht hindex) :
    D.ChronologicalSaddleGlobalLaw t ht hindex :=
  ofMergeRelativeFrameClasses Htop
    (D.chronologicalSaddleMergeRelativeFrameClasses_of_spliceData
      t ht hindex F)
    (by omega)

/-- Split counterpart of `ofMergeSpliceData`. -/
theorem ofSplitSpliceData
    (Htop : D.ChronologicalSaddleSplitTopology t ht hindex)
    (F : D.ChronologicalSaddleSplitRelativeFrameSpliceData t ht hindex) :
    D.ChronologicalSaddleGlobalLaw t ht hindex :=
  ofSplitRelativeFrameClasses Htop
    (D.chronologicalSaddleSplitRelativeFrameClasses_of_spliceData
      t ht hindex F)
    (by omega)

variable {hpositive : D.position.eventCenter t ht ∈
  (D.signedOutput.labelMorsePosition D.position).positiveCenters}

/-- A merge exterior geometry alone resolves the residual global law: its
connectivity fields give the topology and its exterior loops compute the
actual frame splice. -/
theorem ofMergeGeometry
    (G : ChronologicalSaddleMergeGeometry D t ht hpositive hindex) :
    D.ChronologicalSaddleGlobalLaw t ht hindex :=
  ofMergeSpliceData G.toMergeTopology G.frame

/-- Split counterpart of `ofMergeGeometry`. -/
theorem ofSplitGeometry
    (G : ChronologicalSaddleSplitGeometry D t ht hpositive hindex) :
    D.ChronologicalSaddleGlobalLaw t ht hindex :=
  ofSplitSpliceData G.toSplitTopology G.frame

end ChronologicalSaddleGlobalLaw

/-- Either exterior geometry resolves the residual global law. -/
theorem chronologicalSaddleGlobalLaw_of_exteriorGeometry
    (D : ValueSeparatedSignedMorsePackage TC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (G : ChronologicalSaddleMergeGeometry D t ht hpositive hindex ⊕
      ChronologicalSaddleSplitGeometry D t ht hpositive hindex) :
    D.ChronologicalSaddleGlobalLaw t ht hindex :=
  G.elim
    (fun H => ChronologicalSaddleGlobalLaw.ofMergeGeometry H)
    (fun H => ChronologicalSaddleGlobalLaw.ofSplitGeometry H)

end ValueSeparatedSignedMorsePackage

/-! ## Family-level endpoints -/

/-- A dimension-uniform family of merge/split exterior geometries, in the
event range consumed by the production dispatcher.  This is the sole
remaining geometric input of the saddle frontier. -/
abbrev ProductionMorseSaddleExteriorGeometries (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)}
    {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle),
      Nonempty
        (ValueSeparatedSignedMorsePackage.ChronologicalSaddleMergeGeometry
            D t ht hpositive hindex ⊕
          ValueSeparatedSignedMorsePackage.ChronologicalSaddleSplitGeometry
            D t ht hpositive hindex)

/-- A family of exterior geometries resolves every residual global law. -/
theorem productionMorseSaddleGlobalLaws_of_exteriorGeometries {a : ℕ}
    (K : ProductionMorseSaddleExteriorGeometries a) :
    ProductionMorseSaddleGlobalLaws a := by
  intro X Y S T C D t ht hpositive hindex
  obtain ⟨G⟩ := K C D t ht hpositive hindex
  exact D.chronologicalSaddleGlobalLaw_of_exteriorGeometry
    t ht hpositive hindex G

/-- Endpoint: a family of exterior geometries feeds the final production
saddle frontier directly. -/
theorem productionMorseSaddleSupplies_of_exteriorGeometries {a : ℕ}
    (K : ProductionMorseSaddleExteriorGeometries a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_globalLaws
    (productionMorseSaddleGlobalLaws_of_exteriorGeometries K)

end Submission
