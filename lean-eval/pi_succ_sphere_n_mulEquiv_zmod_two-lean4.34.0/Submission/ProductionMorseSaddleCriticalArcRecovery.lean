import Submission.ProductionMorseSaddleCriticalArcCompactAvoidance

/-!
# Recovering a compact critical saddle arc on regular slices

Every punctured critical saddle arc has compact image and, by critical-value
separation, that image lies in the slab-regular locus.  This file attaches the
canonical compact time-tamed field to one arbitrary arc and records the exact
regular-slice consequence: after every safe short flow, its two endpoints lie
on one and the same intrinsic orbit.

The remaining oriented endpoint theorem is thereby reduced to a cut-order
statement on that regular orbit.  Keeping this reduction independent of a
pre-existing four-end pairing avoids the circularity of constructing a field
from already chosen mate arcs.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

open Set Function
open scoped RealInnerProductSpace unitInterval

namespace Submission

variable {n : ℕ}

namespace SaddleCriticalExteriorArc

variable {C : FramedLevelCobordism n}
variable {P : MorsePosition C}
variable {t : ℝ} {ht : t ∈ P.eventTimes}
variable {Q : Type*}
variable {endpoint : Q → EuclideanSpace ℝ (Fin (n + 2))}
variable {p q : Q}

/-- The smallest compact ambient core attached to one arbitrary critical
arc: its path image. -/
def recoveryCore
    (A : SaddleCriticalExteriorArc endpoint
      (StandardMorseEventAt.puncturedCriticalSlice C
        (P.eventCenter t ht)) p q) :
    Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  Set.range A.toPath

theorem isCompact_recoveryCore
    (A : SaddleCriticalExteriorArc endpoint
      (StandardMorseEventAt.puncturedCriticalSlice C
        (P.eventCenter t ht)) p q) :
    IsCompact (recoveryCore (n := n) A) := by
  simpa [recoveryCore] using isCompact_univ.image A.toPath.continuous

theorem mem_recoveryCore
    (A : SaddleCriticalExteriorArc endpoint
      (StandardMorseEventAt.puncturedCriticalSlice C
        (P.eventCenter t ht)) p q)
    (u : I) :
    A.toPath u ∈ recoveryCore (n := n) A :=
  ⟨u, rfl⟩

/-- Critical-value separation makes the whole per-arc compact core suitable
for a compact time-tamed field. -/
theorem recoveryCore_subset_slabRegularSet
    (A : SaddleCriticalExteriorArc endpoint
      (StandardMorseEventAt.puncturedCriticalSlice C
        (P.eventCenter t ht)) p q) :
    recoveryCore (n := n) A ⊆
      slabRegularSet C.toLevelCobordismData.G := by
  intro z hz
  obtain ⟨u, rfl⟩ := hz
  have hpunct := A.mem_exterior u
  exact mem_slabRegularSet_of_spatial_surjective
    (C.regular _ hpunct.1)
    (StandardMorseEventAt.puncturedCriticalSlice_spatialDeriv_surjective
      (P := P) (ht := ht) hpunct)

/-- The canonical compact time field built from one arbitrary critical arc.
No pairing data or candidate mate is used in its construction. -/
noncomputable def recoveryTimeField
    (A : SaddleCriticalExteriorArc endpoint
      (StandardMorseEventAt.puncturedCriticalSlice C
        (P.eventCenter t ht)) p q) :
    CompactTimeTamedField C.toLevelCobordismData
      (recoveryCore (n := n) A) :=
  (exists_compactTimeTamedField C.toLevelCobordismData
    (isCompact_recoveryCore (n := n) A)
    (recoveryCore_subset_slabRegularSet (n := n) (P := P) (ht := ht) A)).some

/-- The arbitrary critical arc, flowed for one safe signed time, remains a
spatially regular zero path. -/
noncomputable def flowedRegularZeroPath
    (A : SaddleCriticalExteriorArc endpoint
      (StandardMorseEventAt.puncturedCriticalSlice C
        (P.eventCenter t ht)) p q)
    (d : ℝ) (hd : |d| ≤
      (recoveryTimeField (n := n) (C := C) (P := P) (ht := ht) A).safeTime) :
    SpatiallyRegularZeroPath C.G
      ((recoveryTimeField (n := n) (C := C) (P := P) (ht := ht) A).base.flow
        (endpoint p) d)
      ((recoveryTimeField (n := n) (C := C) (P := P) (ht := ht) A).base.flow
        (endpoint q) d) :=
  (recoveryTimeField (n := n) (C := C) (P := P) (ht := ht)
    A).flowSliceRegularZeroPath
      (StandardMorseEventAt.SaddleCriticalExteriorArc.toSpatiallyRegularZeroPath
        (P := P) (ht := ht) A)
      (mem_recoveryCore (n := n) A) hd

/-- Exact regular-slice recovery available without an oriented cut theorem:
the flowed target endpoint belongs to the complete orbit of the flowed source
endpoint. -/
theorem flowed_target_mem_source_orbit
    (A : SaddleCriticalExteriorArc endpoint
      (StandardMorseEventAt.puncturedCriticalSlice C
        (P.eventCenter t ht)) p q)
    {d : ℝ} (hd : |d| ≤
      (recoveryTimeField (n := n) (C := C) (P := P) (ht := ht) A).safeTime)
    (hreg : sliceRegular C.G (tcoord (P.eventCenter t ht) + d))
    (V : TamedField
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData
        (tcoord (P.eventCenter t ht) + d) hreg)) :
    spacePart ((recoveryTimeField (n := n) (C := C) (P := P) (ht := ht)
      A).base.flow (endpoint q) d) ∈
      V.orbit
        (spacePart ((recoveryTimeField (n := n) (C := C) (P := P) (ht := ht)
          A).base.flow (endpoint p) d)) := by
  exact (recoveryTimeField (n := n) (C := C) (P := P) (ht := ht)
    A).flowSlicePath_endpoints_mem_same_orbit
    A.toPath (mem_recoveryCore (n := n) A)
    (fun u => (A.mem_exterior u).2.1)
    (fun u => (A.mem_exterior u).1)
    hd hreg V

end SaddleCriticalExteriorArc

end Submission
