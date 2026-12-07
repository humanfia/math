-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Tower/DiskTower.lean.
-- Adapted from o150/x0392 at 715ed45, Tower/DiskTower.lean.
-- Adapted from this LOT tree, o014/x0043 at f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/DiskTower.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower.LiftedFaces

/-! Finite ascent of a singular polyhedral disk through two-sheeted
covers of neighborhoods of its image. -/

noncomputable section
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower

open Set Function Topology LeanEval.KnotTheory

variable {X : Type} [TopologicalSpace X] {f : C(X,R3)}

/-- A disk lifted into an ambient three-manifold locally modeled on its
original ambient space by the recorded projection. -/
structure LiftedDisk (f : C(X,R3)) where
  ambient : TopCat.{0}
  hausdorff : T2Space ambient
  projection : C(ambient,R3)
  localProjection : IsLocalHomeomorph projection
  disk : C(X,ambient)
  projects : ∀ x, projection (disk x) = f x

/-- Start in the prescribed open set containing the disk. -/
def LiftedDisk.inOpen {U : Set R3} (hU : IsOpen U) (hf : range f ⊆ U) : LiftedDisk f where
  ambient := TopCat.of U
  hausdorff := inferInstanceAs (T2Space U)
  projection := ⟨Subtype.val,continuous_subtype_val⟩
  localProjection := hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  disk := ⟨fun x => ⟨f x,hf (mem_range_self x)⟩,f.continuous.subtype_mk _⟩
  projects _ := rfl

/-- One step consists of restricting to a neighborhood, passing to a
double cover, and lifting the disk. -/
structure DoubleCoverStep (L : LiftedDisk f) where
  neighborhood : Set L.ambient
  openNeighborhood : IsOpen neighborhood
  contains : range L.disk ⊆ neighborhood
  space : TopCat.{0}
  hausdorff : T2Space space
  cover : C(space,neighborhood)
  covering : IsCoveringMap cover
  twoSheets : ∀ b : neighborhood, Nonempty (Fin 2 ≃ ↥(cover ⁻¹' {b}))
  lift : C(X,space)
  commutes : ∀ x, (cover (lift x)).val = L.disk x

namespace DoubleCoverStep
variable {L : LiftedDisk f} (S : DoubleCoverStep L)

def down : C(S.space,L.ambient) := ⟨fun e => (S.cover e).val, continuous_subtype_val.comp S.cover.continuous⟩

def next : LiftedDisk f where
  ambient := S.space
  hausdorff := S.hausdorff
  projection := L.projection.comp S.down
  localProjection := L.localProjection.comp (S.openNeighborhood.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    S.covering.isLocalHomeomorph)
  disk := S.lift
  projects x := (congrArg L.projection (S.commutes x)).trans (L.projects x)

end DoubleCoverStep

/-- A finite sequence of genuine double covers. The neighborhood
condition can impose whatever geometric restrictions are needed for descent. -/
def DiskTowerStep (allowed : (L : LiftedDisk f) → Set L.ambient → Prop) (L L' : LiftedDisk f) :
    Prop := ∃ S : DoubleCoverStep L, allowed L S.neighborhood ∧ S.next = L'

/-- An admissible tower of minimal intersection count has a section on the
disk image for every further admissible lift. -/
theorem terminal_disk_tower_of_rigid {ι : Type*} [Fintype ι] [CompactSpace X]
    (F : RigidFaceCover ι f) (initial : LiftedDisk f)
    (allowed : (L : LiftedDisk f) → Set L.ambient → Prop) :
    ∃ L : LiftedDisk f, Relation.ReflTransGen (DiskTowerStep allowed) initial L ∧
      ∀ S : DoubleCoverStep L, allowed L S.neighborhood →
        ∃ σ : C(range L.disk,S.space), (∀ x, σ ⟨L.disk x,mem_range_self x⟩ = S.lift x) ∧
          ∀ y, (S.cover (σ y)).val = y.val := by
  classical
  let P (n : ℕ) := ∃ L : LiftedDisk f, Relation.ReflTransGen (DiskTowerStep allowed) initial L ∧
    (F.intersections L.disk).card = n
  have ex : ∃ n, P n := ⟨_,initial,.refl,rfl⟩
  obtain ⟨L,hL,hmin⟩ := Nat.find_spec ex
  refine ⟨L,hL,fun S hS => ?_⟩
  let := L.hausdorff
  let := S.hausdorff
  have reach : Relation.ReflTransGen (DiskTowerStep allowed) initial S.next :=
    hL.tail ⟨S,hS,rfl⟩
  have le : (F.intersections L.disk).card ≤ (F.intersections S.lift).card := by
    rw [hmin]
    exact Nat.find_min' ex ⟨S.next,reach,rfl⟩
  exact F.section_of_intersection_count L.disk S.lift S.down L.projection S.next.localProjection.isLocallyInjective
    L.projects S.commutes le


end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower
