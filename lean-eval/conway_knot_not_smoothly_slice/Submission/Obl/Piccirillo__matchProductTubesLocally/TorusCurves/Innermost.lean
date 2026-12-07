-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Innermost.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.AnnulusDisk

/-! Select a disk whose interior contains no other member of a finite
family of disjoint intersection circles. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Topology Metric Function Submission.Lib.SquareTubeGeometry

private abbrev Annulus := unitInterval × Square
private abbrev Wide := ℝ × Square

namespace MeridianDisk

variable {w v : C(Square,Annulus)}

/-- The disk image in the open annulus. -/
def region (d : MeridianDisk w) : Set Wide := range (includeMeridian.comp d.disk)

theorem frontier_region (D : MeridianDisk w) : frontier D.region = range (includeMeridian.comp w) :=
  D.frontier_eq

private def basePoint : Square := ⟨(1,0),by simp [Prod.norm_def]⟩

private theorem zero_outside (D : MeridianDisk w) : ((0:ℝ),basePoint) ∉ D.region := by
  rintro ⟨z,h⟩
  exact (D.height z).1.ne' (congrArg (Prod.fst (α := ℝ) (β := Square)) h)

private theorem sides {X : Type*} [TopologicalSpace X] {K B : Set X}
    (h : IsPreconnected K) (dis : Disjoint K (frontier B)) : K ⊆ interior B ∨ K ⊆ interior Bᶜ := by
  apply h.subset_or_subset isOpen_interior isOpen_interior
    (disjoint_left.mpr (fun _ hi ho => (interior_subset (s := Bᶜ) ho) (interior_subset hi)))
  rw [← compl_frontier_eq_union_interior]
  exact disjoint_left.mp dis

/-- When a second rim lies inside the disk, so does its filling. -/
theorem nested (D : MeridianDisk w) (E : MeridianDisk v)
    (h : range (includeMeridian.comp v) ⊆ interior D.region) : E.region ⊆ interior D.region := by
  have pc : IsPreconnected (interior D.region)ᶜ := by
    rw [← closure_compl]
    exact D.exterior.closure
  have hd : Disjoint (interior D.region)ᶜ (frontier E.region) := by
    rw [E.frontier_region]
    exact disjoint_left.mpr (fun _ ho he => ho (h he))
  have out := (sides pc hd).resolve_left (by
    intro inside
    exact E.zero_outside (interior_subset (inside
      (show ((0:ℝ),basePoint) ∉ interior D.region from fun h => D.zero_outside (interior_subset h)))))
  intro x hx
  by_contra hn
  exact (interior_subset (s := E.regionᶜ) (out hn)) hx

/-- A loop carried by an embedded disk contracts already in the compact meridian. -/
theorem null_of_subset (D : MeridianDisk w) (h : range (includeMeridian.comp v) ⊆ D.region) :
    v.Nullhomotopic := by
  have sub (z : Square) : v z ∈ range D.disk := by
    obtain ⟨u,hu⟩ := h (mem_range_self z)
    exact ⟨u,includeMeridian_injective hu⟩
  let m : C(Square,range D.disk) := ⟨fun z => ⟨v z,sub z⟩, v.continuous.subtype_mk _⟩
  let e := (D.disk.continuous.isClosedEmbedding D.inj).isEmbedding.toHomeomorph
  let : ContractibleSpace (CellDisk Plane) := contractibleSpace_closedBall zero_le_one
  let : ContractibleSpace (range D.disk) := e.contractibleSpace_iff.mp inferInstance
  exact ((id_nullhomotopic (range D.disk)).comp_left m).comp_right (ContinuousMap.subtypeVal _)

private theorem rim_mem (D : MeridianDisk w) (z : Square) : includeMeridian (w z) ∈ D.region :=
  ⟨⟨z.val,sphere_subset_closedBall z.2⟩,congrArg includeMeridian (D.rim z)⟩

/-- Finitely many disjoint embedded meridian circles with at least one contractible
member have an innermost marked disk. Every other circle misses the entire disk. -/
theorem exists_innermost {ι : Type*} [Finite ι] (c : ι → C(Square,Annulus))
    (dis : Pairwise (fun i j => Disjoint (range (c i)) (range (c j))))
    (fill : ∀ i, (c i).Nullhomotopic → Nonempty (MeridianDisk (c i)))
    (hn : ∃ i, (c i).Nullhomotopic) :
    ∃ i, ∃ D : MeridianDisk (c i), ∀ j, j ≠ i → Disjoint (range (c j)) (range D.disk) := by
  classical
  let N := {i : ι // (c i).Nullhomotopic}
  let D (i : N) := (fill i.val i.2).some
  have non : (univ : Set N).Nonempty := hn.elim fun i hi => ⟨⟨i,hi⟩,mem_univ _⟩
  obtain ⟨i,_,mi⟩ := Set.Finite.exists_minimalFor (fun i : N => (D i).region)
    univ finite_univ non
  let : ConnectedSpace Square :=
    Submission.Lib.RoundTubeGeometry.squareAngle.connectedSpace_iff.mpr inferInstance
  refine ⟨i.val,D i,fun j hji => disjoint_left.mpr ?_⟩
  rintro x ⟨u,rfl⟩ ⟨a,ha⟩
  let v := includeMeridian.comp (c j)
  have hd : Disjoint (range v) (frontier (D i).region) := by
    rw [(D i).frontier_region]
    apply disjoint_left.mpr
    rintro _ ⟨b,rfl⟩ ⟨z,hz⟩
    exact disjoint_left.mp (dis hji) (mem_range_self b)
      ⟨z,includeMeridian_injective hz⟩
  have vin : range v ⊆ interior (D i).region := (sides (isPreconnected_range v.continuous) hd).resolve_right (by
    intro hout
    apply (interior_subset (s := (D i).regionᶜ) (hout (mem_range_self u)))
    exact ⟨a,congrArg includeMeridian ha⟩)
  let j' : N := ⟨j,(D i).null_of_subset (vin.trans interior_subset)⟩
  have inside := (D i).nested (D j') vin
  have sub : (D i).region ⊆ (D j').region := mi (mem_univ j') (inside.trans interior_subset)
  have fr : includeMeridian (c i.val basePoint) ∈ frontier (D i).region := by
    rw [(D i).frontier_region]
    exact mem_range_self basePoint
  exact fr.2 (inside (sub ((D i).rim_mem basePoint)))

end MeridianDisk

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
