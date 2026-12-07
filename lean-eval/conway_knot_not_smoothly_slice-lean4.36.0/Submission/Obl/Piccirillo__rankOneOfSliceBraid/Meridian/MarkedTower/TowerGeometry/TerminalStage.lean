-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TowerGeometry/TerminalStage.lean.
-- Adapted from o150/x0392 at 715ed45, TowerGeometry/TerminalStage.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalSpheres
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TriangleSheets
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TriangleTrim

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry

/-- At the last stage of the covering tower, replace a proper singular
triangle by an embedded physically PL disk. The old parametrization is
preserved outside a polygon compactly contained in its relative interior. -/
theorem terminal_triangle_stage {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} (hq : IsLocalHomeomorph q)
    (ι : Plane →ᵃ[ℝ] R3) (π : R3 →ᵃ[ℝ] Plane) (left : LeftInverse π ι)
    (p b : AffineBasis (Fin 3) ℝ Plane) (sub : triangle b ⊆ interior (triangle p))
    (f : C(triangle p,Y)) (F : Finset (Plane →ᵃ[ℝ] R3))
    (aff : ∀ z : triangle p, ∃ L ∈ F, q (f z) = L z.val)
    (split : ∀ N : Set Y, IsOpen N → range f ⊆ N →
      (∃ e : ContinuousMap.HomotopyEquiv (range f) N, ∀ s, (e s).val = s.val) → DoubleCoverSections N)
    (single : ∀ z : triangle p, z.val ∉ interior (triangle b) → ∀ w, f z = f w → z = w)
    {V : Set Y} (op : IsOpen V) (proper : ∀ z : triangle p, z.val ∈ interior (triangle p) → f z ∈ V) :
    ∃ (J : PolygonalCircle) (k : C(triangle p,Y)), Injective k ∧
      J.closedRegion ⊆ interior (triangle p) ∧
      (∀ z : triangle p, z.val ∉ J.interiorRegion → k z = f z) ∧
      (∀ z : triangle p, z.val ∈ interior (triangle p) → k z ∈ V) ∧
      ∃ G : Finset (Plane →ᵃ[ℝ] R3), ∀ z : triangle p, ∃ L ∈ G, q (k z) = L z.val := by
  let T := triangle p
  let D := triangle b
  let A := T \ interior D
  let D₀ : Set T := Subtype.val ⁻¹' D
  let S := f '' D₀
  let a := f.comp (ContinuousMap.inclusion (show A ⊆ T from sdiff_subset))
  have dt : D ⊆ T := sub.trans interior_subset
  have full : D ∪ A = T := by
    apply Subset.antisymm (union_subset dt sdiff_subset)
    intro x hx
    by_cases inc : x ∈ interior D
    · exact Or.inl (interior_subset inc)
    · exact Or.inr ⟨hx,inc⟩
  have dt' : D ⊆ interior (D ∪ A) := by rwa [full]
  have ct : IsCompact T := (finite_range p).isCompact_convexHull ℝ
  have cd : IsCompact D := (finite_range b).isCompact_convexHull ℝ
  have ni : (interior D).Nonempty := ⟨_,b.centroid_mem_interior_convexHull⟩
  have cv : Convex ℝ D := convex_convexHull ℝ _
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp ct
  let _ : ContractibleSpace D := cv.contractibleSpace (ni.mono interior_subset)
  obtain ⟨⟨r,fix⟩,sc⟩ := convex_trim_topology cd cv ni dt
  have cut : Subtype.val '' D₀ = D := image_preimage_eq_of_subset (Subtype.range_coe ▸ dt)
  have pc : IsPathConnected D₀ := IsInducing.subtypeVal.isPathConnected_iff.mpr
    (cut.symm ▸ cv.isPathConnected (ni.mono interior_subset))
  have conn : IsPathConnected S := pc.image f.continuous
  let retract : C(T,D₀) := ⟨fun z => ⟨⟨(r z.val).val,dt (r z.val).property⟩,(r z.val).property⟩,
    ((continuous_subtype_val.comp (r.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _⟩
  have fixes (z : D₀) : retract z.val = z := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : D => x.val) (fix ⟨z.val.val,z.property⟩)
  have solo (z : T) (out : z ∉ D₀) := single z (fun hz => out (show z.val ∈ D from interior_subset hz))
  have ai : Injective a := fun z w eq => Subtype.ext (congrArg (fun z : T => z.val)
    (single ⟨z.val,z.property.1⟩ z.property.2 ⟨w.val,w.property.1⟩ eq))
  have seam (z : A) : a z ∈ S ↔ z.val ∈ D := by
    constructor
    · rintro ⟨w,hw,eq⟩
      have same := single ⟨z.val,z.property.1⟩ z.property.2 w eq.symm
      exact (congrArg (fun x : T => x.val) same).symm ▸ (show w.val ∈ D from hw)
    · intro hz
      exact ⟨⟨z.val,z.property.1⟩,hz,rfl⟩
  obtain ⟨allSheets,coreSheets,ann⟩ := lifted_triangle_parts hq ι π left p b dt f F aff
  have sections (N : CollaredNeighborhood S V) : DoubleCoverSections N.carrier :=
    terminal_neighborhood_of_trimmed_image hq f allSheets isOpen_univ (subset_univ _)
      (fun O ho sub _ eq => split O ho sub eq) retract fixes solo N
  have su : S ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    exact proper z (sub hz)
  obtain ⟨J,u,ui,core,within,inside,exterior,G,glob⟩ :=
    terminal_physical_disk hq coreSheets op su sections
      (fun N flat _ bd sec => terminal_frontier_spheres hq conn N flat bd sec)
      cd (ct.diff isOpen_interior) dt' a ai ann seam sc F (fun z => aff ⟨z.val,z.property.1⟩)
  let inc := ContinuousMap.inclusion full.ge
  let k := u.comp inc
  have keep (z : T) (out : z.val ∉ J.interiorRegion) : k z = f z := by
    have za : z.val ∈ A := ⟨z.property,fun hd => out (core (interior_subset hd))⟩
    exact exterior ⟨z.val,za⟩ out
  refine ⟨J,k,ui.comp (inclusion_injective full.ge),?_,keep,fun z hz => ?_,G,fun z => glob (inc z)⟩
  · rwa [full] at within
  · by_cases inJ : z.val ∈ J.closedRegion
    · exact inside (inc z) inJ
    · rw [keep z (fun hi => inJ (J.closedRegion_eq_union ▸ Or.inl hi))]
      exact proper z hz

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry
