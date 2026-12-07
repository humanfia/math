-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/PlanarSource.lean.
-- Adapted from o150/x0392 at 715ed45, PlanarSource.lean.
import Mathlib
import ChallengeDeps
import LeanPool.ClassificationOfSurfaces.Moise.FreeTriangle

open Set Function Geometry LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (TriangleMesh Plane)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- Affine coordinates on the plane carrying the source complex. -/
structure PlanarCoordinates (K : SimplicialComplex ℝ R3) where
  project : R3 →ᵃ[ℝ] Plane
  lift : Plane →ᵃ[ℝ] R3
  left : LeftInvOn lift project K.space

namespace PlanarCoordinates

variable {K : SimplicialComplex ℝ R3} (c : PlanarCoordinates K)

theorem independent {s : Finset R3} (hs : s ∈ K.faces) :
    AffineIndependent ℝ (fun i : s => c.project i) := by
  apply AffineIndependent.of_comp c.lift
  have eq : (c.lift ∘ fun i : s => c.project i) = ((↑) : s → R3) :=
    funext (fun i => c.left (K.subset_space hs i.2))
  rw [eq]
  exact K.indep hs

include c in
theorem card_le_three {s : Finset R3} (hs : s ∈ K.faces) : s.card ≤ 3 := by
  have h := (c.independent hs).card_le_finrank_succ
  have d := Submodule.finrank_le (vectorSpan ℝ (range fun i : s => c.project i))
  have dim : Module.finrank ℝ Plane = 2 := by simp [LeanEval.Topology.ClassificationOfSurfaces.Moise.Plane]
  simp only [Fintype.card_coe] at h
  omega

/-- The top-dimensional triangles cover any finite planar mesh with regular closed
support in the source plane. -/
theorem triangles_cover (fin : K.faces.Finite)
    (reg : closure (interior (c.project '' K.space)) = c.project '' K.space) :
    ∀ x ∈ K.space, ∃ s ∈ K.faces, s.card = 3 ∧ x ∈ convexHull ℝ (s : Set R3) := by
  classical
  let W := c.project '' K.space
  let triangles := {s ∈ K.faces | s.card = 3}
  let H := ⋃ s ∈ triangles, c.project '' convexHull ℝ (s : Set R3)
  have ft : triangles.Finite := fin.subset (fun _ h => h.1)
  have closed : IsClosed H := ft.isClosed_biUnion (fun s _ =>
    ((s.finite_toSet.isCompact_convexHull ℝ).image c.project.continuous_of_finiteDimensional).isClosed)
  let small := {s ∈ K.faces | s.card ≤ 2}
  let : Finite small := (fin.subset (show small ⊆ K.faces from fun _ h => h.1)).to_subtype
  let A (s : small) := affineSpan ℝ (c.project '' (s.val : Set R3))
  have dense (s : small) : Dense ((A s : Set Plane)ᶜ) := by
    have proper : A s ≠ ⊤ := by
      apply affineSpan_image_ne_top_of_encard_le_finrank
      rw [Set.encard_coe_eq_coe_finsetCard,show Module.finrank ℝ Plane = 2 by
        simp [LeanEval.Topology.ClassificationOfSurfaces.Moise.Plane]]
      exact_mod_cast s.2.2
    apply interior_eq_empty_iff_dense_compl.mp
    apply Set.not_nonempty_iff_eq_empty.mp
    intro h
    exact proper (top_unique ((isOpen_interior.affineSpan_eq_top h) ▸
      affineSpan_le.mpr (interior_subset (s := (A s : Set Plane)))))
  have inside : interior W ⊆ H := by
    intro y hy
    by_contra miss
    have op : IsOpen (interior W \ H) := isOpen_interior.sdiff closed
    obtain ⟨z,hz,out⟩ := (dense_iInter_of_isOpen
      (fun s : small => (A s).isClosed_of_finiteDimensional.isOpen_compl) dense).inter_open_nonempty
        (interior W \ H) op ⟨y,hy,miss⟩
    obtain ⟨x,hx,rfl⟩ := interior_subset hz.1
    obtain ⟨v,hv,hxv⟩ := K.mem_space_iff.mp hx
    have vh : v.card ≠ 3 := fun h => hz.2 (mem_iUnion₂.mpr ⟨v,⟨hv,h⟩,mem_image_of_mem _ hxv⟩)
    have smallv : v ∈ small := ⟨hv,by have := c.card_le_three hv; omega⟩
    apply mem_iInter.mp out (⟨v,smallv⟩ : small)
    exact convexHull_subset_affineSpan _ ((c.project.image_convexHull (v : Set R3)) ▸ mem_image_of_mem c.project hxv)
  have eq : closure (interior W) = W := reg
  have whole : W ⊆ H := eq ▸ closure_minimal inside closed
  intro x hx
  obtain ⟨s,hs,y,hy,eq⟩ := mem_iUnion₂.mp (whole (mem_image_of_mem c.project hx))
  have yx := (c.left (K.convexHull_subset_space hs.1 hy)).symm.trans ((congrArg c.lift eq).trans (c.left hx))
  exact ⟨s,hs.1,hs.2,yx ▸ hy⟩

/-- Forgetting the proof on the labels of a finite vertex face. -/
def sourceVertices (u : Finset K.vertices) : Finset R3 := u.map (Embedding.subtype _)

theorem projected_hull (u : Finset K.vertices) :
    convexHull ℝ ((fun i : K.vertices => c.project i) '' (u : Set K.vertices)) =
      c.project '' convexHull ℝ (sourceVertices u : Set R3) := by
  rw [c.project.image_convexHull,sourceVertices,Finset.coe_map,Set.image_image]
  rfl

/-- Present the triangular faces as a finite straight-line mesh in the actual plane
coordinates, retaining the original vertices as labels. -/
noncomputable def planeMesh [Fintype K.vertices] : TriangleMesh := by
  classical
  let tr := Finset.univ.filter (fun u : Finset K.vertices => sourceVertices u ∈ K.faces ∧ u.card = 3)
  have mem {u : Finset K.vertices} : u ∈ tr ↔ sourceVertices u ∈ K.faces ∧ u.card = 3 := by simp [tr]
  refine { Vertex := K.vertices, position := fun i => c.project i, triangles := tr,
           position_injective := fun i j eq => Subtype.ext ((c.left (K.vertices_subset_space i.2)).symm.trans
             ((congrArg c.lift eq).trans (c.left (K.vertices_subset_space j.2)))),
           card_triangle := fun u hu => (mem.mp hu).2, affineIndependent_triangle := ?_, triangle_inter := ?_ }
  · intro u hu
    let e : u ↪ sourceVertices u := {
      toFun := fun i => ⟨i.val.val,Finset.mem_map_of_mem _ i.2⟩
      inj' := fun i j eq => Subtype.ext (Subtype.ext (congrArg (fun z : sourceVertices u => (z : R3)) eq)) }
    exact (c.independent (mem.mp hu).1).comp_embedding e
  · intro u hu v hv
    rw [c.projected_hull,c.projected_hull,c.projected_hull,
      ← c.left.injOn.image_inter (K.convexHull_subset_space (mem.mp hu).1) (K.convexHull_subset_space (mem.mp hv).1),
      K.convexHull_inter_convexHull (mem.mp hu).1 (mem.mp hv).1]
    simp only [sourceVertices,Finset.map_inter,Finset.coe_inter]

theorem mem_planeMesh [Fintype K.vertices] {u : Finset K.vertices} :
    u ∈ c.planeMesh.triangles ↔ sourceVertices u ∈ K.faces ∧ u.card = 3 := by
  classical
  change u ∈ Finset.univ.filter _ ↔ _
  simp

theorem planeMesh_support [Fintype K.vertices] (pure : ∀ x ∈ K.space,
    ∃ s ∈ K.faces, s.card = 3 ∧ x ∈ convexHull ℝ (s : Set R3)) :
    c.planeMesh.toPlaneComplex.support = c.project '' K.space := by
  classical
  rw [TriangleMesh.toPlaneComplex_support]
  apply Subset.antisymm
  · rintro z hz
    obtain ⟨u,hu,hz⟩ := mem_iUnion₂.mp hz
    have h : z ∈ c.project '' convexHull ℝ (sourceVertices u : Set R3) := by
      rw [← c.projected_hull u]
      exact hz
    exact image_mono (K.convexHull_subset_space (c.mem_planeMesh.mp hu).1) h
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨s,hs,sc,hxs⟩ := pure x hx
    let u := Finset.subtype (· ∈ K.vertices) s
    have lift : sourceVertices u = s := Finset.subtype_map_of_mem (p := (· ∈ K.vertices))
      (fun i hi => K.vertices_eq.symm ▸ mem_iUnion₂.mpr ⟨s,hs,hi⟩)
    have card : u.card = s.card := by rw [← lift,sourceVertices,Finset.card_map]
    refine mem_iUnion₂.mpr ⟨u,c.mem_planeMesh.mpr ⟨lift ▸ hs,card.trans sc⟩,?_⟩
    change c.project x ∈ convexHull ℝ ((fun i : K.vertices => c.project i) '' u)
    rw [c.projected_hull,lift]
    exact mem_image_of_mem _ hxs

end PlanarCoordinates

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
