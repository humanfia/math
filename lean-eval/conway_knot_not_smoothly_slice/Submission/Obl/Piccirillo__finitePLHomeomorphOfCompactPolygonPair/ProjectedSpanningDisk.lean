import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EngulfTriangulatedDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TopologicalDiskTriangulation

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Metric Function Geometry LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane IsTriangle)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- A continuous map of a closed plane triangle into the plane which fixes
its boundary reaches every point of the triangle. -/
theorem covers_triangle_of_fixed_rim {A : Set Plane} (hA : IsTriangle A) (f : A → Plane)
    (cf : Continuous f) (fix : ∀ x : A, x.val ∈ frontier A → f x = x.val) :
    A ⊆ range f := by
  intro y hy
  by_cases interiorY : y ∈ interior A
  · by_contra miss
    obtain ⟨R,cr,rf⟩ := DiskModel.exists_radial_retraction_to_frontier
      hA.convex hA.isCompact.isBounded interiorY
    let lift (x : A) : {q : Plane // q ≠ y} := ⟨f x,fun eq => miss ⟨x,eq⟩⟩
    apply DiskModel.IsTriangle.no_retraction hA
    refine ⟨R ∘ lift,cr.comp (cf.subtype_mk _),?_⟩
    intro z
    have nz : z.val ≠ y := fun eq => disjoint_left.mp disjoint_interior_frontier interiorY (eq ▸ z.property)
    have ez : lift ⟨z.val,hA.isCompact.isClosed.frontier_subset z.property⟩ = ⟨z.val,nz⟩ :=
      Subtype.ext (fix _ z.property)
    exact (congrArg R ez).trans (rf z)
  · exact ⟨⟨y,hy⟩,fix _ ⟨subset_closure hy,interiorY⟩⟩

/-- A triangular meridian with a marked planar projection forces its finite
PL spanning disk to intersect every projected fiber over the base triangle.
The disk stays inside the specified open set. -/
theorem projected_pl_spanning_disk (p : AffineBasis (Fin 3) ℝ Plane) (P : PLKnot)
    (simple : P.IsSimple) {W : Set R3} (ow : IsOpen W)
    (disk : C(↥(closedBall (0:ℂ) 1),R3)) (di : Injective disk) (inside : range disk ⊆ W)
    (edge : disk '' {z | ‖z.val‖ = 1} = P.image)
    (j : Plane → R3) (cj : ContinuousOn j (frontier (convexHull ℝ (range p))))
    (ij : InjOn j (frontier (convexHull ℝ (range p))))
    (rim : j '' frontier (convexHull ℝ (range p)) = P.image)
    (F : Finset (Plane →ᵃ[ℝ] R3)) (forms : ∀ x ∈ frontier (convexHull ℝ (range p)),
      ∃ L ∈ F, j x = L x) (π : C(R3,Plane))
    (proj : ∀ x ∈ frontier (convexHull ℝ (range p)), π (j x) = x) :
    ∃ (T : SimplicialComplex ℝ R3) (_ : T.faces.Finite)
      (e : convexHull ℝ (range p) ≃ₜ T.space), T.space ⊆ W ∧ ChartFormulas e ∧
      (∀ x : convexHull ℝ (range p), x.val ∈ frontier (convexHull ℝ (range p)) → (e x).val = j x.val) ∧
      convexHull ℝ (range p) ⊆ π '' T.space := by
  let A := convexHull ℝ (range p)
  have hA : IsTriangle A := ⟨p,p.ind,rfl⟩
  have tri := triangulated_disk_of_topological_disk P simple ow disk di inside edge
  obtain ⟨T,ft,d,_,body,mark⟩ := triangulated_disk_of_plane_rim tri hA.isCompact hA.convex
    ⟨_,p.centroid_mem_interior_convexHull⟩ cj ij rim
  obtain ⟨e,boundary,ef,_⟩ := DiskModel.triangle_chart T ft hA d F fun x hx =>
    (forms x.val hx).imp fun L h => ⟨h.1,(mark x hx).trans h.2⟩
  have fixed (x : A) (hx : x.val ∈ frontier A) : π (e x).val = x.val :=
    (congrArg π ((boundary x hx).trans (mark x hx))).trans (proj _ hx)
  refine ⟨T,ft,e,body,ef,fun x hx => (boundary x hx).trans (mark x hx),?_⟩
  intro y hy
  obtain ⟨x,hx⟩ := covers_triangle_of_fixed_rim hA _
    (π.continuous.comp (continuous_subtype_val.comp e.continuous)) fixed hy
  exact ⟨(e x).val,(e x).property,hx⟩

/-- A chosen fiber can meet the PL replacement only in a preassigned
endpoint neighborhood. The marked boundary forces at least one such meeting. -/
theorem localized_fiber_crossing (p : AffineBasis (Fin 3) ℝ Plane) (P : PLKnot)
    (simple : P.IsSimple) {W V : Set R3} (ow : IsOpen W) (ov : IsOpen V)
    (disk : C(↥(closedBall (0:ℂ) 1),R3)) (di : Injective disk) (inside : range disk ⊆ W)
    (edge : disk '' {z | ‖z.val‖ = 1} = P.image)
    (j : Plane → R3) (cj : ContinuousOn j (frontier (convexHull ℝ (range p))))
    (ij : InjOn j (frontier (convexHull ℝ (range p))))
    (rim : j '' frontier (convexHull ℝ (range p)) = P.image)
    (F : Finset (Plane →ᵃ[ℝ] R3)) (forms : ∀ x ∈ frontier (convexHull ℝ (range p)),
      ∃ L ∈ F, j x = L x) (π : C(R3,Plane))
    (proj : ∀ x ∈ frontier (convexHull ℝ (range p)), π (j x) = x)
    (y : Plane) (hy : y ∈ convexHull ℝ (range p)) (cap : ∀ z, π (disk z) = y → disk z ∈ V) :
    ∃ (T : SimplicialComplex ℝ R3) (_ : T.faces.Finite)
      (d : convexHull ℝ (range p) ≃ₜ T.space), T.space ⊆ W ∧ ChartFormulas d ∧
      (∀ x : convexHull ℝ (range p), x.val ∈ frontier (convexHull ℝ (range p)) → (d x).val = j x.val) ∧
      (T.space ∩ π ⁻¹' {y}).Nonempty ∧ T.space ∩ π ⁻¹' {y} ⊆ V := by
  let allowed := W ∩ ((π ⁻¹' {y})ᶜ ∪ V)
  have oa : IsOpen allowed := ow.inter (((isClosed_singleton.preimage π.continuous).isOpen_compl).union ov)
  have safe : range disk ⊆ allowed := by
    rintro _ ⟨z,rfl⟩
    refine ⟨inside (mem_range_self z),?_⟩
    by_cases eq : π (disk z) = y
    · exact Or.inr (cap z eq)
    · exact Or.inl eq
  obtain ⟨T,ft,d,sub,df,mark,surj⟩ := projected_pl_spanning_disk p P simple oa disk di safe edge
    j cj ij rim F forms π proj
  obtain ⟨x,hx,hit⟩ := surj hy
  exact ⟨T,ft,d,sub.trans inter_subset_left,df,mark,⟨x,hx,hit⟩,
    fun q hq => ((sub hq.1).2).resolve_left (fun no => no hq.2)⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
