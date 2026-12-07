import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.CoverTower
import Submission.Lib.LiftedPolyhedra

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Geometry LeanEval.KnotTheory
open Lib.PolyhedralRegions Lib.LiftedPolyhedra Lib.LiftedPolyhedra.MarkedWeights

/-- Each face of a lifted affine disk gives a single physical sheet. Their
union is exactly the image, including at coincident projected simplices. -/
theorem sheets_of_lifted_complex (M : SimplicialComplex ℝ R3) [Nonempty M.space]
    (f : C(R3,R3)) (forms : ∀ s ∈ M.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ (s : Set R3)))
    (L : LiftedDisk (f.restrict M.space)) :
    ∃ P : M.faces → PolyhedralSheet L.projection, (⋃ s, (P s).image) = range L.disk := by
  classical
  let := L.hausdorff
  let g (x : R3) := if hx : x ∈ M.space then L.disk ⟨x,hx⟩ else L.disk (Classical.arbitrary M.space)
  have eq (x : M.space) : g x.val = L.disk x := by simp [g,x.property]
  have cg : ContinuousOn g M.space :=
    continuousOn_iff_continuous_domRestrict.mpr (L.disk.continuous.congr (fun x => (eq x).symm))
  have proj (s : M.faces) : ∃ A : R3 →ᵃ[ℝ] R3, EqOn (L.projection ∘ g) A (convexHull ℝ (s.val : Set R3)) := by
    obtain ⟨A,hA⟩ := forms s.val s.property
    refine ⟨A,fun x hx => ?_⟩
    let y : M.space := ⟨x,M.convexHull_subset_space s.property hx⟩
    exact (congrArg L.projection (eq y)).trans ((L.projects y).trans (hA hx))
  have img : (⋃ s : M.faces, g '' convexHull ℝ (s.val : Set R3)) = range L.disk := by
    ext y
    constructor
    · intro hy
      obtain ⟨s,x,hx,rfl⟩ := mem_iUnion.mp hy
      let z : M.space := ⟨x,M.convexHull_subset_space s.property hx⟩
      exact ⟨z,(eq z).symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨s,hs,hx⟩ := M.mem_space_iff.mp x.property
      exact mem_iUnion.mpr ⟨⟨s,hs⟩,x.val,hx,eq x⟩
  choose A law using proj
  choose P images using fun s : M.faces => polyhedral_sheet_of_affine_lift L.localProjection s.val g
    (cg.mono (M.convexHull_subset_space s.property)) (A s) (law s)
  exact ⟨P,(iUnion_congr images).trans img⟩

/-- For a disk covered by affine faces, the terminal lift has a compact
collared manifold neighborhood supporting sections of every double cover. -/
theorem terminal_of_complex (M : SimplicialComplex ℝ R3) (finite : M.faces.Finite)
    [CompactSpace M.space] [SimplyConnectedSpace M.space] [LocallyPathConnectedSpace M.space]
    (f : C(R3,R3)) (forms : ∀ s ∈ M.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ (s : Set R3)))
    (initial : LiftedDisk (f.restrict M.space)) (allowed : (L : LiftedDisk (f.restrict M.space)) → Set L.ambient → Prop) :
    ∃ L : LiftedDisk (f.restrict M.space), Relation.ReflTransGen (DiskTowerStep allowed) initial L ∧
      ∀ U : Set L.ambient, IsOpen U → range L.disk ⊆ U →
        (∀ O : Set L.ambient, IsOpen O → range L.disk ⊆ O → O ⊆ U → allowed L O) →
        ∃ N : CollaredNeighborhood (range L.disk) U, HasHalfSpaceCharts N.carrier ∧ DoubleCoverSections N.carrier := by
  classical
  let := finite.fintype
  obtain ⟨L,reach,term⟩ := terminal_sections (rigidCoverOfAffine M f forms) initial allowed
  refine ⟨L,reach,?_⟩
  let := L.hausdorff
  obtain ⟨P,img⟩ := sheets_of_lifted_complex M f forms L
  intro U ou inside admissible
  have nb := lifted_polyhedron_neighborhood L.localProjection P ou (img.subset.trans inside)
  rw [img] at nb
  obtain ⟨N,charts⟩ := nb
  obtain ⟨e,same⟩ := N.interiorEquiv
  have op := isOpen_interior (s := N.carrier)
  exact ⟨N,charts,N.double_cover_sections (term _ N.contains op (admissible _ op N.contains
    (interior_subset.trans N.within)) e same)⟩

/-- A finite cover tower and its terminal manifold for an actual partially
defined PL map on any nonempty convex compact polyhedron. -/
theorem terminal_of_displacement {D U : Set R3} (compact : IsCompact D) (poly : HasCutPlanes D)
    (convex : Convex ℝ D) (ne : D.Nonempty) {p : R3 → R3} (disp : ScaledDisplacementOn p D)
    (op : IsOpen U) (into : MapsTo p D U) :
    ∃ f : C(R3,R3), EqOn f p D ∧ ∃ bound : range (f.restrict D) ⊆ U, ∃ L : LiftedDisk (f.restrict D),
      Relation.ReflTransGen (DiskTowerStep (fun _ _ => True)) (LiftedDisk.inOpen op bound) L ∧
      ∀ W : Set L.ambient, IsOpen W → range L.disk ⊆ W →
        ∃ N : CollaredNeighborhood (range L.disk) W, HasHalfSpaceCharts N.carrier ∧ DoubleCoverSections N.carrier := by
  obtain ⟨f,same⟩ := disp.continuous_rep
  obtain ⟨M,finite,space,forms,_⟩ := disp.triangulation compact poly (fun _ : Unit => D) (fun _ => Subset.rfl) (fun _ => poly)
  subst D
  let := isCompact_iff_compactSpace.mp compact
  let := convex.contractibleSpace ne
  let := convex.locallyPathConnectedSpace
  have bound : range (f.restrict M.space) ⊆ U := by
    rintro _ ⟨x,rfl⟩
    exact same x.property ▸ into x.property
  have ff (s : Finset R3) (hs : s ∈ M.faces) : ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ (s : Set R3)) := by
    obtain ⟨A,hA⟩ := forms s hs
    exact ⟨A,(same.mono (M.convexHull_subset_space hs)).trans hA⟩
  obtain ⟨L,reach,term⟩ := terminal_of_complex M finite f ff (LiftedDisk.inOpen op bound) (fun _ _ => True)
  exact ⟨f,same,bound,L,reach,fun W openW within => term W openW within (fun _ _ _ _ => trivial)⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
