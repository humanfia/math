import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.RelativeLevel
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.RelativeTower

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory
open Lib.LiftedPolyhedra Lib.LiftedPolyhedra.MarkedWeights Lib.PolyhedralRegions

/-- The terminal lifted disk has a compact region in the chosen physical
side. Exactly the original wall parameters land on its frontier, and every
double cover of the clipped region admits a section. -/
theorem terminal_clipped_of_complex (M : SimplicialComplex ℝ R3) (finite : M.faces.Finite)
    [CompactSpace M.space] [SimplyConnectedSpace M.space] [LocallyPathConnectedSpace M.space]
    (f : C(R3,R3)) (forms : ∀ s ∈ M.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ (s : Set R3)))
    (initial : LiftedDisk (f.restrict M.space)) (allowed : (L : LiftedDisk (f.restrict M.space)) → Set L.ambient → Prop) :
    ∃ L : LiftedDisk (f.restrict M.space), Relation.ReflTransGen (DiskTowerStep allowed) initial L ∧
      ∀ (_ : ∀ O : Set L.ambient, IsOpen O → range L.disk ⊆ O → allowed L O),
      ∀ W : Set L.ambient, IsOpen W → range L.disk ⊆ W → ∀ (P : Set R3), IsClosed P → HasCutPlanes P → MapsTo f M.space P →
      ∃ T : RelativeNeighborhoodMesh L.projection (range L.disk) W (fun _ : Unit => P),
        IsCompact (T.region ()) ∧ T.region () ⊆ W ∩ L.projection ⁻¹' P ∧ DoubleCoverSections (T.region ()) ∧
        ∀ x : M.space, L.disk x ∈ frontier (T.region ()) ↔ f x.val ∈ frontier P := by
  classical
  obtain ⟨L,reach,term⟩ := terminal_of_complex M finite f forms initial allowed
  refine ⟨L,reach,?_⟩
  let := L.hausdorff
  intro admissible
  obtain ⟨N,_,splitN⟩ := term univ isOpen_univ (subset_univ _) (fun O op sub _ => admissible O op sub)
  obtain ⟨e,_⟩ := homotopy_equiv_of_strong_retraction (N.contains.trans interior_subset) N.deform N.continuous_deform
    N.at_zero N.at_one N.fixed
  have splitS := sections_of_equiv e.symm splitN
  obtain ⟨B,images⟩ := sheets_of_lifted_complex M f forms L
  let := finite.fintype
  intro W op into P closed cuts all
  have meshes := relative_neighborhood_mesh L.localProjection B op (images.subset.trans into) (fun _ : Unit => P)
    (fun _ => closed) (fun _ => cuts)
  rw [images] at meshes
  obtain ⟨T⟩ := meshes
  have side : range L.disk ⊆ L.projection ⁻¹' P := by
    rintro _ ⟨x,rfl⟩
    change L.projection (L.disk x) ∈ P
    rw [L.projects]
    exact all x.property
  obtain ⟨d,_⟩ := T.region_equiv () side
  refine ⟨T,T.region_compact L.projection.continuous () closed,?_,sections_of_equiv d splitS,?_⟩
  · intro y hy
    exact ⟨(T.level_subset (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hy.1)).2,hy.2⟩
  · intro x
    exact (T.marked_frontier L.localProjection () side (mem_range_self x)).trans (by rw [L.projects]; rfl)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
