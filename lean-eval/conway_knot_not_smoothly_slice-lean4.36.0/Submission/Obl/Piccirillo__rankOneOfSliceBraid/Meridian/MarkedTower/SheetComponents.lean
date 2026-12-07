-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/SheetComponents.lean.
-- Adapted from o150/x0392 at 715ed45, SheetComponents.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.AdaptedNeighborhood

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

private theorem component_open_of_finite_cover {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (K : ι → Set X) (cl : ∀ i, IsClosed (K i)) (pc : ∀ i, IsPreconnected (K i))
    (cover : ∀ x, ∃ i, x ∈ K i) (x : X) : IsOpen (connectedComponent x) := by
  classical
  let J := {i | Disjoint (K i) (connectedComponent x)}
  have eq : (connectedComponent x)ᶜ = ⋃ i ∈ J, K i := by
    ext y
    constructor
    · intro out
      obtain ⟨i,hi⟩ := cover y
      refine mem_iUnion₂.mpr ⟨i,disjoint_left.mpr (fun z hz hzx => ?_),hi⟩
      apply out
      rw [connectedComponent_eq hzx]
      exact (pc i).subset_connectedComponent hz hi
    · intro hy
      obtain ⟨i,dis,hi⟩ := mem_iUnion₂.mp hy
      exact fun hc => disjoint_left.mp dis hi hc
  apply isClosed_compl_iff.mp
  rw [eq]
  exact J.toFinite.isClosed_biUnion (fun i _ => cl i)

/-- Finite polyhedral sheets have open components, even when a physical
projection identifies distinct sheets. -/
theorem HasSheetPresentation.open_component {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} {S : Set Y} (s : HasSheetPresentation q S) (x : S) :
    IsOpen (connectedComponent x) := by
  classical
  obtain ⟨n,P,p⟩ := s
  obtain ⟨G,adapt⟩ := HasCutPlanes.finite_family (fun i => (P i).base) (fun i => (P i).cuts)
  let A := ofForms G
  have fit := adapt A (fun _ h => mem_ofForms h)
  let F := PolyhedralSheet.triangulate P A fit
  let familyFinite (i : Fin n) : Fintype (complex A (P i).base).faces := (faces_finite ..).fintype
  let : Fintype (PolyhedralSheet.SimplexIndex P A) := inferInstanceAs
    (Fintype (Σ i : Fin n, (complex A (P i).base).faces))
  have space : F.space = S := (PolyhedralSheet.triangulate_space P A fit).trans p
  let K (i : PolyhedralSheet.SimplexIndex P A) := F.sheet i '' F.hull i
  have ks (i) : K i ⊆ S := space ▸ subset_iUnion K i
  have cl (i) : IsCompact (K i) :=
    ((F.simplex i).finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn (F.continuous i)
  have co (i) : IsPreconnected (K i) := (convex_convexHull ℝ _).isPreconnected.image _ (F.continuous i)
  apply component_open_of_finite_cover (fun i => (Subtype.val ⁻¹' K i : Set S))
    (fun i => (cl i).isClosed.preimage continuous_subtype_val)
  · intro i
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe,inter_eq_right.mpr (ks i)]
    exact co i
  · intro y
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show y.val ∈ ⋃ i, K i from space.symm ▸ y.property)
    exact ⟨i,hi⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
