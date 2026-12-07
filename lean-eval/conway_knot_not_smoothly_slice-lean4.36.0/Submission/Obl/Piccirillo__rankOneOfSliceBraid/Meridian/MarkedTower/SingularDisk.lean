-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/SingularDisk.lean.
-- Adapted from o150/x0392 at 715ed45, SingularDisk.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.RelativeMesh
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.VertexInterpolation

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ isOpen_germ)
open Set Metric Topology Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- Interpolating the original map preserves its values on a neighborhood
of the mark and approximates its values uniformly on the whole polyhedron. -/
theorem interpolate_relative {D C : Set R3} (hd : IsCompact D) (cuts : HasCutPlanes D)
    (hc : IsCompact C) (f : R3 → R3) (cf : Continuous f) (good : ∀ x ∈ C, Germ f x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (q : R3 → R3) (K : SimplicialComplex ℝ R3) (W : Set R3),
      K.faces.Finite ∧ K.space = D ∧ ContinuousOn q D ∧
      (∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn q L (convexHull ℝ (s : Set R3))) ∧
      IsOpen W ∧ C ⊆ W ∧ EqOn q f (D ∩ W) ∧ ∀ x ∈ D, dist (q x) (f x) < ε := by
  obtain ⟨P,K,J,_,inside,fin,space,sub,patch,aff,small⟩ :=
    relative_mesh hd cuts hc f cf good (half_pos he)
  obtain ⟨q,cont,samples⟩ := interpolate_mesh K fin f
  refine ⟨q,K,interior P,fin,space,space ▸ cont,fun s hs => ?_,isOpen_interior,inside,?_,?_⟩
  · obtain ⟨L,eq,_⟩ := samples s hs
    exact ⟨L,eq⟩
  · intro x hx
    have hxJ : x ∈ J.space := by rw [patch]; exact ⟨hx.1,interior_subset hx.2⟩
    obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp hxJ
    obtain ⟨A,hA⟩ := aff s hs
    obtain ⟨L,eq,vert⟩ := samples s (sub hs)
    have same : EqOn L A (s : Set R3) := vert.trans (hA.mono (subset_convexHull ℝ _))
    exact (eq hx).trans ((AffineMap.eqOn_affineSpan same (convexHull_subset_affineSpan _ hx)).trans
      (hA hx).symm)
  · intro x hx
    obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp (space.symm ▸ hx)
    obtain ⟨z,oneBall⟩ := small s hs
    obtain ⟨L,eq,vert⟩ := samples s hs
    have vin : L '' (s : Set R3) ⊆ ball z (ε / 2) := by
      rintro _ ⟨v,hv,rfl⟩
      rw [vert hv]
      exact oneBall (subset_convexHull ℝ _ hv)
    have hxL : L x ∈ convexHull ℝ (L '' (s : Set R3)) := by
      rw [← L.image_convexHull]
      exact mem_image_of_mem _ hx
    have near : L x ∈ ball z (ε / 2) := convexHull_min vin (convex_ball z _) hxL
    rw [eq hx]
    calc
      dist (L x) (f x) ≤ dist (L x) z + dist z (f x) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (mem_ball.mp near) (by simpa only [dist_comm z (f x)] using mem_ball.mp (oneBall hx))
      _ = ε := add_halves _

/-- A uniform tolerance away from a compact fixed collar enforces properness
and prevents any other point of the disk from mapping onto the smaller collar. -/
theorem proper_approximation_tolerance {D B : Set R3} (hd : IsCompact D) (sub : D ⊆ B)
    (h : R3 ≃ₜ R3) (good : ∀ x ∈ D ∩ frontier B, Germ h x) :
    ∃ (C W : Set R3) (δ : ℝ), IsCompact C ∧ (∀ x ∈ C, Germ h x) ∧
      IsOpen W ∧ D ∩ frontier B ⊆ W ∧ 0 < δ ∧
      ∀ q : R3 → R3, EqOn q h (D ∩ C) → (∀ x ∈ D, dist (q x) (h x) < δ) →
        EqOn q h (D ∩ W) ∧ (∀ x ∈ D ∩ W, ∀ y ∈ D, q x = q y → x = y) ∧
        MapsTo q (D \ frontier B) (h '' interior B) := by
  let R := D ∩ frontier B
  have cR : IsCompact R := hd.inter_right isClosed_frontier
  obtain ⟨A,cA,_,rim,aG⟩ := polyhedral_neighborhood cR (isOpen_germ h) good
  obtain ⟨C,cC,_,aC,cG⟩ := polyhedral_neighborhood cA (isOpen_germ h) aG
  let E := D \ interior C
  have cE : IsCompact E := hd.diff isOpen_interior
  let V := (h '' interior B) \ h '' A
  have op : IsOpen V := (h.isOpenMap _ isOpen_interior).sdiff (cA.image h.continuous).isClosed
  have eV : h '' E ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    have nf : x ∉ frontier B := fun hf => hx.2 (aC (interior_subset (rim ⟨hx.1,hf⟩)))
    have ib : x ∈ interior B := by
      by_contra hn
      exact nf ⟨subset_closure (sub hx.1),hn⟩
    exact ⟨mem_image_of_mem h ib,fun hh => hx.2 (aC (h.injective.mem_set_image.mp hh))⟩
  obtain ⟨r,hr,clear⟩ := (cE.image h.continuous).exists_cthickening_subset_open op eV
  refine ⟨C,interior A,r,cC,cG,isOpen_interior,rim,hr,?_⟩
  intro q atC approx
  have inV {x : R3} (hx : x ∈ E) : q x ∈ V := clear <|
    mem_cthickening_of_dist_le _ (h x) _ _ (mem_image_of_mem h hx)
      (approx x hx.1).le
  have aSub : interior A ⊆ C := interior_subset.trans (aC.trans interior_subset)
  refine ⟨atC.mono (inter_subset_inter_right _ aSub),?_,?_⟩
  · intro x hx y hy same
    have ex := atC ⟨hx.1,aSub hx.2⟩
    by_cases yc : y ∈ interior C
    · exact h.injective (ex.symm.trans (same.trans (atC ⟨hy,interior_subset yc⟩)))
    · exact ((inV ⟨hy,yc⟩).2 (same ▸ ex.symm ▸ mem_image_of_mem h (interior_subset hx.2))).elim
  · intro x hx
    by_cases xc : x ∈ interior C
    · rw [atC ⟨hx.1,interior_subset xc⟩]
      apply mem_image_of_mem
      by_contra hn
      exact hx.2 ⟨subset_closure (sub hx.1),hn⟩
    · exact (inV ⟨hx.1,xc⟩).1

/-- A proper singular PL disk in the given image ball, with a collar which is
disjoint from all the double points, can be chosen arbitrarily close to the
original embedded disk. The same statement holds for any compact polyhedron
in a closed set, relative to its intersection with the frontier. -/
theorem relative_singular_disk {D B : Set R3} (hd : IsCompact D) (cut : HasCutPlanes D)
    (sub : D ⊆ B) (h : R3 ≃ₜ R3) (good : ∀ x ∈ D ∩ frontier B, Germ h x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (q : R3 → R3) (K : SimplicialComplex ℝ R3) (W : Set R3),
      K.faces.Finite ∧ K.space = D ∧ ContinuousOn q D ∧
      (∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn q L (convexHull ℝ (s : Set R3))) ∧
      IsOpen W ∧ D ∩ frontier B ⊆ W ∧ EqOn q h (D ∩ W) ∧
      (∀ x ∈ D ∩ W, ∀ y ∈ D, q x = q y → x = y) ∧
      MapsTo q (D \ frontier B) (h '' interior B) ∧ ∀ x ∈ D, dist (q x) (h x) < ε := by
  obtain ⟨C,W,δ,hC,cg,ow,rim,hδ,place⟩ := proper_approximation_tolerance hd sub h good
  obtain ⟨q,K,G,fin,space,cont,aff,_,fixed,eq,near⟩ :=
    interpolate_relative hd cut hC h h.continuous cg (lt_min he hδ)
  obtain ⟨same,one,side⟩ := place q (eq.mono (inter_subset_inter_right _ fixed))
    (fun x hx => (near x hx).trans_le (min_le_right ..))
  exact ⟨q,K,W,fin,space,cont,aff,ow,rim,same,one,side,fun x hx => (near x hx).trans_le (min_le_left ..)⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
