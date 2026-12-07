-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TowerGeometry/Approximate.lean.
-- Adapted from o150/x0392 at 715ed45, TowerGeometry/Approximate.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.FiniteFiberDisk
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower.FaceParameters
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry.Section

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ)
open Set Function Topology Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry

/-- A proper planar parametrization of the singular PL approximation, carrying
the finite convex face cover used for ascent and the original clean rim band. -/
theorem proper_singular_section (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane)
    (h : R3 ≃ₜ R3) (germ : ∀ x ∈ sectionDisk b ∩ frontier (solid b), Germ h x) :
    ∃ f : C(triangle p,R3), (∃ n : ℕ, Nonempty (ConvexFaceCover (Fin n) f)) ∧
      (∃ F : Finset (Plane →ᵃ[ℝ] R3), ∀ z : triangle p, ∃ L ∈ F, f z = L z.val) ∧
      (∀ z : triangle p, z.val ∈ interior (triangle p) → f z ∈ h '' interior (solid b)) ∧
      ∃ W : Set Plane, IsOpen W ∧ frontier (triangle p) ⊆ W ∧
        (∀ z : triangle p, z.val ∈ W → f z = h (sectionMap b p z.val)) ∧
        ∀ z : triangle p, z.val ∈ W → ∀ w, f z = f w → z = w := by
  classical
  let D := sectionDisk b
  let B := solid b
  let T := triangle p
  let ι := sectionMap b p
  let sd : Finset R3 := {midpoint ℝ (b 0) (b 1),b 2,b 3}
  have de : D = convexHull ℝ (sd : Set R3) := by simp [D,sectionDisk,sd]
  have cpD := de.symm ▸ sd.finite_toSet.isCompact_convexHull ℝ
  have cutD := de.symm ▸ cuts_convexHull sd
  have cpB := (finite_range b).isCompact_convexHull ℝ
  have cutB : HasCutPlanes B := by
    simpa only [B,solid,Finset.coe_image,Finset.coe_univ,image_univ] using
      cuts_convexHull (Finset.univ.image b)
  obtain ⟨P,Q,K,V,_,_,within,finite,space,cq,aff,_,op,rv,agree,clean,_,inner,_⟩ :=
    finite_fiber_disk_in_polyhedral_target cpD cutD cpB cutB (sectionDisk_subset_solid b)
      h germ isOpen_univ (subset_univ _) zero_lt_one
  have disk (z : T) : ι z.val ∈ D := (sectionMap_image b p).subset (mem_image_of_mem ι z.property)
  have ct := (finite_range p).isCompact_convexHull ℝ
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp ct
  let u : C(T,R3) := ⟨fun z => ι z.val,ι.continuous_of_finiteDimensional.comp continuous_subtype_val⟩
  let f : C(T,R3) := ⟨fun z => Q (u z),cq.comp_continuous u.continuous disk⟩
  let k := (u.continuous.isClosedEmbedding ((leftInverse_sectionMap b p).injective.comp
    Subtype.val_injective)).isEmbedding.toHomeomorph
  have ks : range u = K.space := (T.range_domRestrict ι).trans ((sectionMap_image b p).trans space.symm)
  let e := k.trans (Homeomorph.setCongr ks)
  let pieces := parametrizedFaceCover e f Q (fun _ => rfl) aff
  let _ : Fintype K.faces := finite.fintype
  let j := (Fintype.equivFin K.faces).symm
  let cover : ConvexFaceCover (Fin (Fintype.card K.faces)) f := {
    sheet := fun i => pieces.sheet (j i)
    covers := fun z => by obtain ⟨s,hs⟩ := pieces.covers z; exact ⟨j.symm s,by simpa only [j.apply_symm_apply] using hs⟩
    compact := fun i => pieces.compact (j i)
    inj := fun i => pieces.inj (j i)
    convex := fun i => pieces.convex (j i) }
  choose L good using (fun s : K.faces => aff s.val s.property)
  let F := Finset.univ.image (fun s : K.faces => (L s).comp ι)
  refine ⟨f,⟨_,⟨cover⟩⟩,⟨F,fun z => ?_⟩,fun z hz => ?_,ι ⁻¹' V,
    op.preimage ι.continuous_of_finiteDimensional,fun x hx => ?_,fun z hz => agree ⟨disk z,hz⟩,
    fun z hz w eq => Subtype.ext ((leftInverse_sectionMap b p).injective (clean _ ⟨disk z,hz⟩ _ (disk w) eq))⟩
  · obtain ⟨s,hs⟩ := pieces.covers z
    exact ⟨(L s).comp ι,Finset.mem_image_of_mem _ (Finset.mem_univ s),(good s).1 hs⟩
  · have zB : ι z.val ∈ interior B := (sectionMap_interior b p z.val).mpr hz
    have val := inner (show ι z.val ∈ D \ frontier B from ⟨disk z,fun hc => hc.2 zB⟩)
    have hinc : P ⊆ h '' B := within.trans inter_subset_left
    exact (h.image_interior B).symm.subset (interior_mono hinc val)
  · have zT : x ∈ T := ct.isClosed.frontier_subset hx
    exact rv ⟨disk ⟨x,zT⟩,(sectionMap_frontier b p zT).mpr hx⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry
