-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/FiniteFiberDisk.lean.
-- Adapted from o150/x0392 at 715ed45, FiniteFiberDisk.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.NondegenerateInterpolation
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolyhedralTarget

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ)
open Set Metric Topology Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- A proper PL approximation with finite fibers and an embedded untouched rim collar.
It is injective on each simplex and stays in a compact polyhedral target. -/
theorem finite_fiber_disk_in_polyhedral_target {D B U : Set R3} (hd : IsCompact D) (cd : HasCutPlanes D)
    (cb : IsCompact B) (hb : HasCutPlanes B) (sub : D ⊆ B) (h : R3 ≃ₜ R3)
    (good : ∀ x ∈ D ∩ frontier B, Germ h x) (op : IsOpen U) (allowed : h '' D ⊆ U)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (P : Set R3) (q : R3 → R3) (K : SimplicialComplex ℝ R3) (W : Set R3),
      IsCompact P ∧ HasCutPlanes P ∧ P ⊆ (h '' B) ∩ U ∧
      K.faces.Finite ∧ K.space = D ∧ ContinuousOn q D ∧
      (∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn q L (convexHull ℝ (s : Set R3)) ∧
        InjOn q (convexHull ℝ (s : Set R3))) ∧
      (∀ y, (D ∩ q ⁻¹' {y}).Finite) ∧
      IsOpen W ∧ D ∩ frontier B ⊆ W ∧ EqOn q h (D ∩ W) ∧
      (∀ x ∈ D ∩ W, ∀ y ∈ D, q x = q y → x = y) ∧
      MapsTo q (D ∩ frontier B) (frontier P) ∧ MapsTo q (D \ frontier B) (interior P) ∧
      ∀ x ∈ D, dist (q x) (h x) < ε := by
  obtain ⟨P,cp,cuts,inside,da,rim⟩ := polyhedral_target_pair hd cb hb sub h good op allowed
  let A := h ⁻¹' P
  obtain ⟨C,W,δ,hC,cg,ow,rw',hδ,place⟩ :=
    proper_approximation_tolerance hd da h (rim.symm ▸ good)
  obtain ⟨q,K,G,hK,space,cont,aff,_,fixed,agree,near⟩ :=
    interpolate_nondegenerate hd cd hC h cg (lt_min he hδ)
  obtain ⟨eq,one,inner⟩ := place q (agree.mono (inter_subset_inter_right _ fixed))
    (fun x hx => (near x hx).trans_le (min_le_right ..))
  have fibers (y) : (D ∩ q ⁻¹' {y}).Finite := space ▸ finite_fiber_of_injOn_faces K hK
    (fun s hs => (aff s hs).choose_spec.2) y
  have small (x) (hx : x ∈ D) := (near x hx).trans_le (min_le_left ε δ)
  rw [rim] at rw'
  refine ⟨P,q,K,W,cp,cuts,inside,hK,space,cont,aff,fibers,ow,rw',eq,one,?_,?_,small⟩
  · intro x hx
    rw [eq ⟨hx.1,rw' hx⟩]
    have hf := (show x ∈ D ∩ frontier A from rim.symm ▸ hx).2
    change x ∈ h ⁻¹' frontier P
    rwa [h.preimage_frontier]
  · intro x hx
    have hi := inner (show x ∈ D \ frontier A from ⟨hx.1,fun hz => hx.2 (show x ∈ D ∩ frontier B from rim ▸ ⟨hx.1,hz⟩).2⟩)
    rwa [show interior A = h ⁻¹' interior P from (h.preimage_interior _).symm,h.image_preimage] at hi

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
