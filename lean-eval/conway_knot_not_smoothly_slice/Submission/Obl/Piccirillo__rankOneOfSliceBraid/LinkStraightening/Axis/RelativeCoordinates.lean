-- Adapted from this LOT tree, o154/x0408 at f8aa8bb, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RelativeCoordinates.lean.
import Submission.Lib.RelativeDiskApproximation
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.Clipping

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter Geometry LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Lib.RelativeDiskApproximation (polyhedral_neighborhood interpolate_relative)

/-- Approximate a continuous coordinate map on a compact set, with exact
agreement throughout a neighborhood of a marked compact set of PL germs.
Clamping to a large coordinate cube extends the mesh interpolation globally. -/
theorem relative_coordinate_approximation {S C : Set R3} (cS : IsCompact S) (cC : IsCompact C)
    (f : R3 → R3) (cf : Continuous f) (pl : ∀ x ∈ C, PLAt f x) {ε : ℝ} (he : 0 < ε) :
    ∃ (q : R3 → R3) (W : Set R3), Continuous q ∧ Formulas q ∧ IsOpen W ∧ C ⊆ W ∧
      EqOn q f W ∧ ∀ x ∈ S, dist (q x) (f x) < ε := by
  classical
  obtain ⟨R,hR,bound⟩ := (((cS.union cC).image cubeCoordinates.continuous).isBounded.subset_closedBall_lt 0 (0:Cube))
  let V := {x : R3 | ‖cubeCoordinates x‖ < R+1}
  have oV : IsOpen V := isOpen_lt cubeCoordinates.continuous.norm continuous_const
  have inV : S ∪ C ⊆ V := fun x hx => by
    have le : ‖cubeCoordinates x‖ ≤ R := by
      simpa only [mem_closedBall,dist_zero_right] using bound (mem_image_of_mem cubeCoordinates hx)
    exact lt_of_le_of_lt le (lt_add_one R)
  let c := clippedError (fun _ => R+1) id
  have cr : Continuous c := clippedError_continuous continuous_const continuous_id
  have Fc : Formulas c := clippedError_formulas (Formulas.const (R+1)) Formulas.id
  have same (x : R3) (hx : x ∈ V) : c x = x := clippedError_eq (show ‖cubeCoordinates x‖ ≤ R+1 from le_of_lt hx)
  let N := ‖cubeCoordinates.symm.toContinuousLinearMap‖ * (R+1)
  obtain ⟨D,cD,cuts,includes,_⟩ := polyhedral_neighborhood (isCompact_closedBall (0:R3) N)
    isOpen_univ (subset_univ _)
  have into (x : R3) : c x ∈ D := interior_subset (includes (by
    rw [mem_closedBall,dist_zero_right]
    exact clippedError_bound id (by linarith)))
  obtain ⟨p,K,U,fin,space,cp,forms,oU,sub,agree,approx⟩ := interpolate_relative cD cuts cC f cf pl he
  let := fin.to_subtype
  let := Fintype.ofFinite K.faces
  let A (s : K.faces) := (forms s.val s.property).choose
  have selection (y : R3) (hy : y ∈ D) : ∃ L ∈ Finset.univ.image A, p y = L y := by
    obtain ⟨s,hs,hit⟩ := K.mem_space_iff.mp (space ▸ hy)
    exact ⟨A ⟨s,hs⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),(forms s hs).choose_spec hit⟩
  obtain ⟨B,hB⟩ := Fc
  have Fq : Formulas (p ∘ c) := by
    refine ⟨Finset.image₂ AffineMap.comp (Finset.univ.image A) B,fun x => ?_⟩
    obtain ⟨L,hL,ex⟩ := selection (c x) (into x)
    obtain ⟨M,hM,ec⟩ := hB x
    exact ⟨_,Finset.mem_image₂.mpr ⟨L,hL,M,hM,rfl⟩,ex.trans (congrArg L ec)⟩
  refine ⟨p ∘ c,U ∩ V,continuousOn_univ.mp
    (cp.comp cr.continuousOn (fun x _ => into x)),
    Fq,oU.inter oV,fun x hx => ⟨sub hx,inV (Or.inr hx)⟩,fun x hx => ?_,fun x hx => ?_⟩
  · have eq := same x hx.2
    exact (congrArg p eq).trans (agree ⟨eq ▸ into x,hx.1⟩)
  · have eq := same x (inV (Or.inl hx))
    change dist (p (c x)) (f x) < ε
    rw [eq]
    exact approx x (eq ▸ into x)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
