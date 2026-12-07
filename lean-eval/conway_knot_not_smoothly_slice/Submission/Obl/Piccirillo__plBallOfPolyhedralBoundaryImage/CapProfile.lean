-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CapProfile.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DiskPush
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CompareRoofs
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FacetRoof
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalSchoenflies

/-! Upper and lower caps with a prescribed polygonal roof profile. -/

open Set LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- Prescribe the shape of the displacement roof on a clean disk. One positive
constant makes both caps and the supporting isotopy thin enough to miss the obstacle. -/
theorem push_disk_profile {S : Set R3} (hS : HasCutPlanes S) (q : Frame) (c : ℝ)
    (J : PolygonalCircle) (hcut : J.closedRegion ∩ (level q c) ⁻¹' S = J.carrier)
    {f : SlicePlane → ℝ} (fc : Continuous f) (ff : Formulas f)
    (hp : ∀ z, 0 ≤ f z) (hpos : ∀ z, 0 < f z ↔ z ∈ J.interiorRegion)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℝ) (e : R3 ≃ₜ R3), 0 < a ∧ AffineCharts e ∧ EqOn e id S ∧
      (∀ z, 3 * (a * f z) ≤ ε) ∧
      (∀ z, e (level q c z) = q.symm (z,c+a*f z) ∧
        e.symm (level q c z) = q.symm (z,c-a*f z)) ∧
      (∀ z t, 3 * (a * f z) ≤ |t-c| → e (q.symm (z,t)) = q.symm (z,t)) ∧
      ∀ z t, |t| ≤ 3*(a*f z) → (q.symm (z,c+t) ∈ S ↔ level q c z ∈ S) := by
  obtain ⟨b,bc,bf,br,bz,bs⟩ := vertical_clearance hS q c hε
  have hz (z : SlicePlane) (he : b z = 0) : f z ≤ 0 := by
    by_contra! hn
    have hin := (hpos z).mp hn
    have hd : z ∈ J.closedRegion := J.closedRegion_eq_union ▸ Or.inl hin
    have hnot : z ∈ J.carrierᶜ := J.interior_union_exterior ▸
      (Or.inl hin : z ∈ J.interiorRegion ∪ J.exteriorRegion)
    exact hnot (hcut ▸ (⟨hd,(bz z).mp he⟩ : z ∈ J.closedRegion ∩ (level q c) ⁻¹' S))
  obtain ⟨m,hm,hmb⟩ := compare_plane_roofs q J.isCompact_closedRegion fc bc ff bf
    (fun z => (br z).1) hz
  let a := m / 3
  have ha : 0 < a := div_pos hm (by norm_num)
  have ha3 : 3*a = m := by dsimp [a]; ring
  have hb (z : SlicePlane) : 3*(a*f z) ≤ b z := by
    rw [← mul_assoc,ha3]
    by_cases hs : z ∈ J.closedRegion
    · exact hmb z hs
    · have hf : f z ≤ 0 := le_of_not_gt (fun he => hs
        (J.closedRegion_eq_union ▸ Or.inl ((hpos z).mp he)))
      exact (mul_nonpos_of_nonneg_of_nonpos hm.le hf).trans (br z).1
  obtain ⟨e,ef,etop,efix⟩ := displace_graphs q c (h := fun z => a*f z)
    (continuous_const.mul fc) (ff.smul a) (fun z => mul_nonneg ha.le (hp z))
  have avoid (z t) (ht : |t| ≤ 3*(a*f z)) := bs z t (ht.trans (hb z))
  refine ⟨a,e,ha,ef,?_,fun z => (hb z).trans (br z).2,etop,efix,avoid⟩
  intro x hx
  let z := (q x).1
  let t := (q x).2
  have hx' : q.symm (z,t) = x := q.symm_apply_apply x
  rw [← hx'] at hx ⊢
  apply efix
  by_contra! hsmall
  have hs : q.symm (z,c+(t-c)) ∈ S := by rwa [add_sub_cancel]
  have hzero := (bz z).mpr ((avoid z _ hsmall.le).mp hs)
  linarith [hb z,abs_nonneg (t-c)]

/-- The height on a triangle with a single peak at its centroid, extended by zero. -/
noncomputable def triangleRoof (b : AffineBasis (Fin 3) ℝ SlicePlane) (z : SlicePlane) :=
  max 0 (FacetRoof.height b z)

theorem triangleRoof_continuous (b : AffineBasis (Fin 3) ℝ SlicePlane) :
    Continuous (triangleRoof b) := continuous_const.sup (FacetRoof.continuous_height b)

theorem triangleRoof_formulas (b : AffineBasis (Fin 3) ℝ SlicePlane) :
    Formulas (triangleRoof b) := (Formulas.const 0).max (FacetRoof.formulas_height b)

theorem triangleRoof_pos (b : AffineBasis (Fin 3) ℝ SlicePlane) (z : SlicePlane) :
    0 < triangleRoof b z ↔ z ∈ interior (convexHull ℝ (range b)) := by
  simpa only [triangleRoof,lt_max_iff,lt_self_iff_false,false_or] using FacetRoof.height_pos b z

/-- A plane PL coordinate change makes the polygonal cutting disk triangular.
The same height profile can consequently be used for the upper and lower cut caps. -/
theorem polygonal_roof (J : PolygonalCircle) :
    ∃ (u : SlicePlane ≃ₜ SlicePlane) (b : AffineBasis (Fin 3) ℝ SlicePlane),
      AffineCharts u ∧ u '' J.closedRegion = convexHull ℝ (range b) ∧
      u '' J.carrier = frontier (convexHull ℝ (range b)) ∧
      ∀ z, 0 < triangleRoof b (u z) ↔ z ∈ J.interiorRegion := by
  obtain ⟨u,hu,⟨C,hC,hrim,hreg⟩,-⟩ := J.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  obtain ⟨v,hv,he⟩ := hC
  let b : AffineBasis (Fin 3) ℝ SlicePlane :=
    ⟨v,hv,(hv.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)⟩
  have hd : u '' J.closedRegion = convexHull ℝ (range b) := hreg.trans he
  refine ⟨u,b,hu,hd,hrim.trans (congrArg frontier he),fun z => ?_⟩
  rw [triangleRoof_pos,← hd,← u.image_interior,J.interior_closedRegion]
  exact u.injective.mem_set_image

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
