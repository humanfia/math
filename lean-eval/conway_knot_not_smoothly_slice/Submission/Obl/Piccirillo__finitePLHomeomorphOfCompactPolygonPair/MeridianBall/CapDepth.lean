-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/CapDepth.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FacetRoof
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.InnermostPolygon
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TouchingPolygons
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalSchoenflies

open Set Function
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

private theorem polygon_height (J : PolygonalCircle) :
    ∃ w : ModelPlane → ℝ, Continuous w ∧ Formulas w ∧ (∀ x, w x ∈ Icc 0 1) ∧
      ∀ x, 0 < w x ↔ x ∈ J.interiorRegion := by
  obtain ⟨g,hg,⟨T,⟨s,hs,rfl⟩,_,hT⟩,_⟩ := J.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  let b : AffineBasis (Fin 3) ℝ ModelPlane :=
    ⟨s,hs,hs.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  let w (x : ModelPlane) := max 0 (FacetRoof.height b (g x))
  have him : g '' J.interiorRegion = interior (convexHull ℝ (range b)) := by
    rw [← J.interior_closedRegion,g.image_interior,hT]
    rfl
  refine ⟨w,continuous_const.sup ((FacetRoof.continuous_height b).comp g.continuous),
    (Formulas.const 0).max ((FacetRoof.formulas_height b).comp hg.forward),fun x =>
      ⟨le_max_left ..,max_le zero_le_one (FacetRoof.height_le_one b _)⟩,fun x => ?_⟩
  change 0 < max 0 (FacetRoof.height b (g x)) ↔ _
  rw [lt_max_iff,lt_self_iff_false,false_or,FacetRoof.height_pos,← him]
  exact g.injective.mem_set_image

/-- Disjoint polygonal rims whose closed disks meet are strictly nested. -/
theorem closed_regions_at_common_point {J K : PolygonalCircle} (h : Disjoint J.carrier K.carrier)
    {x : ModelPlane} (hx : x ∈ J.closedRegion) (hy : x ∈ K.closedRegion) :
    J.closedRegion ⊆ K.interiorRegion ∨ K.closedRegion ⊆ J.interiorRegion := by
  rcases Slicing.polygon_separates J K.isConnected_carrier.isPreconnected h.symm with hi|ho
  · exact Or.inr (Slicing.nested_disk hi)
  have hd := J.disjoint_closedRegion_exteriorRegion.mono_right ho
  exact Or.inl ((Slicing.polygon_separates K J.isConnected_closedRegion.isPreconnected hd).resolve_right
    (fun he => disjoint_left.mp K.disjoint_closedRegion_exteriorRegion hy (he hx)))

/-- Assign depths to finitely many disks bounded by disjoint planar polygons. At any
overlap the larger disk lies strictly deeper, and each depth vanishes at its own rim.
Summing bumps of all enclosed disks keeps the depth functions continuous and PL. -/
theorem disjoint_polygon_depths {ι : Type*} [Fintype ι] (J : ι → PolygonalCircle)
    (hd : Pairwise fun i j => Disjoint (J i).carrier (J j).carrier) :
    ∃ depth : ι → ModelPlane → ℝ,
      (∀ i, Continuous (depth i) ∧ Formulas (depth i)) ∧
      (∀ i x, depth i x ∈ Icc 0 (1/8 : ℝ)) ∧
      (∀ i x, 0 < depth i x ↔ x ∈ (J i).interiorRegion) ∧
      ∀ i j, i ≠ j → ∀ x ∈ (J i).closedRegion ∩ (J j).closedRegion, depth i x ≠ depth j x := by
  classical
  choose w wc wF wb wp using fun i => polygon_height (J i)
  let lower (i : ι) := Finset.univ.filter fun j => (J j).closedRegion ⊆ (J i).closedRegion
  have mem (i j) : j ∈ lower i ↔ (J j).closedRegion ⊆ (J i).closedRegion := by simp [lower]
  let δ : ℝ := (8 * ((Fintype.card ι : ℝ) + 1))⁻¹
  have δp : 0 < δ := by dsimp [δ]; positivity
  let d (i : ι) (x : ModelPlane) := δ * ∑ j ∈ lower i, w j x
  have fs (s : Finset ι) : Formulas (fun x => ∑ j ∈ s, w j x) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Formulas.const (X := ModelPlane) (0:ℝ))
    | insert j s hj ih => simpa only [Finset.sum_insert hj] using (wF j).add ih
  have ord (i j) (hs : (J i).closedRegion ⊆ (J j).interiorRegion) (x) (hx : x ∈ (J i).closedRegion) :
      d i x < d j x := by
    apply mul_lt_mul_of_pos_left _ δp
    have hs' : (J i).closedRegion ⊆ (J j).closedRegion :=
      hs.trans ((J j).closedRegion_eq_union ▸ subset_union_left)
    have hnot : j ∉ lower i := by
      intro h
      obtain ⟨z,hz⟩ := (J j).carrier_nonempty
      have hz' : z ∈ (J j).closedRegion := (J j).closedRegion_eq_union ▸ Or.inr hz
      exact (show z ∈ (J j).carrierᶜ from (J j).interior_union_exterior ▸ Or.inl (hs ((mem i j).mp h hz'))) hz
    exact Finset.sum_lt_sum_of_subset (fun k hk => (mem j k).mpr (((mem i k).mp hk).trans hs'))
      ((mem j j).mpr Subset.rfl) hnot ((wp j x).mpr (hs hx)) (fun k _ _ => (wb k x).1)
  refine ⟨d,fun i => ⟨continuous_const.mul (continuous_finsetSum _ fun j _ => wc j),(fs _).smul δ⟩,?_,?_,?_⟩
  · intro i x
    refine ⟨mul_nonneg δp.le (Finset.sum_nonneg fun j _ => (wb j x).1),?_⟩
    have hs : ∑ j ∈ lower i, w j x ≤ ∑ _j ∈ lower i, (1:ℝ) := Finset.sum_le_sum fun j _ => (wb j x).2
    have hu : ∑ j ∈ lower i, w j x ≤ (Fintype.card ι : ℝ) := by
      exact (by simpa using hs : ∑ j ∈ lower i, w j x ≤ ((lower i).card : ℝ)).trans
        (by exact_mod_cast Finset.card_le_univ (lower i))
    calc d i x ≤ δ * (Fintype.card ι : ℝ) := mul_le_mul_of_nonneg_left hu δp.le
         _ ≤ 1/8 := by
           rw [show δ * (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) / (8*((Fintype.card ι : ℝ)+1)) by
             simp [δ,div_eq_mul_inv,mul_comm]]
           apply (div_le_iff₀ (by positivity)).mpr
           linarith
  · intro i x
    change 0 < δ * _ ↔ _
    rw [mul_pos_iff_of_pos_left δp,Finset.sum_pos_iff_of_nonneg (fun j _ => (wb j x).1)]
    constructor
    · rintro ⟨j,hj,hp⟩
      have hsub := interior_mono ((mem i j).mp hj)
      rw [(J i).interior_closedRegion,(J j).interior_closedRegion] at hsub
      exact hsub ((wp j x).mp hp)
    · exact fun hx => ⟨i,(mem i i).mpr Subset.rfl,(wp i x).mpr hx⟩
  · rintro i j hij x ⟨hx,hy⟩
    rcases closed_regions_at_common_point (hd hij) hx hy with hs|hs
    · exact (ord i j hs x hx).ne
    · exact (ord j i hs x hy).ne'

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
