-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/RadialRim.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.EngulfedRim
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.AnnularCompression

open Set Function Filter Topology AffineMap LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

/-- All points between a triangle and its homothetic inner copy lie on the
radial collar. The intermediate value theorem applied to the least barycentric
coordinate finds the boundary endpoint of the ray. -/
theorem radial_core (p : AffineBasis (Fin 3) ℝ Plane) {c : Plane} (hc : c ∈ interior (triangle p))
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C : Set Plane, IsCompact C ∧ C ⊆ interior (triangle p) ∧
      frontier C = (fun x => lineMap c x r) '' frontier (triangle p) ∧
      ∀ x ∈ triangle p \ interior C, ∃ s ∈ Icc r 1, ∃ y ∈ frontier (triangle p), x = lineMap c y s := by
  let T := triangle p
  let e := (AffineEquiv.homothetyUnitsMulHom c (Units.mk0 r hr.1.ne')).toContinuousAffineEquiv.toHomeomorph
  have ef (x : Plane) : e x = lineMap c x r := homothety_eq_lineMap c r x
  have eb (x : Plane) : e.symm x = lineMap c x r⁻¹ := homothety_eq_lineMap c r⁻¹ x
  let C := e '' T
  have ci : C ⊆ interior T := by
    rintro _ ⟨x,hx,rfl⟩
    exact ef x ▸ (convex_convexHull ℝ (range p)).openSegment_interior_self_subset_interior hc hx
      (lineMap_mem_openSegment ℝ c x hr)
  have edge : frontier C = (fun x => lineMap c x r) '' frontier T :=
    (e.image_frontier T).symm.trans (image_congr fun x _ => ef x)
  refine ⟨C,(compact_triangle p).image e.continuous,ci,edge,fun x hx => ?_⟩
  let v (s : ℝ) := lineMap c x s⁻¹
  let d (s : ℝ) := FacetRoof.height p (v s)
  have invs : ContinuousOn (fun s : ℝ => s⁻¹) (Icc r 1) :=
    (continuousOn_id (s := Icc r 1)).inv₀ fun s hs => (hr.1.trans_le hs.1).ne'
  have cv : ContinuousOn v (Icc r 1) :=
    ((lineMap c x : ℝ →ᵃ[ℝ] Plane).continuous_of_finiteDimensional).comp_continuousOn invs
  have cd : ContinuousOn d (Icc r 1) := (FacetRoof.continuous_height p).comp_continuousOn cv
  have dr : d r ≤ 0 := by
    apply not_lt.mp
    intro hp
    have hi := (FacetRoof.height_pos p _).mp hp
    have eqq : e (v r) = x := (congrArg e (eb x).symm).trans (e.apply_symm_apply _)
    exact hx.2 ((e.image_interior T).subset ⟨v r,hi,eqq⟩)
  have hnon (x : Plane) : 0 ≤ FacetRoof.height p x ↔ x ∈ T :=
    (FacetRoof.le_height p x 0).trans ((congrArg (x ∈ ·) p.convexHull_eq_nonneg_coord).symm.to_iff)
  have d1 : 0 ≤ d 1 := by simpa [d,v] using (hnon x).2 hx.1
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc hr.2.le cd (show 0 ∈ Icc (d r) (d 1) from ⟨dr,d1⟩)
  refine ⟨s,hs,v s,⟨subset_closure ((hnon _).1 eq.ge),fun hi => (eq.not_gt ((FacetRoof.height_pos p _).mpr hi))⟩,?_⟩
  simp [v,lineMap_lineMap_right,(hr.1.trans_le hs.1).ne']

/-- The exact physical meridian follows from a PL ball in the open target
containing a radially pushed-off rim. The affine hypotheses are needed only
on the swept band. -/
theorem spanning_of_engulfed_radial_rim (t : Fin 4 → R3) (D : Set R3) (h : R3 ≃ₜ R3)
    (ht : AffineIndependent ℝ t) (hD : D = sectionDisk t)
    {c : R3} (cen : c ∈ D ∩ interior (solid t)) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    (F : Finset (R3 →ᵃ[ℝ] R3))
    (sweep : ∀ s ∈ Icc r 1, ∀ x ∈ D ∩ frontier (solid t), ∃ L ∈ F, h (lineMap c x s) = L (lineMap c x s))
    (β : AffineBasis (Fin 4) ℝ R3) {N : Set R3} (d : solid β ≃ₜ N) (df : ChartFormulas d)
    (ns : N ⊆ h '' interior (solid t))
    (engulf : (fun x => h (lineMap c x r)) '' (D ∩ frontier (solid t)) ⊆ interior N) :
    ∃ (Q : Set R3) (f : D ≃ₜ Q), HasAffineFormulas f D ∧
      (∀ x : D, x.val ∈ frontier (solid t) → (f x).val = h x.val) ∧
      ∀ x : D, x.val ∉ frontier (solid t) → (f x).val ∈ h '' interior (solid t) := by
  classical
  subst D
  let b : AffineBasis (Fin 4) ℝ R3 := ⟨t,ht,ht.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  obtain ⟨p : AffineBasis (Fin 3) ℝ Plane⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (ι := Fin 3) (k := ℝ) (P := Plane) (V := Plane) (by simp [Plane])
  let φ := sectionMap b p
  let T := triangle p
  let u := h ∘ φ
  obtain ⟨o,ho,eco⟩ := (sectionMap_image b p).symm.subset cen.1
  have oi : o ∈ interior T := (sectionMap_interior b p o).mp (eco ▸ cen.2)
  obtain ⟨C,cc,ci,edge,band⟩ := radial_core p oi hr
  have rim_on {y : Plane} (hy : y ∈ frontier T) : φ y ∈ sectionDisk b ∩ frontier (solid b) := by
    have hyT := (compact_triangle p).isClosed.frontier_subset hy
    exact ⟨(sectionMap_image b p).subset (mem_image_of_mem φ hyT),(sectionMap_frontier b p hyT).2 hy⟩
  have marked (s : ℝ) (y : Plane) : φ (lineMap o y s) = lineMap c (φ y) s := by
    rw [AffineMap.apply_lineMap,eco]
  have inU : MapsTo u (interior T) (h '' interior (solid b)) :=
    fun x hx => mem_image_of_mem h ((sectionMap_interior b p x).2 hx)
  have outN : MapsTo u (frontier T) Nᶜ := fun x hx hn => (rim_on hx).2.2
    (h.injective.mem_set_image.mp (ns hn))
  have inN : MapsTo u (frontier C) (interior N) := by
    rintro x hx
    obtain ⟨y,hy,ey⟩ := edge.subset hx
    rw [← ey]
    change h (φ (lineMap o y r)) ∈ interior N
    rw [marked]
    exact engulf (mem_image_of_mem _ (rim_on hy))
  obtain ⟨Q,g,hg,gr,gi⟩ := fill_engulfed_rim p cc ci u (h.continuous.comp φ.continuous_of_finiteDimensional)
    (h.injective.comp (leftInverse_sectionMap b p).injective).injOn (F.image (fun L => L.comp φ)) (by
      intro x hx
      obtain ⟨s,hs,y,hy,rfl⟩ := band x hx
      obtain ⟨L,hL,eq⟩ := sweep s hs _ (rim_on hy)
      exact ⟨L.comp φ,Finset.mem_image_of_mem _ hL,(congrArg h (marked s y)).trans (eq.trans (congrArg L (marked s y).symm))⟩)
    inU β d df ns outN inN
  exact ⟨Q,restore_section_domain b p h g hg gr gi⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
