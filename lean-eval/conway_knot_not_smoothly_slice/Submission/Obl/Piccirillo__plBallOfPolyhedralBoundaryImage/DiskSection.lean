-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/DiskSection.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.PrismBall
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TrianglePolygon

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism

noncomputable def level (q : Frame) (c : ℝ) : Plane →ᵃ[ℝ] R3 :=
  q.symm.toAffineMap.comp ((AffineMap.id ℝ Plane).prod (AffineMap.const ℝ Plane c))

noncomputable def sectionAt (q : Frame) (P : Set R3) (c : ℝ) := level q c ⁻¹' P

theorem level_coords (q : Frame) (c : ℝ) (z : Plane) : q (level q c z) = (z,c) := q.apply_symm_apply _

/-- The solid planar section is determined by a single polygonal frontier trace
as soon as the level passes through an interior point of the solid. -/
theorem section_of_single_loop (q : Frame) {P : Set R3} (hc : IsCompact P) (c : ℝ)
    (J : Moise.PolygonalCircle) (hf : sectionAt q (frontier P) c ⊆ J.carrier)
    (hin : (sectionAt q (interior P) c).Nonempty) : sectionAt q P c = J.closedRegion := by
  let S := sectionAt q P c
  let f := level q c
  have hfc := f.continuous_of_finiteDimensional
  have hcl : IsClosed S := hc.isClosed.preimage hfc
  have hsub : S ⊆ (fun y : R3 => (q y).1) '' P := by
    intro x hx
    exact ⟨f x,hx,congrArg Prod.fst (level_coords q c x)⟩
  have hb := (hc.image (continuous_fst.comp q.toAffineMap.continuous_of_finiteDimensional)).isBounded.subset hsub
  have hfront : frontier S ⊆ J.carrier := (hfc.frontier_preimage_subset P).trans hf
  have side (U : Set Plane) (hU : IsPreconnected U) (ho : U ⊆ J.carrierᶜ) :
      U ⊆ interior S ∨ U ⊆ Sᶜ := by
    apply hU.subset_or_subset isOpen_interior hcl.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
    intro x hx
    by_cases h : x ∈ S
    · exact Or.inl ((mem_interior_iff_notMem_frontier h).mpr (fun hm => ho hx (hfront hm)))
    · exact Or.inr h
  have extOut : J.exteriorRegion ⊆ Sᶜ :=
    (side _ J.isConnected_exteriorRegion.isPreconnected (J.interior_union_exterior ▸ subset_union_right)).resolve_left
      (fun he => J.not_isBounded_exteriorRegion (hb.subset (he.trans interior_subset)))
  have hSJ : S ⊆ J.closedRegion := by
    intro x hx
    rw [J.closedRegion_eq_union]
    by_cases h : x ∈ J.carrier
    · exact Or.inr h
    · exact Or.inl ((J.interior_union_exterior.symm ▸ (show x ∈ J.carrierᶜ from h)).resolve_right
        (fun he => extOut he hx))
  obtain ⟨z,hz⟩ := hin
  have hi : z ∈ interior S := interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage hfc) hz
  have hJz : z ∈ J.interiorRegion := J.interior_closedRegion ▸ interior_mono hSJ hi
  have hs := (side _ J.isConnected_interiorRegion.isPreconnected (J.interior_union_exterior ▸ subset_union_left)).resolve_right
    (fun he => he hJz (interior_subset hi))
  exact Subset.antisymm hSJ (closure_minimal (hs.trans interior_subset) hcl)

/-- Parametrize the entire closed region bounded by a polygonal loop by a plane triangle. -/
theorem polygon_chart (J : Moise.PolygonalCircle) :
    ∃ (t : AffineBasis (Fin 3) ℝ Plane) (d : convexHull ℝ (range t) ≃ₜ J.closedRegion), ChartFormulas d := by
  obtain ⟨g,hg,⟨T,hT,_,hreg⟩,_⟩ := J.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  obtain ⟨s,hs,rfl⟩ := hT
  let t : AffineBasis (Fin 3) ℝ Plane := ⟨s,hs,hs.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  let k := (g.image J.closedRegion).trans (Homeomorph.setCongr hreg)
  exact ⟨t,k.symm,.of_ambient hg.backward (fun _ => rfl)⟩

/-- The chart of a planar section can be used with its physical copy in the slicing plane. -/
theorem physical_chart (q : Frame) (P : Set R3) (c : ℝ) (t : AffineBasis (Fin 3) ℝ Plane)
    (d : convexHull ℝ (range t) ≃ₜ sectionAt q P c) (hd : ChartFormulas d) :
    ∃ e : convexHull ℝ (range t) ≃ₜ (P ∩ {x : R3 | (q x).2 = c} : Set R3), ChartFormulas e := by
  let f := level q c
  let D := sectionAt q P c
  have hc : IsCompact D := by
    let _ := isCompact_iff_compactSpace.mp ((finite_range t).isCompact_convexHull ℝ)
    exact isCompact_iff_compactSpace.mpr d.compactSpace
  have hi : Function.Injective f := by
    intro x y he
    exact (congrArg Prod.fst (level_coords q c x)).symm.trans
      ((congrArg (fun p => (q p).1) he).trans (congrArg Prod.fst (level_coords q c y)))
  have him : f '' D = P ∩ {x : R3 | (q x).2 = c} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,congrArg Prod.snd (level_coords q c y)⟩
    · rintro ⟨hx,he⟩
      have eq : f (q x).1 = x := q.injective ((level_coords q c _).trans (Prod.ext rfl he.symm))
      exact ⟨(q x).1,show f _ ∈ P from eq.symm ▸ hx,eq⟩
  let k := compactImageChart hc f f.continuous_of_finiteDimensional.continuousOn hi.injOn him
  exact ⟨d.trans k,hd.trans (.of_ambient (.affine f) (fun _ => rfl))⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
