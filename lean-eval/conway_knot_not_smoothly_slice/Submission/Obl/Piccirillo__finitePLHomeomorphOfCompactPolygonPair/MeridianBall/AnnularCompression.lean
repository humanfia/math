-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/AnnularCompression.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.AnnularCut
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.LocalPush

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

/-- Move the domain of a parametrized disk from planar section coordinates to its
original affine plane in three-space. -/
theorem restore_section_domain (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane)
    (h : R3 ≃ₜ R3) {P : Set R3} (g : triangle p ≃ₜ P) (hg : ChartFormulas g)
    (rim : ∀ x : triangle p, x.val ∈ frontier (triangle p) → (g x).val = h (sectionMap b p x.val))
    (inside : ∀ x : triangle p, x.val ∈ interior (triangle p) → (g x).val ∈ h '' interior (solid b)) :
    ∃ f : sectionDisk b ≃ₜ P, HasAffineFormulas f (sectionDisk b) ∧
      (∀ x : sectionDisk b, x.val ∈ frontier (solid b) → (f x).val = h x.val) ∧
      ∀ x : sectionDisk b, x.val ∉ frontier (solid b) → (f x).val ∈ h '' interior (solid b) := by
  let φ := sectionMap b p
  let ψ := sectionProjection b p
  have ha := leftInverse_sectionMap b p
  let a := compactImageChart (compact_triangle p) φ φ.continuous_of_finiteDimensional.continuousOn
    ha.injective.injOn (sectionMap_image b p)
  have coe_inv (x : sectionDisk b) : φ (a.symm x).val = x.val :=
    congrArg Subtype.val (a.apply_symm_apply x)
  have af : ChartFormulas a.symm := ⟨{ψ},fun x => ⟨ψ,by simp,
    (ha _).symm.trans (congrArg ψ (coe_inv x))⟩⟩
  obtain ⟨F,hF⟩ := af.trans hg
  refine ⟨a.symm.trans g,⟨F,fun x _ => hF x⟩,fun x hx => ?_,fun x hx => ?_⟩
  · apply (rim (a.symm x) ((sectionMap_frontier b p (a.symm x).2).mp (coe_inv x ▸ hx))).trans
    exact congrArg h (coe_inv x)
  · apply inside
    by_contra hn
    exact hx (coe_inv x ▸ (sectionMap_frontier b p (a.symm x).2).mpr
      ⟨subset_closure (a.symm x).2,hn⟩)

/-- An unmarked compressing disk on the PL annulus in the interior suffices.  Its rim may
be any embedded essential polygon on that annulus.  Essentiality is expressed by the
absence of a disk extension missing the connected core in the parameter plane. -/
theorem spanning_of_annular_compression
    (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane) (h : R3 ≃ₜ R3)
    (C : Set Plane) (conn : IsPreconnected C)
    (good : ∀ x ∈ triangle p \ interior C, HasAffineFormulasAt h (sectionMap b p x))
    (K : PolygonalCircle) (q : Plane → R3)
    (cq : ContinuousOn q K.closedRegion) (iq : InjOn q K.closedRegion)
    (F : Finset (Plane →ᵃ[ℝ] R3)) (qf : ∀ x ∈ K.closedRegion, ∃ L ∈ F, q x = L x)
    (qr : MapsTo q K.carrier ((h ∘ sectionMap b p) '' (interior (triangle p) \ C)))
    (qi : MapsTo q K.interiorRegion
      ((h '' interior (solid b)) \ (h ∘ sectionMap b p) '' (triangle p \ interior C)))
    (essential : ¬ ∃ a : C(K.closedRegion, Plane), (∀ x, a x ∉ C) ∧
      ∀ x : K.closedRegion, x.val ∈ K.carrier → h (sectionMap b p (a x)) = q x.val) :
    ∃ (P : Set R3) (f : sectionDisk b ≃ₜ P), HasAffineFormulas f (sectionDisk b) ∧
      (∀ x : sectionDisk b, x.val ∈ frontier (solid b) → (f x).val = h x.val) ∧
      ∀ x : sectionDisk b, x.val ∉ frontier (solid b) → (f x).val ∈ h '' interior (solid b) := by
  classical
  let T := triangle p
  let φ := sectionMap b p
  let ψ := sectionProjection b p
  let u : Plane → R3 := h ∘ φ
  have cu : Continuous u := h.continuous.comp φ.continuous_of_finiteDimensional
  have ha := leftInverse_sectionMap b p
  have iu : Injective u := h.injective.comp ha.injective
  let v : Plane → Plane := ψ ∘ h.symm ∘ q
  have kr : K.carrier ⊆ K.closedRegion := K.closedRegion_eq_union ▸ subset_union_right
  have vr (x : Plane) (hx : x ∈ K.carrier) : v x ∈ interior T \ C ∧ u (v x) = q x := by
    obtain ⟨z,hz,eq⟩ := qr hx
    have ev : v x = z := (congrArg (ψ ∘ h.symm) eq.symm).trans (by simp [ha z,ψ])
    exact ⟨ev ▸ hz,ev ▸ eq⟩
  have cv : ContinuousOn v K.carrier :=
    (ψ.continuous_of_finiteDimensional.comp h.symm.continuous).comp_continuousOn (cq.mono kr)
  have iv : InjOn v K.carrier := by
    intro x hx y hy e
    exact iq (kr hx) (kr hy) ((vr x hx).2.symm.trans ((congrArg u e).trans (vr y hy).2))
  have germs : ∀ z ∈ q '' K.carrier, HasAffineFormulasAt h.symm z := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,eq⟩ := qr hx
    exact eq ▸ inverse_affine_germ h (good z ⟨interior_subset hz.1,fun hh => hz.2 (interior_subset hh)⟩)
  obtain ⟨N,hN⟩ := compact_formulas (K.isCompact_carrier.image_of_continuousOn (cq.mono kr)) h.symm germs
  let G := Finset.image₂ (fun (M : R3 →ᵃ[ℝ] R3) (L : Plane →ᵃ[ℝ] R3) => ψ.comp (M.comp L)) N F
  have Gv : ∀ x ∈ K.carrier, ∃ L ∈ G, v x = L x := by
    intro x hx
    obtain ⟨L,hL,eq⟩ := qf x (kr hx)
    obtain ⟨M,hM,em⟩ := hN _ (mem_image_of_mem q hx)
    exact ⟨_,Finset.mem_image₂.mpr ⟨M,hM,L,hL,rfl⟩,congrArg ψ (em.trans (congrArg M eq))⟩
  obtain ⟨J,him⟩ := polygon_image_of_formulas K cv iv G Gv
  have js : J.carrier ⊆ interior T \ C := him ▸ image_subset_iff.mpr fun x hx => (vr x hx).1
  have jt : J.closedRegion ⊆ interior T := compact_subset_convex_of_frontier J.isCompact_closedRegion
    (convex_convexHull ℝ (range p)).interior (J.frontier_closedRegion ▸ js.trans sdiff_subset)
  have split := conn.subset_or_subset J.isOpen_interiorRegion J.isOpen_exteriorRegion
    J.disjoint_interior_exterior (show C ⊆ J.interiorRegion ∪ J.exteriorRegion by
      rw [J.interior_union_exterior]
      exact fun x hx hy => (js hy).2 hx)
  obtain ⟨c,cf,ci,cr,_⟩ := mark_polygon_to_polygon K J v cv iv him.symm G Gv
  have core : C ⊆ J.interiorRegion := split.resolve_right fun ce => essential
    ⟨⟨fun z => (c z).val,continuous_subtype_val.comp c.continuous⟩,
      fun x hx => disjoint_left.mp J.disjoint_closedRegion_exteriorRegion (c x).2 (ce hx),
      fun x hx => (congrArg u (cr x hx)).trans (vr x.val hx).2⟩
  have core' : C ⊆ J.closedRegion := core.trans subset_closure
  let P := q '' K.closedRegion
  let d := compactImageChart K.isCompact_closedRegion q cq iq (rfl : q '' K.closedRegion = P)
  have df : ChartFormulas d := ⟨F,fun x => qf x x.2⟩
  have avoid : Disjoint P (u '' (T \ J.closedRegion)) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    rcases K.closedRegion_eq_union.subset hx with hxi | hxr
    · exact (qi hxi).2 ⟨y,⟨hy.1,fun hh => hy.2 (core' (interior_subset hh))⟩,eq⟩
    · have e := iu (eq.trans (vr x hxr).2.symm)
      exact hy.2 (e ▸ (J.closedRegion_eq_union ▸ Or.inr (him ▸ mem_image_of_mem v hxr)))
  obtain ⟨B,hB⟩ := compact_formulas (((compact_triangle p).diff isOpen_interior).image
    φ.continuous_of_finiteDimensional) h (by
      rintro _ ⟨x,hx,rfl⟩
      exact good x hx)
  let H := B.image (fun L => L.comp φ)
  have Hf : ∀ x ∈ T \ J.closedRegion, ∃ L ∈ H, u x = L x := by
    intro x hx
    obtain ⟨L,hL,e⟩ := hB _ (mem_image_of_mem φ ⟨hx.1,fun hh => hx.2 (core' (interior_subset hh))⟩)
    exact ⟨_,Finset.mem_image_of_mem _ hL,e⟩
  obtain ⟨f,hf,hout⟩ := sew_polygonal_cap (compact_triangle p) J K (jt.trans interior_subset) u cu iu
    d df v cv iv him.symm G Gv (fun x hx => (vr x hx).2.symm) avoid H Hf
  refine ⟨_,restore_section_domain b p h f hf (fun x hx => hout x (fun hi => hx.2 (jt (subset_closure hi)))) ?_⟩
  intro x hx
  by_cases hxi : x.val ∈ J.interiorRegion
  · have insideP : (f x).val ∈ P := by
      refine (f x).2.resolve_right ?_
      rintro ⟨y,hy,e⟩
      have out : y ∉ J.interiorRegion := fun hi => hy.2 (subset_closure hi)
      have eq := congrArg Subtype.val (f.injective (Subtype.ext ((hout ⟨y,hy.1⟩ out).trans e)))
      exact out ((show y = x.val from eq).symm ▸ hxi)
    obtain ⟨z,hz,e⟩ := insideP
    rcases K.closedRegion_eq_union.subset hz with zi | zr
    · exact e ▸ (qi zi).1
    · exact (vr z zr).2.trans e ▸ mem_image_of_mem h ((sectionMap_interior b p _).mpr (vr z zr).1.1)
  · rw [hout x hxi]
    exact mem_image_of_mem h ((sectionMap_interior b p _).mpr hx)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
