import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EngulfTriangulatedDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.InnerMeridianTriangulation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.RadialRim

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Function Filter AffineMap LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.PolyhedralPairs (solid)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)

/-- A PL ball contained in the open side of the meridian can be obtained
by triangulating a contracted disk whose boundary stays in the PL collar. -/
theorem proper_meridian_of_open_triangulation (triangulate : OpenPolygonDiskTriangulation)
    (t : Fin 4 → R3) (D : Set R3) (h : R3 ≃ₜ R3) (ind : AffineIndependent ℝ t)
    (mid : D = convexHull ℝ ({midpoint ℝ (t 0) (t 1), t 2,t 3} : Set R3))
    (localMaps : ∀ x ∈ D ∩ frontier (solid t), ∃ F : Finset (R3 →ᵃ[ℝ] R3),
      ∀ᶠ y in 𝓝 x, ∃ L ∈ F, h y = L y) :
    ∃ (Q : Set R3) (f : D ≃ₜ Q), Submission.Lib.PolyhedralTorus.HasAffineFormulas f D ∧
      (∀ x : D, x.val ∈ frontier (solid t) → (f x).val = h x.val) ∧
      ∀ x : D, x.val ∉ frontier (solid t) → (f x).val ∈ h '' interior (solid t) := by
  classical
  obtain ⟨c,r,F,cen,hr,band⟩ := meridian_polygon_band t ind D mid h localMaps
  have sweep := fun s hs x hx => ((band s hs).2 x hx).2.1
  obtain ⟨P,simple,pr⟩ := (band r ⟨le_rfl,hr.2.le⟩).1
  let W := h '' interior (solid t)
  have ow : IsOpen W := h.isOpenMap _ isOpen_interior
  let α := homothety c r
  have aeq (x : R3) : α x = lineMap c x r := homothety_eq_lineMap c r x
  have ir : Injective α := homothety_injective c hr.1.ne'
  have rim : (h ∘ α) '' (D ∩ frontier (solid t)) = P.image := pr.symm
  have fit : MapsTo (h ∘ α) D W := by
    intro x hx
    apply mem_image_of_mem h
    rw [aeq]
    exact (convex_convexHull ℝ (range t)).openSegment_interior_self_subset_interior cen.2
      ((mid ▸ meridian_subset_solid t) hx) (lineMap_mem_openSegment ℝ c x hr)
  obtain ⟨v,vi,vr,ve⟩ := meridian_disk_parameters t ind D mid
  let cap := (h ∘ α) ∘ v
  have cc := h.continuous.comp α.continuous_of_finiteDimensional
  have tri := triangulate P simple ow ⟨cap,cc.comp v.continuous⟩ (h.injective.comp (ir.comp vi))
    (range_subset_iff.mpr fun z => fit (vr ▸ mem_range_self z))
    (by change ((h ∘ α) ∘ v) '' _ = _; rw [image_comp,ve,rim])
  let b : AffineBasis (Fin 4) ℝ R3 := ⟨t,ind,ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  obtain ⟨p : AffineBasis (Fin 3) ℝ Plane⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (ι := Fin 3) (k := ℝ) (P := Plane) (V := Plane) (by simp [Plane])
  let m := MeridianBall.sectionMap b p
  let A := convexHull ℝ (range p)
  have closed : IsClosed A := ((finite_range p).isCompact_convexHull ℝ).isClosed
  have body : m '' A = D := (MeridianBall.sectionMap_image b p).trans mid.symm
  have rim_m : m '' frontier A = D ∩ frontier (solid t) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have ha := closed.frontier_subset hx
      exact ⟨body ▸ mem_image_of_mem m ha,(MeridianBall.sectionMap_frontier b p ha).2 hx⟩
    · rintro ⟨hy,hy'⟩
      obtain ⟨x,hx,rfl⟩ := body.symm ▸ hy
      exact ⟨x,(MeridianBall.sectionMap_frontier b p hx).1 hy',rfl⟩
  let j := (h ∘ α) ∘ m
  have edge : j '' frontier A = P.image := (image_comp _ _ _).trans ((congrArg ((h ∘ α) '' ·) rim_m).trans rim)
  have chart : MeridianBall.EngulfedIn P.image W := by
    apply engulf_triangulated_disk_rim tri ow (trianglePolygon p) (trianglePolygon_region p)
      (convex_convexHull ..) (cc.comp m.continuous_of_finiteDimensional).continuousOn
      ((h.injective.comp ir).comp (MeridianBall.leftInverse_sectionMap b p).injective).injOn edge
      (F.image (fun L => L.comp (α.comp m)))
    intro x hx
    have inRim := rim_m ▸ mem_image_of_mem m hx
    obtain ⟨L,hL,eq⟩ := sweep r ⟨le_rfl,hr.2.le⟩ (m x) inRim
    exact ⟨L.comp (α.comp m),Finset.mem_image_of_mem _ hL,eq⟩
  obtain ⟨β,e,ef,small,large⟩ := chart
  have en : e.symm '' solid β = e ⁻¹' solid β := e.toEquiv.image_symm_eq_preimage _
  let d := (e.symm.image (solid β)).trans (Homeomorph.setCongr en)
  apply MeridianBall.spanning_of_engulfed_radial_rim t D h ind mid cen hr F sweep β d
    (ChartFormulas.of_ambient ef.backward (fun _ => rfl)) large
  rw [←e.preimage_interior,←pr]
  exact small

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
