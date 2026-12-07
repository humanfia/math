-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CapBody.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CapProfile

/-! A cutting disk and either one of its displaced caps bound a marked PL tetrahedron. -/

open Set LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

private noncomputable def scaleAxis (c a : ℝ) (ha : a ≠ 0) : ℝ ≃ᵃ[ℝ] ℝ := by
  let L : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ c + a • AffineMap.id ℝ ℝ
  have hL (t) : L t = c+a*t := rfl
  refine AffineEquiv.ofBijective (φ := L) ⟨?_,?_⟩
  · intro x y he
    simp only [hL,add_right_inj] at he
    exact mul_left_cancel₀ ha he
  · intro y
    exact ⟨(y-c)/a,by rw [hL]; field_simp; ring⟩

/-- The solid between the plane at c and the roof at height c + a f(z),
using positive or negative vertical scale. -/
def capBody (q : Frame) (c a : ℝ) (D : Set SlicePlane) (f : SlicePlane → ℝ) : Set R3 :=
  {x | ∃ z ∈ D, ∃ t ∈ Icc 0 (f z), q.symm (z,c+a*t) = x}

/-- An explicit ambient PL chart for either half of the lens over the disk. The
last identity gives the exact chart on the base and on the other three facets. -/
theorem chart_cap_body {J : PolygonalCircle} (u : SlicePlane ≃ₜ SlicePlane) (hu : AffineCharts u)
    (b : AffineBasis (Fin 3) ℝ SlicePlane) (hd : u '' J.closedRegion = convexHull ℝ (range b))
    (q : Frame) (c a : ℝ) (ha : a ≠ 0) :
    ∃ e : R3 ≃ₜ R3, AffineCharts e ∧
      e '' solid (Pyramid.basis b) = capBody q c a J.closedRegion (triangleRoof b ∘ u) ∧
      ∀ z t, e ((FacetRoof.coords b).symm (u z,t)) = q.symm (z,c+a*t) := by
  let A := FacetRoof.coords b
  let H := (scaleAxis c a ha).toContinuousAffineEquiv.toHomeomorph
  let W := u.symm.prodCongr H
  let U := A.toContinuousAffineEquiv.toHomeomorph
  let Q := q.symm.toContinuousAffineEquiv.toHomeomorph
  let e := (U.trans W).trans Q
  have hU : AffineCharts U := ⟨Formulas.affine A.toAffineMap,Formulas.affine A.symm.toAffineMap⟩
  have hQ : AffineCharts Q := ⟨Formulas.affine q.symm.toAffineMap,Formulas.affine q.toAffineMap⟩
  have hH : AffineCharts H := ⟨Formulas.affine (scaleAxis c a ha).toAffineMap,
    Formulas.affine (scaleAxis c a ha).symm.toAffineMap⟩
  have hW : AffineCharts W := ⟨(hu.backward.comp Formulas.id.fst).pair (hH.forward.comp Formulas.id.snd),
    (hu.forward.comp Formulas.id.fst).pair (hH.backward.comp Formulas.id.snd)⟩
  have he (z : SlicePlane) (t : ℝ) : e (A.symm (u z,t)) = q.symm (z,c+a*t) := by
    change q.symm (W (A (A.symm (u z,t)))) = _
    rw [A.apply_symm_apply]
    change q.symm (u.symm (u z),H t) = _
    rw [u.symm_apply_apply]
    rfl
  have hbase (z) : 0 ≤ FacetRoof.height b (u z) ↔ z ∈ J.closedRegion := by
    rw [FacetRoof.le_height,← u.injective.mem_set_image,hd,b.convexHull_eq_nonneg_coord]
    rfl
  have hs (z t) : A.symm (u z,t) ∈ solid (Pyramid.basis b) ↔
      z ∈ J.closedRegion ∧ t ∈ Icc 0 (triangleRoof b (u z)) := by
    rw [FacetRoof.mem_iff]
    change (A (A.symm (u z,t))).2 ∈ Icc 0 (FacetRoof.height b (A (A.symm (u z,t))).1) ↔ _
    rw [A.apply_symm_apply]
    constructor
    · intro ht
      have hnonneg := ht.1.trans ht.2
      exact ⟨(hbase z).mp hnonneg,⟨ht.1,ht.2.trans (le_max_right ..)⟩⟩
    · rintro ⟨hz,ht⟩
      simpa only [triangleRoof,max_eq_right ((hbase z).mpr hz)] using ht
  refine ⟨e,(hU.trans hW).trans hQ,?_,he⟩
  apply Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    let z := u.symm (A v).1
    let t := (A v).2
    have eqv : A.symm (u z,t) = v := by
      dsimp only [z,t]
      rw [u.apply_symm_apply,Prod.mk.eta,A.symm_apply_apply]
    have hh := (hs z t).mp (eqv.symm ▸ hv)
    exact ⟨z,hh.1,t,hh.2,((he z t).symm.trans (congrArg e eqv))⟩
  · rintro x ⟨z,hz,t,ht,rfl⟩
    exact ⟨A.symm (u z,t),(hs z t).mpr ⟨hz,ht⟩,he z t⟩

/-- One regular cut supplies a clean disk and an ambient move fixing the surface.
In common planar coordinates the upper and lower caps have the triangular roof
profile. Both adjoining solids have the marked charts of chart_cap_body. -/
theorem regular_pyramidal_cut {D : Set R3} (hr : closure (interior D) = D)
    (B : Mesh) (hb : B.faces.Finite) (hS : B.space = frontier D)
    [ChartedSpace SlicePlane B.space] (q : Frame) (c : ℝ) (hreg : Regular B (height q) c)
    (hne : ((level q c) ⁻¹' frontier D).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : PolygonalCircle) (u : SlicePlane ≃ₜ SlicePlane)
      (b : AffineBasis (Fin 3) ℝ SlicePlane) (a : ℝ) (e : R3 ≃ₜ R3),
      J.closedRegion ∩ (level q c) ⁻¹' frontier D = J.carrier ∧
      (MapsTo (level q c) J.interiorRegion (interior D) ∨
        MapsTo (level q c) J.interiorRegion (interior Dᶜ)) ∧
      AffineCharts u ∧ u '' J.closedRegion = convexHull ℝ (range b) ∧
      u '' J.carrier = frontier (convexHull ℝ (range b)) ∧ 0 < a ∧
      AffineCharts e ∧ EqOn e id (frontier D) ∧
      let f := triangleRoof b ∘ u
      (∀ z, 3*(a*f z) ≤ ε) ∧
      (∀ z, e (level q c z) = q.symm (z,c+a*f z) ∧ e.symm (level q c z) = q.symm (z,c-a*f z)) ∧
      (∀ z t, 3*(a*f z) ≤ |t-c| → e (q.symm (z,t)) = q.symm (z,t)) ∧
      ∀ z t, |t| ≤ 3*(a*f z) → (q.symm (z,c+t) ∈ frontier D ↔ level q c z ∈ frontier D) := by
  obtain ⟨J,hcut,hside⟩ := regular_section_disk hr B hb hS q c hreg hne
  obtain ⟨u,b,hu,hd,hrim,hpos⟩ := polygonal_roof J
  have ho : HasCutPlanes (frontier D) := hS ▸ cuts_complex B hb
  obtain ⟨a,e,ha,ef,efix,hbnd,etop,hband,hs⟩ := push_disk_profile ho q c J hcut
    ((triangleRoof_continuous b).comp u.continuous) ((triangleRoof_formulas b).comp hu.forward)
    (fun z => le_max_left ..) hpos hε
  exact ⟨J,u,b,a,e,hcut,hside,hu,hd,hrim,ha,ef,efix,hbnd,etop,hband,hs⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
