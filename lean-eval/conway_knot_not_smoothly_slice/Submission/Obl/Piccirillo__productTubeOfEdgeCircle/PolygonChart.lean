import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.SquareModel
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.OpenChart

/-! Match the standard square torus to a thin tube of an arbitrary simple polygon. -/

namespace Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel
open LeanEval.KnotTheory Set Function Filter Topology
open Submission.Lib.PolygonProductTube Submission.Lib.PolyhedralTorus
open scoped Topology
noncomputable section

private theorem length_pos (P : PLKnot) : (0:ℝ) < P.vertices.length := by
  exact_mod_cast (by have := P.three_le; omega : 0 < P.vertices.length)

private def periodChange (P : PLKnot) : Model ≃ₜ AddCircle (P.vertices.length:ℝ) × Fiber :=
  (AddCircle.homeomorphAddCircle (square.vertices.length:ℝ) (P.vertices.length:ℝ)
    (length_pos square).ne' (length_pos P).ne').prodCongr (Homeomorph.refl _)

private def scale (P : PLKnot) : ℝ := (square.vertices.length:ℝ)⁻¹ * P.vertices.length

private theorem change_coe (P : PLKnot) (s : ℝ) (a : Fiber) :
    periodChange P ((s : AddCircle (square.vertices.length:ℝ)),a) =
      (((s*scale P:ℝ) : AddCircle (P.vertices.length:ℝ)),a) := by
  apply Prod.ext _ rfl
  exact AddCircle.equivAddCircle_apply_mk _ _ _ _ _

private def scaleEq (k : ℝ) (hk : k ≠ 0) : R3 ≃ᵃ[ℝ] R3 :=
  let e : R3 ≃ₗ[ℝ] R3 := {
    toFun := fun x => xyz (x 0*k) (x 1) (x 2)
    invFun := fun x => xyz (x 0/k) (x 1) (x 2)
    left_inv := fun x => by
      apply PiLp.ext; intro i; fin_cases i
      · change (x 0*k)/k = x 0; field_simp
      · rfl
      · rfl
    right_inv := fun x => by
      apply PiLp.ext; intro i; fin_cases i
      · change x 0/k*k = x 0; field_simp
      · rfl
      · rfl
    map_add' := fun x y => by
      apply PiLp.ext; intro i; fin_cases i
      · change (x 0+y 0)*k = x 0*k+y 0*k; ring
      · rfl
      · rfl
    map_smul' := fun r x => by
      apply PiLp.ext; intro i; fin_cases i
      · change (r*x 0)*k = r*(x 0*k); ring
      · rfl
      · rfl }
  e.toAffineEquiv

private theorem scaleEq_xyz (k : ℝ) (hk : k ≠ 0) (s u v : ℝ) :
    scaleEq k hk (xyz s u v) = xyz (s*k) u v := rfl

private theorem composite_formulas {P : PLKnot} (F : Frame P) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ i, Submission.Lib.PolygonProductTube.Small F i ε) :
    ∃ G : Finset (R3 ≃ᵃ[ℝ] R3), ∀ z : Model, ∃ g ∈ G,
      g (solidMap frame width z) = solidMap F ε (periodChange P z) := by
  classical
  let : Fact ((0:ℝ) < square.vertices.length) := ⟨length_pos square⟩
  obtain ⟨A,hA⟩ := sweep_formulas frame (by norm_num : 0 < width) square_small
  obtain ⟨B,hB⟩ := sweep_formulas F hε hsmall
  have hk : 0 < scale P := mul_pos (inv_pos.mpr (length_pos square)) (length_pos P)
  let S := scaleEq (scale P) hk.ne'
  let combine (p : (R3 ≃ᵃ[ℝ] R3) × (R3 ≃ᵃ[ℝ] R3)) := p.1.symm.trans (S.trans p.2)
  refine ⟨(A ×ˢ B).image combine,?_⟩
  rintro ⟨x,a⟩
  let s := AddCircle.equivIco (square.vertices.length:ℝ) 0 x
  have hs : ((s:ℝ) : AddCircle (square.vertices.length:ℝ)) = x := AddCircle.coe_equivIco (a := 0)
  have hs' : (s:ℝ) ∈ Ico (0:ℝ) square.vertices.length := ⟨s.2.1,s.2.2.trans_eq (zero_add _)⟩
  have hk' : (square.vertices.length:ℝ)*scale P = P.vertices.length := by
    unfold scale; rw [← mul_assoc,mul_inv_cancel₀ (length_pos square).ne',one_mul]
  have ht : (s:ℝ)*scale P ∈ Ico (0:ℝ) P.vertices.length :=
    ⟨mul_nonneg hs'.1 hk.le,(mul_lt_mul_of_pos_right hs'.2 hk).trans_eq hk'⟩
  obtain ⟨g,hg,hgs⟩ := hA s hs' a
  obtain ⟨f,hf,hft⟩ := hB _ ht a
  refine ⟨combine (g,f),Finset.mem_image.mpr ⟨(g,f),Finset.mem_product.mpr ⟨hg,hf⟩,rfl⟩,?_⟩
  rw [← hs,change_coe,solidMap_coe,solidMap_coe,← hgs]
  change f (S (g.symm (g (xyz s a.1 a.2)))) = _
  rw [g.symm_apply_apply,scaleEq_xyz,hft]

private def zeroFiber : Fiber := (⟨0,by norm_num⟩,⟨0,by norm_num⟩)

private theorem source_core (z : Model) : solidMap frame width z ∈ core ↔ z.2 = zeroFiber := by
  rw [modelCore]
  exact ⟨fun h => Prod.ext (Subtype.ext h.1) (Subtype.ext h.2), fun h =>
    ⟨congrArg (fun a : Fiber => (a.1:ℝ)) h,congrArg (fun a : Fiber => (a.2:ℝ)) h⟩⟩

private theorem range_core {P : PLKnot} (F : Frame P) (ε : ℝ) :
    range (fun x : AddCircle (P.vertices.length:ℝ) => solidMap F ε (x,zeroFiber)) = P.image := by
  let : Fact ((0:ℝ) < P.vertices.length) := ⟨length_pos P⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    let s := AddCircle.equivIco (P.vertices.length:ℝ) 0 x
    have hs : ((s:ℝ) : AddCircle (P.vertices.length:ℝ)) = x := AddCircle.coe_equivIco (a := 0)
    change solidMap F ε (x,zeroFiber) ∈ P.image
    rw [← hs,solidMap_coe,zeroFiber,sweep_core]
    exact ⟨s,⟨s.2.1,s.2.2.trans_eq (zero_add _)⟩,rfl⟩
  · rintro ⟨s,_,rfl⟩
    exact ⟨(s : AddCircle (P.vertices.length:ℝ)),sweep_core F ε s⟩

private theorem affine_chart {D : Set R3} (e : Chart D) (G : Finset (R3 ≃ᵃ[ℝ] R3))
    (h : ∀ x ∈ tube, ∃ g ∈ G, g x = e.coord x) : e.HasAffineFormulas := by
  classical
  constructor
  · refine ⟨G.image AffineEquiv.toAffineMap,?_⟩
    intro x _
    obtain ⟨g,hg,he⟩ := h x x.2
    exact ⟨g.toAffineMap,Finset.mem_image_of_mem _ hg,he.symm⟩
  · refine ⟨G.image (fun g => g.symm.toAffineMap),?_⟩
    intro y _
    let x := e.param.symm y
    obtain ⟨g,hg,he⟩ := h x x.2
    have hxy : e.coord x = (y:R3) := congrArg Subtype.val (e.param.apply_symm_apply y)
    exact ⟨g.symm.toAffineMap,Finset.mem_image_of_mem _ hg,(g.symm_apply_eq.mpr (he.trans hxy).symm).symm⟩

private theorem continuous_depth : Continuous depth := by
  unfold depth; fun_prop

/-- A polygonal core in an ambient open region admits a product chart with
finite affine formulas in both directions on the full standard tube. -/
theorem chart_of_polygon {P : PLKnot} (hP : P.IsSimple) {D : Set R3} (hin : P.image ⊆ interior D) :
    ∃ e : Chart D, e.mark = P.image ∧ e.HasAffineFormulas := by
  obtain ⟨F⟩ := frame_nonempty P hP
  obtain ⟨δ,hδ,hemb⟩ := exists_embedded_tube F hP
  obtain ⟨r,hr,hall⟩ := Metric.mem_nhds_iff.mp ((eventually_small F).and
    (eventually_inside F isOpen_interior hin))
  let ε := min δ r / 2
  have hp : 0 < ε := half_pos (lt_min hδ hr)
  have hd : ε < δ := (div_two_lt_of_pos (lt_min hδ hr)).trans_le (min_le_left ..)
  have hr' : ε < r := (div_two_lt_of_pos (lt_min hδ hr)).trans_le (min_le_right ..)
  have hgood := hall (show ε ∈ Metric.ball (0:ℝ) r by simpa [Real.dist_eq,abs_of_pos hp] using hr')
  let W := {x : R3 | depth x ≤ width}
  let U := {x : R3 | depth x < width}
  let f : W → R3 := solidMap F ε ∘ (periodChange P) ∘ modelHomeo.symm
  have hf : IsEmbedding f := (hemb ε ⟨hp,hd⟩).comp ((periodChange P).isEmbedding.comp modelHomeo.symm.isEmbedding)
  have hU : IsOpen U := isOpen_lt continuous_depth continuous_const
  have htube : tube ⊆ U := fun x hx => (show depth x ≤ 1 from hx).trans_lt (by norm_num : (1:ℝ)<width)
  have hcore : core ⊆ tube := fun x hx => (show depth x = 0 from hx).le.trans zero_le_one
  have hUD : U ⊆ W := fun x hx => (show depth x < width from hx).le
  have hne : U.Nonempty := ⟨xyz 2 0 0,by norm_num [U,depth,xyz,BraidClosure.mkR3,width]⟩
  obtain ⟨c,hsrc,hc⟩ := open_chart hf hU hne hUD
  have hval (z : Model) (hz : solidMap frame width z ∈ U) :
      c (solidMap frame width z) = solidMap F ε (periodChange P z) := by
    have hh := hc (⟨modelHomeo z,hz⟩ : U)
    change c (solidMap frame width z) = solidMap F ε (periodChange P (modelHomeo.symm (modelHomeo z))) at hh
    simpa only [modelHomeo.symm_apply_apply] using hh
  have hrep (x : R3) (hx : x ∈ tube) : ∃ z : Model, solidMap frame width z = x :=
    ⟨modelHomeo.symm ⟨x,hUD (htube hx)⟩,congrArg Subtype.val (modelHomeo.apply_symm_apply _)⟩
  let e : Chart D := {
    coord := c
    definedOn := hsrc ▸ htube
    inside := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨z,rfl⟩ := hrep x hx
      rw [hval z (htube hx)]
      exact hgood.2 (mem_range_self _) }
  refine ⟨e,?_,?_⟩
  · change c '' core = P.image
    rw [← range_core F ε]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,rfl⟩ := hrep x (hcore hx)
      have hq := (source_core z).mp hx
      rw [hval z (htube (hcore hx))]
      refine ⟨(periodChange P z).1,?_⟩
      apply congrArg (solidMap F ε)
      exact Prod.ext rfl hq.symm
    · rintro ⟨θ,rfl⟩
      let z := (periodChange P).symm (θ,zeroFiber)
      have hz : solidMap frame width z ∈ core := (source_core z).mpr rfl
      refine ⟨_,hz,?_⟩
      rw [hval z (htube (hcore hz))]
      exact congrArg (solidMap F ε) ((periodChange P).apply_symm_apply _)
  · obtain ⟨G,hG⟩ := composite_formulas F hp hgood.1
    apply affine_chart e G
    intro x hx
    obtain ⟨z,rfl⟩ := hrep x hx
    change ∃ g ∈ G, g (solidMap frame width z) = c (solidMap frame width z)
    rw [hval z (htube hx)]
    exact hG z

end
end Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel
