-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/DiskPush.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Clearance

/-! An ambient PL displacement of a clean polygonal section disk. -/

open Set LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

private noncomputable def slide (b t : ℝ) := t + max 0 (min b ((3*b - |t|)/2))
private noncomputable def unslide (b t : ℝ) := t - max 0 (min b (min ((t+3*b)/3) (3*b-t)))

private theorem slide_pieces {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    slide b s = if s ≤ -3*b then s else if s ≤ -b then (3*s+3*b)/2
      else if s ≤ b then s+b else if s ≤ 3*b then (s+3*b)/2 else s := by
  unfold slide
  split_ifs with h₁ h₂ h₃ h₄
  · rw [abs_of_nonpos (by linarith), max_eq_left ((min_le_right ..).trans (by linarith)),add_zero]
  · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  · have ha : |s| ≤ b := abs_le.mpr ⟨by linarith,h₃⟩
    rw [min_eq_left (by linarith),max_eq_right hb]
  · rw [abs_of_nonneg (by linarith),min_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith),max_eq_left ((min_le_right ..).trans (by linarith)),add_zero]

private theorem unslide_pieces {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    unslide b s = if s ≤ -3*b then s else if s ≤ 0 then (2*s-3*b)/3
      else if s ≤ 2*b then s-b else if s ≤ 3*b then 2*s-3*b else s := by
  unfold unslide
  split_ifs with h₁ h₂ h₃ h₄
  · rw [max_eq_left ((min_le_right ..).trans ((min_le_left ..).trans (by linarith))),sub_zero]
  · rw [min_eq_left (show (s+3*b)/3 ≤ 3*b-s by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  · rw [min_eq_left (le_min (by linarith) (by linarith)),max_eq_right hb]
  · rw [min_eq_right (show 3*b-s ≤ (s+3*b)/3 by linarith),min_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  · rw [max_eq_left ((min_le_right ..).trans ((min_le_right ..).trans (by linarith))),sub_zero]

private theorem slide_inv (b : ℝ) (hb : 0 ≤ b) (t : ℝ) :
    unslide b (slide b t) = t ∧ slide b (unslide b t) = t := by
  constructor
  · rw [slide_pieces hb]
    split_ifs <;> rw [unslide_pieces hb] <;> split_ifs <;> linarith
  · rw [unslide_pieces hb]
    split_ifs <;> rw [slide_pieces hb] <;> split_ifs <;> linarith

private theorem slide_center (b : ℝ) (hb : 0 ≤ b) :
    slide b 0 = b ∧ unslide b 0 = -b := by
  simp only [slide,unslide,abs_zero,sub_zero,zero_add,zero_sub]
  grind

private theorem slide_fixed {b t : ℝ} (hb : 3*b ≤ |t|) : slide b t = t := by
  unfold slide
  have : (3*b - |t|)/2 ≤ 0 := by linarith
  simp [max_eq_left ((min_le_right ..).trans this)]

private noncomputable def diskSlide (h : SlicePlane → ℝ) (hc : Continuous h)
    (hp : ∀ z, 0 ≤ h z) (c : ℝ) : SlicePlane × ℝ ≃ₜ SlicePlane × ℝ where
  toFun p := (p.1,c + slide (h p.1) (p.2-c))
  invFun p := (p.1,c + unslide (h p.1) (p.2-c))
  left_inv := by
    rintro ⟨z,t⟩
    exact Prod.ext rfl (by dsimp; rw [add_sub_cancel_left,(slide_inv _ (hp z) _).1]; ring)
  right_inv := by
    rintro ⟨z,t⟩
    exact Prod.ext rfl (by dsimp; rw [add_sub_cancel_left,(slide_inv _ (hp z) _).2]; ring)
  continuous_toFun := by dsimp [slide]; fun_prop
  continuous_invFun := by dsimp [unslide]; fun_prop

private theorem diskSlide_charts {h : SlicePlane → ℝ} (hc : Continuous h) (hf : Formulas h)
    (hp : ∀ z, 0 ≤ h z) (c : ℝ) : AffineCharts (diskSlide h hc hp c) := by
  let P := SlicePlane × ℝ
  have p := @Formulas.id P _ _
  have b := hf.comp p.fst
  have t := p.snd.sub (Formulas.const c)
  have b3 := b.smul 3
  have half := ((b3.sub t.abs).smul (2:ℝ)⁻¹)
  have third := ((t.add b3).smul (3:ℝ)⁻¹)
  have a := (Formulas.const c).add (t.add ((Formulas.const 0).max (b.min half)))
  have d := (Formulas.const c).add (t.sub ((Formulas.const 0).max
    (b.min (third.min (b3.sub t)))))
  constructor
  · change Formulas (fun x : SlicePlane × ℝ => (x.1,c + slide (h x.1) (x.2 - c)))
    simpa only [Function.comp_apply, id_eq, slide, smul_eq_mul, div_eq_inv_mul]
      using p.fst.pair a
  · change Formulas (fun x : SlicePlane × ℝ => (x.1,c + unslide (h x.1) (x.2 - c)))
    simpa only [Function.comp_apply, id_eq, unslide, smul_eq_mul, div_eq_inv_mul]
      using p.fst.pair d

/-- A vertical slide and its inverse send the center plane to the graphs of h and -h.
The support over each base point lies in the interval of radius 3h. -/
theorem displace_graphs (q : Frame) (c : ℝ) {h : SlicePlane → ℝ} (hc : Continuous h)
    (hf : Formulas h) (hp : ∀ z, 0 ≤ h z) :
    ∃ e : R3 ≃ₜ R3, AffineCharts e ∧
      (∀ z, e (level q c z) = q.symm (z,c+h z) ∧
        e.symm (level q c z) = q.symm (z,c-h z)) ∧
      ∀ z t, 3*h z ≤ |t-c| → e (q.symm (z,t)) = q.symm (z,t) := by
  let H := diskSlide h hc hp c
  let Q := q.toContinuousAffineEquiv.toHomeomorph
  let e := (Q.trans H).trans Q.symm
  have hQ : AffineCharts Q := ⟨Formulas.affine q.toAffineMap,Formulas.affine q.symm.toAffineMap⟩
  have he (z : SlicePlane) (t : ℝ) :
      e (q.symm (z,t)) = q.symm (z,c+slide (h z) (t-c)) := by
    change q.symm (H (q (q.symm (z,t)))) = _
    rw [q.apply_symm_apply]
    rfl
  have he' (z : SlicePlane) (t : ℝ) :
      e.symm (q.symm (z,t)) = q.symm (z,c+unslide (h z) (t-c)) := by
    change q.symm (H.symm (q (q.symm (z,t)))) = _
    rw [q.apply_symm_apply]
    rfl
  have hfix (z t) (ht : 3*h z ≤ |t-c|) : e (q.symm (z,t)) = q.symm (z,t) := by
    rw [he,slide_fixed ht,add_sub_cancel]
  refine ⟨e,(hQ.trans (diskSlide_charts hc hf hp c)).trans hQ.symm,?_,hfix⟩
  intro z
  change e (q.symm (z,c)) = _ ∧ e.symm (q.symm (z,c)) = _
  rw [he,he',sub_self,(slide_center _ (hp z)).1,(slide_center _ (hp z)).2,sub_eq_add_neg]
  exact ⟨rfl,rfl⟩

/-- The forward and inverse ambient PL maps move the level disk to opposite graphs.
They fix the obstacle and fix every vertical line off the open disk, as well as the
complement of the prescribed horizontal slab. -/
theorem push_clean_disk {S : Set R3} (hS : HasCutPlanes S) (q : Frame) (c : ℝ)
    (J : PolygonalCircle) (hcut : J.closedRegion ∩ (level q c) ⁻¹' S = J.carrier)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : SlicePlane → ℝ) (e : R3 ≃ₜ R3),
      Continuous h ∧ Formulas h ∧ (∀ z, h z ∈ Icc 0 ε) ∧
      (∀ z, 0 < h z ↔ z ∈ J.interiorRegion) ∧ AffineCharts e ∧ EqOn e id S ∧
      (∀ z, e (level q c z) = q.symm (z,c+h z) ∧
        e.symm (level q c z) = q.symm (z,c-h z)) ∧
      (∀ z t, z ∉ J.interiorRegion ∨ ε ≤ |t-c| → e (q.symm (z,t)) = q.symm (z,t)) ∧
      ∀ z t, |t| ≤ 3*h z → (q.symm (z,c+t) ∈ S ↔ level q c z ∈ S) := by
  classical
  obtain ⟨b,bc,bf,br,bz,bs⟩ := vertical_clearance hS q c hε
  let h := J.interiorRegion.piecewise (fun z => b z / 3) (fun _ => 0)
  have hh (z : SlicePlane) : h z = if z ∈ J.interiorRegion then b z / 3 else 0 := rfl
  have hbc : ∀ z ∈ J.carrier, b z = 0 := by
    intro z hz
    exact (bz z).mpr (show z ∈ J.closedRegion ∩ (level q c) ⁻¹' S from hcut ▸ hz).2
  have hc : Continuous h := Continuous.piecewise (fun z hz => by
    simp [(hbc z (J.frontier_interiorRegion ▸ hz))]) (bc.div_const 3) continuous_const
  have hb' : Formulas (fun z => b z / 3) := by
    simpa only [smul_eq_mul,div_eq_inv_mul] using bf.smul (3:ℝ)⁻¹
  have hf : Formulas h := hb'.select (Formulas.const 0) (fun z => by rw [hh]; split <;> simp_all)
  have hbounds (z) : 0 ≤ h z ∧ 3*h z ≤ b z := by
    have := (br z).1
    rw [hh]
    split <;> constructor <;> linarith
  have hpos (z) : 0 < h z ↔ z ∈ J.interiorRegion := by
    rw [hh]
    split_ifs with hz
    · have hnot : z ∈ J.carrierᶜ := J.interior_union_exterior ▸ (Or.inl hz : z ∈ J.interiorRegion ∪ J.exteriorRegion)
      have hin : z ∈ J.closedRegion := J.closedRegion_eq_union ▸ Or.inl hz
      have hb : 0 < b z := lt_of_le_of_ne (br z).1 (fun he => hnot
        (hcut ▸ (⟨hin,(bz z).mp he.symm⟩ : z ∈ J.closedRegion ∩ (level q c) ⁻¹' S)))
      exact iff_of_true (by linarith) hz
    · simp [hz]
  have hp (z) := (hbounds z).1
  obtain ⟨e,ef,et,hfix⟩ := displace_graphs q c hc hf hp
  have avoid (z t) (ht : |t| ≤ 3*h z) := bs z t (ht.trans (hbounds z).2)
  refine ⟨h,e,hc,hf,fun z => ⟨hp z,by have := (hbounds z).2; have := (br z).2; linarith [hp z]⟩,
    hpos,ef,?_,et,?_,avoid⟩
  · intro x hx
    let z := (q x).1
    let t := (q x).2
    have hx' : q.symm (z,t) = x := q.symm_apply_apply x
    rw [← hx'] at hx ⊢
    apply hfix
    by_contra! hsmall
    have hs : q.symm (z,c+(t-c)) ∈ S := by rwa [add_sub_cancel]
    have hz := (avoid z _ hsmall.le).mp hs
    have hzero := (bz z).mpr hz
    linarith [(hbounds z).2,abs_nonneg (t-c)]
  · intro z t hout
    apply hfix
    rcases hout with hz | ht
    · simp [hh z,hz]
    · exact (hbounds z).2.trans ((br z).2.trans ht)

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
