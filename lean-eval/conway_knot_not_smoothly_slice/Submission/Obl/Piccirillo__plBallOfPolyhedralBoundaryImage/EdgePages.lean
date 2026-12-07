-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/EdgePages.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.BoundaryEdges
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk

/-! The two triangular pages at an interior edge of a triangulated surface. -/

open Set Geometry LeanEval.KnotTheory AffineMap Filter
open Submission.Obl.Piccirillo__collarTriangulatedRegion (open_range_disk second_boundary_triangle)
open scoped Topology

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev tri (p q r : R3) := convexHull ℝ ({p,q,r} : Set R3)

private noncomputable def page (p q r : R3) (a t : ℝ) : R3 :=
  lineMap (lineMap p q a) r t

private theorem page_mem {a t : ℝ} (ha : a ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (p q r : R3) : page p q r a t ∈ tri p q r := by
  have hcv := convex_convexHull ℝ ({p,q,r} : Set R3)
  have e : lineMap p q a ∈ tri p q r := hcv.segment_subset
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) (lineMap_mem_segment ℝ p q ha)
  exact hcv.segment_subset e (subset_convexHull ℝ _ (by simp)) (lineMap_mem_segment ℝ (lineMap p q a) r ht)

private theorem tri_subset (K : SimplicialComplex ℝ R3) {p q r : R3} (hf : {p,q,r} ∈ K.faces) :
    tri p q r ⊆ K.space := by
  simpa only [tri,Finset.coe_insert,Finset.coe_singleton] using K.convexHull_subset_space hf

private theorem apex_coordinate (K : SimplicialComplex ℝ R3) {p q r : R3} (hpr : p ≠ r)
    (hqr : q ≠ r) (hf : {p,q,r} ∈ K.faces) :
    ∃ L : R3 →ᵃ[ℝ] ℝ, (∀ a t, L (page p q r a t) = t) ∧
      ∀ x ∈ segment ℝ p q, L x = 0 := by
  classical
  obtain ⟨T,hT,hi,hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top (K.indep hf)
  let b : AffineBasis T ℝ R3 := ⟨Subtype.val,hi,by rwa [Subtype.range_coe]⟩
  let r' : T := ⟨r,hT (by simp)⟩
  let p' : T := ⟨p,hT (by simp)⟩
  let q' : T := ⟨q,hT (by simp)⟩
  let L := b.coord r'
  have hp : L p = 0 := b.coord_apply_ne (i := r') (j := p') (fun h => hpr (congrArg Subtype.val h).symm)
  have hq : L q = 0 := b.coord_apply_ne (i := r') (j := q') (fun h => hqr (congrArg Subtype.val h).symm)
  have hr : L r = 1 := b.coord_apply_eq r'
  refine ⟨L, fun a t => ?_, ?_⟩
  · simp only [page,apply_lineMap,hp,hq,hr,lineMap_same_apply]
    simp [lineMap_apply_module]
  · rw [segment_eq_image_lineMap]
    rintro _ ⟨a, _, rfl⟩
    simp [apply_lineMap, hp, hq]

private theorem pages_inter (K : SimplicialComplex ℝ R3) {p q r s : R3} (hrs : r ≠ s)
    (hr : {p,q,r} ∈ K.faces) (hs : {p,q,s} ∈ K.faces) :
    tri p q r ∩ tri p q s ⊆ segment ℝ p q := by
  classical
  have h := K.inter_subset_convexHull hr hs
  simp only [Finset.coe_insert, Finset.coe_singleton] at h
  rw [← convexHull_pair]
  apply h.trans (convexHull_mono ?_)
  intro a ha
  simp only [mem_inter_iff,mem_insert_iff,mem_singleton_iff] at ha ⊢
  grind

private theorem page_inj {p q r : R3} (hne : p ≠ q) {L : R3 →ᵃ[ℝ] ℝ}
    (hL : ∀ a t, L (page p q r a t) = t) {a t b u : ℝ} (ht : t < 1)
    (he : page p q r a t = page p q r b u) : a = b ∧ t = u := by
  have htu : t = u := (hL a t).symm.trans ((congrArg L he).trans (hL b u))
  subst u
  refine ⟨lineMap_injective ℝ hne ?_,rfl⟩
  unfold page at he
  simp only [lineMap_apply_module (lineMap p q a) r t, lineMap_apply_module (lineMap p q b) r t,
    add_left_inj] at he
  exact (smul_right_injective _ (sub_ne_zero.mpr ht.ne')) he

private noncomputable def book (p q r s : R3) (z : Plane) : R3 :=
  if 0 ≤ z 1 then page p q r (z 0) (z 1) else page p q s (z 0) (-z 1)

private def rect : Set Plane := {z | z 0 ∈ Ioo 0 1 ∧ |z 1| < 1}

private theorem book_mem {p q r s : R3} {z : Plane} (hz : z ∈ rect) :
    book p q r s z ∈ tri p q r ∪ tri p q s := by
  have h := abs_lt.mp hz.2
  unfold book
  split_ifs with hp
  · exact Or.inl (page_mem (Ioo_subset_Icc_self hz.1) ⟨hp,h.2.le⟩ p q r)
  · exact Or.inr (page_mem (Ioo_subset_Icc_self hz.1) ⟨by linarith,by linarith⟩ p q s)

private theorem book_inj (K : SimplicialComplex ℝ R3) {p q r s : R3} (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    (hr : {p,q,r} ∈ K.faces) (hs : {p,q,s} ∈ K.faces) : InjOn (book p q r s) rect := by
  classical
  obtain ⟨L,hL,h0⟩ := apex_coordinate K hpr hqr hr
  obtain ⟨M,hM,h0'⟩ := apex_coordinate K hps hqs hs
  have cross {x y : Plane} (hx : x ∈ rect) (hy : y ∈ rect) (hx0 : 0 ≤ x 1) (hy0 : ¬0 ≤ y 1)
      (he : page p q r (x 0) (x 1) = page p q s (y 0) (-y 1)) : False := by
    have hm := pages_inter K hrs hr hs (a := page p q s (y 0) (-y 1))
      ⟨he ▸ page_mem (Ioo_subset_Icc_self hx.1) ⟨hx0,(abs_lt.mp hx.2).2.le⟩ _ _ _,
        page_mem (Ioo_subset_Icc_self hy.1) ⟨by linarith,by linarith [(abs_lt.mp hy.2).1]⟩ _ _ _⟩
    have h := (hM _ _).symm.trans (h0' _ hm)
    linarith
  intro x hx y hy he
  unfold book at he
  split_ifs at he with hx1 hy1 hy1
  · obtain ⟨h0,h1⟩ := page_inj hpq hL (abs_lt.mp hx.2).2 he
    ext i
    fin_cases i <;> assumption
  · exact (cross hx hy hx1 hy1 he).elim
  · exact (cross hy hx hy1 hx1 he.symm).elim
  · obtain ⟨h0,h1⟩ := page_inj hpq hM (show -x 1 < 1 by linarith [(abs_lt.mp hx.2).1]) he
    ext i
    fin_cases i
    · exact h0
    · exact neg_injective h1

/-- Three distinct triangular faces cannot share an edge of a surface without boundary. -/
theorem only_two_pages (K : SimplicialComplex ℝ R3) [ChartedSpace Plane K.space]
    {p q r s : R3} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s)
    (hrs : r ≠ s) (hr : {p,q,r} ∈ K.faces) (hs : {p,q,s} ∈ K.faces)
    {w : R3} (hpw : p ≠ w) (hqw : q ≠ w) (hw : {p,q,w} ∈ K.faces) : w = r ∨ w = s := by
  classical
  by_contra! hn
  obtain ⟨L,hL,h0⟩ := apex_coordinate K hpw hqw hw
  let e : rect → K.space := fun z =>
    ⟨book p q r s z, (book_mem (p := p) (q := q) (r := r) (s := s) z.2).elim (fun h => tri_subset K hr h) (fun h => tri_subset K hs h)⟩
  have hc : Continuous (book p q r s) := by
    apply continuous_if_le continuous_const (by fun_prop)
    · simp only [page,lineMap_apply_module]
      fun_prop
    · simp only [page,lineMap_apply_module]
      fun_prop
    · intro z hz
      simp [hz.symm,page]
  have ho : IsOpen rect := (isOpen_Ioo.preimage (by fun_prop : Continuous (fun z : Plane => z 0))).inter
    (isOpen_lt (by fun_prop : Continuous (fun z : Plane => |z 1|)) continuous_const)
  have he : IsOpen (range e) := open_range_disk ho e ((hc.comp continuous_subtype_val).subtype_mk _)
    (fun x y he => Subtype.ext <| book_inj K hpq hpr hqr hps hqs hrs hr hs x.2 y.2 (congrArg Subtype.val he))
  let z : Plane := WithLp.toLp 2 ![(1/2 : ℝ),0]
  have hz : z ∈ rect := by norm_num [rect,z]
  let m := e ⟨z,hz⟩
  have hm : (m : R3) = lineMap p q (1/2 : ℝ) := by simp [m,e,z,book,page]
  obtain ⟨W,hwOpen,hW⟩ := isOpen_induced_iff.mp he
  have hmW : (m : R3) ∈ W := (hW.symm ▸ mem_range_self (f := e) ⟨z,hz⟩ : m ∈ Subtype.val ⁻¹' W)
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, page p q w (1/2) t ∈ W ∧ t < 1 := by
    have hf : Continuous (page p q w (1/2)) := by
      change Continuous (lineMap (lineMap p q (1/2 : ℝ)) w : ℝ →ᵃ[ℝ] R3)
      exact AffineMap.continuous_of_finiteDimensional _
    exact Filter.Eventually.and (hf.continuousAt (hwOpen.mem_nhds (by simpa only [page,lineMap_apply_zero] using (hm ▸ hmW : lineMap p q (1/2 : ℝ) ∈ W)))) (gt_mem_nhds zero_lt_one)
  obtain ⟨t,ht,htW,ht1⟩ := hnear.exists_gt
  have htwin := page_mem (a := (1/2 : ℝ)) (t := t) (by norm_num) ⟨ht.le,ht1.le⟩ p q w
  let x : K.space := ⟨_,tri_subset K hw htwin⟩
  obtain ⟨u,hu⟩ := (hW ▸ (show x ∈ Subtype.val ⁻¹' W from htW) : x ∈ range e)
  have hval : book p q r s u = page p q w (1/2) t := congrArg Subtype.val hu
  have hpair := hval ▸ book_mem (p := p) (q := q) (r := r) (s := s) u.2
  have hbase : page p q w (1/2) t ∈ segment ℝ p q := hpair.elim
    (fun hu => pages_inter K hn.1 hw hr ⟨htwin,hu⟩) (fun hu => pages_inter K hn.2 hw hs ⟨htwin,hu⟩)
  exact ht.ne' ((hL _ _).symm.trans (h0 _ hbase))

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
