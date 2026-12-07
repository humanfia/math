import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.AffineInverse
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SetCharts

open Set Function Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def readChart {U : Set E} {V : Set F} (e : U ≃ₜ V) (z : E) : F :=
  open Classical in if hz : z ∈ U then (e ⟨z,hz⟩).val else 0

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem read_eq {U : Set E} {V : Set F} (e : U ≃ₜ V) {z : E} (hz : z ∈ U) :
    readChart e z = (e ⟨z,hz⟩).val := by simp [readChart,hz]

private theorem read_cont {U : Set E} {V : Set F} (e : U ≃ₜ V) : ContinuousOn (readChart e) U :=
  continuousOn_iff_continuous_domRestrict.mpr ((continuous_subtype_val.comp e.continuous).congr
    (fun z => (read_eq e z.prop).symm))

private theorem read_inj {U : Set E} {V : Set F} (e : U ≃ₜ V) : InjOn (readChart e) U := by
  intro z hz w hw h
  rw [read_eq e hz,read_eq e hw] at h
  exact congrArg Subtype.val (e.injective (Subtype.ext h))

private theorem read_image {U : Set E} {V : Set F} (e : U ≃ₜ V) : readChart e '' U = V := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩; rw [read_eq e hw]; exact (e ⟨w,hw⟩).prop
  · intro hz; exact ⟨_,(e.symm ⟨z,hz⟩).prop,(read_eq e _).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩

/-- Glue two marked PL arc charts along the same pair of endpoints, including
when the source and target ambient spaces have different dimensions. -/
theorem glue_arc_charts {U V : Set E} {A B : Set F} (cu : IsCompact U) (cv : IsCompact V)
    (e : U ≃ₜ A) (f : V ≃ₜ B) (pe : ChartFormulas e) (pf : ChartFormulas f)
    {p q : E} (pU : p ∈ U) (pV : p ∈ V) (qU : q ∈ U) (qV : q ∈ V)
    (left : (e ⟨p,pU⟩).val = (f ⟨p,pV⟩).val) (right : (e ⟨q,qU⟩).val = (f ⟨q,qV⟩).val)
    (s : ∀ z ∈ U, z ∈ V → z = p ∨ z = q)
    (t : ∀ z ∈ A, z ∈ B → z = (e ⟨p,pU⟩).val ∨ z = (e ⟨q,qU⟩).val) :
    ∃ h : (U ∪ V : Set E) ≃ₜ (A ∪ B : Set F), ChartFormulas h ∧
      (∀ x : U, (h ⟨x.val,Or.inl x.prop⟩).val = (e x).val) ∧
      ∀ x : V, (h ⟨x.val,Or.inr x.prop⟩).val = (f x).val := by
  classical
  let g := U.piecewise (readChart e) (readChart f)
  have ep : readChart e p = readChart f p := (read_eq _ pU).trans (left.trans (read_eq _ pV).symm)
  have eq : readChart e q = readChart f q := (read_eq _ qU).trans (right.trans (read_eq _ qV).symm)
  have ge : EqOn g (readChart e) U := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have gf : EqOn g (readChart f) V := by
    intro x hx
    by_cases hu : x ∈ U
    · rcases s x hu hx with rfl | rfl
      exacts [(ge pU).trans ep,(ge qU).trans eq]
    · exact piecewise_eq_of_notMem _ _ _ hu
  have cg := (continuousOn_union_iff_of_isClosed cu.isClosed cv.isClosed).mpr
    ⟨(read_cont e).congr ge,(read_cont f).congr gf⟩
  have cross {x y} (hx : x ∈ U) (hy : y ∈ V) (h : g x = g y) : x = y := by
    have ey : readChart e x = readChart f y := (ge hx).symm.trans (h.trans (gf hy))
    have ha : readChart e x ∈ A := by rw [read_eq e hx]; exact (e ⟨x,hx⟩).prop
    have hb : readChart e x ∈ B := by rw [ey,read_eq f hy]; exact (f ⟨y,hy⟩).prop
    rcases t _ ha hb with le | ri
    · have k := le.trans (read_eq e pU).symm
      exact (read_inj e hx pU k).trans (read_inj f hy pV (ey.symm.trans (k.trans ep))).symm
    · have k := ri.trans (read_eq e qU).symm
      exact (read_inj e hx qU k).trans (read_inj f hy qV (ey.symm.trans (k.trans eq))).symm
  have ig : InjOn g (U ∪ V) := by
    intro x hx y hy h
    rcases hx with hx | hx <;> rcases hy with hy | hy
    exacts [read_inj e hx hy ((ge hx).symm.trans (h.trans (ge hy))),cross hx hy h,
      (cross hy hx h.symm).symm,read_inj f hx hy ((gf hx).symm.trans (h.trans (gf hy)))]
  have im : g '' (U ∪ V) = A ∪ B := by rw [image_union,ge.image_eq,gf.image_eq,read_image,read_image]
  let h := compactImageChart (cu.union cv) g cg ig im
  obtain ⟨S,hS⟩ := pe
  obtain ⟨T,hT⟩ := pf
  have ve (x : U) : g x.val = (e x).val := (ge x.prop).trans (read_eq e _)
  have vf (x : V) : g x.val = (f x).val := (gf x.prop).trans (read_eq f _)
  refine ⟨h,⟨S ∪ T,fun x => ?_⟩,ve,vf⟩
  rcases x.prop with hu | hv
  · obtain ⟨L,hL,eqL⟩ := hS ⟨x.val,hu⟩
    exact ⟨L,Finset.mem_union_left _ hL,(ve ⟨_,hu⟩).trans eqL⟩
  · obtain ⟨L,hL,eqL⟩ := hT ⟨x.val,hv⟩
    exact ⟨L,Finset.mem_union_right _ hL,(vf ⟨_,hv⟩).trans eqL⟩

/-- Given two polygonal arc parametrizations on the same nondegenerate
interval, their pointwise correspondence is finite affine in the ambient coordinates. -/
theorem arc_correspondence {l r : ℝ} (lr : l < r) {U : Set E} {A : Set F}
    (s : ℝ → E) (t : ℝ → F) (cs : ContinuousOn s (Icc l r)) (ct : ContinuousOn t (Icc l r))
    (si : InjOn s (Icc l r)) (ti : InjOn t (Icc l r))
    (sIm : s '' Icc l r = U) (tIm : t '' Icc l r = A)
    (sf : ∃ S : Finset (ℝ →ᵃ[ℝ] E), ∀ x ∈ Icc l r, ∃ L ∈ S, s x = L x)
    (tf : ∃ T : Finset (ℝ →ᵃ[ℝ] F), ∀ x ∈ Icc l r, ∃ L ∈ T, t x = L x) :
    ∃ e : U ≃ₜ A, ChartFormulas e ∧ ∀ x (hx : x ∈ Icc l r),
      (e ⟨s x,sIm ▸ mem_image_of_mem s hx⟩).val = t x := by
  let u := compactImageChart isCompact_Icc s cs si sIm
  let v := compactImageChart isCompact_Icc t ct ti tIm
  obtain ⟨S,hS⟩ := sf
  have pi := inverse_formulas_of_closed_source u isClosed_Icc
    (by rw [interior_Icc,closure_Ioo lr.ne]) S (fun x => hS x.val x.prop)
  obtain ⟨T,hT⟩ := tf
  have pf : ChartFormulas v := ⟨T,fun x => hT x.val x.prop⟩
  refine ⟨u.symm.trans v,(show ChartFormulas u.symm from pi).trans pf,fun x hx => ?_⟩
  exact congrArg (fun a : Icc l r => (v a).val) (u.symm_apply_apply ⟨x,hx⟩)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
