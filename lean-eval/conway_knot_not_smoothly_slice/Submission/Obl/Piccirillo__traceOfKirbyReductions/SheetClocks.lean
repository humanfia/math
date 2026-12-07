import Submission.Obl.Piccirillo__traceOfKirbyReductions.LabelledWindows
import Submission.Obl.Piccirillo__traceOfKirbyReductions.SmoothCorners

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Metric Filter LeanEval.KnotTheory
open Submission.Lib.KirbyPants Submission.Lib.ProjectedCurveSmoothing
open Submission.Obl.Piccirillo__projectVertexStep (RegularParameter)
open scoped Topology NNReal

noncomputable section

theorem lower_of_regular {f : ℝ → R3} (p : RegularParameter f) : LowerChords f := by
  intro s
  obtain ⟨L,r,m,C,hr,hm,hC,B⟩ := p.bounds s
  have pos : 0 < ‖L‖+1 := by positivity
  refine ⟨r,hr,m/(‖L‖+1),div_pos hm pos,?_⟩
  intro x hx y hy le
  have h := (B x hx y hy le).1
  rw [div_mul_eq_mul_div,div_le_iff₀ pos]
  exact h.trans ((le_abs_self _).trans ((L.le_opNorm _).trans
    (by nlinarith only [norm_nonneg (f y-f x)])))

theorem LowerChords.of_domination {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {p : ℝ → E} {q : ℝ → F} (low : LowerChords p)
    (dom : ∀ s, ∃ r > 0, ∃ C ≥ 0, ∀ x ∈ ball s r, ∀ y ∈ ball s r,
      dist (p x) (p y) ≤ C * dist (q x) (q y)) : LowerChords q := by
  intro s
  obtain ⟨r,hr,k,hk,B⟩ := low s
  obtain ⟨a,ha,C,hC,D⟩ := dom s
  have pos : 0 < C+1 := by linarith
  refine ⟨min r a,lt_min hr ha,k/(C+1),div_pos hk pos,?_⟩
  intro x hx y hy le
  have h := B x (ball_subset_ball (min_le_left ..) hx) y (ball_subset_ball (min_le_left ..) hy) le
  have d := D y (ball_subset_ball (min_le_right ..) hy) x (ball_subset_ball (min_le_right ..) hx)
  rw [dist_eq_norm,dist_eq_norm] at d
  rw [div_mul_eq_mul_div,div_le_iff₀ pos]
  exact h.trans (d.trans (by nlinarith only [norm_nonneg (q y-q x)]))

structure PlanarClock (U : Set RealPlane) where
  curve : ℝ → RealPlane
  cont : Continuous curve
  per : Periodic curve period
  inj : InjOn curve (Ico 0 period)
  image : range curve = U
  straight : LinearGerms curve
  lower : LowerChords curve

/-- On a finite affine surface the inverse image of a straight ray in one
face is straight, even if the face has lower dimension. -/
theorem lift_sheet_clock {D X Y Z : Set R3} (E : EmbeddedPants D X Y Z)
    {U : Set RealPlane} (sub : U ⊆ realPants) {L : ℝ≥0} (lip : LipschitzOnWith L E.f U)
    {p : ℝ → R3} (reg : RegularParameter p) (pl : LinearGerms p) (im : range p = E.f '' U) :
    ∃ k : PlanarClock U, E.f ∘ k.curve = p := by
  classical
  have single : InjOn E.f realPants := injOn_iff_injective.mpr E.embedding.injective
  choose q hq eq using fun s => show p s ∈ E.f '' U from im ▸ mem_range_self s
  let z (s : ℝ) : realPants := ⟨q s,sub (hq s)⟩
  have cz : Continuous z := E.embedding.continuous_iff.mpr
    (show Continuous (realPants.domRestrict E.f ∘ z) from
      (show realPants.domRestrict E.f ∘ z = p from funext eq) ▸ reg.cont)
  have cq : Continuous q := continuous_subtype_val.comp cz
  have periodic : Periodic q period := fun s => single (sub (hq _)) (sub (hq _))
    ((eq _).trans ((reg.per s).trans (eq _).symm))
  have injective : InjOn q (Ico 0 period) := fun x hx y hy e =>
    reg.inj hx hy ((eq x).symm.trans ((congrArg E.f e).trans (eq y)))
  have rangeq : range q = U := by
    refine Subset.antisymm (range_subset_iff.mpr hq) (fun x hx => ?_)
    obtain ⟨s,hs⟩ : E.f x ∈ range p := im.symm ▸ mem_image_of_mem E.f hx
    exact ⟨s,single (sub (hq s)) (sub hx) ((eq s).trans hs)⟩
  let F := E.faces.toFinset
  let cell (i : F) := convexHull ℝ (range i.val)
  have inDom (i : F) : cell i ⊆ realPants := by
    rw [← E.cover]
    exact subset_iUnion₂_of_subset i.val (List.mem_toFinset.mp i.property) Subset.rfl
  choose A affine using fun i : F => E.affine i.val (List.mem_toFinset.mp i.property)
  let face (i : F) := A i '' cell i
  have face_eq (i : F) : face i = E.f '' cell i := (image_congr (affine i)).symm
  have compact (i : F) : IsCompact (face i) :=
    ((finite_range i.val).isCompact_convexHull ℝ).image (A i).continuous_of_finiteDimensional
  have convex (i : F) : Convex ℝ (face i) := (convex_convexHull ..).affine_image (A i)
  have covers (s : ℝ) : ∃ i : F, p s ∈ face i := by
    obtain ⟨v,hv,xv⟩ := mem_iUnion₂.mp (E.cover.symm ▸ sub (hq s))
    let i : F := ⟨v,by simpa [F] using hv⟩
    exact ⟨i,face_eq i ▸ ⟨q s,xv,eq s⟩⟩
  have lin : LinearGerms q := by
    intro s d
    obtain ⟨v,R,hR,st⟩ := pl s d
    obtain ⟨i,r,hr,le,which⟩ := exists_ray_cell face (fun i => (compact i).isClosed) convex
      (p s) v hR (fun h hh => st h hh ▸ covers (s+h*d))
    have atCell {h : ℝ} (hh : h ∈ Icc 0 r) : q (s+h*d) ∈ cell i := by
      obtain ⟨x,hx,val⟩ : p (s+h*d) ∈ E.f '' cell i := by
        rw [← face_eq,st h ⟨hh.1,hh.2.trans le⟩]; exact which h hh
      exact single (inDom i hx) (sub (hq _)) (val.trans (eq _).symm) ▸ hx
    have origin : q s ∈ cell i := by simpa using atCell (left_mem_Icc.mpr hr.le)
    have tip : q (s+r*d) ∈ cell i := atCell (right_mem_Icc.mpr hr.le)
    refine ⟨r⁻¹ • (q (s+r*d)-q s),r,hr,?_⟩
    intro h hh
    let a := h/r
    have ha : a ∈ Icc 0 1 := ⟨div_nonneg hh.1 hr.le,(div_le_one hr).mpr hh.2⟩
    let y := AffineMap.lineMap (q s) (q (s+r*d)) a
    have hy : y ∈ cell i := (convex_convexHull ..).segment_subset origin tip
      (lineMap_mem_segment ℝ _ _ ha)
    have val : E.f y = p (s+h*d) := by
      rw [affine i hy]
      change A i (AffineMap.lineMap _ _ a) = _
      rw [(A i).apply_lineMap,← affine i origin,← affine i tip,eq,eq,
        st r ⟨hr.le,le⟩,st h ⟨hh.1,hh.2.trans le⟩,AffineMap.lineMap_apply_module',add_sub_cancel_left,
        smul_smul,div_mul_cancel₀ _ hr.ne',add_comm]
    have same := single (sub (hq _)) (inDom i hy) ((eq _).trans val.symm)
    simpa only [y,AffineMap.lineMap_apply_module',a,smul_smul,div_eq_mul_inv,add_comm] using same
  have low := (lower_of_regular reg).of_domination (q := q) (fun s =>
    ⟨1,zero_lt_one,L,L.coe_nonneg,fun x _ y _ => by
      rw [← eq x,← eq y]; exact lip.dist_le_mul _ (hq x) _ (hq y)⟩)
  exact ⟨⟨q,cq,periodic,injective,rangeq,lin,low⟩,funext eq⟩

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
