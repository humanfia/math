import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.ProjectionPatch
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.RaisedSaddle
import Submission.Obl.Piccirillo__sliceOfTraceEmbedding.Coordinates
import Submission.Obl.Piccirillo__transportRibbonImmersionOnSlab

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface LeanEval.KnotTheory Set Function Metric Filter
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding (regularAt_of_leftInverse)
open scoped ContDiff Topology

/-- Signed-square coordinates on a spatially embedded patch. The marking
maps are globally smooth, and inverse to each other on the indicated sets. -/
structure SaddleBox (D : Set Plane) (F : Plane → R3 × ℝ) (p : Plane) where
  patch : ProjectionPatch D F p
  coord : Plane → Plane
  point : Plane → Plane
  sCoord : ContDiff ℝ ∞ coord
  sPoint : ContDiff ℝ ∞ point
  coord_center : coord p = 0
  point_center : point 0 = p
  U : Set Plane
  openU : IsOpen U
  center : p ∈ U
  inDomain : U ⊆ interior D
  inPatch : U ⊆ patch.source
  positive : ∀ x ∈ U, 0 < (F x).2
  equation : ∀ x ∈ U, (F x).2 = (F p).2 + saddleHeight (coord x)
  left : LeftInvOn point coord U
  size : ℝ
  size_pos : 0 < size
  maps : MapsTo point (closedBall 0 size) U
  right : RightInvOn point coord (closedBall 0 size)

theorem saddleBox_of_germs {D : Set Plane} {F : Plane → R3 × ℝ} {p : Plane}
    (P : ProjectionPatch D F p) (hs : ContDiff ℝ ∞ F) (hp : p ∈ interior D) (hh : 0 < (F p).2)
    {coord point : Plane → Plane} (sc : ContDiff ℝ ∞ coord) (sp : ContDiff ℝ ∞ point)
    (cp : coord p = 0) (pp : point 0 = p) (left : ∀ᶠ x in 𝓝 p, point (coord x) = x)
    (right : ∀ᶠ z in 𝓝 (0 : Plane), coord (point z) = z)
    (height : ∀ᶠ z in 𝓝 (0 : Plane), (F (point z)).2 = (F p).2 + saddleHeight z) :
    Nonempty (SaddleBox D F p) := by
  have tc : Tendsto coord (𝓝 p) (𝓝 0) := cp ▸ sc.continuous.continuousAt
  have tp : Tendsto point (𝓝 0) (𝓝 p) := pp ▸ sp.continuous.continuousAt
  have nh : ∀ᶠ x in 𝓝 p, x ∈ interior D ∧ x ∈ P.source ∧ 0 < (F x).2 ∧
      point (coord x) = x ∧ (F x).2 = (F p).2 + saddleHeight (coord x) := by
    filter_upwards [isOpen_interior.mem_nhds hp,P.isOpen.mem_nhds P.center,
      hs.snd.continuous.continuousAt (Ioi_mem_nhds hh),left,tc.eventually height]
      with x hd hx hpos inv eq using ⟨hd,hx,hpos,inv,by rwa [inv] at eq⟩
  obtain ⟨U,hU,oU,pu⟩ := _root_.mem_nhds_iff.mp nh
  obtain ⟨R,pos,inside⟩ := Metric.mem_nhds_iff.mp (Eventually.and (p := fun z => point z ∈ U) (tp (oU.mem_nhds pu)) right)
  have hB : closedBall (0:Plane) (R/2) ⊆ ball 0 R := closedBall_subset_ball (half_lt_self pos)
  exact ⟨⟨P,coord,point,sc,sp,cp,pp,U,oU,pu,fun _ hx => (hU hx).1,
    fun _ hx => (hU hx).2.1,fun _ hx => (hU hx).2.2.1,
    fun _ hx => (hU hx).2.2.2.2,
    fun _ hx => (hU hx).2.2.2.1,R/2,half_pos pos,fun _ hz => (inside (hB hz)).1,
    fun _ hz => (inside (hB hz)).2⟩⟩

namespace SaddleBox

variable {D : Set Plane} {F : Plane → R3 × ℝ} {p : Plane} (C : SaddleBox D F p)

noncomputable def correction (r t η : ℝ) : Plane → ℝ :=
  C.U.indicator (saddleLift r t η ∘ C.coord)

noncomputable def movie (r t η : ℝ) (x : Plane) : R3 × ℝ :=
  ((F x).1,(F x).2 + C.correction r t η x)

theorem correction_on {r t η : ℝ} {x : Plane} (hx : x ∈ C.U) :
    C.correction r t η x = saddleLift r t η (C.coord x) := indicator_of_mem hx _

theorem correction_support {r t η : ℝ} (ht : 0 < t) (hη : 0 < η) (width : 4*t^2 < r)
    (collar : η < r) (fits : 3*r < C.size^2) : tsupport (C.correction r t η) ⊆ C.U := by
  let K := C.point '' closedBall (0 : Plane) C.size
  have comp : IsCompact K := (isCompact_closedBall _ _).image C.sPoint.continuous
  apply Subset.trans (closure_minimal (t := K) ?_ comp.isClosed)
    (image_subset_iff.mpr C.maps)
  intro x hx
  have ne : C.correction r t η x ≠ 0 := hx
  by_cases xU : x ∈ C.U
  · rw [C.correction_on xU] at ne
    have localBox := mt (saddleLift_zero (r := r) ht hη (z := C.coord x)) ne
    push Not at localBox
    refine ⟨C.coord x,?_,C.left xU⟩
    rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff]
    have pos := C.size_pos
    constructor <;> rw [Real.norm_eq_abs,abs_le] <;> constructor <;>
      nlinarith [localBox.1,localBox.2]
  · exact (ne (indicator_of_notMem xU _)).elim

theorem correction_smooth {r t η : ℝ} (supp : tsupport (C.correction r t η) ⊆ C.U) :
    ContDiff ℝ ∞ (C.correction r t η) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ C.U
  · apply ((saddleLift_smooth r t η).comp C.sCoord).contDiffAt.congr_of_eventuallyEq
    filter_upwards [C.openU.mem_nhds hx] with y hy using C.correction_on hy
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp
        (fun h => hx (supp h)))

theorem on_source {r t η : ℝ} {x : Plane} (hx : x ∈ C.U) :
    (C.movie r t η x).2 = (F p).2 + raisedHeight r t η (C.coord x) := by
  change (F x).2 + C.correction r t η x = _
  rw [C.equation x hx,C.correction_on hx,raisedHeight,add_assoc]

theorem off_source {r t η : ℝ} {x : Plane} (hx : x ∉ C.U) : C.movie r t η x = F x := by
  change ((F x).1,(F x).2 + C.U.indicator _ x) = F x
  simp [indicator_of_notMem hx]

theorem coord_surjective {x : Plane} (hx : x ∈ C.U) : Surjective (fderiv ℝ C.coord x) := by
  apply (LinearMap.injective_iff_surjective (f := (fderiv ℝ C.coord x).toLinearMap)).mp
  exact (regularAt_of_leftInverse (g := C.point) C.sCoord.contDiffAt
    (C.sPoint.differentiable (by decide) _) (Eventually.mono (p := fun y => y ∈ C.U) (C.openU.mem_nhds hx) fun y hy => C.left hy)).inj

theorem lower_level {r t η : ℝ} (hr : 0 < r) (ht : 0 < t) (hη : 0 < η) (width : 4*t^2 < r)
    (x : Plane) :
    ((F p).2-r ≤ (C.movie r t η x).2 ↔ (F p).2-r ≤ (F x).2) ∧
    ((C.movie r t η x).2 = (F p).2-r ↔ (F x).2 = (F p).2-r) := by
  by_cases hx : x ∈ C.U
  · rw [C.on_source hx,C.equation x hx]
    obtain ⟨l,m⟩ := raisedHeight_lower hr ht hη width (C.coord x)
    constructor <;> constructor <;> intro hyp
    · linarith [(l.mp (by linarith : -r ≤ raisedHeight r t η (C.coord x)))]
    · linarith [(l.mpr (by linarith : -r ≤ saddleHeight (C.coord x)))]
    · linarith [(m.mp (by linarith : raisedHeight r t η (C.coord x) = -r))]
    · linarith [(m.mpr (by linarith : saddleHeight (C.coord x) = -r))]
  · simp [C.off_source hx]

/-- Inside the saddle coordinates the lifted movie is regular at and below
its upper marking. -/
theorem regular_below_upper (B : SaddleBox D F p) {r t η : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hη : 0 < η) {x : Plane} (hx : x ∈ B.U) (high : (B.movie r t η x).2 ≤ (F p).2+r) :
    fderiv ℝ (Prod.snd ∘ B.movie r t η) x ≠ 0 := by
  have germ : Prod.snd ∘ B.movie r t η =ᶠ[𝓝 x] fun y => (F p).2 + raisedHeight r t η (B.coord y) := by
    filter_upwards [B.openU.mem_nhds hx] with y hy using B.on_source hy
  rw [show (B.movie r t η x).2 = _ from B.on_source hx] at high
  have sub := raisedHeight_regular hr ht hη (le_of_add_le_add_left high)
  have sr : ContDiff ℝ ∞ (raisedHeight r t η) :=
    (contDiff_snd.pow 2 |>.sub (contDiff_fst.pow 2)).add (saddleLift_smooth r t η)
  have dr := ((sr.differentiable (by decide) (B.coord x)).hasFDerivAt.comp x
    (B.sCoord.differentiable (by decide) x).hasFDerivAt).const_add (F p).2
  intro zero
  have dz := (dr.congr_of_eventuallyEq germ).fderiv.symm.trans zero
  apply sub
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := B.coord_surjective hx v
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L w) dz

/-- The upper boundary of the modified movie already contains the new handle.
Regular transport carries any realization of this boundary back to the
original lower marked level. -/
theorem descend {d : ℕ} (B : SaddleBox (domain d) F p)
    (sF : ContDiff ℝ ∞ F) (jF : InjOn F (domain d))
    (imF : ∀ x ∈ domain d, Injective (fderiv ℝ F x))
    (floor : ∀ x ∈ domain d, 0 ≤ (F x).2 ∧ ((F x).2 = 0 ↔ x ∈ rim d))
    {r t η : ℝ} (hr : 0 < r) (ht : 0 < t) (hη : 0 < η) (width : 4*t^2 < r)
    (collar : η < r) (fits : 3*r < B.size^2) (room : 2*r < B.patch.radius)
    (above : 0 ≤ (F p).2-r)
    (only : ∀ x ∈ domain d, (F x).2 ∈ Icc ((F p).2-r) ((F p).2+r) →
      fderiv ℝ (Prod.snd ∘ F) x = 0 → x = p) :
    Submission.Lib.RibbonImmersion.RealizedAbove d (B.movie r t η) ((F p).2+r) →
    Submission.Lib.RibbonImmersion.RealizedAbove d F ((F p).2-r) := by
  let k := B.correction r t η
  let G := B.movie r t η
  have supp : tsupport k ⊆ B.U := B.correction_support ht hη width collar fits
  have sk : ContDiff ℝ ∞ k := B.correction_smooth supp
  have bound (x : Plane) : k x ∈ Ico 0 B.patch.radius := by
    by_cases hx : x ∈ B.U
    · obtain ⟨nonneg,le⟩ := saddleLift_mem (t := t) hr hη (B.coord x)
      rw [show k x = _ from B.correction_on hx]
      exact ⟨nonneg,by linarith [sq_nonneg t]⟩
    · rw [show k x = 0 from indicator_of_notMem hx _]
      exact ⟨le_rfl,B.patch.pos⟩
  have sG : ContDiff ℝ ∞ G := sF.fst.prodMk (sF.snd.add sk)
  obtain ⟨jG,imG⟩ := B.patch.lift_embedding sF jF imF sk (supp.trans B.inPatch) bound
  have floorG (x : Plane) (xd : x ∈ domain d) :
      0 ≤ (G x).2 ∧ ((G x).2 = 0 ↔ x ∈ rim d) := by
    by_cases hx : x ∈ B.U
    · have old := B.positive x hx
      have hG : 0 < (G x).2 := add_pos_of_pos_of_nonneg old (bound x).1
      exact ⟨hG.le,iff_of_false hG.ne' (fun e => old.ne' ((floor _ xd).2.mpr e))⟩
    · simpa only [G,B.off_source hx] using floor x xd
  have regular (x : Plane) (xd : x ∈ domain d)
      (inSlab : (G x).2 ∈ Icc ((F p).2-r) ((F p).2+r)) :
      fderiv ℝ (Prod.snd ∘ G) x ≠ 0 := by
    by_cases hx : x ∈ B.U
    · exact B.regular_below_upper hr ht hη hx inSlab.2
    · have outside := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (supp h))
      have germ : Prod.snd ∘ G =ᶠ[𝓝 x] Prod.snd ∘ F := by
        filter_upwards [outside] with y hy using add_eq_left.mpr hy
      intro zero
      have eq : (G x).2 = (F x).2 := germ.eq_of_nhds
      exact hx ((only x xd (eq ▸ inSlab) ((germ.fderiv_eq (𝕜 := ℝ)).symm.trans zero)) ▸ B.center)
  intro upper
  obtain ⟨g,ribbon,mark⟩ := Submission.Piccirillo.transportRibbonImmersionOnSlab d G sG jG imG
    floorG _ _ above (by linarith) regular upper
  have levels : {x ∈ domain d | (F p).2-r ≤ (G x).2} = {x ∈ domain d | (F p).2-r ≤ (F x).2} :=
    Set.ext fun x => and_congr_right fun _ => (B.lower_level hr ht hη width x).1
  exact ⟨g,levels ▸ ribbon,fun x hx => mark ⟨hx.1,((B.lower_level hr ht hη width x).2).mpr hx.2⟩⟩

end SaddleBox

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
