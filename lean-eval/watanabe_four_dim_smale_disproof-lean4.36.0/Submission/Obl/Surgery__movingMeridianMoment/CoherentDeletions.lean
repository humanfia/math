-- Adapted from o050/x0153, Surgery__localizedTetrahedronTori/CoherentDeletions.lean, in this LOT tree.
import Submission.Lib.SurgeryVertex
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIFillings

/-! Interpolating the two contractions of the moving center gives a smooth family of
ambient ball transports. Its two end choices preserve the tunnel and the peg, respectively.
All choices preserve the marked ball on the return edge, and give the same vertex switch. -/

namespace Submission.Obl.Surgery__movingMeridianMoment
namespace CoherentDeletions

open TypeIISurface TypeIIPush Set
open scoped ContDiff unitInterval

noncomputable section

abbrev Params := ℝ × Q

def centers (z : Params) : V :=
  (1 - z.1) • fillingTrack false z.2 + z.1 • fillingTrack true z.2

theorem smooth_centers : ContDiff ℝ ∞ centers :=
  ((contDiff_const.sub contDiff_fst).smul ((smooth_fillingTrack false).comp contDiff_snd)).add
    (contDiff_fst.smul ((smooth_fillingTrack true).comp contDiff_snd))

theorem centers_left (q : Q) : centers (0,q) = fillingTrack false q := by simp [centers]
theorem centers_right (q : Q) : centers (1,q) = fillingTrack true q := by simp [centers]

private theorem centers_agree (b : ℝ) {q : Q} {x : V}
    (hl : fillingTrack false q = x) (hr : fillingTrack true q = x) : centers (b,q) = x := by
  simp only [centers, hl, hr, ← add_smul, sub_add_cancel, one_smul]

theorem centers_start (b s t : ℝ) : centers (b,(0,s),t) = track (s,t) :=
  centers_agree _ (filling_start ..) (filling_start ..)

theorem centers_finish (b s t : ℝ) : centers (b,(1,s),t) = mark :=
  centers_agree _ (filling_end ..) (filling_end ..)

theorem centers_border (b u s t : ℝ)
    (h : s ≤ 1/8 ∨ 7/8 ≤ s ∨ t ≤ 1/8 ∨ 7/8 ≤ t) : centers (b,(u,s),t) = mark :=
  centers_agree _ (filling_border _ _ _ _ h) (filling_border _ _ _ _ h)

abbrev Motion := Submission.Lib.SurgeryVertex.Moving

/-- At the two ends of the auxiliary interval this is the usual two-deletion model. -/
def filled (K : Motion) : FilledMotions where
  r := K.r
  positive := K.positive
  small := K.small
  R := K.R
  room := K.room
  move b q := K.move (if b then 1 else 0, q)
  smooth _ := K.smooth.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  smooth_inv _ := K.smooth_inv.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  agree s t := (K.common 1 s t).symm
  trivial _ := K.trivial _
  start _ := K.start _
  seam _ := K.seam _
  translate b u s t v hv := by
    have tr (b : I) : K.move ((b:ℝ), ((u:ℝ), (s:ℝ)), (t:ℝ)) (mark+v) =
        centers ((b:ℝ), ((u:ℝ), (s:ℝ)), (t:ℝ)) + v := K.translate b u s t v hv
    cases b
    · simpa only [show ((0 : I) : ℝ) = 0 from rfl, Bool.false_eq_true, ite_false, centers_left] using tr 0
    · simpa only [show ((1 : I) : ℝ) = 1 from rfl, ite_true, centers_right] using tr 1
  exterior b := by cases b <;> first | exact K.exterior 0 | exact K.exterior 1
  tunnel := K.tunnel
  peg_fixed := K.peg_fixed

theorem exists_motion : Nonempty Motion := by
  let P := I × I × I
  let sample (p : P × I) : Params := (p.1.1,(p.1.2.1,p.1.2.2),p.2)
  let c := centers ∘ sample
  have hs : Continuous sample := by dsimp only [sample,P]; fun_prop
  have hc : Continuous c := smooth_centers.continuous.comp hs
  let obstacle (z : (I × I) × I) :=
    min 1 (min ‖(fillingTrack false ((z.1.1,z.1.2),z.2)).fst‖
      ‖fillingTrack true ((z.1.1,z.1.2),z.2) - peg‖)
  have hq : Continuous (fun z : (I × I) × I ↦ (((z.1.1:ℝ),(z.1.2:ℝ)),(z.2:ℝ))) := by fun_prop
  have ho : Continuous obstacle := continuous_const.min
    (((WithLp.continuous_fst 2 ℂ ℝ).comp ((smooth_fillingTrack false).continuous.comp hq)).norm.min
      ((((smooth_fillingTrack true).continuous.comp hq).sub continuous_const).norm))
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty ho.continuousOn
  have hpos : 0 < obstacle z := lt_min zero_lt_one (lt_min
    (norm_pos_iff.mpr (erasePeg_avoids _ _))
    (norm_pos_iff.mpr (sub_ne_zero.mpr (eraseTunnel_avoids _ _))))
  let r := obstacle z / 8
  have hr : 0 < r := div_pos hpos (by norm_num)
  have hrs : r ≤ 1/8 := div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
  have hsep (y : (I × I) × I) : 8*r ≤ ‖(fillingTrack false ((y.1.1,y.1.2),y.2)).fst‖ ∧
      8*r ≤ ‖fillingTrack true ((y.1.1,y.1.2),y.2) - peg‖ := by
    rw [show 8*r = obstacle z by dsimp [r]; ring]
    have h : obstacle z ≤ obstacle y := hz (mem_univ y)
    exact le_min_iff.mp (h.trans (min_le_right ..))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC ((0,0,0),0) trivial)
  obtain ⟨F⟩ := BallMotion.exists_lift hc hr
  obtain ⟨S,a,N,hF,-,-,-⟩ := F.subdivision
  let node (p : Params) (i : ℕ) := centers (p.1,p.2.1,p.2.2*(a i : ℝ))
  let move (p : Params) := S.transport (node p) N
  have sn (i : ℕ) : ContDiff ℝ ∞ (fun p ↦ node p i) :=
    smooth_centers.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).mul contDiff_const)))
  have eq (b u s t : I) : move (b,(u,s),t) = F.move ((b,u,s),t) := by rw [hF]; rfl
  refine ⟨{r := r, positive := hr, small := hrs, R := C+4*r+3, room := by linarith
           move := move, smooth := S.contDiff_apply _ (fun i ↦ (sn i).comp contDiff_fst) _ contDiff_snd
           smooth_inv := S.contDiff_symm_apply _ (fun i ↦ (sn i).comp contDiff_fst) _ contDiff_snd
           common := ?_, trivial := ?_, start := ?_, seam := ?_, translate := ?_, exterior := ?_
           tunnel := ?_, peg_fixed := ?_}⟩
  · intro b s t
    simp [move,node,centers_start]
  · intro b s t
    simp [move,node,centers_finish,S.transport_const]
  · intro b u s
    have e (i : ℕ) : node (b,(u,s),0) i = mark := by
      simpa [node] using centers_border b u s 0 (Or.inr (Or.inr (Or.inl (by norm_num))))
    simp only [move,funext e,S.transport_const]
  · intro b u s t h
    have e (i : ℕ) : node (b,(u,s),t) i = mark := centers_border _ _ _ _ (h.imp_right Or.inl)
    simp only [move,funext e,S.transport_const]
  · intro b u s t v hv
    rw [eq]
    have h₀ : c ((b,u,s),0) = mark := centers_border _ _ _ _ (Or.inr (Or.inr (Or.inl (by norm_num))))
    change F.move ((b,u,s),t) (mark+v) = c ((b,u,s),t) + v
    simpa only [h₀] using F.translate (b,u,s) t v hv
  · intro b u s t x hx
    rw [eq]
    apply F.outside
    intro v
    linarith [norm_sub_norm_le x (c ((b,u,s),v)),hC ((b,u,s),v) trivial]
  · intro u s t x hx
    rw [show (0 : ℝ) = ((0 : I) : ℝ) from rfl,eq]
    apply F.outside
    intro v
    let y := c ((0,u,s),v)
    have hy : 8*r ≤ ‖y.fst‖ := by simpa [y,c,sample,centers_left] using (hsep ((u,s),v)).1
    have h₁ := norm_sub_norm_le y.fst x.fst
    rw [norm_sub_rev] at h₁
    have h₂ : ‖x.fst-y.fst‖ ≤ ‖x-y‖ := WithLp.norm_fst_le ℂ (x-y)
    change 2*r ≤ ‖x-y‖
    linarith
  · intro u s t x hx
    change ‖x-peg‖ ≤ 2*r at hx
    rw [show (1 : ℝ) = ((1 : I) : ℝ) from rfl,eq]
    apply F.outside
    intro v
    let y := c ((1,u,s),v)
    have hy : 8*r ≤ ‖y-peg‖ := by simpa [y,c,sample,centers_right] using (hsep ((u,s),v)).2
    have h := norm_sub_le_norm_sub_add_norm_sub y x peg
    rw [norm_sub_rev y x] at h
    change 2*r ≤ ‖x-y‖
    linarith

end
end CoherentDeletions
end Submission.Obl.Surgery__movingMeridianMoment
