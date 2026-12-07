-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIFillings.lean, in this LOT tree.
-- Adapted from o005/x0068, commit 3f67366, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIFillings.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIPush

/-! # Coherent smooth cancellations of the type-II circle family -/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIPush

open Set Metric TypeIISurface
open scoped unitInterval ContDiff

noncomputable section

abbrev Q := (ℝ × ℝ) × ℝ

/-- With the stationary ball filled use the logarithmic contraction, and
with the tunnel filled use the reflected-patch contraction. -/
def fillingTrack (b : Bool) (q : Q) : V := (if b then eraseTunnel else erasePeg)
  (q.1.1,coordinate (q.1.2,q.2))

theorem smooth_fillingTrack (b : Bool) : ContDiff ℝ ∞ (fillingTrack b) := by
  have h : ContDiff ℝ ∞ (fun q : Q ↦ (q.1.1, coordinate (q.1.2,q.2))) :=
    (contDiff_fst.comp contDiff_fst).prodMk (smooth_coordinate.comp
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  cases b
  · exact smooth_erasePeg.comp h
  · exact smooth_eraseTunnel.comp h

theorem filling_start (b : Bool) (s t : ℝ) : fillingTrack b ((0,s),t) = track (s,t) := by
  cases b
  · exact erasePeg_start _
  · exact eraseTunnel_start _

theorem filling_end (b : Bool) (s t : ℝ) : fillingTrack b ((1,s),t) = mark := by
  cases b
  · exact erasePeg_end _
  · exact eraseTunnel_end _

theorem filling_border (b : Bool) (u s t : ℝ)
    (h : s ≤ 1/8 ∨ 7/8 ≤ s ∨ t ≤ 1/8 ∨ 7/8 ≤ t) : fillingTrack b ((u,s),t) = mark := by
  have he : 6 ≤ |(coordinate (s,t)).re| ∨ 6 ≤ |(coordinate (s,t)).im| := by
    simp [coordinate]
    rcases h with h | h | h | h
    · exact Or.inl (by linarith [neg_le_abs (16*s-8)])
    · exact Or.inl (by linarith [le_abs_self (16*s-8)])
    · exact Or.inr (by linarith [neg_le_abs (16*t-8)])
    · exact Or.inr (by linarith [le_abs_self (16*t-8)])
  cases b
  · exact erasePeg_border _ (he.elim (fun h ↦ h.trans (Complex.abs_re_le_norm _))
      (fun h ↦ h.trans (Complex.abs_im_le_norm _)))
  · exact eraseTunnel_border _ he

/-- One family for both fillings. At filling parameter zero their common
face is exactly the original switch. At the other face both are constant. -/
structure FilledMotions where
  r : ℝ
  positive : 0 < r
  small : r ≤ 1/8
  R : ℝ
  room : 2+r < R
  move : Bool → Q → Equiv.Perm V
  smooth : ∀ b, ContDiff ℝ ∞ (fun z : Q × V ↦ move b z.1 z.2)
  smooth_inv : ∀ b, ContDiff ℝ ∞ (fun z : Q × V ↦ (move b z.1).symm z.2)
  agree : ∀ s t, move false ((0,s),t) = move true ((0,s),t)
  trivial : ∀ b s t, move b ((1,s),t) = Equiv.refl V
  start : ∀ b u s, move b ((u,s),0) = Equiv.refl V
  seam : ∀ b u s t, s ≤ 1/8 ∨ 7/8 ≤ s → move b ((u,s),t) = Equiv.refl V
  translate : ∀ b (u s t : I) v, ‖v‖ ≤ r →
    move b ((u,s),t) (mark+v) = fillingTrack b ((u,s),t) + v
  exterior : ∀ b (u s t : I) x, R-r ≤ ‖x‖ → move b ((u,s),t) x = x
  tunnel : ∀ (u s t : I) x, ‖x.fst‖ ≤ 2*r → move false ((u,s),t) x = x
  peg_fixed : ∀ (u s t : I) x, ‖x-peg‖ ≤ 2*r → move true ((u,s),t) x = x

namespace FilledMotions
variable (K : FilledMotions)

/-- The shared face gives one vertex switch with both smooth cancellations
available for that exact family of diffeomorphisms. -/
def vertex : Model where
  r := K.r
  R := K.R
  positive := K.positive
  small := K.small
  room := K.room
  move := fun q ↦ K.move false ((0,q.1),q.2)
  smooth := (K.smooth false).comp ((((contDiff_const.prodMk
    (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd)
  smooth_inv := (K.smooth_inv false).comp ((((contDiff_const.prodMk
    (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd)
  start := K.start false 0
  parameter_collar := K.seam false 0
  translate := fun s t v hv ↦ by
    change K.move false ((0,(s:ℝ)),(t:ℝ)) (mark+v) = track (s,t)+v
    rw [← filling_start false]; exact K.translate false 0 s t v hv
  exterior := K.exterior false 0
  tunnel := K.tunnel 0
  stationaryBall := fun s t x hx ↦ by
    change K.move false ((0,(s:ℝ)),(t:ℝ)) x = x
    rw [K.agree]; exact K.peg_fixed 0 s t x hx

/-- Even along the contraction the marked moving ball has returned on the
top face. The parameter side faces and the exterior collar stay fixed. -/
theorem top_mark (b : Bool) (u s : I) (x : V) (hx : ‖x-mark‖ ≤ K.r) :
    K.move b (((u:ℝ),(s:ℝ)),1) x = x := by
  have h := K.translate b u s 1 (x-mark) hx
  have ht : fillingTrack b (((u:ℝ),(s:ℝ)),1) = mark :=
    filling_border _ _ _ _ (Or.inr (Or.inr (Or.inr (by norm_num))))
  change K.move b (((u:ℝ),(s:ℝ)),1) (mark+(x-mark)) =
    fillingTrack b (((u:ℝ),(s:ℝ)),1) + (x-mark) at h
  simpa only [ht,add_sub_cancel] using h

end FilledMotions

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIPush
