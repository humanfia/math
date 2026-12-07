import Submission.Obl.Surgery__localizedTetrahedronTori.TypeIPush
import Submission.Obl.Surgery__localizedTetrahedronTori.ControlApproximation

/-! Coherent deletion isotopies of the type-I commutator point push.
The two contractions need only be continuous. Smoothing control points in
the common spatial subdivision retains the original return diffeomorphism. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.StaticDeletions

open TypeIPush BallMotion Set Metric
open Submission.Lib.MeridianLinks.PlaneMeridians
open scoped ContDiff Manifold unitInterval

noncomputable section

/-- A square of choices for each time of the point push. On the respective
faces it fixes the mark and either or both of the two tunnels. -/
structure Family (M : Model) extends CubeMotion V where
  start : ∀ m b, perm (coords (m,b,0)) = Equiv.refl V
  finish : ∀ m b, perm (coords (m,b,1)) = M.move 1
  far : ∀ p x, M.R - M.r ≤ ‖x‖ → perm (coords p) x = x
  translates : ∀ p, ∃ a, ∀ x, ‖x‖ ≤ M.r → perm (coords p) x = a+x
  mark : ∀ b t x, ‖x‖ ≤ M.r → perm (coords (1,b,t)) x = x
  tunnel : ∀ (b : Bool) m t x, ‖x.fst-kept b‖ ≤ 2*M.r →
    perm (coords (m,if b then 1 else 0,t)) x = x
  common : ∀ b t x z, z = 1 ∨ z = -1 → ‖x.fst-z‖ ≤ 2*M.r → perm (coords (0,b,t)) x = x

private def hom (b : Bool) := (commutator_null_after_fill b).some
private def pos (b : Bool) (p : I × I) : V := WithLp.toLp 2 ((hom b p).val,0)
private theorem continuous_pos (b : Bool) : Continuous (pos b) :=
  (WithLp.prod_continuous_toLp 2 ℂ ℝ).comp
    ((continuous_subtype_val.comp (hom b).continuous).prodMk continuous_const)

private theorem pos_left (b : Bool) (s : I) : pos b (0,s) = center s :=
  congrArg (fun z ↦ WithLp.toLp 2 (z,(0:ℝ))) (congrArg Subtype.val ((hom b).apply_zero s))
private theorem pos_right (b : Bool) (s : I) : pos b (1,s) = 0 := by
  change WithLp.toLp 2 ((hom b (1,s)).val,0) = _
  rw [(hom b).apply_one]; rfl
private theorem pos_start (b : Bool) (s : I) : pos b (s,0) = 0 := by
  change WithLp.toLp 2 ((hom b (s,0)).val,0) = _
  rw [(hom b).source]; rfl
private theorem pos_finish (b : Bool) (s : I) : pos b (s,1) = 0 := by
  change WithLp.toLp 2 ((hom b (s,1)).val,0) = _
  rw [(hom b).target]; rfl

private def track (z : (I × I) × I) : V :=
  (1-(z.1.1:ℝ)) • pos false (z.1.2,z.2) + (z.1.1:ℝ) • pos true (z.1.2,z.2)

private theorem continuous_track : Continuous track := by
  have hq : Continuous (fun z : (I × I) × I ↦ (z.1.2,z.2)) := continuous_fst.snd.prodMk continuous_snd
  have hb : Continuous (fun z : (I × I) × I ↦ (z.1.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst.fst
  exact ((continuous_const.sub hb).smul ((continuous_pos false).comp hq)).add
    (hb.smul ((continuous_pos true).comp hq))

private theorem track_left (b s : I) : track ((b,0),s) = center s := by
  simp only [track,pos_left,← add_smul,sub_add_cancel,one_smul]
private theorem track_right (b s : I) : track ((b,1),s) = 0 := by simp [track,pos_right]
private theorem track_start (p : I × I) : track (p,0) = 0 := by simp [track,pos_start]
private theorem track_finish (p : I × I) : track (p,1) = 0 := by simp [track,pos_finish]
private theorem track_side (b : Bool) (u s : I) :
    track ((if b then 1 else 0,u),s) = pos b (u,s) := by cases b <;> simp [track]

def ramp (x : ℝ) : I := ⟨Real.smoothTransition x,Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
private theorem continuous_ramp : Continuous ramp := Real.smoothTransition.continuous.subtype_mk _
@[simp] theorem ramp_zero : ramp 0 = 0 := Subtype.ext Real.smoothTransition.zero
@[simp] theorem ramp_one : ramp 1 = 1 := Subtype.ext Real.smoothTransition.one
theorem ramp_of_nonpos {x : ℝ} (h : x ≤ 0) : ramp x = 0 := Subtype.ext (Real.smoothTransition.zero_of_nonpos h)
theorem ramp_of_one_le {x : ℝ} (h : 1 ≤ x) : ramp x = 1 := Subtype.ext (Real.smoothTransition.one_of_one_le h)

private def u (m t : I) : I := σ t * ramp (2*(m:ℝ))
private def v (m t : I) : I := σ (σ t * σ (ramp (2*(m:ℝ)-1)))
private def parameter (p : Cube) : (I × I) × I := ((p.2.1,u p.1 p.2.2),v p.1 p.2.2)

private theorem continuous_parameter : Continuous parameter := by
  have hr : Continuous ramp := continuous_ramp
  unfold parameter u v
  fun_prop

private theorem track_parameter_start (m b s : I) :
    track ((parameter (m,b,0)).1, (parameter (m,b,0)).2*s) = 0 := by
  by_cases hm : (m:ℝ) ≤ 1/2
  · simp [parameter,v,ramp_of_nonpos (by linarith : 2*(m:ℝ)-1 ≤ 0),track_start]
  · simp [parameter,u,ramp_of_one_le (by linarith : 1 ≤ 2*(m:ℝ)),track_right]

private theorem track_parameter_finish (m b s : I) :
    track ((parameter (m,b,1)).1, (parameter (m,b,1)).2*s) = center s := by
  simp [parameter,u,v,track_left]

private theorem last_mark (b t : I) : track (parameter (1,b,t)) = 0 := by
  have hv : v 1 t = 1 := by norm_num [v, show (2:ℝ)-1=1 by norm_num]
  exact (congrArg (fun z ↦ track ((b,u 1 t),z)) hv).trans (track_finish _)

private theorem track_zero (b t s : I) :
    track ((parameter (0,b,t)).1,(parameter (0,b,t)).2*s) = center ((parameter (0,b,t)).2*s) := by
  simp [parameter,u,track_left]

/-- The return map is literally the end of the point push along the frozen
commutator word. All three ordinary single fillings come from this family. -/
theorem exists_family : ∃ M : Model, Nonempty (Family M) := by
  let gap (q : Bool × I × I) := min 1 ‖(pos q.1 q.2).fst - kept q.1‖
  have hg : Continuous gap := continuous_prod_of_discrete_left.mpr fun b ↦ by
    change Continuous (fun p ↦ min 1 ‖(pos b p).fst - kept b‖)
    exact continuous_const.min ((((WithLp.continuous_fst 2 ℂ ℝ).comp (continuous_pos b)).sub (continuous_const (y := kept b))).norm)
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg.continuousOn
  have hpos : 0 < gap q := lt_min zero_lt_one (norm_pos_iff.mpr
    (sub_ne_zero.mpr (hom q.1 q.2).property))
  let r := gap q/8
  have hr : 0 < r := div_pos hpos (by norm_num)
  have hrs : r ≤ 1/4 := by dsimp only [r]; linarith [show gap q ≤ 1 from min_le_left ..]
  have sep (b : Bool) (u s : I) : 8*r ≤ ‖(pos b (u,s)).fst-kept b‖ := by
    have ha : gap q ≤ gap (b,u,s) := hq (mem_univ _)
    have hb : gap (b,u,s) ≤ ‖(pos b (u,s)).fst-kept b‖ := min_le_right .. 
    dsimp only [r]; linarith
  have avoid (b : Bool) (u s : I) (x : V) (hx : ‖x.fst-kept b‖ ≤ 2*r) :
      2*r+r ≤ ‖x - pos b (u,s)‖ := by
    let y := pos b (u,s)
    have h₁ : ‖y.fst-kept b‖ ≤ ‖y.fst-x.fst‖ + ‖x.fst-kept b‖ := norm_sub_le_norm_sub_add_norm_sub ..
    rw [norm_sub_rev y.fst x.fst] at h₁
    have h₂ : ‖x.fst-y.fst‖ ≤ ‖x-y‖ := WithLp.norm_fst_le ℂ (x-y)
    exact by change 2*r+r ≤ ‖x-y‖; linarith [show 8*r ≤ ‖y.fst-kept b‖ from sep b u s]
  have avoid_word (s : I) (x : V) (z : ℂ) (hz : z = 1 ∨ z = -1) (hx : ‖x.fst-z‖ ≤ 2*r) :
      2*r+r ≤ ‖x-center s‖ := by
    rcases hz with rfl | rfl
    · simpa only [pos_left] using avoid true 0 s x hx
    · simpa only [pos_left] using avoid false 0 s x hx
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn continuous_track.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC ((0,0),0) trivial)
  let R := C + 4*r + 2
  have far (p : (I × I) × I) (x : V) (hx : R-r ≤ ‖x‖) : 2*r+r ≤ ‖x-track p‖ := by
    dsimp [R] at hx
    linarith [norm_sub_norm_le x (track p), hC p trivial]
  obtain ⟨F⟩ := BallMotion.exists_lift continuous_track hr
  let M : Model := {
    r := r, positive := hr, small := hrs, R := R, room := by dsimp [R]; linarith
    move := fun t ↦ F.move ((0,0),t)
    continuous := F.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    continuous_inv := F.continuous_inv.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    smooth := fun t ↦ F.smooth ((0,0),t)
    smooth_inv := fun t ↦ F.smooth_inv ((0,0),t)
    start := F.start _
    translate := fun t x hx ↦ by simpa only [track_start,zero_add,track_left] using F.translate (0,0) t x hx
    exterior := fun t x hx ↦ F.outside _ _ _ (fun s ↦ by linarith [far ((0,0),s) x hx])
    tunnels := fun t x z hz hx ↦ F.outside _ _ _ (fun s ↦ by
      rw [track_left]; linarith [avoid_word s x z hz hx]) }
  obtain ⟨J,h₀,h₁,hfix,hmark,htrans⟩ := F.smooth_cube continuous_track parameter continuous_parameter
    ((0,0),1) hr track_start (track_finish _) track_parameter_start (fun m b s ↦ by
      rw [track_parameter_finish,one_mul,track_left])
  refine ⟨M,⟨{ J with start := h₀, finish := h₁, far := ?_, translates := htrans, mark := ?_, tunnel := ?_, common := ?_ }⟩⟩
  · intro p x hx
    exact hfix p x fun _ ↦ far _ x hx
  · intro b t x hx
    exact hmark _ x (last_mark b t) hx
  · intro b m t x hx
    apply hfix
    intro s
    change 2*r+r ≤ ‖x-track (((if b then 1 else 0),u m t),v m t*s)‖
    rw [track_side]
    exact avoid _ _ _ _ hx
  · intro b t x z hz hx
    apply hfix
    intro s
    rw [track_zero]
    exact avoid_word _ _ _ hz hx

namespace Family
variable {M : Model} (K : Family M)

def motion (m b : I) : Submission.Lib.StaticSurgeryCoordinates.Motion V where
  perm t := K.perm ((m:ℝ),(b:ℝ),t)
  smooth := K.smooth.comp ((contDiff_const.prodMk (contDiff_const.prodMk contDiff_fst)).prodMk contDiff_snd)
  smooth_inv := K.smooth_inv.comp ((contDiff_const.prodMk (contDiff_const.prodMk contDiff_fst)).prodMk contDiff_snd)

def deletion : Filling → I × I
  | .ball => (0,0)
  | .tunnel b => (1,if b then 1 else 0)

def cancellations : Cancellations M where
  motion l := K.motion (deletion l).1 (deletion l).2
  start l := K.start ..
  finish l := K.finish ..
  translates_ball t := K.translates (0,0,t)
  marked b t := K.mark _ t
  exterior _ t := K.far (_,_,t)
  tunnel l t x z hz hx := by
    cases l with
    | ball => exact K.common 0 t x z hz hx
    | tunnel b => change z = kept b at hz; subst z; exact K.tunnel b 1 t x hx

end Family

end
end Submission.Obl.Surgery__localizedTetrahedronTori.StaticDeletions
