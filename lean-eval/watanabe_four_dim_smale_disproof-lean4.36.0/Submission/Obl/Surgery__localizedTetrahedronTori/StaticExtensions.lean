import Submission.Obl.Surgery__localizedTetrahedronTori.StaticDeletions
import Submission.Obl.Surgery__localizedTetrahedronTori.PairChoice

/-! Global coordinate maps parametrized by the two deletion controls. Both
directions agree with the exterior cut wherever the corresponding leaf is
protected. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.StaticDeletions
open Set Filter Topology TypeIPush BallMotion
open Submission.Lib.StaticSurgeryCoordinates
open scoped ContDiff Manifold unitInterval

noncomputable section
abbrev Space := ℝ × V

namespace Family
variable {M : Model} (K : Family M)

abbrev ballMotion := K.motion 0 0

def extMap (m b : ℝ) : Space ≃ₘ[ℝ] Space :=
  extension K.ballMotion (K.motion (ramp m) (ramp b))

def exterior : Equiv.Perm Space := cut K.ballMotion

def extDir (rev : Bool) (m b : ℝ) : Space ≃ₘ[ℝ] Space :=
  if rev then (K.extMap m b).symm else K.extMap m b

def cutDir (rev : Bool) : Equiv.Perm Space := if rev then K.exterior.symm else K.exterior

theorem smooth_extDir (rev : Bool) :
    ContDiff ℝ ∞ (fun z : Parameters × Space ↦ K.extDir rev z.1.1 z.1.2.1 z.2) := by
  let h (z : Parameters × Space) := z.2.1
  let x (z : Parameters × Space) := z.2.2
  have hh : ContDiff ℝ ∞ h := contDiff_fst.comp contDiff_snd
  have hx : ContDiff ℝ ∞ x := contDiff_snd.comp contDiff_snd
  let p (z : Parameters × Space) : Parameters := (ramp z.1.1,ramp z.1.2.1,level (h z))
  have hp : ContDiff ℝ ∞ p := (Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)).prodMk
    ((Real.smoothTransition.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk
      (smooth_level.comp hh))
  let B := K.ballMotion
  have hup : ContDiff ℝ ∞ (fun z : Parameters × Space ↦ level (2-h z)) :=
    smooth_level.comp (contDiff_const.sub hh)
  cases rev with
  | false =>
    change ContDiff ℝ ∞ (fun z ↦ (h z,B.perm (level (2-h z)) ((B.perm 1).symm (K.perm (p z) (x z)))))
    exact hh.prodMk (B.smooth.comp (hup.prodMk (B.smooth_inv.comp
      (contDiff_const.prodMk (K.smooth.comp (hp.prodMk hx))))))
  | true =>
    change ContDiff ℝ ∞ (fun z ↦ (h z,(K.perm (p z)).symm (B.perm 1 ((B.perm (level (2-h z))).symm (x z)))))
    exact hh.prodMk (K.smooth_inv.comp (hp.prodMk (B.smooth.comp
      (contDiff_const.prodMk (B.smooth_inv.comp (hup.prodMk hx))))))

theorem fixed_away_height (rev : Bool) (m b : ℝ) {x : Space} (ht : x.1 ∉ Icc (1/3:ℝ) (2/3)) :
    K.extDir rev m b x = K.cutDir rev x := by
  have eqn (y : Space) (hy : y.1 = x.1) : K.extMap m b y = K.exterior y := by
    apply agrees_off_sheet K.ballMotion (K.motion (ramp m) (ramp b)) (K.start ..)
      ((K.finish ..).trans (K.finish ..).symm) (K := univ) (fun _ _ _ hu ↦ (hu trivial).elim)
    exact fun hz ↦ ht (hy ▸ hz.1)
  cases rev with
  | false => exact eqn _ rfl
  | true =>
    apply (K.extMap m b).symm_apply_eq.mpr
    exact ((eqn (K.exterior.symm x) rfl).trans (K.exterior.apply_symm_apply x)).symm

theorem fixed_near_height (rev : Bool) (m b : ℝ) {x : Space} (ht : x.1 ∈ Icc (1/3:ℝ) (2/3))
    (hf : ∀ t : I, K.perm (coords (ramp m,ramp b,t)) x.2 = x.2) :
    K.extDir rev m b x = K.cutDir rev x := by
  have top : level (2-x.1) = 1 := level_right (by linarith [ht.2])
  have hp : K.ballMotion.perm 1 x.2 = x.2 :=
    (DFunLike.congr_fun ((K.finish 0 0).trans (K.finish (ramp m) (ramp b)).symm) x.2).trans (hf 1)
  have he : K.extMap m b x = x := by
    change (x.1,K.ballMotion.perm (level (2-x.1)) ((K.ballMotion.perm 1).symm
      (K.perm (coords (ramp m,ramp b,⟨level x.1,level_mem _⟩)) x.2))) = x
    rw [top,Equiv.apply_symm_apply,hf]
  have hc : K.exterior x = x := by
    refine Prod.ext rfl ?_
    change (if x.1 ≤ 1/2 then Equiv.refl V else K.ballMotion.perm (level (2-x.1))) x.2 = x.2
    rw [top]
    split_ifs <;> first | rfl | exact hp
  cases rev with
  | false => exact he.trans hc.symm
  | true => exact ((K.extMap m b).symm_apply_eq.mpr he.symm).trans (K.exterior.symm_apply_eq.mpr hc.symm).symm

def carrier (_ : Family M) : Set Space := Icc 0 2 ×ˢ Metric.closedBall 0 M.R
theorem compact_carrier : IsCompact K.carrier := isCompact_Icc.prod (isCompact_closedBall ..)

theorem bounded (rev : Bool) (m b : ℝ) {x : Space} (hx : x ∉ K.carrier) : K.extDir rev m b x = x := by
  have far (m b : I) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (y : V) (hy : y ∉ Metric.closedBall 0 M.R) :
      (K.motion m b).perm t y = y := by
    rw [mem_closedBall_zero_iff,not_le] at hy
    exact K.far (m,b,⟨t,ht⟩) y (by linarith [M.positive])
  have H : K.extMap m b x = x :=
    compact_support K.ballMotion (K.motion (ramp m) (ramp b)) (K.start ..) (K.start ..)
      ((K.finish ..).trans (K.finish ..).symm) (far (ramp m) (ramp b)) (far 0 0) hx
  cases rev with
  | false => exact H
  | true => exact (K.extMap m b).symm_apply_eq.mpr H.symm

end Family
end
end Submission.Obl.Surgery__localizedTetrahedronTori.StaticDeletions
