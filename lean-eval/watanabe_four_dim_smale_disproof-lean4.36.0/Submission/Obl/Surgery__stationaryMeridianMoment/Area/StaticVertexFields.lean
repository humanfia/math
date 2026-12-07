-- Adapted from o050/x0157, eeb84c5, Submission/Lib/StationaryMeridianArea/StaticVertexFields.lean.
-- Adapted from: here:o050
import Submission.Lib.SurgeryVertex
import Submission.Obl.Surgery__stationaryMeridianMoment.Area.StaticRayCone

/-! # Meridian fields on the actual stationary surgery page

The ordered tunnel and point fields below use the selected inverses in
`SurgeryVertex.Stationary.moment`. The clock can be varied independently
for the point meridian while staying away from its singularity. -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Area.StaticVertexFields

open Submission.Lib.SurgeryVertex
open Submission.Lib.StaticSurgeryCoordinates Set Filter Topology
open Submission.Lib.MeridianLinks.PlaneMeridians
open scoped ContDiff unitInterval
noncomputable section

abbrev model (P : Push) : TypeIPush.Model := P

private def ramp (u : ℝ) : I :=
  ⟨Real.smoothTransition u,Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private def combine (a b : ℝ × ℝ) : ℝ × ℝ :=
  (1-(1-a.1)*(1-b.1),1-(1-a.2)*(1-b.2))

private theorem combine_comm (a b : ℝ × ℝ) : combine a b = combine b a :=
  Prod.ext (by simp [combine,mul_comm]) (by simp [combine,mul_comm])

private def protects : Leaf → ℝ → ℝ → Prop
  | .mark,m,_ => m = 1
  | .peg,_,b => b = 1
  | .tunnel,m,b => m = 0 ∨ b = 0

private theorem bitsM : Leaf.mark.bits = (1,0) := rfl
private theorem bitsP : Leaf.peg.bits = (0,1) := rfl
private theorem bitsT : Leaf.tunnel.bits = (0,0) := rfl

private theorem combine_protects (c : Leaf) (a : ℝ × ℝ) (ha : a.1 = 0 ∨ a.2 = 0) :
    protects c (combine a c.bits).1 (combine a c.bits).2 := by
  cases c <;> simp [protects,combine,bitsM,bitsP,bitsT,ha]

def wallCollar (M : Push) (c : Leaf) (x : V) : Prop :=
  match c with
  | .mark => ‖x‖ ≤ M.r
  | .peg => ‖x.fst-1‖ ≤ 2*M.r
  | .tunnel => ‖x.fst-(-1)‖ ≤ 2*M.r

private theorem protected_fix (S : Stationary) (c : Leaf) (a b : ℝ) (hz : protects c a b)
    (t : I) {x : V} (hx : wallCollar S.push c x) :
    S.perm ((ramp a:ℝ),(ramp b:ℝ),(t:ℝ)) x = x := by
  have h0 : ramp 0 = 0 := Subtype.ext (Real.smoothTransition.zero_of_nonpos le_rfl)
  have h1 : ramp 1 = 1 := Subtype.ext (Real.smoothTransition.one_of_one_le le_rfl)
  cases c with
  | mark =>
    change a = 1 at hz
    subst a; rw [h1]; exact S.mark _ t _ hx
  | peg =>
    change b = 1 at hz
    subst b; rw [h1]; exact S.tunnel true _ t _ hx
  | tunnel =>
    change a = 0 ∨ b = 0 at hz
    rcases hz with rfl | rfl
    · rw [h0]; exact S.common _ t _ _ (Or.inr rfl) hx
    · rw [h0]; exact S.tunnel false _ t _ hx

variable (S : Stationary) (F : S.Flags)

def flags (p : Page) : ℝ × ℝ := (F.mark p,F.peg p)

private theorem controls_eq (p : Page) (c : Leaf) :
    F.controls p c = combine (flags S F p) c.bits := rfl

theorem controls_smooth (c : Leaf) : ContDiff ℝ ∞ (fun p ↦ F.controls p c) := by
  apply ContDiff.prodMk
  · exact contDiff_const.sub ((contDiff_const.sub F.smooth_mark).mul contDiff_const)
  · exact contDiff_const.sub ((contDiff_const.sub F.smooth_peg).mul contDiff_const)

/-- Evaluate the inverse at an independent clock and at the actual spatial
flags of the smooth-coordinate point. -/
def trajectory (c : Leaf) (t : ℝ) (p : Page) : V :=
  let w := F.controls p c
  (S.perm (Real.smoothTransition w.1,Real.smoothTransition w.2,t)).symm p.2

theorem trajectory_smooth (c : Leaf) :
    ContDiff ℝ ∞ (fun u : ℝ × Page ↦ trajectory S F c u.1 u.2) := by
  have hw := (controls_smooth S F c).comp (contDiff_snd (E := ℝ))
  exact S.smooth_inv.comp (((Real.smoothTransition.contDiff.comp hw.fst).prodMk
    ((Real.smoothTransition.contDiff.comp hw.snd).prodMk contDiff_fst)).prodMk contDiff_snd.snd)

theorem position_true (p : Page) (c : Leaf) :
    S.position F true p c = trajectory S F c (level p.1) p := rfl

theorem position_smooth (on : Bool) (c : Leaf) :
    ContDiff ℝ ∞ (fun p ↦ S.position F on p c) := by
  cases on
  · exact contDiff_snd
  · have hg : ContDiff ℝ ∞ (fun p : Page ↦ (level p.1,p)) :=
      (smooth_level.comp contDiff_fst).prodMk contDiff_id
    change ContDiff ℝ ∞ ((fun u : ℝ × Page ↦ trajectory S F c u.1 u.2) ∘ (fun p : Page ↦ (level p.1,p)))
    exact (trajectory_smooth S F c).comp hg

theorem trajectory_zero (c : Leaf) (p : Page) : trajectory S F c 0 p = p.2 :=
  congrArg (fun e : Equiv.Perm V ↦ e.symm p.2) (S.start (ramp _) (ramp _))

theorem trajectory_one (c : Leaf) (p : Page) :
    trajectory S F c 1 p = ((model S.push).push).symm p.2 :=
  congrArg (fun e : Equiv.Perm V ↦ e.symm p.2) (S.finish (ramp _) (ramp _))

theorem trajectory_far (c : Leaf) (t : I) (p : Page) (hp : S.push.R-S.push.r ≤ ‖p.2‖) :
    trajectory S F c t p = p.2 := by
  apply (S.perm _).symm_apply_eq.mpr
  exact (S.far (ramp _,ramp _,t) p.2 hp).symm

theorem trajectory_wall (c d : Leaf) (t : I) (p : Page)
    (hf : flags S F p = d.bits) (hp : wallCollar (model S.push) d p.2) :
    trajectory S F c t p = p.2 := by
  apply (S.perm _).symm_apply_eq.mpr
  have e : F.controls p c = combine c.bits d.bits := by
    simp only [controls_eq S F p c,hf]; apply combine_comm
  change p.2 = S.perm ((ramp (F.controls p c).1:ℝ),(ramp (F.controls p c).2:ℝ),(t:ℝ)) p.2
  rw [e]
  exact (protected_fix S d _ _
    (combine_protects d c.bits (by cases c <;> simp [bitsM,bitsP,bitsT])) t hp).symm

theorem trajectory_clear (c : Leaf) (t : I) {p : Page}
    (hp : 0 < clearance false c p.2) : 0 < clearance false c (trajectory S F c t p) := by
  let w := F.controls p c
  let e := S.perm ((ramp w.1:ℝ),(ramp w.2:ℝ),(t:ℝ))
  change 0 < clearance false c (e.symm p.2)
  by_contra! hz
  have hc : wallCollar (model S.push) c (e.symm p.2) := by
    cases c <;> dsimp [clearance,wallCollar,model] at hz ⊢ <;> linarith [S.push.positive]
  have he : protects c w.1 w.2 := by
    dsimp only [w]; rw [controls_eq]
    exact combine_protects _ _ (F.separated _)
  have hfix : e (e.symm p.2) = e.symm p.2 := protected_fix S c _ _ he t hc
  rw [e.apply_symm_apply] at hfix
  exact hz.not_gt (hfix ▸ hp)

theorem region_iff (p : Page) :
    p ∈ body false S.push.r S.push.R ↔ p.1 ∈ Icc 0 1 ∧ p.2 ∈ (model S.push).region := by
  constructor
  · rintro ⟨⟨ht,hr⟩,h⟩
    exact ⟨ht,mem_closedBall_zero_iff.mp hr,h .peg,h .tunnel,h .mark⟩
  · rintro ⟨ht,hr⟩
    refine ⟨⟨ht,mem_closedBall_zero_iff.mpr hr.1⟩,?_⟩
    intro c
    cases c
    · exact hr.2.2.2
    · exact hr.2.1
    · exact hr.2.2.1

theorem position_clear (c : Leaf) (on : Bool) {p : Page} (hp : p ∈ body false S.push.r S.push.R) :
    0 < clearance false c (S.position F on p c) := by
  have h : 0 < clearance false c p.2 :=
    (show 0 < radius S.push.r c by
      cases c
      · exact half_pos S.push.positive
      · exact S.push.positive
      · exact S.push.positive).trans_le (hp.2 c)
  cases on
  · exact h
  · exact trajectory_clear S F c ⟨_,level_mem _⟩ h

abbrev Cap := StaticRayCone.Cap (model S.push)

def rayPoint (w : ℂ) (q : ℝ × ℝ) : Page :=
  (q.1,StaticRayCone.point (model S.push) w q.2)

theorem rayPoint_cont (w : ℂ) : Continuous (rayPoint S w) := by
  have h : Continuous (fun q : ℝ × ℝ ↦ (w,q.2)) := continuous_const.prodMk continuous_snd
  have hv := (StaticRayCone.point_cont (model S.push)).comp h
  change Continuous (fun q : ℝ × ℝ ↦ (q.1,((fun wt : ℂ × ℝ ↦ StaticRayCone.point (model S.push) wt.1 wt.2) ∘ (fun z : ℝ × ℝ ↦ (w,z.2))) q))
  exact continuous_fst.prodMk hv

theorem rayPoint_mem (w : Cap S) (q : I × I) :
    rayPoint S w (q.1,q.2) ∈ body false S.push.r S.push.R :=
  (region_iff S _).mpr ⟨q.1.prop,StaticRayCone.point_mem _ w q.2⟩

/-- The complex maps before normalizing to their circles. The positive
tunnel coordinate uses the fixed rotation by minus one. -/
def tunnels (p : Page) : ℂ × ℂ :=
  (TunnelAxes.coordinate (S.position F true p .peg).fst,
    TunnelAxes.coordinate (-(S.position F true p .tunnel).fst))

theorem tunnels_smooth : ContDiff ℝ ∞ (tunnels S F) := by
  have hfst : ContDiff ℝ ∞ (fun x : V ↦ x.fst) := (WithLp.fstL 2 ℝ ℂ ℝ).contDiff
  exact (TunnelAxes.coordinate_smooth.comp (hfst.comp (position_smooth S F true .peg))).prodMk
    (TunnelAxes.coordinate_smooth.comp (hfst.comp (position_smooth S F true .tunnel)).neg)

theorem tunnels_ne {p : Page} (hp : p ∈ body false S.push.r S.push.R) :
    (tunnels S F p).1 ≠ 0 ∧ (tunnels S F p).2 ≠ 0 := by
  refine ⟨TunnelAxes.coordinate_ne ?_,TunnelAxes.coordinate_ne ?_⟩
  · exact sub_ne_zero.mp (norm_pos_iff.mp (position_clear S F .peg true hp))
  · intro h
    exact (sub_ne_zero.mp (norm_pos_iff.mp (position_clear S F .tunnel true hp))) (neg_eq_iff_eq_neg.mp h)

def rectangle (w : Cap S) : C(I × I,TunnelAxes.Torus) where
  toFun q := (⟨_,(tunnels_ne S F (rayPoint_mem S w q)).1⟩,
    ⟨_,(tunnels_ne S F (rayPoint_mem S w q)).2⟩)
  continuous_toFun := by
    have h : Continuous (fun q : I × I ↦ tunnels S F (rayPoint S w (q.1,q.2))) :=
      ((tunnels_smooth S F).continuous.comp (rayPoint_cont S w)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    exact (h.fst.subtype_mk _).prodMk (h.snd.subtype_mk _)

private theorem read_common (w : Cap S) (q : I × I) {v : (model S.push).region}
    (h : ∀ c, S.position F true (rayPoint S w (q.1,q.2)) c = v.val) :
    rectangle S F w q = (TunnelAxes.project ((model S.push).project v)).val := by
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun z : V ↦ TunnelAxes.coordinate z.fst) (h .peg)
  · apply Subtype.ext
    exact congrArg (fun z : V ↦ TunnelAxes.coordinate (-z.fst)) (h .tunnel)

theorem rectangle_bottom (w : Cap S) (t : I) :
    rectangle S F w (0,t) = (TunnelAxes.project Submission.Lib.MeridianLinks.PlaneMeridians.origin).val := by
  rw [read_common S F w _ (v := StaticRayCone.ray _ (w,t)) ?_,StaticRayCone.project_ray]
  intro c
  rw [position_true,show level (rayPoint S w (↑(0:I),↑t)).1 = 0 from level_left (by norm_num [rayPoint]),
    trajectory_zero]
  rfl

theorem rectangle_top (w : Cap S) (t : I) :
    rectangle S F w (1,t) = (StaticRayCone.top _ w t).val := by
  apply read_common
  intro c
  rw [position_true,show level (rayPoint S w (↑(1:I),↑t)).1 = 1 from level_right (by norm_num [rayPoint]),
    trajectory_one]
  rfl

theorem rectangle_outer (w : Cap S) (s : I) :
    rectangle S F w (s,0) = (TunnelAxes.project Submission.Lib.MeridianLinks.PlaneMeridians.origin).val := by
  rw [read_common S F w _ (v := StaticRayCone.ray _ (w,0)) ?_,StaticRayCone.project_ray]
  intro c
  apply trajectory_far S F c ⟨_,level_mem _⟩
  dsimp only [rayPoint]
  rw [StaticRayCone.norm_point _ _ (0:I)]
  change S.push.R - S.push.r ≤ (1-(↑(0:I):ℝ))*S.push.R + (↑(0:I):ℝ)*(S.push.r/2)
  simp [S.push.positive.le]

theorem rectangle_inner (w : Cap S) (s : I) :
    rectangle S F w (s,1) = (TunnelAxes.project Submission.Lib.MeridianLinks.PlaneMeridians.origin).val := by
  rw [read_common S F w _ (v := StaticRayCone.ray _ (w,1)) ?_,StaticRayCone.project_ray]
  let p := rayPoint S w ((s:ℝ),(↑(1:I):ℝ))
  have hn : ‖p.2‖ = S.push.r/2 := by
    change ‖StaticRayCone.point _ w (↑(1:I):ℝ)‖ = _
    rw [StaticRayCone.norm_point _ _ (1:I)]
    simp [StaticRayCone.rad,model]
  have hp := rayPoint_mem S w (s,1)
  have hf : flags S F p = Leaf.mark.bits := (F.germ .mark p hp.1 hn.le).eq_of_nhds
  intro c
  exact trajectory_wall S F c .mark ⟨_,level_mem _⟩ p hf (by
    change ‖p.2‖ ≤ S.push.r
    linarith [hn,S.push.positive])

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Area.StaticVertexFields
