-- Adapted from o050, session x0264, Submission/Obl/Piccirillo__handleAtlasesOfPantsSlide/RadialMarking.lean (1c72bc7).
import Submission.Lib.KirbyIsotopy.Stretch
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion.ChartIsotopy

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.KirbyIsotopy
open Submission.Obl.Piccirillo__existsCollaredSliceDisk

noncomputable section

abbrev CuffAngle := ↥circle1

private def polarDirection (p : Plane) : CuffAngle :=
  if h : 0 < radius p then ⟨direction p,direction_mem h⟩ else ⟨unitVec 0,mem_circle.mpr (radius_unit 0)⟩

private theorem polarDirection_of_pos {p : Plane} (h : 0 < radius p) :
    (polarDirection p : Plane) = direction p := by simp [polarDirection,h]

private theorem continuousAt_polarDirection {p : Plane} (hp : 0 < radius p) :
    ContinuousAt polarDirection p := by
  apply tendsto_subtype_rng.mpr
  apply (direction_smooth hp).continuousAt.congr_of_eventuallyEq
  filter_upwards [radius_cont.continuousAt.eventually_mem (Ioi_mem_nhds hp)]
    with x hx
  exact polarDirection_of_pos hx

/-- Polar coordinates about a cuff center, retaining the normal height. -/
private def cuffPolar (c : Plane) : OpenPartialHomeomorph ((CuffAngle × ℝ) × ℝ) (Plane × ℝ) where
  toFun p := (c + p.2 • (p.1.1 : Plane),p.1.2)
  invFun p := ((polarDirection (p.1-c),p.2),radius (p.1-c))
  source := {p | 0 < p.2}
  target := {p | 0 < radius (p.1-c)}
  map_source' := by
    rintro ⟨⟨u,z⟩,r⟩ (hr : 0 < r)
    change 0 < radius (c+r • (u:Plane)-c)
    simpa [add_sub_cancel_left,radius_smul,mem_circle.mp u.2,abs_of_pos hr] using hr
  map_target' := fun _ h => h
  left_inv' := by
    rintro ⟨⟨u,z⟩,r⟩ (hr : 0 < r)
    have hrad : radius (c+r • (u:Plane)-c) = r := by
      rw [add_sub_cancel_left,radius_smul,mem_circle.mp u.2,abs_of_pos hr,mul_one]
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) hrad
    change (polarDirection (c+r • (u:Plane)-c) : Plane) = u
    have hp : 0 < radius (c+r • (u:Plane)-c) := by rwa [hrad]
    rw [polarDirection_of_pos hp,direction,hrad,add_sub_cancel_left,smul_smul,
      inv_mul_cancel₀ hr.ne',one_smul]
  right_inv' := by
    intro p (hp : 0 < radius (p.1-c))
    refine Prod.ext ?_ rfl
    change c + radius (p.1-c) • (polarDirection (p.1-c) : Plane) = p.1
    rw [polarDirection_of_pos hp,smul_direction]
    abel
  open_source := isOpen_lt continuous_const continuous_snd
  open_target := isOpen_lt continuous_const (radius_cont.comp (continuous_fst.sub continuous_const))
  continuousOn_toFun := by
    have vu : Continuous (fun p : (CuffAngle × ℝ) × ℝ => (p.1.1 : Plane)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    exact ((continuous_const.add (continuous_snd.smul vu)).prodMk
      (continuous_snd.comp continuous_fst)).continuousOn
  continuousOn_invFun := by
    intro p (hp : 0 < radius (p.1-c))
    have csub : Continuous (fun q : Plane × ℝ => q.1-c) := continuous_fst.sub continuous_const
    exact (((continuousAt_polarDirection hp).comp (f := fun q : Plane × ℝ => q.1-c)
      csub.continuousAt).prodMk continuous_snd.continuousAt).prodMk
      (radius_cont.comp csub).continuousAt |>.continuousWithinAt

private def shutter (x : ℝ) : ℝ := max 0 (1-|x|)

private theorem shutter_closed (x : ℝ) : shutter x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩

private theorem shutter_off {x : ℝ} (h : x ∉ Icc (-1:ℝ) 1) : shutter x = 0 := by
  apply max_eq_left
  have : 1 ≤ |x| := le_of_lt (lt_of_not_ge (fun he => h (abs_le.mp he)))
  linarith

private abbrev Cylinder := (CuffAngle × ℝ) × ℝ

private def shell (l h : ℝ) : Set Cylinder :=
  (univ ×ˢ Icc (-1:ℝ) 1) ×ˢ Icc l h

/-- A compactly supported family of increasing changes in the radial coordinate. -/
private theorem shell_stretch {l h R : ℝ} (inside : R ∈ Ioo l h)
    (ρ : CuffAngle → ℝ) (cρ : Continuous ρ) (hρ : ∀ u, ρ u ∈ Ioo l h) :
    ∃ a : (ℝ × Cylinder) ≃ₜ (ℝ × Cylinder),
      (∀ t x, (a (t,x)).1 = t) ∧ (∀ x, (a (0,x)).2 = x) ∧
      EqOn a id (Icc 0 2 ×ˢ shell l h)ᶜ ∧
      ∀ u : CuffAngle, (a (1,((u,0),R))).2 = ((u,0),ρ u) := by
  let w (p : ℝ × Cylinder) := shutter (p.1-1) * shutter p.2.1.2
  let d (p : ℝ × Cylinder) := AffineMap.lineMap R (ρ p.2.1.1) (w p)
  have cw : Continuous w := by dsimp [w,shutter]; fun_prop
  have cd : Continuous d := by
    simp only [d,AffineMap.lineMap_apply_ring]
    fun_prop
  have din (p : ℝ × Cylinder) : d p ∈ Ioo l h := by
    have wt : w p ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg (shutter_closed _).1 (shutter_closed _).1,
      (mul_le_of_le_one_right (shutter_closed _).1 (shutter_closed _).2).trans (shutter_closed _).2⟩
    exact (convex_Ioo l h).segment_subset inside (hρ _) (lineMap_mem_segment ℝ _ _ wt)
  let F (p : ℝ × Cylinder) := (p.1,(p.2.1,stretch l h R (d p) p.2.2))
  let G (p : ℝ × Cylinder) := (p.1,(p.2.1,stretch l h (d p) R p.2.2))
  have cf : Continuous F := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (continuous_stretch continuous_const continuous_const continuous_const cd
      (continuous_snd.comp continuous_snd) (fun _ _ => inside)))
  have cg : Continuous G := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (continuous_stretch continuous_const continuous_const cd continuous_const
      (continuous_snd.comp continuous_snd) (fun p _ => din p)))
  let a : (ℝ × Cylinder) ≃ₜ (ℝ × Cylinder) :=
    ⟨⟨F,G,fun p => Prod.ext rfl (Prod.ext rfl (stretch_inverse inside (din p) p.2.2)),
      fun p => Prod.ext rfl (Prod.ext rfl (stretch_inverse (din p) inside p.2.2))⟩,cf,cg⟩
  have fixed (p : ℝ × Cylinder) (hw : w p = 0) : a p = p := by
    have hd : d p = R := by simp [d,hw]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change stretch l h R (d p) p.2.2 = p.2.2
    rw [hd,stretch_same]
  refine ⟨a,fun _ _ => rfl,fun x => congrArg Prod.snd (fixed (0,x) (by norm_num [w,shutter])),?_,?_⟩
  · intro p hp
    by_cases t : p.1 ∈ Icc 0 2
    · by_cases z : p.2.1.2 ∈ Icc (-1:ℝ) 1
      · have r : p.2.2 ∉ Icc l h := fun hr => hp ⟨t,⟨mem_univ _,z⟩,hr⟩
        refine Prod.ext rfl (Prod.ext rfl ?_)
        rcases not_and_or.mp r with lo | hi
        · exact stretch_below inside.1 (le_of_lt (lt_of_not_ge lo))
        · exact stretch_above inside.2 (le_of_lt (lt_of_not_ge hi))
      · exact fixed p (by simp [w,shutter_off z])
    · have ht : p.1-1 ∉ Icc (-1:ℝ) 1 := by
        rintro ⟨h₁,h₂⟩
        exact t ⟨by linarith,by linarith⟩
      exact fixed p (by simp [w,shutter_off ht])
  · intro u
    have hd : d (1,((u,0),R)) = ρ u := by norm_num [d,w,shutter]
    exact Prod.ext rfl ((stretch_center inside.1 inside.2 _).trans hd)

/-- Shell in the actual three-dimensional sheet coordinates, including its normal height. -/
def cuffShell (c : Plane) (l h : ℝ) : Set (Plane × ℝ) :=
  {p | radius (p.1-c) ∈ Icc l h ∧ p.2 ∈ Icc (-1:ℝ) 1}

/-- With a product chart containing a closed annular neighborhood, move a circle to any
continuous radial graph inside the annulus while fixing its exterior for all times. -/
theorem mark_radial_graph (e : OpenPartialHomeomorph (Plane × ℝ) R3)
    (c : Plane) {l h R : ℝ} (hl : 0 < l) (hR : R ∈ Ioo l h)
    (ρ : CuffAngle → ℝ) (cρ : Continuous ρ) (hρ : ∀ u, ρ u ∈ Ioo l h)
    (sub : cuffShell c l h ⊆ e.source) :
    ∃ H : TopAmbientIsotopy,
      (∀ u : CuffAngle, H.H 1 (e (c+R • (u:Plane),0)) = e (c+ρ u • (u:Plane),0)) ∧
      ∀ t, EqOn (H.H t) id (e '' cuffShell c l h)ᶜ := by
  let p := cuffPolar c
  let E := p.trans e
  have surface {q : Cylinder} (hq : q ∈ shell l h) : p q ∈ cuffShell c l h := by
    change radius (c+q.2 • (q.1.1 : Plane)-c) ∈ Icc l h ∧ q.1.2 ∈ Icc (-1:ℝ) 1
    rw [add_sub_cancel_left,radius_smul,mem_circle.mp q.1.1.2,abs_of_pos (hl.trans_le hq.2.1),mul_one]
    exact ⟨hq.2,hq.1.2⟩
  have source {q : Cylinder} (hq : q ∈ shell l h) : q ∈ E.source :=
    ⟨hl.trans_le hq.2.1,sub (surface hq)⟩
  let : CompactSpace CuffAngle := isCompact_iff_compactSpace.mp circle_compact
  obtain ⟨a,ht,h0,hf,at_cuff⟩ := shell_stretch hR ρ cρ hρ
  obtain ⟨H,moves,fix⟩ := transport_chart_isotopy E a ht h0 (shell l h)
    ((isCompact_univ.prod isCompact_Icc).prod isCompact_Icc) (fun _ hq => source hq) hf
  refine ⟨H,fun u => ?_,fun t => (fix t).mono (compl_subset_compl.mpr ?_)⟩
  · have hm := moves 1 ((u,0),R) (source ⟨⟨mem_univ _,by norm_num⟩,hR.1.le,hR.2.le⟩)
    rw [at_cuff] at hm
    exact hm
  · rintro _ ⟨q,hq,rfl⟩
    exact ⟨p q,surface hq,rfl⟩

end
end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion
