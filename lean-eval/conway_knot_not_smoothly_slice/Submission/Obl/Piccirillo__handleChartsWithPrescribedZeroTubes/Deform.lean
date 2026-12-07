import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.FiberMotion

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.PantsBlock (Tube)
open Submission.Lib.TubeGerms
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped ContDiff Topology

noncomputable section

private theorem skew_regular (A : Plane → Plane) (B : Plane → Plane →L[ℝ] Plane)
    (u : Plane) (ra : RegularAt A u) (sb : ContDiffAt ℝ ∞ B u) (ib : Injective (B u)) :
    RegularAt (fun p : TubeParams => (A p.1,B p.1 p.2)) (u,0) := by
  let T (p : TubeParams) := (A p.1,B p.1 p.2)
  have sa := ra.smooth.comp (u,(0:Plane)) (f := (Prod.fst : TubeParams → Plane)) contDiffAt_fst
  have sB : ContDiffAt ℝ ∞ (fun p : TubeParams => B p.1 p.2) (u,0) :=
    (sb.comp (u,0) contDiffAt_fst).clm_apply contDiffAt_snd
  have sT : ContDiffAt ℝ ∞ T (u,0) := sa.prodMk sB
  refine ⟨sT,?_⟩
  let D := fderiv ℝ T (u,0)
  have dT : HasFDerivAt T D (u,0) := (sT.differentiableAt (by decide)).hasFDerivAt
  have first (x y : Plane) : (D (x,y)).1 = fderiv ℝ A u x := by
    have e := dT.fst.fderiv
    change fderiv ℝ (A ∘ (Prod.fst : TubeParams → Plane)) (u,0) = _ at e
    rw [((ra.smooth.differentiableAt (by decide)).hasFDerivAt.comp (u,0) hasFDerivAt_fst).fderiv] at e
    exact (congrArg (fun L : TubeParams →L[ℝ] Plane => L (x,y)) e).symm
  have fiber (w : Plane) : (D (0,w)).2 = B u w := by
    have e := ((dT.comp (f := fun w : Plane => (u,w)) 0 ((hasFDerivAt_const u 0).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (0:Plane)))).snd).fderiv
    change fderiv ℝ (B u) 0 = _ at e
    rw [(B u).hasFDerivAt.fderiv] at e
    exact (congrArg (fun L : Plane →L[ℝ] Plane => L w) e).symm
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x,y⟩ eq
  change D (x,y) = 0 at eq
  have hx : x = 0 := ra.inj ((first x y).symm.trans ((congrArg Prod.fst eq).trans (map_zero _).symm))
  subst x
  exact Prod.ext rfl (ib ((fiber y).symm.trans ((congrArg Prod.snd eq).trans (map_zero _).symm)))

namespace RelativeTubes
variable {K : Set R3} {s v : Tube} {q : R3 → TubeParams} (d : RelativeTubes K s v q)
include d

set_option maxHeartbeats 600000 in
/-- Deform the fiber-linear transition by interpolating the angular lift
and the two normal columns in the spatial coordinates of the old tube. -/
theorem deform_linear_path (hl : HasNormalLog q v) :
    ∃ a b : Bool, Nonempty (GermPath K (linearTube s v q) (signedTube a b s)) := by
  obtain ⟨c,hc⟩ := d.clock_homeomorph
  obtain ⟨a⟩ := angles_exist c (d.angular_regular c hc)
  obtain ⟨b⟩ := d.frames_exist hl
  let H (t : ℝ) (p : TubeParams) := s (a.A t p.1,b.B t p.1 p.2)
  let G (t : ℝ) (p : TubeParams) := (a.A t p.1,b.B t (direction p.1) p.2)
  have eq (t : ℝ) (p : TubeParams) (hp : 0 < radius p.1) : attach (H t) p = attach s (G t p) := by
    change (s (a.A t (direction p.1),_),1-radius p.1) = (s (direction (a.A t p.1),_),1-radius (a.A t p.1))
    rw [a.on_direction _ _ hp,a.rad]
    rfl
  let X := Icc (-1:ℝ) 2 × circle1
  let : CompactSpace circle1 := isCompact_iff_compactSpace.mp circle_compact
  let F (z : X) := b.B z.1.val z.2.val
  have cF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hr : radius z.2.val = 1 := mem_circle.mp z.2.2
    have sm := b.smooth z.1.val z.2.val (by rw [hr]; norm_num) (by rw [hr]; norm_num)
    let U (z : X) := (z.1.val,z.2.val)
    have cu : Continuous U := (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
    have cf := sm.continuousAt.comp (f := U) (x := z) cu.continuousAt
    simpa only [comp_def,U,direction_unit (Subtype.prop _)] using cf
  obtain ⟨r,rp,_,width⟩ := uniform_fiber_width F cF
  have lands (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 2) (p : TubeParams) (hp : p ∈ collar r) :
      G t p ∈ collar 2 := by
    have h := width (⟨t,ht⟩,⟨direction p.1,direction_mem (lt_trans (by norm_num) hp.1)⟩) p.2 hp.2.2
    exact ⟨(a.rad t p.1) ▸ hp.1,(a.rad t p.1) ▸ hp.2.1,h⟩
  have sg (t : ℝ) (p : TubeParams) (hp : p ∈ collar r) : ContDiffAt ℝ ∞ (uncurry G) (t,p) := by
    let U (z : ℝ × TubeParams) := (z.1,z.2.1)
    have su : ContDiff ℝ ∞ U := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    exact ((a.smooth _ _ (lt_trans (by norm_num) hp.1)).comp (t,p) (f := U) su.contDiffAt).prodMk
      (((b.smooth _ _ hp.1 hp.2.1).comp (t,p) (f := U) su.contDiffAt).clm_apply
        (contDiffAt_snd.comp _ contDiffAt_snd))
  have am (t : ℝ) {u : Plane} (hu : u ∈ circle1) : a.A t u ∈ circle1 :=
    mem_circle.mpr ((a.rad t u).trans (mem_circle.mp hu))
  have core (t : ℝ) (u : Plane) : H t (u,0) = s (a.A t u,0) := by simp only [H,map_zero]
  refine ⟨a.sign,b.sign,⟨⟨H,r,rp,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · rintro ⟨t,p⟩ ⟨ht,hp⟩
    have ct : t ∈ Icc (-1:ℝ) 2 := Ioo_subset_Icc_self ht
    have sm := (regular_attach d.old (lands t ct p hp)).smooth.comp (t,p) (f := uncurry G) (sg t p hp)
    apply ContDiffAt.contDiffWithinAt
    apply sm.congr_of_eventuallyEq
    have hr : 0 < radius p.1 := lt_trans (by norm_num) hp.1
    filter_upwards [((radius_cont.comp continuous_fst).comp continuous_snd).continuousAt.eventually_const_lt hr] with z hz
    exact eq z.1 z.2 hz
  · intro t ht x hx y hy h
    change H t (x,0) = H t (y,0) at h
    rw [core,core] at h
    exact a.inj t ht (core_inj d.old (am t hx) (am t hy) h)
  · intro t ht x hx
    change H t (x,0) ∈ K
    rw [core,← d.old.2.2.2]
    exact ⟨a.A t x,am t hx,rfl⟩
  · intro t ht u hu
    have h := unit_core_collar hu
    have ur : 0 < radius u := lt_trans (by norm_num) h.1
    have sb : ContDiffAt ℝ ∞ (fun p => b.B t (direction p)) u :=
      (b.smooth t u h.1 h.2.1).comp u (contDiffAt_const.prodMk contDiffAt_id)
    have ib := b.inj t ht u hu
    have rg : RegularAt (G t) (u,0) := skew_regular (a.A t) (fun p => b.B t (direction p)) u (a.regular t ht u ur) sb
      (by rwa [direction_unit hu])
    have mem : G t (u,0) ∈ collar 2 := by
      change (a.A t u,b.B t (direction u) 0) ∈ collar 2
      rw [map_zero]
      exact unit_core_collar (am t hu)
    have nearby : ∀ᶠ p : TubeParams in 𝓝 (u,(0:Plane)), 0 < radius p.1 :=
      ((radius_cont.comp (continuous_fst : Continuous (Prod.fst : TubeParams → Plane))).continuousAt
        (x := (u,(0:Plane)))).eventually_const_lt ur
    have ev : attach (H t) =ᶠ[𝓝 (u,(0:Plane))] attach s ∘ G t := nearby.mono fun p hp => eq t p hp
    exact ((regular_attach d.old mem).comp (f := G t) rg |>.congr ev).inj
  · rintro ⟨u,w⟩ ⟨hu,_⟩
    change s (a.A 0 u,b.B 0 u w) = s (clockChange q v u,normalBlock q v u w)
    rw [b.start u hu,show a.A 0 u = clockChange q v u from (a.start ⟨u,hu⟩).trans (hc _)]
  · rintro ⟨u,w⟩ ⟨hu,_⟩
    change s (a.A 1 u,b.B 1 u w) = s (flip a.sign u,flip b.sign w)
    rw [a.finish,b.finish u hu]

end RelativeTubes
end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
