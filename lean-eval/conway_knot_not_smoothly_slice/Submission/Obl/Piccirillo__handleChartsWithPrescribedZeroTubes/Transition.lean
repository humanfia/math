import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.AngularMotion
import Submission.Obl.Piccirillo__compressZeroFramingInCollar.Tube

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.PantsBlock (Tube)
open Submission.Lib.TubeGerms
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open Submission.Obl.Piccirillo__compressZeroFramingInCollar (attach_unit collar_open)
open scoped ContDiff Topology

noncomputable section

abbrev TubeParams := Plane × Plane

structure RelativeTubes (K : Set R3) (s v : Tube) (q : R3 → TubeParams) : Prop where
  old : Regular K s
  prescribed : Regular K v
  smooth : ∀ x ∈ s '' solid 2, ContDiffAt ℝ ∞ q x
  left : LeftInvOn q s (solid 2)

def clockChange (q : R3 → TubeParams) (v : Tube) (u : Plane) := (q (v (u,0))).1
def normalBlock (q : R3 → TubeParams) (v : Tube) (u : Plane) :=
  fderiv ℝ (fun w : Plane => (q (v (u,w))).2) 0
def linearTube (s v : Tube) (q : R3 → TubeParams) : Tube :=
  fun p => s (clockChange q v p.1,normalBlock q v p.1 p.2)
def invAttach (q : R3 → TubeParams) (z : FourSpace) : TubeParams :=
  ((1-z.2) • (q z.1).1,(q z.1).2)

theorem regular_attach {K : Set R3} {s : Tube} (hs : Regular K s) {p : TubeParams}
    (hp : p ∈ collar 2) : RegularAt (attach s) p :=
  ⟨hs.1.contDiffAt (collar_open.mem_nhds hp),hs.2.2.1 p hp⟩

theorem unit_core_collar {u : Plane} (hu : u ∈ circle1) : (u,(0:Plane)) ∈ collar 2 := by
  change 1/2 < radius u ∧ radius u < 2 ∧ radius 0 < 2
  rw [mem_circle.mp hu,radius_zero]
  norm_num

theorem core_inj {K : Set R3} {s : Tube} (hs : Regular K s) : InjOn (fun u => s (u,0)) circle1 := by
  intro u hu v hv eq
  change s (u,0) = s (v,0) at eq
  exact congrArg Prod.fst (hs.2.1 (unit_core_collar hu) (unit_core_collar hv)
    (by rw [attach_unit _ hu,attach_unit _ hv,eq]))

theorem direction_unit {u : Plane} (hu : u ∈ circle1) : direction u = u := by
  simp [direction,mem_circle.mp hu]

namespace RelativeTubes

variable {K : Set R3} {s v : Tube} {q : R3 → TubeParams} (d : RelativeTubes K s v q)
include d

theorem clock_facts {u : Plane} (hu : u ∈ circle1) :
    clockChange q v u ∈ circle1 ∧ s (clockChange q v u,0) = v (u,0) ∧
    q (v (u,0)) = (clockChange q v u,0) := by
  have mem : v (u,0) ∈ (fun z => s (z,0)) '' circle1 := by
    rw [d.old.2.2.2,← d.prescribed.2.2.2]
    exact ⟨u,hu,rfl⟩
  obtain ⟨a,ha,h⟩ := mem
  have eq : q (v (u,0)) = (a,0) := h ▸ d.left (show (a,0) ∈ solid 2 from ⟨ha,by
    change radius 0 < 2; rw [radius_zero]; norm_num⟩)
  simpa only [clockChange,eq] using And.intro ha (And.intro h eq)

theorem inv_smooth {z : FourSpace} (hz : z.1 ∈ s '' solid 2) : ContDiffAt ℝ ∞ (invAttach q) z := by
  have qs := (d.smooth _ hz).comp z contDiffAt_fst
  exact ((contDiffAt_const.sub contDiffAt_snd).smul qs.fst).prodMk qs.snd

theorem inv_left {p : TubeParams} (hp : p ∈ collar 2) : invAttach q (attach s p) = p := by
  have rd : 0 < radius p.1 := lt_trans (by norm_num) hp.1
  have hq := d.left (show (direction p.1,p.2) ∈ solid 2 from ⟨direction_mem rd,hp.2.2⟩)
  change ((1-(1-radius p.1)) • (q (s (direction p.1,p.2))).1,(q (s (direction p.1,p.2))).2) = p
  rw [hq,sub_sub_cancel,smul_direction]

theorem inv_reg {p : TubeParams} (hp : p ∈ collar 2) : RegularAt (invAttach q) (attach s p) := by
  have sm := d.inv_smooth (z := attach s p) (show (attach s p).1 ∈ s '' solid 2 from
    ⟨(direction p.1,p.2),⟨direction_mem (lt_trans (by norm_num) hp.1),hp.2.2⟩,rfl⟩)
  have sa := regular_attach d.old hp
  have ev : (invAttach q ∘ attach s) =ᶠ[𝓝 p] id :=
    Filter.mem_of_superset (collar_open.mem_nhds hp) fun _ hy => d.inv_left hy
  have eq := ev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (sm.differentiableAt (by decide)) (sa.smooth.differentiableAt (by decide)),
    fderiv_id] at eq
  have dim : Module.finrank ℝ TubeParams = Module.finrank ℝ FourSpace := by
    norm_num [TubeParams,Plane,FourSpace,R3,Module.finrank_prod,finrank_euclideanSpace_fin]
  have su := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (attach s) p).toLinearMap) dim).mp sa.inj
  refine ⟨sm,?_⟩
  intro a b h
  obtain ⟨x,rx⟩ := su a
  obtain ⟨y,ry⟩ := su b
  change fderiv ℝ (attach s) p x = a at rx
  change fderiv ℝ (attach s) p y = b at ry
  have he := congrArg (fderiv ℝ (attach s) p) (show x = y by
    have e : (fderiv ℝ (invAttach q) (attach s p) ∘L fderiv ℝ (attach s) p) x =
        (fderiv ℝ (invAttach q) (attach s p) ∘L fderiv ℝ (attach s) p) y :=
      by simpa only [ContinuousLinearMap.comp_apply,rx,ry] using h
    rwa [eq] at e)
  exact rx.symm.trans (he.trans ry)

theorem transition_reg {p : Plane} (hp : 1/2 < radius p ∧ radius p < 2) :
    RegularAt (invAttach q ∘ attach v) (p,0) := by
  have hr : 0 < radius p := lt_trans (by norm_num) hp.1
  have hf := d.clock_facts (direction_mem hr)
  let a := radius p • clockChange q v (direction p)
  have ra : radius a = radius p := by
    simp [a,radius_smul,abs_of_pos hr,mem_circle.mp hf.1]
  have da : direction a = clockChange q v (direction p) := by
    change (radius a)⁻¹ • (radius p • _) = _
    rw [ra,inv_smul_smul₀ hr.ne']
  have ea : attach s (a,0) = attach v (p,0) := by
    change (s (direction a,0),1-radius a) = (v (direction p,0),1-radius p)
    rw [ra,da,hf.2.1]
  have pc : (p,(0:Plane)) ∈ collar 2 := ⟨hp.1,hp.2,by change radius 0 < 2; rw [radius_zero]; norm_num⟩
  have ac : (a,(0:Plane)) ∈ collar 2 := ⟨ra ▸ hp.1,ra ▸ hp.2,pc.2.2⟩
  exact (ea ▸ d.inv_reg ac : RegularAt (invAttach q) (attach v (p,0))).comp (regular_attach d.prescribed pc)

theorem normal_smooth {p : Plane} (hp : 1/2 < radius p ∧ radius p < 2) :
    ContDiffAt ℝ ∞ (fun z => normalBlock q v (direction z)) p := by
  exact ((d.transition_reg hp).smooth.snd).fderiv (f := fun z w => (invAttach q (attach v (z,w))).2)
    contDiffAt_const (by simp)

theorem block_bijective {u : Plane} (hu : u ∈ circle1) : Bijective (normalBlock q v u) := by
  let T := invAttach q ∘ attach v
  let D := fderiv ℝ T (u,0)
  have rg := d.transition_reg (p := u) (by rw [mem_circle.mp hu]; norm_num)
  have su : Surjective D := LinearMap.injective_iff_surjective.mp rg.inj
  have sd := rg.smooth.differentiableAt (by decide)
  have col (w : Plane) : normalBlock q v u w = (D (0,w)).2 := by
    have h := ((sd.hasFDerivAt.comp (0:Plane) ((hasFDerivAt_const u (0:Plane)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) 0))).snd).fderiv
    change fderiv ℝ (fun x => (q (v (direction u,x))).2) 0 = _ at h
    rw [direction_unit hu] at h
    exact congrArg (fun L : Plane →L[ℝ] Plane => L w) h
  have zero (w : Plane) : (D (w,0)).2 = 0 := by
    have der := ((sd.hasFDerivAt.comp u ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk
      (hasFDerivAt_const (0:Plane) u))).snd).fderiv
    have ev : (fun x => (q (v (direction x,0))).2) =ᶠ[𝓝 u] (fun _ => (0:Plane)) := by
      filter_upwards [radius_cont.continuousAt.eventually_const_lt (show 0 < radius u by rw [mem_circle.mp hu]; norm_num)] with x hx
      exact congrArg Prod.snd (d.clock_facts (direction_mem hx)).2.2
    change fderiv ℝ (fun x => (q (v (direction x,0))).2) u = _ at der
    rw [ev.fderiv_eq,(hasFDerivAt_const (𝕜 := ℝ) (0:Plane) u).fderiv] at der
    exact (congrArg (fun L : Plane →L[ℝ] Plane => L w) der).symm
  have sur : Surjective (normalBlock q v u) := by
    intro w
    obtain ⟨⟨x,y⟩,hxy⟩ := su (0,w)
    refine ⟨y,?_⟩
    rw [col]
    have a := congrArg Prod.snd hxy
    change (D (x,y)).2 = w at a
    rwa [show (x,y) = (x,(0:Plane))+(0,y) by simp,map_add,Prod.snd_add,zero,zero_add] at a
  exact ⟨(LinearMap.injective_iff_surjective (f := (normalBlock q v u).toLinearMap)).mpr sur,sur⟩

theorem clock_homeomorph :
    ∃ c : circle1 ≃ₜ circle1, ∀ u : circle1, (c u).val = clockChange q v u.val := by
  let f (u : circle1) : circle1 := ⟨clockChange q v u.val,(d.clock_facts u.2).1⟩
  have fi : Injective f := by
    intro u w e
    have he : clockChange q v u.val = clockChange q v w.val := congrArg Subtype.val e
    exact Subtype.ext (core_inj d.prescribed u.2 w.2
      (by dsimp only; rw [← (d.clock_facts u.2).2.1,← (d.clock_facts w.2).2.1,he]))
  have fs : Surjective f := by
    intro u
    have h : s (u.val,0) ∈ (fun z => v (z,0)) '' circle1 := by
      rw [d.prescribed.2.2.2,← d.old.2.2.2]; exact ⟨u.val,u.2,rfl⟩
    obtain ⟨x,hx,ex⟩ := h
    exact ⟨⟨x,hx⟩,Subtype.ext (core_inj d.old (d.clock_facts hx).1 u.2
      ((d.clock_facts hx).2.1.trans ex))⟩
  have ct (u : circle1) : ContinuousAt (fun z : circle1 => clockChange q v z.val) u := by
    let g (z : circle1) : TubeParams := (z.val,0)
    have cg : Continuous g := continuous_subtype_val.prodMk continuous_const
    have va := (regular_attach d.prescribed (unit_core_collar u.2)).smooth.continuousAt.comp (f := g) (x := u) cg.continuousAt
    have cs := (d.smooth (s (clockChange q v u.val,0))
      ⟨(clockChange q v u.val,0),⟨(d.clock_facts u.2).1,by change radius 0 < 2; rw [radius_zero]; norm_num⟩,rfl⟩)
    rw [(d.clock_facts u.2).2.1] at cs
    have out : (fun z : circle1 => (attach v (g z)).1) = fun z => v (z.val,0) :=
      funext fun z => congrArg Prod.fst (attach_unit v z.2 0)
    have cv : ContinuousAt (fun z : circle1 => (attach v (g z)).1) u := va.fst
    rw [out] at cv
    exact (cs.continuousAt.comp (f := fun z : circle1 => v (z.val,0)) cv).fst
  let L := Equiv.ofBijective f ⟨fi,fs⟩
  let : CompactSpace circle1 := isCompact_iff_compactSpace.mp circle_compact
  have hL : Continuous L := (continuous_iff_continuousAt.mpr ct).subtype_mk _
  exact ⟨hL.homeoOfEquivCompactToT2,fun _ => rfl⟩

theorem angular_regular (c : circle1 ≃ₜ circle1)
    (hc : ∀ u : circle1, (c u).val = clockChange q v u.val) (t : ℝ) :
    RegularAt (fun s => (c (circleArg s)).val) t := by
  let j (s : ℝ) : TubeParams := (unitVec s,0)
  have rj : RegularAt j t := by
    have sm : RegularAt (fun z : Plane => (z,(0:Plane))) (unitVec t) :=
      regularAt_of_leftInverse (g := Prod.fst) (by fun_prop) (by fun_prop) (Eventually.of_forall fun _ => rfl)
    exact sm.comp (unitVec_reg t)
  let g (x : ℝ) := (c (circleArg x)).val
  have matchf : (invAttach q ∘ attach v) ∘ j = (fun x => (g x,(0:Plane))) := by
    funext x
    change ((1-(1-radius (unitVec x))) • (q (v (direction (unitVec x),0))).1,
      (q (v (direction (unitVec x),0))).2) = (g x,0)
    have um : unitVec x ∈ circle1 := (circleArg x).2
    rw [radius_unit,direction_unit um,(d.clock_facts um).2.2]
    simp [g,hc,circleArg]
  have reg := (d.transition_reg (p := unitVec t) (by rw [radius_unit]; norm_num)).comp (f := j) rj
  rw [matchf] at reg
  have sg : ContDiffAt ℝ ∞ g t := reg.smooth.fst
  have df := ((sg.differentiableAt (by decide)).hasFDerivAt.prodMk
    (hasFDerivAt_const (𝕜 := ℝ) (0:Plane) t)).fderiv
  have ig := reg.inj
  rw [df] at ig
  exact ⟨sg,fun x y eq => ig (Prod.ext eq rfl)⟩

end RelativeTubes
end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
