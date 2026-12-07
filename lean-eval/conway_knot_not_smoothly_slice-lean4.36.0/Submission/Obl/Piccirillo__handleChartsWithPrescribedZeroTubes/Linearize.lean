import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.Transition

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.PantsBlock (Tube)
open Submission.Lib.TubeGerms
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open Submission.Obl.Piccirillo__compressZeroFramingInCollar (attach_unit)
open scoped ContDiff Topology

noncomputable section

/-- A compact family of fiberwise linear maps sends a single positive width
into the open spatial tube. -/
theorem uniform_fiber_width {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (B : X → Plane →L[ℝ] Plane) (cB : Continuous B) :
    ∃ r > 0, r ≤ 2 ∧ ∀ x w, radius w < r → radius (B x w) < 2 := by
  let O := {z : X × Plane | radius (B z.1 z.2) < 2}
  have op : IsOpen O := isOpen_lt (radius_cont.comp ((cB.comp continuous_fst).clm_apply continuous_snd)) continuous_const
  have sub : (univ : Set X) ×ˢ {(0:Plane)} ⊆ O := by
    rintro ⟨x,w⟩ ⟨_,rfl⟩
    change radius (B x 0) < 2
    rw [map_zero,radius_zero]
    norm_num
  obtain ⟨U,V,_,ov,uU,zV,good⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton op sub
  obtain ⟨r,rp,ball⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (zV (mem_singleton _)))
  refine ⟨min r 2,lt_min rp (by norm_num),min_le_right _ _,fun x w hw => ?_⟩
  apply good (Set.mk_mem_prod (uU (mem_univ x)) (ball ?_))
  rw [Metric.mem_ball,dist_zero_right]
  exact (Submission.Obl.Piccirillo__embedTraceOfTransverseDisk.norm_le_radius w).trans_lt (lt_min_iff.mp hw).1

private theorem injective_lerp {E N F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : E × N →L[ℝ] F) (Q : F →L[ℝ] N) (iA : Injective A)
    (tangent : ∀ x, A (x,0) = B (x,0)) (zero : ∀ x, Q (A (x,0)) = 0)
    (normal : ∀ w, Q (A (0,w)) = Q (B (0,w)))
    (inv : Injective (fun w => Q (A (0,w)))) (t : ℝ) :
    Injective ((1-t) • A+t • B) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x,w⟩ eq
  change (1-t) • A (x,w)+t • B (x,w) = 0 at eq
  have qe := congrArg Q eq
  rw [show (x,w) = (x,0)+(0,w) by simp] at qe
  simp only [map_add,map_smul,← tangent,← normal,zero,zero_add,← add_smul,sub_add_cancel,one_smul,map_zero] at qe
  have we : w = 0 := inv (qe.trans (zero 0).symm)
  subst w
  rw [← tangent,← add_smul,sub_add_cancel,one_smul] at eq
  exact iA (eq.trans (map_zero _).symm)

namespace RelativeTubes

variable {K : Set R3} {s v : Tube} {q : R3 → TubeParams} (d : RelativeTubes K s v q)
include d

private def sourceMap (v : Tube) (q : R3 → TubeParams) (p : TubeParams) : TubeParams :=
  ((invAttach q (attach v (p.1,0))).1,normalBlock q v (direction p.1) p.2)

private theorem source_eq (p : TubeParams) (hp : 0 < radius p.1) :
    radius (sourceMap v q p).1 = radius p.1 ∧
    direction (sourceMap v q p).1 = clockChange q v (direction p.1) := by
  have eq : (sourceMap v q p).1 = radius p.1 • clockChange q v (direction p.1) := by
    simp [sourceMap,invAttach,attach,clockChange,direction]
  rw [eq]
  have ra : radius (radius p.1 • clockChange q v (direction p.1)) = radius p.1 := by
    rw [radius_smul,abs_of_pos hp,mem_circle.mp (d.clock_facts (direction_mem hp)).1,mul_one]
  exact ⟨ra,by change (radius (radius p.1 • clockChange q v (direction p.1)))⁻¹ • _ = _; rw [ra,inv_smul_smul₀ hp.ne']⟩

private theorem model_smooth {p : TubeParams} (hp : 1/2 < radius p.1 ∧ radius p.1 < 2)
    (hw : radius (normalBlock q v (direction p.1) p.2) < 2) :
    ContDiffAt ℝ ∞ (attach (linearTube s v q)) p := by
  have hr : 0 < radius p.1 := lt_trans (by norm_num) hp.1
  have ra := (d.source_eq p hr).1
  have sm : ContDiffAt ℝ ∞ (sourceMap v q) p :=
    (((d.transition_reg hp).smooth.comp p (contDiffAt_fst.prodMk contDiffAt_const)).fst).prodMk
      (((d.normal_smooth hp).comp p contDiffAt_fst).clm_apply contDiffAt_snd)
  have hab : ContDiffAt ℝ ∞ (attach s ∘ sourceMap v q) p :=
    (regular_attach d.old (p := sourceMap v q p) ⟨ra ▸ hp.1,ra ▸ hp.2,hw⟩).smooth.comp p sm
  apply hab.congr_of_eventuallyEq
  filter_upwards [(radius_cont.comp continuous_fst).continuousAt.eventually_const_lt hr] with z hz
  change (s (clockChange q v (direction z.1),normalBlock q v (direction z.1) z.2),1-radius z.1) =
    (s (direction (sourceMap v q z).1,(sourceMap v q z).2),1-radius (sourceMap v q z).1)
  rw [(d.source_eq z hz).1,(d.source_eq z hz).2]
  rfl

theorem normal_cont : Continuous (fun u : circle1 => normalBlock q v u.val) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have ss := (d.normal_smooth (p := u.val) (by rw [mem_circle.mp u.2]; norm_num)).continuousAt.comp
    (f := (Subtype.val : circle1 → Plane)) continuous_subtype_val.continuousAt
  simpa only [comp_def,direction_unit (Subtype.prop _)] using ss

private theorem common_tangent {u : Plane} (hu : u ∈ circle1) :
    (fun p => attach (linearTube s v q) (p,0)) =ᶠ[𝓝 u] (fun p => attach v (p,0)) := by
  filter_upwards [radius_cont.continuousAt.eventually_const_lt (show 0 < radius u by rw [mem_circle.mp hu]; norm_num)] with p hp
  exact Prod.ext (by
    change s (clockChange q v (direction p),normalBlock q v (direction p) 0) = v (direction p,0)
    rw [map_zero,(d.clock_facts (direction_mem hp)).2.1]) rfl

private theorem model_fiber {u : Plane} (hu : u ∈ circle1) :
    (fun w => (q (linearTube s v q (u,w))).2) =ᶠ[𝓝 (0:Plane)] normalBlock q v u := by
  have ht := (radius_cont.comp (normalBlock q v u).continuous).continuousAt
    |>.eventually_lt_const (show radius (normalBlock q v u 0) < 2 by rw [map_zero,radius_zero]; norm_num)
  filter_upwards [ht] with w hw
  exact congrArg Prod.snd (d.left (show (clockChange q v u,normalBlock q v u w) ∈ solid 2 from
    ⟨(d.clock_facts hu).1,hw⟩))

/-- Interpolate the prescribed tube with its linear normal transition. Their
core derivatives agree and the normal-coordinate projection of their normal
derivatives agrees, so every intermediate derivative has full rank. -/
theorem linearization_path : Nonempty (GermPath K v (linearTube s v q)) := by
  let m := linearTube s v q
  let H (t : ℝ) (p : TubeParams) := (1-t) • v p + t • m p
  have mix (t : ℝ) (p : TubeParams) :
      attach (H t) p = (1-t) • attach v p + t • attach m p :=
    Prod.ext rfl (show 1-radius p.1 = (1-t)*(1-radius p.1)+t*(1-radius p.1) by ring)
  let : CompactSpace circle1 := isCompact_iff_compactSpace.mp circle_compact
  obtain ⟨r,rp,r2,bound⟩ := uniform_fiber_width _ d.normal_cont
  have model {p : TubeParams} (hp : p ∈ collar r) : ContDiffAt ℝ ∞ (attach m) p :=
    d.model_smooth ⟨hp.1,hp.2.1⟩ (bound ⟨direction p.1,direction_mem (lt_trans (by norm_num) hp.1)⟩ p.2 hp.2.2)
  have old {p : TubeParams} (hp : p ∈ collar r) : RegularAt (attach v) p :=
    regular_attach d.prescribed ⟨hp.1,hp.2.1,lt_of_lt_of_le hp.2.2 r2⟩
  have mc (t : ℝ) {u : Plane} (hu : u ∈ circle1) : H t (u,0) = v (u,0) := by
    change (1-t) • v (u,0) + t • s (clockChange q v u,normalBlock q v u 0) = _
    rw [map_zero,(d.clock_facts hu).2.1,← add_smul,sub_add_cancel,one_smul]
  refine ⟨⟨H,r,rp,?_,fun t _ x hx y hy eq => core_inj d.prescribed hx hy
    ((mc t hx).symm.trans (eq.trans (mc t hy))),fun t _ x hx => ?_,?_,
    fun p _ => by simp [H],fun p _ => by simp [H,m]⟩⟩
  · intro z hz
    simp_rw [mix]
    exact (((contDiffAt_const.sub contDiffAt_fst).smul ((old hz.2).smooth.comp z contDiffAt_snd)).add
      (contDiffAt_fst.smul ((model hz.2).comp z contDiffAt_snd))).contDiffWithinAt
  · change H t (x,0) ∈ K
    rw [mc t hx,← d.prescribed.2.2.2]
    exact ⟨x,hx,rfl⟩
  · intro t ht u hu
    have pc : (u,(0:Plane)) ∈ collar r := ⟨(unit_core_collar hu).1,(unit_core_collar hu).2.1,by
      change radius 0 < r; rwa [radius_zero]⟩
    let p : TubeParams := (u,0)
    let R (z : FourSpace) := (q z.1).2
    have center : attach m p = attach v p := (d.common_tangent hu).self_of_nhds
    have rs : ContDiffAt ℝ ∞ R (attach v p) := (d.inv_smooth (z := attach v p) (by
      rw [show attach v p = (v (u,0),0) from attach_unit _ hu _]
      exact ⟨(clockChange q v u,0),⟨(d.clock_facts hu).1,by change radius 0 < 2; rw [radius_zero]; norm_num⟩,
        (d.clock_facts hu).2.1⟩)).snd
    let Q := fderiv ℝ R (attach v p)
    let A := fderiv ℝ (attach v) p
    let B := fderiv ℝ (attach m) p
    have da : HasFDerivAt (attach v) A p := ((old pc).smooth.differentiableAt (by decide)).hasFDerivAt
    have db : HasFDerivAt (attach m) B p := ((model pc).differentiableAt (by decide)).hasFDerivAt
    have dr : HasFDerivAt R Q (attach v p) := (rs.differentiableAt (by decide)).hasFDerivAt
    have drb : HasFDerivAt R Q (attach m p) := center.symm ▸ dr
    have tang := (d.common_tangent hu).fderiv_eq (𝕜 := ℝ)
    have i := (hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (0:Plane) u)
    have j := (hasFDerivAt_const u (0:Plane)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0:Plane))
    change fderiv ℝ (attach m ∘ (fun x => (x,0))) u = fderiv ℝ (attach v ∘ (fun x => (x,0))) u at tang
    rw [(db.comp u (f := fun x => (x,(0:Plane))) i).fderiv,(da.comp u (f := fun x => (x,(0:Plane))) i).fderiv] at tang
    have tan (x : Plane) : A (x,0) = B (x,0) := congrArg (fun L : Plane →L[ℝ] FourSpace => L x) tang.symm
    have ze : (R ∘ (attach v ∘ fun x : Plane => (x,0))) =ᶠ[𝓝 u] fun _ => (0:Plane) := by
      filter_upwards [radius_cont.continuousAt.eventually_const_lt (show 0 < radius u by rw [mem_circle.mp hu]; norm_num)] with x hx
      exact congrArg Prod.snd (d.clock_facts (direction_mem hx)).2.2
    have zd := ze.fderiv_eq (𝕜 := ℝ)
    rw [(dr.comp u (da.comp u (f := fun x => (x,(0:Plane))) i)).fderiv,(hasFDerivAt_const (𝕜 := ℝ) (0:Plane) u).fderiv] at zd
    have zero (x : Plane) : Q (A (x,0)) = 0 := congrArg (fun L : Plane →L[ℝ] Plane => L x) zd
    have formula (z : Tube) : (R ∘ (attach z ∘ fun w : Plane => (u,w))) = fun w => (q (z (u,w))).2 :=
      funext fun w => congrArg R (attach_unit z hu w)
    have na := (dr.comp (0:Plane) (da.comp (0:Plane) (f := fun w => (u,w)) j)).fderiv
    have nb := (drb.comp (0:Plane) (db.comp (0:Plane) (f := fun w => (u,w)) j)).fderiv
    rw [formula] at na nb
    change normalBlock q v u = _ at na
    rw [(d.model_fiber hu).fderiv_eq,(normalBlock q v u).hasFDerivAt.fderiv] at nb
    have col (x : Plane) : Q (A (0,x)) = normalBlock q v u x := congrArg (fun L : Plane →L[ℝ] Plane => L x) na.symm
    have col' (x : Plane) : normalBlock q v u x = Q (B (0,x)) := congrArg (fun L : Plane →L[ℝ] Plane => L x) nb
    have di := (da.const_smul (1-t)).add (db.const_smul t)
    rw [show attach (H t) = fun y => (1-t) • attach v y + t • attach m y from funext (mix t)]
    change Injective (fderiv ℝ ((1-t) • attach v+t • attach m) p)
    rw [di.fderiv]
    exact injective_lerp A B Q (old pc).inj tan zero (fun x => (col x).trans (col' x))
      (fun x y e => (d.block_bijective hu).1 ((col x).symm.trans (e.trans (col y)))) t

end RelativeTubes
end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
