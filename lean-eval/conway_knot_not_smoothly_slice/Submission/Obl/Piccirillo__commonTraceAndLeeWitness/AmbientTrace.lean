import Submission.Lib.KnotTrace
import Submission.Obl.Piccirillo__sliceOfTraceEmbedding

namespace Submission.Obl.Piccirillo__commonTraceAndLeeWitness

open Set Function Topology Filter LeanEval.KnotTheory Lib.KnotTrace
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped Topology ContDiff

private theorem unit_radius {u : Plane} (hu : u ∈ circle1) : radius u = 1 := by
  change u.1 ^ 2 + u.2 ^ 2 = 1 at hu
  simp [radius, hu]

/-- A spatial ambient isotopy changes the attaching coordinates on the
zero-handle. Its height and the entire embedded trace image stay fixed. -/
theorem trace_of_ambient_image {C J : Knot} {T : Set TraceSpace}
    (F : AmbientIsotopy) (hF : F.H 1 '' range C.curve = range J.curve)
    (tr : IsZeroTrace C T) : IsZeroTrace J T := by
  obtain ⟨tube,b,h,fr,⟨bs,be,bi⟩,hc,ht,bo,ho,matchCharts⟩ := tr
  let f := F.H 1
  let g := F.Hinv 1
  have fs : ContDiff ℝ ∞ f := F.smooth.comp (contDiff_const.prodMk contDiff_id)
  have gs : ContDiff ℝ ∞ g := F.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  let up := fun z : FourSpace => (f z.1, z.2)
  let down := fun z : FourSpace => (g z.1, z.2)
  have us : ContDiff ℝ ∞ up := (fs.comp contDiff_fst).prodMk contDiff_snd
  have ds : ContDiff ℝ ∞ down := (gs.comp contDiff_fst).prodMk contDiff_snd
  have du : LeftInverse down up := fun z => Prod.ext (F.inv_left 1 z.1) rfl
  have ud : LeftInverse up down := fun z => Prod.ext (F.inv_right 1 z.1) rfl
  have hu (z : FourSpace) : RegularAt up z := regularAt_of_leftInverse us.contDiffAt
    (ds.differentiable (by simp)).differentiableAt (Eventually.of_forall du)
  have hd (z : FourSpace) : RegularAt down z := regularAt_of_leftInverse ds.contDiffAt
    (us.differentiable (by simp)).differentiableAt (Eventually.of_forall ud)

  let V : Set (Plane × Plane) := {p | 1/2 < radius p.1 ∧ radius p.1 < 2 ∧ radius p.2 < 2}
  have hr : Continuous radius := by delta radius; fun_prop
  have vo : IsOpen V := (isOpen_lt (continuous_const (y := (1/2 : ℝ))) (hr.comp continuous_fst)).inter
    ((isOpen_lt (hr.comp continuous_fst) (continuous_const (y := (2 : ℝ)))).inter
     (isOpen_lt (hr.comp continuous_snd) (continuous_const (y := (2 : ℝ)))))
  obtain ⟨ats,atj,ati,core,D,Dc,Dn,Db⟩ := fr
  have reg (x : Plane × Plane) (hx : x ∈ V) : RegularAt (attach tube) x :=
    ⟨ats.contDiffAt (vo.mem_nhds hx), ati x hx⟩
  let offset : Plane := (1/2,0)
  let parallel := fun v : Plane => tube (v, offset)
  have pc : ContinuousOn parallel circle1 := by
    have hmem : MapsTo (fun v => (v,offset)) circle1 V := by
      intro v hv
      change 1/2 < radius v ∧ radius v < 2 ∧ radius offset < 2
      rw [unit_radius hv]
      norm_num [offset, radius, Real.sqrt_lt']
    have H := ats.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmem
    exact H.fst.congr (fun v hv => by simp [parallel, comp_apply, attach, unit_radius hv])
  have freq : IsZeroFraming J (f ∘ tube) := by
    refine ⟨fun x hx => ((hu _).comp (reg x hx)).smooth.contDiffWithinAt,
      fun x hx y hy he => atj hx hy (du.injective he),
      fun x hx => ((hu _).comp (reg x hx)).inj, ?_, ?_⟩
    · change (f ∘ (fun u => tube (u,0))) '' circle1 = _
      rw [image_comp, core, hF]
    · let cap := fun p : Plane × Plane => f (D p + parallel p.2) - f (parallel p.2)
      have hp : ContinuousOn (fun p : Plane × Plane => parallel p.2) (disk2 ×ˢ circle1) :=
        pc.comp continuous_snd.continuousOn (fun _ h => h.2)
      refine ⟨cap, (fs.continuous.comp_continuousOn (Dc.add hp)).sub
        (fs.continuous.comp_continuousOn hp), ?_, ?_⟩
      · intro p hp hz
        have he := (show LeftInverse g f from F.inv_left 1).injective (sub_eq_zero.mp hz)
        exact Dn p hp (add_eq_right.mp he)
      · intro u hu' v hv
        simp [cap, parallel, Db u hu' v hv, offset]

  have bd : (b ∘ down) '' zeroHandle = b '' zeroHandle := by
    ext x
    exact ⟨fun ⟨z,hz,he⟩ => ⟨down z,hz,he⟩,
      fun ⟨z,hz,he⟩ => ⟨up z,hz,(congrArg b (du z)).trans he⟩⟩
  have zo : IsOpen zeroHandle := isOpen_lt continuous_snd continuous_const
  let up' : zeroHandle → zeroHandle := fun z => ⟨up z,z.property⟩
  let down' : zeroHandle → zeroHandle := fun z => ⟨down z,z.property⟩
  have inv : LeftInverse up' down' := fun z => Subtype.ext (ud z)
  have home : IsEmbedding down' := inv.isEmbedding
    ((us.continuous.comp continuous_subtype_val).subtype_mk _)
    ((ds.continuous.comp continuous_subtype_val).subtype_mk _)
  have regb (z : FourSpace) (hz : z ∈ zeroHandle) : RegularAt (b ∘ down) z :=
    (RegularAt.comp (show RegularAt b (down z) from
      ⟨bs.contDiffAt (zo.mem_nhds hz), bi _ hz⟩) (hd z))
  refine ⟨f ∘ tube, b ∘ down, h, freq,
    ⟨fun z hz => (regb z hz).smooth.contDiffWithinAt, be.comp home, fun z hz => (regb z hz).inj⟩,
    hc, bd ▸ ht, bd ▸ bo, ho, ?_⟩
  intro a ha p hp
  rw [comp_apply, matchCharts (down a) ha p hp]
  apply and_congr_right
  intro _
  change down a = attach tube p ↔ a = up (attach tube p)
  exact ⟨fun he => (ud a).symm.trans (congrArg up he), fun he => he ▸ du _⟩

end Submission.Obl.Piccirillo__commonTraceAndLeeWitness
