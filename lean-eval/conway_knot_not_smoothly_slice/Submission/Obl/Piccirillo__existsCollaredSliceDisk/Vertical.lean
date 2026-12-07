import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Height
import Submission.Lib.TraceGluing

namespace Submission.Obl.Piccirillo__existsCollaredSliceDisk

open Submission.Lib.KnotTrace LeanEval.KnotTheory Set Function Filter
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped Topology ContDiff

noncomputable section

/-- Within a low horizontal slice use the spatial curve from a slice closer to
the boundary. The old height of the sampled curve depends only on the new height. -/
theorem vertical_collar {J : Knot} (D : TransverseSliceDisk J)
    (hd : ∀ u ∈ circle1, (fun p => (D.disk p).2) =ᶠ[𝓝 u] fun p => 1-radius p) :
    ∃ A : TransverseSliceDisk J, ∀ u ∈ circle1,
      A.disk =ᶠ[𝓝 u] fun p => ((A.disk (direction p)).1, 1-radius p) := by
  let h (p : Plane) := (D.disk p).2
  have hs : ContDiff ℝ ∞ h := D.smooth.snd
  obtain ⟨ε,hε,hband⟩ := uniform_band hd
  let a := min ε 1 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1/2 := by dsimp [a]; gcongr; exact min_le_right .. 
  have haε : a < ε := by dsimp [a]; linarith [min_le_left ε 1]
  let K := disk2 ∩ {p | radius p ≤ 1-a}
  have hK : IsCompact K := Submission.Lib.SliceHandle.disk2_compact.inter_right
    (isClosed_le radius_cont continuous_const)
  have h0 : (0:Plane) ∈ K := ⟨mem_disk.mpr (by rw [radius_zero]; norm_num),
    (by change radius 0 ≤ 1-a; rw [radius_zero]; linarith)⟩
  obtain ⟨m,hm,hmin⟩ := hK.exists_isMinOn ⟨0,h0⟩ hs.continuous.continuousOn
  have hpmin : 0 < h m := lt_of_le_of_ne (D.height_nonneg m hm.1) (by
    intro eq
    have e := mem_circle.mp ((D.height_zero m hm.1).mp eq.symm)
    have := hm.2
    change radius m ≤ 1-a at this
    linarith)
  let b := min (h m) a / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbm : b < h m := by dsimp [b]; linarith [min_le_left (h m) a]
  have hba : b < a := by dsimp [b]; linarith [min_le_right (h m) a]
  have hb₁ : b < 1 := by linarith
  let w := step (b/2) b
  have hw : ContDiff ℝ ∞ w := step_smooth _ _
  have hb' : b/2 < b := half_lt_self hb
  let S (t : ℝ) := w t * t
  let c (t : ℝ) := w t + (1-w t)/(1-t)
  have Sw (t : ℝ) (ht : b ≤ t) : S t = t := by simp [S,w,step_one hb' ht]
  have cw (t : ℝ) (ht : b ≤ t) : c t = 1 := by simp [c,w,step_one hb' ht]
  have cs : ContDiff ℝ ∞ c := contDiff_iff_contDiffAt.mpr fun t => by
    by_cases ht : b < t
    · exact contDiffAt_const.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun x hx => cw x hx.le)
    · exact hw.contDiffAt.add ((contDiffAt_const.sub hw.contDiffAt).div
        (contDiffAt_const.sub contDiffAt_id) (by change 1-t ≠ 0; linarith))
  have Ss : ContDiff ℝ ∞ S := hw.mul contDiff_id
  have cpos (t : ℝ) : 0 < c t := by
    by_cases ht : b ≤ t
    · simp [cw t ht]
    have hden : 0 < 1-t := by linarith
    obtain ⟨hw₀,hw₁⟩ := step_range (b/2) b t
    change 0 ≤ w t at hw₀
    change w t ≤ 1 at hw₁
    dsimp only [c]
    rcases hw₁.lt_or_eq with hlt | heq
    · exact add_pos_of_nonneg_of_pos hw₀ (div_pos (sub_pos.mpr hlt) hden)
    · simp [heq]
  let Q (p : Plane) := c (h p) • p
  have Qs : ContDiff ℝ ∞ Q := (cs.comp hs).smul contDiff_id
  have Qrad {p : Plane} (he : h p = 1-radius p) (hr : 0 < radius p) :
      radius (Q p) = 1-S (h p) := by
    change radius (c (h p) • p) = _
    rw [radius_smul, abs_of_pos (cpos _)]
    dsimp only [c,S]
    have e : 1-h p = radius p := by linarith
    rw [e,add_mul,div_mul_cancel₀ _ hr.ne']
    rw [he]
    ring
  have low {p : Plane} (hp : p ∈ disk2) (hl : h p ≤ b) : |radius p - 1| < a := by
    rw [abs_lt]
    refine ⟨?_, by linarith [mem_disk.mp hp]⟩
    by_contra! hn
    have hk : p ∈ K := ⟨hp, (by change radius p ≤ 1-a; linarith)⟩
    have hh : h m ≤ h p := hmin hk
    linarith
  let band := {p : Plane | |radius p - 1| < a}
  have bopen : IsOpen band := isOpen_lt ((radius_cont.sub continuous_const).abs) continuous_const
  have radial {p : Plane} (hp : p ∈ band) : h p = 1-radius p := hband p (lt_trans hp haε)
  have qlow {p : Plane} (hp : p ∈ disk2) (hl : h p ≤ b) :
      Q p ∈ disk2 ∧ Q p ∈ band := by
    have hx := low hp hl
    have hr : 0 < radius p := by linarith [(abs_lt.mp hx).1]
    rw [mem_disk]
    have e := Qrad (radial hx) hr
    have hnn := D.height_nonneg p hp
    change 0 ≤ h p at hnn
    have sw : S (h p) ∈ Icc 0 (h p) :=
      ⟨mul_nonneg (step_range _ _ _).1 hnn, mul_le_of_le_one_left hnn (step_range _ _ _).2⟩
    change radius (Q p) ≤ 1 ∧ |radius (Q p)-1| < a
    rw [e,abs_lt]
    constructor
    · linarith [sw.1]
    · constructor <;> linarith [sw.1,sw.2]
  have Qmem : MapsTo Q disk2 disk2 := by
    intro p hp
    by_cases hl : h p ≤ b
    · exact (qlow hp hl).1
    · simpa only [Q,cw _ (le_of_not_ge hl),one_smul] using hp
  have recon (p : Plane) (hp : p ∈ disk2) :
      h ∘ Q =ᶠ[𝓝 p] S ∘ h := by
    by_cases hl : b < h p
    · filter_upwards [hs.continuous.continuousAt (lt_mem_nhds hl)] with x hx
      change b < h x at hx
      simp only [comp_apply,Q,cw _ hx.le,one_smul,Sw _ hx.le]
    · have hx := low hp (le_of_not_gt hl)
      filter_upwards [bopen.mem_nhds hx, Qs.continuous.continuousAt
        (bopen.mem_nhds (qlow hp (le_of_not_gt hl)).2)] with x hx hq
      have rx : 0 < radius x := by linarith [(abs_lt.mp (show |radius x-1| < a from hx)).1]
      change h (Q x) = S (h x)
      rw [radial hq,Qrad (radial hx) rx]
      ring
  let A (p : Plane) : FourSpace := ((D.disk (Q p)).1,h p)
  have As : ContDiff ℝ ∞ A := (D.smooth.comp Qs).fst.prodMk hs
  have Aj : InjOn A disk2 := by
    intro p hp q hq eq
    obtain ⟨eqx,eqh⟩ := Prod.mk.inj eq
    have e := D.injOn (Qmem hp) (Qmem hq) (Prod.ext eqx
      ((recon p hp).self_of_nhds.trans ((congrArg S eqh).trans (recon q hq).self_of_nhds.symm)))
    change c (h p) • p = c (h q) • q at e
    rw [eqh] at e
    exact smul_right_injective _ (cpos _).ne' e
  have Ar (p : Plane) (hp : p ∈ disk2) : RegularAt A p := by
    obtain ⟨L,ls,le⟩ := Submission.Lib.TraceGluing.local_left_inverse
      D.smooth.contDiffAt (D.immersion (Q p) (Qmem hp))
    let resample (y : FourSpace) : FourSpace := (y.1, S y.2)
    have rs : ContDiff ℝ ∞ resample := contDiff_fst.prodMk (Ss.comp contDiff_snd)
    have recover : resample ∘ A =ᶠ[𝓝 p] D.disk ∘ Q := (recon p hp).mono fun x hx => Prod.ext rfl hx.symm
    have lsr : ContDiffAt ℝ ∞ L (resample (A p)) := by
      rw [show resample (A p) = D.disk (Q p) from recover.self_of_nhds]
      exact ls
    apply regularAt_of_leftInverse (g := fun y : FourSpace => (c y.2)⁻¹ • L (resample y)) As.contDiffAt
    · exact (((cs.comp contDiff_snd).contDiffAt.inv (cpos _).ne').smul
        (lsr.comp _ rs.contDiffAt)).differentiableAt (by simp)
    · filter_upwards [recover, Qs.continuous.continuousAt (x := p) le] with x hx hL
      change (c (h x))⁻¹ • L (resample (A x)) = x
      change resample (A x) = D.disk (Q x) at hx
      rw [hx,hL]
      simp [Q,smul_smul,(cpos _).ne']
  have Qfix {u} (hu : u ∈ circle1) : Q u = u := by
    have hz : h u = 0 := (D.height_zero u (mem_disk.mpr (mem_circle.mp hu).le)).mpr hu
    simp [Q,hz,c]
  let A' : TransverseSliceDisk J := {
    disk := A
    smooth := As
    injOn := Aj
    height_nonneg := D.height_nonneg
    height_zero := D.height_zero
    immersion := fun p hp => (Ar p hp).inj
    boundary := (show EqOn (fun p => (A p).1) (fun p => (D.disk p).1) circle1 from
      fun p hp => congrArg (fun x => (D.disk x).1) (Qfix hp)).image_eq.trans D.boundary
    transverse := D.transverse
  }
  refine ⟨A', fun u hu => ?_⟩
  have hz : h u = 0 := (D.height_zero u (mem_disk.mpr (mem_circle.mp hu).le)).mpr hu
  filter_upwards [hd u hu, hs.continuous.continuousAt.eventually_lt (g := fun _ => b/2)
    continuousAt_const (by rw [hz]; positivity), continuousAt_const.eventually_lt
    (f := fun _ => (0:ℝ)) radius_cont.continuousAt (by rw [mem_circle.mp hu]; norm_num)]
    with x he hx hr
  have ww : w (h x) = 0 := step_zero hb' hx.le
  change h x = 1-radius x at he
  have qdir : Q x = direction x := by
    simp only [Q,c,ww,zero_add,sub_zero,one_div,direction]
    rw [he,sub_sub_cancel]
  exact Prod.ext (congrArg (fun p => (D.disk p).1)
    (qdir.trans (Qfix (direction_mem hr)).symm)) he

end
end Submission.Obl.Piccirillo__existsCollaredSliceDisk
