import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar

namespace Submission.Obl.Piccirillo__existsCollaredSliceDisk

open Submission.Lib.KnotTrace LeanEval.KnotTheory Set Function Filter
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped Topology ContDiff

noncomputable section

private theorem extend_smooth_disk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {V : Set Plane} (hV : IsOpen V) (hd : disk2 ⊆ V)
    (hs : ∀ x ∈ V, ContDiffAt ℝ ∞ f x) :
    ∃ g : Plane → E, ContDiff ℝ ∞ g ∧ ∀ p ∈ disk2, g =ᶠ[𝓝 p] f := by
  obtain ⟨w,hw,-,hzero,hone⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    hV.isClosed_compl Submission.Lib.SliceHandle.disk2_compact.isClosed
    (disjoint_compl_left_iff_subset.mpr hd)
  let χ := step (1/4) (3/4) ∘ w
  have hc : ContDiff ℝ ∞ χ := (step_smooth _ _).comp hw
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.mpr fun x => ?_, fun p hp => ?_⟩
  · by_cases hx : x ∈ V
    · exact hc.contDiffAt.smul (hs x hx)
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [hw.continuous.continuousAt.eventually_lt (g := fun _ => 1/4)
        continuousAt_const (by rw [(hzero x).mp hx]; norm_num)] with y hy
      simp only [χ, comp_apply, zero_smul, step_zero (by norm_num : (1:ℝ)/4 < 3/4) hy.le]
  · filter_upwards [continuousAt_const.eventually_lt (f := fun _ => (3:ℝ)/4)
      hw.continuous.continuousAt (by rw [(hone p).mp hp]; norm_num)] with y hy
    simp only [χ, comp_apply, one_smul, step_one (by norm_num : (1:ℝ)/4 < 3/4) hy.le]

theorem transverse_of_radial_height {h : Plane → ℝ} {u : Plane} (hu : u ∈ circle1)
    (germ : h =ᶠ[𝓝 u] fun x => 1-radius x) : fderiv ℝ h u u < 0 := by
  have ru := mem_circle.mp hu
  have hu' : 0 < radius u := by rw [ru]; norm_num
  have hs : ContDiffAt ℝ ∞ h u := (contDiffAt_const.sub (radius_smooth hu')).congr_of_eventuallyEq germ
  have d : HasDerivAt (fun r : ℝ => r • u) u 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const u
  have eq : (fun r : ℝ => h (r • u)) =ᶠ[𝓝 1] fun r => 1-r := by
    have ht : Tendsto (fun r : ℝ => r • u) (𝓝 1) (𝓝 u) := by simpa using d.continuousAt.tendsto
    filter_upwards [germ.comp_tendsto ht, Ioi_mem_nhds (by norm_num : (0:ℝ)<1)] with r hr hr'
    simpa [radius_smul, ru, abs_of_pos (show 0 < r from hr')] using hr
  have e := eq.deriv_eq
  have dH : HasFDerivAt h (fderiv ℝ h u) ((1:ℝ) • u) := by simpa using (hs.differentiableAt (by simp)).hasFDerivAt
  have dh := dH.comp_hasDerivAt 1 d
  rw [show deriv (fun r : ℝ => h (r • u)) 1 = _ from dh.deriv,
    show deriv (fun r : ℝ => 1-r) 1 = -1 from ((hasDerivAt_id (1:ℝ)).const_sub 1).deriv] at e
  linarith

/-- Change the source radius along each ray, keeping its endpoints, so that
the height of the disk becomes exactly one minus the radius in a collar. -/
private theorem height_coordinates {h : Plane → ℝ} (hs : ContDiff ℝ ∞ h)
    (hb : ∀ u ∈ circle1, h u = 0) (ht : ∀ u ∈ circle1, fderiv ℝ h u u < 0) :
    ∃ g : Plane → Plane, ContDiff ℝ ∞ g ∧ InjOn g disk2 ∧ MapsTo g disk2 disk2 ∧
      (∀ p ∈ disk2, RegularAt g p) ∧ EqOn g id circle1 ∧
      ∀ u ∈ circle1, h ∘ g =ᶠ[𝓝 u] fun p => 1-radius p := by
  have ev : ∀ᶠ r : ℝ in 𝓝 1, ∀ u ∈ circle1,
      fderiv ℝ h (r • u) u < 0 ∧ h (r • u) < 1/4 := by
    apply circle_compact.eventually_forall_of_forall_eventually
    intro u hu
    have cs : Continuous (fun z : ℝ × Plane => z.1 • z.2) := continuous_fst.smul continuous_snd
    have cd := ((hs.continuous_fderiv (by simp)).comp cs).clm_apply continuous_snd
    exact (cd.continuousAt.eventually_lt continuousAt_const (by simpa using ht u hu)).and
      ((hs.continuous.comp cs).continuousAt.eventually_lt continuousAt_const (by simp [hb u hu]))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ev
  let δ := min ε 1 / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1/4 := by dsimp [δ]; gcongr; exact min_le_right _ _
  have hδε : δ < ε := by dsimp [δ]; linarith [min_le_left ε 1]
  let a := 1 - δ
  let b := 1 - δ/2
  let B := 1 + δ
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a,b]; linarith
  have hb₁ : b < 1 := by dsimp [b]; linarith
  have hB : 1 < B := by dsimp [B]; linarith
  let w := step a b
  let R (u : Plane) (r : ℝ) := (1-w r)*(r/2) + w r*(1-h (r • u))
  have Rsm (u : Plane) : ContDiff ℝ ∞ (R u) := by
    dsimp [R,w,step]
    fun_prop
  have Rinner (u : Plane) {r : ℝ} (hr : r ≤ a) : R u r = r/2 := by simp [R,w,step_zero hab hr]
  have Router (u : Plane) {r : ℝ} (hr : b ≤ r) : R u r = 1 - h (r • u) := by simp [R,w,step_one hab hr]
  have Rzero (u : Plane) : R u 0 = 0 := by simp [Rinner u ha.le]
  have Rone {u : Plane} (hu : u ∈ circle1) : R u 1 = 1 := by simp [Router u hb₁.le, hb u hu]
  have Rposder {u : Plane} (hu : u ∈ circle1) {r : ℝ} (hr : r < B) : 0 < deriv (R u) r := by
    by_cases hra : r < a
    · have eq : R u =ᶠ[𝓝 r] fun t => t/2 := (gt_mem_nhds hra).mono fun _ ht => Rinner u ht.le
      rw [eq.deriv_eq, show deriv (fun t : ℝ => t/2) r = 1/2 from ((hasDerivAt_id r).div_const 2).deriv]
      norm_num
    have near : r ∈ Metric.ball 1 ε := by
      change |r - 1| < ε
      rw [abs_lt]
      dsimp [a,B] at hra hr
      constructor <;> linarith
    obtain ⟨hdh,hheight⟩ := he near u hu
    have dw : HasDerivAt w (deriv w r) r := ((step_smooth a b).differentiable (by simp) r).hasDerivAt
    have dd : HasDerivAt (fun t : ℝ => h (t • u)) (fderiv ℝ h (r • u) u) r :=
      (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (by simpa using (hasDerivAt_id r).smul_const u)
    have eq := (((dw.const_sub 1).mul ((hasDerivAt_id r).div_const 2)).add
      (dw.mul (dd.const_sub 1))).deriv
    change deriv (R u) r = _ at eq
    rw [eq]
    have hw := step_range a b r
    have dpos : 0 ≤ deriv w r := (step_mono hab).deriv_nonneg
    have hgap : 0 < 1 - h (r • u) - r/2 := by dsimp [B] at hr; linarith
    have h1 : 0 < (1 - w r) * (1/2) + w r * (- fderiv ℝ h (r • u) u) := by
      by_cases hw0 : w r = 0
      · norm_num [hw0]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw.2) (by norm_num))
          (mul_pos (lt_of_le_of_ne hw.1 (Ne.symm hw0)) (neg_pos.mpr hdh))
    dsimp only [id_eq]
    nlinarith only [h1, mul_nonneg dpos hgap.le]
  have Rmono {u : Plane} (hu : u ∈ circle1) : StrictMonoOn (R u) (Ico 0 B) :=
    strictMonoOn_of_deriv_pos (convex_Ico ..) (Rsm u).continuous.continuousOn
      fun _ hr => Rposder hu (interior_subset hr).2
  have Rpos {u : Plane} (hu : u ∈ circle1) {r : ℝ} (hr : 0 < r) (hrB : r < B) : 0 < R u r := by
    simpa only [Rzero] using Rmono hu (show 0 ∈ Ico 0 B from ⟨le_rfl, by linarith⟩) ⟨hr.le,hrB⟩ hr
  let F (p : Plane) := R (direction p) (radius p) • direction p
  have Finner {p} (hp : radius p ≤ a) : F p = (1/2 : ℝ) • p := by
    dsimp only [F]
    rw [Rinner _ hp, div_eq_inv_mul, ← smul_smul, smul_direction]
    norm_num
  have Fpolar {r : ℝ} (hr : 0 < r) (s : ℝ) :
      F (polar (r,s)) = polar (R (unitVec s) r,s) := by
    simp only [F, direction_polar hr, radius_polar hr.le]
    rfl
  let U := {p | radius p < B}
  have hU : IsOpen U := isOpen_lt radius_cont continuous_const
  have dU : disk2 ⊆ U := fun p hp => lt_of_le_of_lt (mem_disk.mp hp) hB
  have RF (p : Plane) : radius (F p) = R (direction p) (radius p) ∨ radius p ≥ B := by
    by_cases h : radius p < B
    · left
      rcases (radius_nonneg p).eq_or_lt with hz | hp
      · rw [← hz, Rzero, show F p = 0 by simp [F, ← hz, Rzero], radius_zero]
      · dsimp only [F]
        rw [radius_smul, mem_circle.mp (direction_mem hp), mul_one,
          abs_of_pos (Rpos (direction_mem hp) hp h)]
    · exact Or.inr (le_of_not_gt h)
  have Fj : InjOn F U := by
    intro p hp q hq e
    have rp := (RF p).resolve_right (not_le.mpr hp)
    have rq := (RF q).resolve_right (not_le.mpr hq)
    have eq := congrArg radius e
    rw [rp,rq] at eq
    have nz (x : Plane) (hx : x ∈ U) : 0 < radius x → 0 < R (direction x) (radius x) :=
      fun hr => Rpos (direction_mem hr) hr hx
    rcases (radius_nonneg p).eq_or_lt with h0 | hpos
    · rw [← h0,Rzero] at eq
      have hq0 : radius q = 0 := le_antisymm (le_of_not_gt fun h => (nz q hq h).ne' eq.symm) (radius_nonneg _)
      rw [radius_eq_zero.mp h0.symm, radius_eq_zero.mp hq0]
    have hqpos : 0 < radius q := by
      by_contra! hn
      rw [le_antisymm hn (radius_nonneg q),Rzero] at eq
      exact (nz p hp hpos).ne' eq
    have dirEq : direction p = direction q := by
      change R (direction p) (radius p) • direction p = R (direction q) (radius q) • direction q at e
      rw [← eq] at e
      exact (smul_right_injective _ (nz p hp hpos).ne') e
    rw [dirEq] at eq
    have rEq := (Rmono (direction_mem hqpos)).injOn ⟨hpos.le,hp⟩ ⟨hqpos.le,hq⟩ eq
    calc p = radius p • direction p := (smul_direction p).symm
         _ = radius q • direction q := by rw [rEq,dirEq]
         _ = q := smul_direction _
  have Fr (p : Plane) (hp : p ∈ U) : RegularAt F p := by
    by_cases hz : p = 0
    · subst p
      have eq : F =ᶠ[𝓝 0] fun x : Plane => (1/2 : ℝ) • x :=
        (radius_cont.continuousAt.eventually_lt continuousAt_const (radius_zero ▸ ha : radius 0 < a)).mono
          fun x hx => Finner hx.le
      apply RegularAt.congr _ eq
      apply regularAt_of_leftInverse (g := fun x : Plane => (2:ℝ) • x) (by fun_prop) (by fun_prop)
      exact Eventually.of_forall fun x => by simp [comp_apply,smul_smul]
    have hr : 0 < radius p := lt_of_le_of_ne (radius_nonneg p) (Ne.symm (mt radius_eq_zero.mp hz))
    let s := angleOf p
    let z : Plane := (radius p,s)
    let K (v : Plane) := R (unitVec v.2) v.1
    have ksm : ContDiff ℝ ∞ K := by
      dsimp [K,R,w,unitVec,step]
      fun_prop
    have kg := triangular_fst (p := z) ksm.contDiffAt
      (Rposder (mem_circle.mpr (radius_unit s)) hp).ne'
    have pos := Rpos (mem_circle.mpr (radius_unit s)) hr hp
    have full : RegularAt (polar ∘ fun v : Plane => (K v,v.2)) z := (polar_reg pos.ne').comp kg
    have eq : F ∘ polar =ᶠ[𝓝 z] polar ∘ (fun v : Plane => (K v,v.2)) :=
      (continuousAt_const.eventually_lt continuous_fst.continuousAt hr).mono fun v hv => Fpolar hv v.2
    have := regular_of_coords (polar_reg (z := z) hr.ne') (full.congr eq)
    exact polar_angle p ▸ this
  obtain ⟨Vopen,Ir⟩ := inverse_chart hU Fj Fr
  let I := invFunOn F U
  have Fcircle {p} (hp : p ∈ circle1) : F p = p := by
    simp [F, direction, mem_circle.mp hp, Rone hp]
  have covers (p : Plane) (hp : p ∈ disk2) : ∃ q ∈ disk2, F q = p := by
    let s := angleOf p
    have hu := mem_circle.mpr (radius_unit s)
    have rr : radius p ∈ Icc (R (unitVec s) 0) (R (unitVec s) 1) := by
      rw [Rzero,Rone hu]
      exact ⟨radius_nonneg _,mem_disk.mp hp⟩
    obtain ⟨r,hr,heq⟩ := intermediate_value_Icc zero_le_one (Rsm _).continuous.continuousOn rr
    refine ⟨polar (r,s), mem_disk.mpr (by rw [radius_polar hr.1]; exact hr.2), ?_⟩
    rcases hr.1.eq_or_lt with hz | hz
    · subst r
      rw [Rzero] at heq
      simp [polar, F, radius_zero, Rzero, direction, radius_eq_zero.mp heq.symm]
    · rw [Fpolar hz,heq]
      exact polar_angle p
  have Vdisk : disk2 ⊆ F '' U := by
    intro p hp
    obtain ⟨q,hq,heq⟩ := covers p hp
    exact ⟨q,dU hq,heq⟩
  obtain ⟨g,gs,ge⟩ := extend_smooth_disk Vopen Vdisk (fun x hx => (Ir x hx).smooth)
  have fix {u : Plane} (hu : u ∈ circle1) : I u = u := by
    simpa only [Fcircle hu] using Fj.leftInvOn_invFunOn (dU (mem_disk.mpr (mem_circle.mp hu).le))
  refine ⟨g,gs, ((invFunOn_injOn_image F U).mono Vdisk).congr
    (fun p hp => (ge p hp).self_of_nhds.symm), ?_, fun p hp => (Ir p (Vdisk hp)).congr (ge p hp),
    fun u hu => (ge u (mem_disk.mpr (mem_circle.mp hu).le)).self_of_nhds.trans (fix hu), ?_⟩
  · intro p hp
    obtain ⟨q,hq,heq⟩ := covers p hp
    rw [(ge p hp).self_of_nhds, ← heq, Fj.leftInvOn_invFunOn (dU hq)]
    exact hq
  · intro u hu
    have hud := mem_disk.mpr (mem_circle.mp hu).le
    have near : ∀ᶠ y in 𝓝 u, b < radius (I y) := by
      apply (continuousAt_const.eventually_lt (radius_cont.continuousAt.comp (Ir u (Vdisk hud)).smooth.continuousAt))
      change b < radius (I u)
      rwa [fix hu,mem_circle.mp hu]
    filter_upwards [ge u hud, near, Vopen.mem_nhds (Vdisk hud)] with y hy hby hyV
    change h (g y) = _
    rw [hy]
    have inv : F (I y) = y := invFunOn_eq hyV
    have yU : I y ∈ U := invFunOn_mem hyV
    have rad := (RF (I y)).resolve_right (not_le.mpr yU)
    rw [inv,Router _ hby.le,smul_direction] at rad
    linarith

theorem disk_with_radial_height {J : Knot} (D : TransverseSliceDisk J) :
    ∃ A : TransverseSliceDisk J, ∀ u ∈ circle1,
      (fun p => (A.disk p).2) =ᶠ[𝓝 u] fun p => 1-radius p := by
  obtain ⟨g,gs,gi,gm,gr,fix,ht⟩ := height_coordinates D.smooth.snd
    (fun u hu => (D.height_zero u (mem_disk.mpr (mem_circle.mp hu).le)).mpr hu) D.transverse
  have circle (p : Plane) (hp : p ∈ disk2) : g p ∈ circle1 ↔ p ∈ circle1 := by
    refine ⟨fun h => ?_, fun h => by rwa [fix h]⟩
    have e : g (g p) = g p := fix h
    rwa [gi (gm hp) hp e] at h
  exact ⟨{
    disk := D.disk ∘ g
    smooth := D.smooth.comp gs
    injOn := D.injOn.comp gi gm
    height_nonneg := fun p hp => D.height_nonneg _ (gm hp)
    height_zero := fun p hp => (D.height_zero _ (gm hp)).trans (circle p hp)
    immersion := fun p hp => ((RegularAt.mk D.smooth.contDiffAt (D.immersion _ (gm hp))).comp (gr p hp)).inj
    boundary := (show EqOn (fun p => (D.disk (g p)).1) (fun p => (D.disk p).1) circle1 from
      fun u hu => congrArg (fun p => (D.disk p).1) (fix hu)).image_eq.trans D.boundary
    transverse := fun u hu => transverse_of_radial_height hu (ht u hu)
    }, ht⟩

end
end Submission.Obl.Piccirillo__existsCollaredSliceDisk
