import Submission.Obl.Clifford__gaussianProfile.Leaves

/-! # Recovering the latitude on the closed triangle -/
open Set Filter
open scoped Topology ContDiff
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (dt dr Function2)
open Submission.Lib.CliffordTriangle.Triangle (Data chart time target time_mono)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStrip (strip Signed)
open Submission.Lib.CliffordAngularProfile (change total change_domain)
open Submission.Lib.CliffordStripDrive
open Submission.Obl.Clifford__gaussianDriveStep (Chart prescribed_iff)
open Submission.Obl.Clifford__gaussianDriveClosed.Sheet (root_jets)
open Submission.Obl.Clifford__stripUniformJets (JB)
open Submission.Obl.Clifford__stripUniformJets.Sol (norm_tri norm_phys)
open Submission.Obl.Clifford__triangleFirstBound
  (quotient quotient_smooth quotient_mul slope slope_mul slope_smooth slope_base atHeight)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Drive.Leaf

variable (s : Leaf) {p : Pair}

theorem scale_mem (hp : p ∈ domain) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    (p.1,a * time s.A p) ∈ strip s.G := by
  obtain ⟨⟨r,q⟩,h⟩ := CliffordTriangle.Triangle.chart_surjective s.matchG.data
    (p.1,a * time s.A p)
  have hr : r = p.1 := congrArg Prod.fst h
  subst r
  have ht : time s.A (p.1,q) = a * time s.A p := congrArg Prod.snd h
  rw [← h,s.matchG.mem]
  let T (x : ℝ) := time s.A (p.1,x)
  have hm : StrictMono T := time_mono s.matchG.data _
  have hz : T 0 = 0 := by simp [T,time]
  have hi : T q ∈ uIcc (T 0) (T p.2) := by
    rw [hz]
    change min 0 (time s.A p) ≤ time s.A (p.1,q) ∧
      time s.A (p.1,q) ≤ max 0 (time s.A p)
    rw [ht]
    rcases le_total 0 (time s.A p) with hv|hv
    · rw [min_eq_left hv,max_eq_right hv]
      exact ⟨mul_nonneg ha.1 hv,mul_le_of_le_one_left hv ha.2⟩
    · rw [min_eq_right hv,max_eq_left hv]
      exact ⟨le_mul_of_le_one_left hv ha.2,mul_nonpos_of_nonneg_of_nonpos ha.1 hv⟩
  have hr := (abs_nonneg _).trans hp.1
  have hq := abs_le.mp hp.1
  refine ⟨abs_le.mpr ⟨hm.le_iff_le.mp ?_,hm.le_iff_le.mp ?_⟩,hp.2⟩
  · exact (le_min (hm.monotone (neg_nonpos.mpr hr)) (hm.monotone hq.1)).trans hi.1
  · exact hi.2.trans (max_le (hm.monotone hr) (hm.monotone hq.2))

def relation (x : Pair × ℝ) := x.2 * quotient s.G (x.1.1,x.1.2*x.2) + x.1.1*x.2^2 - 1

theorem smooth : ContDiff ℝ ∞ s.relation :=
  ((contDiff_snd.mul ((quotient_smooth s.matchG.reg.smooth).comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd)))).add
    (contDiff_fst.fst.mul (contDiff_snd.pow 2))).sub contDiff_const

theorem relation_eq (p : Pair) (u : ℝ) :
    s.relation (p,u) = (u-s.A p) * slope s.A s.G (atHeight p (u-s.A p)) := by
  have hc : Continuous (fun x => (u-s.A x) * slope s.A s.G (atHeight x (u-s.A x))) :=
    (continuous_const.sub s.matchG.data.smooth.continuous).mul
      ((slope_smooth s.matchG.data s.matchG.reg.toSigned).continuous.comp
        (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const.sub s.matchG.data.smooth.continuous))))
  have he (x : Pair) (hx : x.2 ≠ 0) :
      s.relation (x,u) = (u-s.A x) * slope s.A s.G (atHeight x (u-s.A x)) := by
    apply mul_left_cancel₀ hx
    rw [← mul_assoc,slope_mul s.matchG.reg.toSigned s.matchG.eq]
    simp only [Submission.Obl.Clifford__triangleFirstBound.sample,atHeight,
      Submission.Obl.Clifford__triangleFirstBound.level,
      Submission.Obl.Clifford__triangleFirstBound.plane,add_sub_cancel,relation]
    rw [← quotient_mul s.matchG.reg.toSigned]
    ring
  have h := tendsto_const_nhds (x := p.1) (f := 𝓝[≠] p.2) |>.prodMk_nhds nhdsWithin_le_nhds
  by_cases hq : p.2 = 0
  · apply tendsto_nhds_unique_of_eventuallyEq
      ((s.smooth.continuous.comp (continuous_id.prodMk (continuous_const (y := u)))).continuousAt
        |>.tendsto.comp h) (hc.continuousAt.tendsto.comp h)
    filter_upwards [self_mem_nhdsWithin] with q hq'
    exact he (p.1,q) (hq ▸ hq' : q ≠ 0)
  exact he p hq

theorem at_root (p : Pair) :
    s.relation (p,s.A p) = 0 ∧ HasDerivAt (fun y => s.relation (p,y)) (s.speed p) (s.A p) := by
  have h : ContDiff ℝ ∞ (fun y => slope s.A s.G (atHeight p (y-s.A p))) :=
    (slope_smooth s.matchG.data s.matchG.reg.toSigned).comp
      (by unfold atHeight; fun_prop)
  have hh := ((hasDerivAt_id' (s.A p)).sub_const (s.A p)).fun_mul
    (h.differentiable (by simp) (s.A p)).hasDerivAt
  simp_rw [relation_eq]
  simpa [speed,slope_base] using And.intro (show (0:ℝ) = 0 from rfl) hh


variable {ι : Type} {w : ι → Pair} {u : ι → Leaf} {τ : ι → ℝ} {f : Function2}
    (hf : Signed f) (ht : ∀ i, τ i ∈ Icc (0:ℝ) 1)
    (hs : ∀ i, Solves 1 f (τ i) (u i).A)

include hf ht hs

theorem latitude (hw : ∀ i, w i ∈ strip (u i).G) (n : ℕ) :
    JB n w (fun i => (u i).G) := by
  obtain ⟨B,hB⟩ := first
  have he : CliffordGraph.SmoothOdd (change f) :=
    ⟨CliffordAngularProfile.smooth_change hf.smooth,CliffordAngularProfile.change_turn hf⟩
  obtain ⟨C,_,hC⟩ := Tilt.bounded he (show (0:ℝ)<1/10^24 by norm_num) B n
  let back (p : Pair) := (p.1-p.2^2,p.2)
  have hb : JB n w (fun _ => back) :=
    (JB.ident n ⟨1, fun i => norm_phys (hw i)⟩).post (u := back) (by unfold back; fun_prop)
  have hd (i : ι) := (prescribed_iff (u i).matchG.reg.smooth).mpr
    ((u i).matchG.prescribed (hs i))
  have hg : JB n (fun i => back (w i)) (fun i => change (u i).G) := by
    refine ⟨fun i => (u i).signed.1.contDiffAt,fun j hj => ⟨C,fun i => ?_⟩⟩
    apply hC _ (ht i) _ (u i).signed (hd i) (u i).guard (hB _) _ _ j hj
    rw [change_domain,show total (back (w i)) = w i by simp [total,back]]
    exact hw i
  refine ((hb.thenJ hg).post (u := Neg.neg) (by fun_prop)).congr ?_
  intro i
  apply Eventually.of_forall
  intro y
  simp [change,total,back]

theorem controlled (hw : ∀ i, w i ∈ domain) (n : ℕ) :
    JB n w (fun i => (u i).A) := by
  let P (i : ι) := (w i,(u i).A (w i))
  have hp : ∃ M : ℝ, ∀ i, ‖P i‖ ≤ M := by
    refine ⟨10^10,fun i => ?_⟩
    rw [Prod.norm_def]
    exact max_le ((norm_tri (hw i)).trans (by norm_num)) ((u i).range.cap _ (hw i)).1
  have hq : JB n (fun i => chart (u i).A (w i)) (fun i => quotient (u i).G) := by
    have hh := latitude (u := fun i : ι × Icc (0:ℝ) 1 => u i.1)
      (w := fun i => ((w i.1).1, i.2.val * time (u i.1).A (w i.1)))
      hf (fun i => ht i.1) (fun i => hs i.1)
      (fun i => (u i.1).scale_mem (hw i.1) _ i.2.property) (n+1)
    exact Submission.Obl.Clifford__stripUniformJets.Divide.divide
      (fun i => quotient_smooth (u i).matchG.reg.smooth)
      (fun i _ => quotient_mul (u i).matchG.reg.toSigned _ _)
      (fun i => norm_phys (((u i).matchG.mem _).mpr (hw i))) hh
  have hx := JB.ident n hp
  have hy := (hx.post (u := fun z : Pair × ℝ => (z.1.1,z.1.2*z.2)) (by fun_prop)).thenJ hq
  refine root_jets (u := fun i => (u i).A) (H := fun i => (u i).relation)
    (fun i => (u i).matchG.data.smooth) (fun i => (u i).smooth)
    (fun i p => ((u i).at_root p).1) (by norm_num : (0:ℝ) < 1/10^10)
    (fun i => ⟨_,((u i).speed_bounds (hw i)).1,((u i).at_root _).2⟩) ?_ hp
  exact (hx.pair hy).post (u := fun z : (Pair × ℝ) × ℝ =>
    z.1.2*z.2 + z.1.1.1*z.1.2^2 - 1) (by fun_prop)

open Submission.Obl.Clifford__stripCompactness (Ext Ext_bound)

theorem extensions (n : ℕ) : ∃ C : ℝ, ∀ i x, ‖iteratedFDeriv ℝ n (Ext (u i).A) x‖ ≤ C := by
  have hb := controlled (u := fun a : ι × domain => u a.1) (w := fun a => a.2.val)
    hf (fun a => ht a.1) (fun a => hs a.1) (fun a => a.2.property) n
  obtain ⟨B,_,hB⟩ := hb.together
  obtain ⟨C,_,hC⟩ := Ext_bound n
  exact ⟨C*B,fun i => hC _ (u i).matchG.data.smooth B
    (fun j hj p hp => hB j hj (i,⟨p,hp⟩)) n le_rfl⟩

end Submission.Obl.Clifford__gaussianProfile.Drive.Leaf
