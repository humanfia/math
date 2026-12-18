import Submission.Lib.CliffordGraph
import Submission.Lib.CliffordStrip

/-! # From scalar angular kernels to signed profile kernels

The change of coordinates replaces the total radius squared by the sum
of squared lengths of the two rotating blocks. The signed convention
of CliffordGraph also negates the height.
-/
open Set Filter CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordStrip
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordAngularCenter (defect)
open Submission.Lib.CliffordPolynomial (embed)
open Submission.Lib.CliffordGraph (Scalar Base turn domain core Shape Trace Equation Spectral)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordAngularProfile

open Submission.Lib
def total (z : Base) : Plane := (z.1 + z.2^2, z.2)
def change (G : Function2) (z : Base) := -G (total z)

variable {G U : Function2} {z : Base}

theorem change_angular (G : Function2) : CliffordGraph.angular (change G) = G := by
  ext z
  delta CliffordGraph.angular
  simp [change, total]

theorem change_domain (G : Function2) (z : Base) : z ∈ domain (change G) ↔ total z ∈ strip G := by
  delta domain strip
  simp only [Set.mem_ofPred_eq,change,abs_neg,h,total,add_sub_cancel_right,and_comm]

theorem change_core (G : Function2) (z : Base) : z ∈ core (change G) ↔ total z ∈ strict G := by
  delta core strict
  simp only [Set.mem_ofPred_eq,change,abs_neg,h,total,add_sub_cancel_right,and_comm]

theorem smooth_total : ContDiff ℝ ∞ total := by
  delta total
  fun_prop

theorem smooth_change (hg : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (change G) :=
  (hg.comp smooth_total).neg

theorem turn_total (z : Base) : total (turn z) = mirror (total z) := by
  simp only [total,turn,mirror,neg_sq]

theorem change_turn (hg : Signed G) (z : Base) : change G (turn z) = -change G z := by
  rw [change, turn_total, change]
  exact congrArg Neg.neg (hg.odd _ _)

theorem change_velocity (hg : ContDiff ℝ ∞ G) (z : Base) (a : ℝ) :
    fderiv ℝ (change G) z (-2*z.2*a,a) = -(a * dt G (total z)) := by
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2)).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have ht : fderiv ℝ total z (-2*z.2*a,a) = a • ((0,1) : Plane) := by
    rw [show fderiv ℝ total z = _ from hd.fderiv]
    simp
  have hh := ((hg.differentiable (by simp) (total z)).hasFDerivAt.comp z
    (smooth_total.differentiable (by simp) z).hasFDerivAt).neg
  rw [show fderiv ℝ (change G) z = _ from hh.fderiv]
  simp only [_root_.neg_apply, ContinuousLinearMap.comp_apply,ht,map_smul]
  rfl

theorem shape (hg : Regular G) : Shape (change G) := by
  refine ⟨smooth_change hg.smooth,change_turn hg.toSigned,?_,?_,?_⟩
  · simpa [total] using (change_velocity hg.smooth (0,0) 1).trans_ne
      (show -(1 * dt G (total (0,0))) ≠ 0 by simpa [total] using hg.tip.ne')
  · intro t ht ht' h
    have hz : total (0,t) ∈ strip G :=
      (change_domain G (0,t)).mp ⟨by rw [h,abs_zero], by simpa using ht⟩
    have hp := positive_height hz.2 (hg.edge _ hz (by simpa [total] using sq_pos_of_ne_zero ht'))
    simp [CliffordStrip.h,total] at hp
  intro z hz hpos he hzero
  have hmem := (change_domain G z).mp hz
  have hp : 0 < (total z).1 := add_pos_of_pos_of_nonneg hpos (sq_nonneg _)
  have hs := mul_pos hpos (hg.edge _ hmem hp)
  have hh : (total z).1 - (total z).2^2 = z.1 := add_sub_cancel_right _ _
  have ht : (total z).2 = z.2 := rfl
  have hw : (G (total z))^2 = z.1^2 := by
    rw [← sq_abs]
    simpa only [change,abs_neg] using congrArg (fun a : ℝ => a^2) he
  rw [change_velocity hg.smooth, change] at hzero
  have heq : z.1 * dt G (total z) + 2 * z.2 * G (total z) = 0 := by linarith
  have hsplit := gram_split (total z).1 (total z).2 (G (total z)) (dt G (total z))
  rw [hh,ht,hw,heq] at hsplit
  rw [ht] at hs
  linarith

theorem equation (hg : ContDiff ℝ ∞ G) (he : ∀ w ∈ strip G, defect 0 G w = 0) :
    Equation (change G) := by
  rw [CliffordGraph.equation_iff_residual (smooth_change hg)]
  intro z hz
  delta CliffordGraph.residual
  rw [change_angular]
  simpa only [change,neg_neg,neg_eq_zero] using! he _ ((change_domain G z).mp hz)


/-- Extend a trace using the signed dependence on three basic invariants.
Only the values on the section matter. -/
theorem extend_trace (hg : Regular G)
    (hb : ∀ V : Profile, Variation V → ∃ B : ℝ × ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ B ∧ (∀ r t q, B (r,-t,-q) = -B (r,t,q)) ∧
      ∀ x : X, dot x x ≤ 1 → V (embed x) = B (dot x x,x 4,CliffordGraph.L x))
    {k : Scalar} (hk : Trace (change G) k) :
    ∃ U : Function2, Signed U ∧ EqOn (change U) k (domain (change G)) := by
  obtain ⟨V,hV,hk⟩ := hk
  obtain ⟨B,hB,ho,hx⟩ := hb V hV
  let U : Function2 := fun w => -B (w.1,w.2,G w)
  refine ⟨U,⟨(hB.comp (contDiff_fst.prodMk (contDiff_snd.prodMk hg.smooth))).neg,?_⟩,?_⟩
  · intro r t
    dsimp only [U]
    rw [hg.odd,ho]
  intro z hz
  let x := (CliffordGraph.chart (change G) z).1
  have hr : dot x x = z.1 + z.2^2 := by
    rw [CliffordGraph.dot_q, show CliffordGraph.q x = z.1 from (CliffordGraph.chart_q hz).1]
    rfl
  have ht : x 4 = z.2 := rfl
  have hq : CliffordGraph.L x = -change G z := (CliffordGraph.chart_q hz).2
  have he : embed x = CliffordGraph.chart (change G) z :=
    Prod.ext rfl (congrArg (fun a : ℝ => 1-a) hr)
  rw [hk z hz,← he,hx x (hr.trans_le hz.2),hr,ht,hq]
  simp only [change,U,total,neg_neg]

theorem perturb_change (G U : Function2) (a : ℝ) :
    change G + a • change U = change (G + a • U) := by
  ext z
  simp only [change,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_neg,neg_add]

theorem transfer_deriv (hg : Regular G) {k : Scalar}
    (hu : EqOn (change U) k (domain (change G))) (hz : z ∈ core (change G)) :
    deriv (fun a : ℝ => CliffordGraph.residual (change G + a • k) z) 0 =
      -deriv (fun a : ℝ => defect 0 (G + a • U) (total z)) 0 := by
  have he : change U =ᶠ[𝓝 z] k := hu.eventuallyEq_of_mem
    (mem_of_superset ((CliffordGraph.core_open (shape hg)).mem_nhds hz) fun _ h =>
      CliffordGraph.core_domain h)
  have hr (a : ℝ) : CliffordGraph.residual (change G + a • k) z =
      -defect 0 (G + a • U) (total z) := by
    have hd : change G + a • k =ᶠ[𝓝 z] change G + a • change U := by
      filter_upwards [he] with x hx
      rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hx]
    rw [CliffordGraph.residual_congr hd,perturb_change]
    delta CliffordGraph.residual
    rw [change_angular]
    simp only [change,neg_neg]
    rfl
  simp_rw [hr]
  exact deriv.neg


theorem smooth_partial {P : ℝ × Plane → ℝ} (hp : ContDiff ℝ ∞ P) (v : Plane) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => fderiv ℝ (fun w => P (p.1,w)) p.2 v) := by
  have h : ∀ p : ℝ × Plane,
      fderiv ℝ (fun w => P (p.1,w)) p.2 v = fderiv ℝ P p (0,v) := by
    intro p
    have he := (hp.differentiable (by simp) p).hasFDerivAt.comp (f := fun x : Plane => (p.1,id x)) p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
    rw [show fderiv ℝ (fun w => P (p.1,w)) p.2 = _ from he.fderiv]
    rfl
  simp_rw [h]
  exact (hp.fderiv_right (by simp)).clm_apply contDiff_const

set_option maxHeartbeats 600000 in
theorem derivative_cont (hg : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ U) :
    Continuous (fun z : Plane => deriv (fun a : ℝ => defect 0 (G + a • U) z) 0) := by
  let P (p : ℝ × Plane) := (G + p.1 • U) p.2
  have hp : ContDiff ℝ ∞ P := (hg.comp contDiff_snd).add
    (contDiff_fst.smul (hu.comp contDiff_snd))
  have hr : ContDiff ℝ ∞ (fun p : ℝ × Plane => dr (G + p.1 • U) p.2) :=
    smooth_partial hp (1,0)
  have ht : ContDiff ℝ ∞ (fun p : ℝ × Plane => dt (G + p.1 • U) p.2) :=
    smooth_partial hp (0,1)
  have hrr : ContDiff ℝ ∞ (fun p : ℝ × Plane => dr (dr (G + p.1 • U)) p.2) :=
    smooth_partial hr (1,0)
  have hrt : ContDiff ℝ ∞ (fun p : ℝ × Plane => dt (dr (G + p.1 • U)) p.2) :=
    smooth_partial hr (0,1)
  have htr : ContDiff ℝ ∞ (fun p : ℝ × Plane => dr (dt (G + p.1 • U)) p.2) :=
    smooth_partial ht (1,0)
  have htt : ContDiff ℝ ∞ (fun p : ℝ × Plane => dt (dt (G + p.1 • U)) p.2) :=
    smooth_partial ht (0,1)
  have hj : ContDiff ℝ ∞ (fun p : ℝ × Plane =>
      (P p,record 0 (jet (G + p.1 • U) p.2) p.2.1 p.2.2)) := by
    refine hp.prodMk ?_
    rw [contDiff_pi]
    intro i
    delta record jet
    fin_cases i
    · exact contDiff_const
    · exact contDiff_fst.comp contDiff_snd
    · exact contDiff_snd.comp contDiff_snd
    · exact hp
    · exact hr
    · exact ht
    · exact hrr
    · exact hrt.add htr
    · exact htt
  let F (p : ℝ × Plane) := defect 0 (G + p.1 • U) p.2
  have hf : ContDiff ℝ 1 F := (contDiff_pi.mp (eval_smooth.comp (hj.of_le (by simp)))) 2
  have he (z : Plane) : deriv (fun a : ℝ => defect 0 (G + a • U) z) 0 =
      fderiv ℝ F (0,z) (1,0) :=
    ((hf.differentiable one_ne_zero (0,z)).hasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => (a,z)) (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 z))).deriv
  simp_rw [he]
  exact ((hf.continuous_fderiv one_ne_zero).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const

theorem solution (hg : Regular G) (he : ∀ w ∈ strip G, defect 0 G w = 0)
    (hker : ∀ U : Function2, Signed U →
      (∀ z ∈ strip G, deriv (fun a : ℝ => defect 0 (G + a • U) z) 0 = 0) →
      ∀ z ∈ strip G, U z = 0)
    (hb : ∀ V : Profile, Variation V → ∃ B : ℝ × ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ B ∧ (∀ r t q, B (r,-t,-q) = -B (r,t,q)) ∧
      ∀ x : X, dot x x ≤ 1 → V (embed x) = B (dot x x,x 4,CliffordGraph.L x)) :
    let H := CliffordGraph.profile (change G)
    Admissible H ∧ Transverse H ∧ Solves 0 H ∧ Nondegenerate H := by
  have ha := shape hg
  have hc := equation hg.smooth he
  apply CliffordGraph.solution ha hc
  rw [CliffordGraph.spectral_iff ha hc]
  intro k hk htest z hz
  obtain ⟨U,hU,hu⟩ := extend_trace hg hb hk
  have hzero (y : Plane) (hy : y ∈ strict G) :
      deriv (fun a : ℝ => defect 0 (G + a • U) y) 0 = 0 := by
    let w : Base := (y.1-y.2^2,y.2)
    have hd : total w = y := Prod.ext (sub_add_cancel _ _) rfl
    have hw := (change_core G w).mpr (hd.symm ▸ hy)
    have h := htest w hw
    rw [transfer_deriv hg hu hw,hd,neg_eq_zero] at h
    exact h
  have htest' (y : Plane) (hy : y ∈ strip G) :
      deriv (fun a : ℝ => defect 0 (G + a • U) y) 0 = 0 := by
    rw [← hg.dense] at hy
    exact closure_minimal (fun x hx => hzero x hx) (isClosed_eq
      (derivative_cont hg.smooth hU.smooth) (continuous_const (y := 0))) hy
  rw [← hu hz,change,hker _ hU htest' _ ((change_domain G z).mp hz),neg_zero]

end Submission.Lib.CliffordAngularProfile
