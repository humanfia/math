import Submission.Lib.CliffordStripSpeed
import Submission.Lib.CliffordWindowChart
import Submission.Lib.CliffordElliptic.Quasi

/-! # Transport a reference with slack from the Gaussian equation to positive scales -/
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordStripTrials (Margins domain)
open Submission.Lib.CliffordProfile (scale scale_pos)
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripSpeed
open Submission.Lib.CliffordStripModel
open Submission.Lib.CliffordWindowChart (LocalChart compact)
open Submission.Lib.CliffordTriangle.Triangle (chart inverse_chart)
open Submission.Lib.CliffordElliptic (partial_smooth)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStripSeed

def raw (A : Function2) (x : ℝ × Pair) :=
  scalar x.1 A x.2 / (Real.sqrt (speedSq x.1 A x.2))^3

def mirror : Pair →L[ℝ] Pair :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

private def flip (a : Coeff) : Coeff := ⟨-a.r,a.t,a.Q⟩
private def reverse (u : Triple) : Triple := (u.1,-u.2.1,-u.2.2)
private def turn (b : Curv) : Curv := ⟨-b.rr,b.rq,-b.qq⟩

private theorem ax_flip (a : Coeff) (x : Triple) :
    (flip a).ax (reverse x) = -a.ax x := by
  simp only [flip,reverse,Coeff.ax]
  ring

private theorem pair_flip (a b : Coeff) (x : Triple) :
    (flip a).pair (flip b) (reverse x) = a.pair b x := by
  simp only [Coeff.pair,Coeff.ax,flip,reverse]
  ring

private theorem diff_flip (a : Coeff) (x : Triple) :
    (flip a).diff (reverse x) = -a.diff x := by
  simp only [flip,reverse,Coeff.diff]
  ring

private theorem op_flip (l : ℝ) (x : Triple) (n p : Coeff) (B : Curv) :
    op l (reverse x) (flip n) (flip p) (turn B) = -op l x n p B := by
  have r : (reverse x).1 = x.1 := rfl
  have rq : (reverse x).2.2 = -x.2.2 := rfl
  have he : (flip n).shift (bias l x.1 * -n.ax x) = flip (n.shift (bias l x.1 * n.ax x)) := by
    simp only [Coeff.shift,flip,Coeff.mk.injEq]
    simp only [and_true]
    ring
  have hv (v : Coeff) :
      alongV (flip n) (flip p) (turn B) (reverse x) (flip v) = -alongV n p B x v := by
    simp only [alongV,pair_flip,ax_flip,diff_flip]
    simp only [flip,turn,Curv.val]
    ring
  have hx : alongX (flip n) (flip p) (turn B) (reverse x) = -alongX n p B x := by
    simp only [alongX,ax_flip,r,rq]
    simp only [flip,turn,Curv.val]
    ring
  have ht : lap (flip n) (flip p) (turn B) (reverse x) = -lap n p B x := by
    simp only [lap,ax_flip,pair_flip,r]
    simp only [flip,turn]
    ring
  simp only [op,pair_flip,ax_flip,r,he,hv,hx,ht,action]
  ring

private theorem dir_parity {F : Function2} (hf : ContDiff ℝ ∞ F) (c : ℝ)
    (he : ∀ x, F (mirror x) = c * F x) (x : Pair) :
    dr F (mirror x) = c * dr F x ∧ dt F (mirror x) = -(c * dt F x) := by
  have H := ((hf.differentiable (by simp) (mirror x)).hasFDerivAt).comp x
    mirror.hasFDerivAt
  have ea : F ∘ mirror = fun x => c * F x := funext he
  rw [ea] at H
  have hd := H.unique (((hf.differentiable (by simp) x).hasFDerivAt).const_mul c)
  have h₁ : mirror (1,0) = (1,0) := by ext <;> simp [mirror]
  have h₂ : mirror (0,1) = -(0,1) := by ext <;> simp [mirror]
  constructor
  · simpa [dr,h₁] using DFunLike.congr_fun hd (1,0)
  · have hh : fderiv ℝ F (mirror x) (mirror (0,1)) = c * dt F x := DFunLike.congr_fun hd (0,1)
    rw [h₂,map_neg,neg_eq_iff_eq_neg] at hh
    exact hh

private theorem odd_jet {F : Function2} (hf : ContDiff ℝ ∞ F)
    (he : ∀ x, F (mirror x) = -F x) (x : Pair) :
    dr F (mirror x) = -dr F x ∧ dt F (mirror x) = dt F x ∧
    dr (dr F) (mirror x) = -dr (dr F) x ∧ dt (dr F) (mirror x) = dt (dr F) x ∧
    dr (dt F) (mirror x) = dr (dt F) x ∧ dt (dt F) (mirror x) = -dt (dt F) x := by
  have h := dir_parity hf (-1) (by simpa only [neg_one_mul] using he)
  simp only [neg_one_mul,neg_neg] at h
  have hr : ContDiff ℝ ∞ (dr F) := (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have ht : ContDiff ℝ ∞ (dt F) := (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have r := dir_parity hr (-1) (fun y => by simpa using (h y).1) x
  have t := dir_parity ht 1 (fun y => by simpa using (h y).2) x
  simp only [neg_one_mul,one_mul,neg_neg] at r t
  exact ⟨(h x).1,(h x).2,r.1,r.2,t⟩

theorem raw_odd {A : Function2} (ha : Amplitude A) (l : ℝ) (p : Pair) :
    raw A (l,mirror p) = -raw A (l,p) := by
  have he : A (mirror p) = A p := ha.2 p.1 p.2
  have a : ContDiff ℝ ∞ (T A) := contDiff_snd.mul ha.1
  have b : ContDiff ℝ ∞ (D A) :=
    contDiff_snd.mul (contDiff_const.sub (contDiff_fst.mul (ha.1.pow 2)))
  have t : ∀ x, T A (mirror x) = -T A x := fun x => by
    change -x.2 * A (x.1,-x.2) = -(x.2 * A (x.1,x.2))
    rw [ha.2,neg_mul]
  have d : ∀ x, D A (mirror x) = -D A x := fun x => by
    change -x.2 * (1-x.1*A (x.1,-x.2)^2) = -(x.2 * (1-x.1*A (x.1,x.2)^2))
    rw [ha.2,neg_mul]
  have hx : data A (mirror p) = reverse (data A p) := by simp only [data,reverse,t,d]; rfl
  have pr : project A (mirror p) = flip (project A p) := by
    simp only [project,he,show (mirror p).1 = p.1 from rfl,show (mirror p).2 = -p.2 from rfl,
      flip,neg_mul,neg_div]
  obtain ⟨hr,ht,rr,rt,tr,tt⟩ := odd_jet a t p
  obtain ⟨_,_,dr',dt',tr',tt'⟩ := odd_jet b d p
  have hn : normal A (mirror p) = flip (normal A p) := by
    simp only [normal,hr,ht,pr,flip,Coeff.mk.injEq]
    simp; ring
  have hc : curv A (mirror p) = turn (curv A p) := by
    simp only [curv,hn,flip,turn,add_apply,smul_apply,smul_eq_mul,Scalar.hess a,Scalar.hess b]
    delta dr dt at rr rt tr tt dr' dt' tr' tt'
    rw [rr,rt,tr,tt,dr',dt',tr',tt']
    simp only [Curv.mk.injEq]
    exact ⟨by ring,trivial,by ring⟩
  simp only [raw,speedSq,scalar,hx,hn,hc,pr,op_flip,ax_flip,pair_flip,neg_sq,neg_div]
  rfl

set_option maxHeartbeats 2500000 in
private theorem raw_smooth {A : ℝ × ℝ → ℝ} (ha : Amplitude A) {x : ℝ × ℝ × ℝ}
    (hr : 0 < 1+x.2.1*A x.2^2) :
    ContinuousAt (fun z : ℝ × ℝ × ℝ => speedSq z.1 A z.2) x ∧
    (0 < speedSq x.1 A x.2 →
    ContDiffAt ℝ ∞ (raw A) x) := by
  have a : ContDiff ℝ ∞ (T A) := contDiff_snd.mul ha.1
  have b : ContDiff ℝ ∞ (D A) :=
    contDiff_snd.mul (contDiff_const.sub (contDiff_fst.mul (ha.1.pow 2)))
  have t : ContDiff ℝ ∞ (dr (T A)) := (a.fderiv_right (by simp)).clm_apply contDiff_const
  have v : ContDiff ℝ ∞ (dt (T A)) := (a.fderiv_right (by simp)).clm_apply contDiff_const
  have ht : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (T A))) :=
    (a.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  have hd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (D A))) :=
    (b.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  have h := ha.1
  have jp : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => (project A y.2).r) x ∧
      ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => (project A y.2).t) x ∧
      ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => (project A y.2).Q) x := by
    simp only [project]
    exact ⟨by fun_prop (disch := exact hr.ne'),by fun_prop (disch := exact hr.ne'),
      by fun_prop (disch := exact hr.ne')⟩
  obtain ⟨pr,pt,pq⟩ := jp
  have jn : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => (normal A y.2).r) x ∧
      ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => (normal A y.2).t) x ∧
      ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => (normal A y.2).Q) x := by
    simp only [normal]
    exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  obtain ⟨nr,nt,nq⟩ := jn
  have hs : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => speedSq y.1 A y.2) x := by
    simp only [speedSq,Coeff.pair,Coeff.ax,bias,data]
    fun_prop
  have hu : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => scalar y.1 A y.2) x := by
    simp only [scalar,op,action,lap,alongX,alongV,Curv.val,curv,Coeff.diff,Coeff.pair,Coeff.ax,
      Coeff.shift,data,extra,drift,bias,add_apply,smul_apply,smul_eq_mul]
    fun_prop
  refine ⟨hs.continuousAt,fun hv => ?_⟩
  exact hu.div ((hs.sqrt hv.ne').pow 3) (pow_ne_zero _ (Real.sqrt_pos.mpr hv).ne')

open scoped Manifold in
private theorem extend_raw {A : Function2} (ha : Amplitude A) (hm : Margins (1/100) A) :
    ∃ g : ℝ × Pair → ℝ, ContDiff ℝ ∞ g ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ domain, g (t,p) = raw A (t,p) := by
  let K := Icc (0:ℝ) 1 ×ˢ domain
  let U := interior {z | ContDiffAt ℝ ∞ (raw A) z}
  have hK : IsCompact K := isCompact_Icc.prod compact
  have hu : K ⊆ U := by
    intro x hx
    have hr : 0 ≤ x.2.1 := (abs_nonneg _).trans hx.2.1
    have hr' : 0 < 1+x.2.1*A x.2^2 := by positivity
    have hv := speedSq_pos hx.1.1 (by norm_num) ha.1 hm hx.2
    have h1 : Continuous (fun z : ℝ × Pair => 1+z.2.1 * A z.2^2) :=
      continuous_const.add (continuous_snd.fst.mul ((ha.1.continuous.comp continuous_snd).pow 2))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h1.continuousAt.eventually (lt_mem_nhds hr'),
      (raw_smooth ha hr').1.eventually (lt_mem_nhds hv)] with y hy hy'
    exact (raw_smooth ha hy).2 hy'
  obtain ⟨b,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ × Pair)
    (n := ⊤) (show IsOpen U from isOpen_interior).isClosed_compl
      hK.isClosed (disjoint_right.mpr fun _ hp hx => hx (hu hp))
  refine ⟨fun x => b x * raw A x,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact (contMDiff_iff_contDiff.mp b.contMDiff).contDiffAt.mul (interior_subset hx)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [h0.filter_mono (nhds_le_nhdsSet (show x ∈ Uᶜ from hx))] with y hy
    rw [hy,zero_mul]
  · intro t ht p hp
    simp only [h1.self_of_nhdsSet (t,p) ⟨ht,hp⟩,one_mul]

private theorem recover {A : Function2} (ha : Amplitude A) (hm : Margins (1/100) A) :
    ∃ Y : Pair → Pair, ContDiff ℝ ∞ Y ∧ ∀ p ∈ domain, Y (chart A p) = p := by
  have h : LocalChart A :=
    ⟨fun _ _ => Eventually.of_forall (fun _ => ha.1.contDiffAt),ha.2,
      fun p hp => lt_of_lt_of_le (by norm_num) (hm.slope p hp)⟩
  obtain ⟨B,hb,he⟩ := h.extend (fun r q hq hr =>
    lt_of_le_of_lt (hm.upper (r,q) ⟨hq,hr⟩) (by norm_num))
  obtain ⟨Y,hy,hy'⟩ := inverse_chart hb
  refine ⟨Y,hy,fun p hp => ?_⟩
  simpa only [chart,Submission.Lib.CliffordTriangle.Triangle.time,(he p hp).self_of_nhds] using hy' p

/-- A single smooth Gaussian trial with slack in the prescribed curvature. -/
structure Seed (a f : Function2) : Prop where
  amplitude : Amplitude a
  smooth : ContDiff ℝ ∞ f
  odd : ∀ r y, f (r,-y) = -f (r,y)
  small : ∀ j : ℕ, j ≤ 8 → ∀ p, ‖p‖ ≤ 2 → ‖iteratedFDeriv ℝ j f p‖ < (100000:ℝ)^j/(10:ℝ)^20
  start : ∀ p ∈ domain, raw a (0,p) = f (chart a p)
  room : ∀ A, Amplitude A → Near a A 1 → Margins (1/100) A ∧ Bound A (10^9)

variable {a f : Function2}

theorem Seed.family (h : Seed a f) :
    ∃ F : ℝ × Pair → ℝ, ContDiff ℝ ∞ F ∧ (∀ l r q, F (l,r,-q) = -F (l,r,q)) ∧
      (∀ p, F (0,p) = f p) ∧ ∀ l ∈ Icc (0:ℝ) 1, ∀ p ∈ domain,
      F (l,chart a p) = raw a (l,p) := by
  have hm := (h.room a h.amplitude (fun j _ p _ => by
    simp only [sub_self,norm_zero,allowance]; positivity)).1
  obtain ⟨g,hg,hg'⟩ := extend_raw h.amplitude hm
  obtain ⟨Y,hy,hy'⟩ := recover h.amplitude hm
  let u (x : ℝ × Pair) := g (x.1,Y x.2) - g (0,Y x.2)
  have hs := hy.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ))
  have hu : ContDiff ℝ ∞ u := (hg.comp (contDiff_fst.prodMk hs)).sub
    (hg.comp (contDiff_const.prodMk hs))
  let F (x : ℝ × Pair) := f x.2 + (u x - u (x.1,mirror x.2))/2
  refine ⟨F, (h.smooth.comp contDiff_snd).add ((hu.sub
    (hu.comp (contDiff_fst.prodMk (mirror.contDiff.comp contDiff_snd)))).div_const _),?_,?_,?_⟩
  · intro l r q
    change f (r,-q) + (u (l,r,-q) - u (l,r,-(-q)))/2 =
      -(f (r,q) + (u (l,r,q) - u (l,r,-q))/2)
    rw [h.odd,neg_neg]
    ring
  · intro p
    simp [F,u]
  · intro l hl p hp
    have hr : mirror p ∈ domain := ⟨by change |-p.2| ≤ p.1; rw [abs_neg]; exact hp.1,hp.2⟩
    have hq : mirror (chart a p) = chart a (mirror p) := by
      change (p.1,-(p.2*a (p.1,p.2))) = (p.1,-p.2*a (p.1,-p.2))
      rw [h.amplitude.2,neg_mul]
    dsimp only [F,u]
    rw [hq,hy' p hp,hy' _ hr,hg' l hl _ hp,hg' l hl _ hr,
      hg' 0 ⟨le_rfl,zero_le_one⟩ _ hp,hg' 0 ⟨le_rfl,zero_le_one⟩ _ hr,
      raw_odd h.amplitude,raw_odd h.amplitude,h.start _ hp]
    ring

set_option maxHeartbeats 800000 in
private theorem small_family {F : ℝ × Pair → ℝ} (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ p, F (0,p) = f p) (h : Seed a f) :
    ∀ᶠ l in 𝓝 (0:ℝ), ∀ j : ℕ, j ≤ 8 → ∀ p, ‖p‖ ≤ 2 →
      ‖iteratedFDeriv ℝ j (fun y => F (l,y)) p‖ ≤ (100000:ℝ)^j/(10:ℝ)^20 := by
  apply (finite_Iic (8:ℕ)).eventually_all.mpr
  intro j hj
  let K := Metric.closedBall (0:Pair) 2
  let U := {x : ℝ × Pair | ‖iteratedFDeriv ℝ j (fun y => F (x.1,y)) x.2‖ < (100000:ℝ)^j/(10:ℝ)^20}
  have hu : IsOpen U := isOpen_lt (f := fun x : ℝ × Pair => ‖iteratedFDeriv ℝ j (fun y => F (x.1,y)) x.2‖)
    (continuous_iff_continuousAt.mpr fun x =>
      (partial_smooth (hF.contDiffAt (x := x)) j).continuousAt.norm) continuous_const
  have hx : ({0} : Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨l,p⟩ ⟨hl,hp⟩
    obtain rfl : l = 0 := hl
    change ‖iteratedFDeriv ℝ j (fun y => F (0,y)) p‖ < _
    rw [funext h0]
    exact h.small j hj _ (by simpa [K,Metric.mem_closedBall] using hp)
  obtain ⟨V,W,hv,_,hv',hw,hs⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) hu hx
  filter_upwards [hv.mem_nhds (hv' (mem_singleton _))] with l hl p hp
  have hx : (l,p) ∈ U := hs ⟨hl,hw (by simpa [Metric.mem_closedBall] using hp)⟩
  exact le_of_lt hx

/-- It suffices to check the strict derivative bounds for one Gaussian prescription. -/
theorem Seed.eventually (h : Seed a f) :
    ∀ᶠ k : ℕ in atTop, ∃ g, Reference k a g := by
  obtain ⟨F,hF,hodd,h0,he⟩ := h.family
  have ht : Tendsto scale atTop (𝓝 0) := by
    delta scale
    exact (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  filter_upwards [ht.eventually (small_family hF h0 h),eventually_ge_atTop 2,
    ht.eventually (gt_mem_nhds zero_lt_one)] with k hk hk' hl
  refine ⟨fun p => F (scale k,p),h.amplitude,hF.comp (contDiff_const.prodMk contDiff_id),
    hodd (scale k),hk,?_,h.room⟩
  intro p hp
  have hm := (h.room a h.amplitude (fun j _ p _ => by
    simp only [sub_self,norm_zero,allowance]; positivity)).1
  have hv := speedSq_pos (scale_pos hk').le (by norm_num) h.amplitude.1 hm hp
  change scalar (scale k) a p - 1 * F (scale k,chart a p) *
    (Real.sqrt (speedSq (scale k) a p))^3 = 0
  rw [he (scale k) ⟨(scale_pos hk').le,le_of_lt hl⟩ p hp,raw,one_mul,
    div_mul_cancel₀ _ (pow_ne_zero 3 (Real.sqrt_pos.mpr hv).ne'),sub_self]

end Submission.Lib.CliffordStripSeed
