import Submission.Lib.CliffordWindowChart

/-! # Smooth triangle charts approximating the comparison in the window norm

Regularize the coordinate q/r to q/(r+δ). Introducing t = r/(r+δ)
gives a compact parameter space in which all three window entries are
continuous and vanish on the face r = 0.
-/

open Filter Set
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordWindowChart
open Submission.Lib.CliffordWindowBounds
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordWindowSeed

def factor (r : ℝ) := √(8 / (1+7*r))
def F (p : ℝ × ℝ) := factor p.1 * P (coord p.1) p.2
def trial (δ : ℝ) (p : ℝ × ℝ) := F (p.1,p.2/(p.1+δ))

theorem F_smooth {r z : ℝ} (hr : 0 < 1+7*r) : ContDiffAt ℝ ∞ F (r,z) := by
  have h : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 1+7*p.1) (r,z) := by fun_prop
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => coord p.1) (r,z) :=
    (contDiffAt_const.mul contDiffAt_fst).div h hr.ne'
  exact ((contDiffAt_const.div h hr.ne').sqrt (show (8 : ℝ) / (1+7*r) ≠ 0 by positivity)).mul
    (Submission.Lib.CliffordWindowBounds.smooth.contDiffAt.comp
      (f := fun p : ℝ × ℝ => (coord p.1,p.2)) _ (hc.prodMk contDiffAt_snd))

theorem trial_smooth {δ : ℝ} {p : ℝ × ℝ} (hr : 0 < 1+7*p.1) (hd : 0 < p.1+δ) :
    ContDiffAt ℝ ∞ (trial δ) p :=
  (F_smooth hr).comp (f := fun x : ℝ × ℝ => (x.1,x.2/(x.1+δ))) p
    (contDiffAt_fst.prodMk (contDiffAt_snd.div (contDiffAt_fst.add contDiffAt_const) hd.ne'))

theorem trial_germ {δ : ℝ} (hd : 0 < δ) {p : ℝ × ℝ} (hp : p ∈ domain) :
    ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ (trial δ) y := by
  have hr := (abs_nonneg _).trans hp.1
  have h : Continuous (fun y : ℝ × ℝ => 1+7*y.1) := by fun_prop
  have h' : Continuous (fun y : ℝ × ℝ => y.1+δ) := by fun_prop
  filter_upwards [(h.tendsto p).eventually (lt_mem_nhds (by positivity : 0 < 1+7*p.1)),
    (h'.tendsto p).eventually (lt_mem_nhds (show 0 < p.1+δ by positivity))] with y hy hy'
  exact trial_smooth hy hy'

theorem lower_bounds {δ : ℝ} (hd : 0 < δ) :
    ∀ p ∈ domain, 54 / 100 ≤ trial δ p ∧ 8 / 100 ≤ dt (time (trial δ)) p := by
  rintro ⟨r,q⟩ hp
  have hq : |q| ≤ r := hp.1
  have hr := (abs_nonneg _).trans hq
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr,hp.2⟩
  have h : 0 < r+δ := by positivity
  let z := q/(r+δ)
  have hz : |z| ≤ 1 := by
    unfold z
    rw [abs_div,abs_of_pos h,div_le_iff₀ h]
    linarith
  have ht := height_deriv (trial_germ hd hp).self_of_nhds
  have hg : HasDerivAt (fun t => P (coord r) (t/(r+δ)))
      (deriv (P (coord r)) z * (1/(r+δ))) q := by
    have hdP := ((smooth_at (coord r)).differentiable (by simp) (q/(r+δ))).hasDerivAt
    have hv := hdP.comp q ((hasDerivAt_id' q).div_const (r+δ))
    exact hv
  rw [ht.unique ((hasDerivAt_id' q).mul (hg.const_mul (factor r)))]
  have hb : |z * deriv (P (coord r)) z| ≤ 46 / 100 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans (angular (coord_mem hr') hz)
  have hm : 8 / 100 ≤ P (coord r) z + z * deriv (P (coord r)) z := by
    linarith [(range_P (coord_mem hr') hz).1, (abs_le.mp hb).1]
  have hf : 1 ≤ factor r := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    linarith [hr'.2]
  refine ⟨(range_P (coord_mem hr') hz).1.trans
    (le_mul_of_one_le_left (by linarith [(range_P (coord_mem hr') hz).1]) hf),?_⟩
  refine (hm.trans (le_mul_of_one_le_left (by linarith) hf)).trans_eq ?_
  dsimp only [z,trial,F]
  ring

theorem chart {δ : ℝ} (hd : 0 < δ) : LocalChart (trial δ) := by
  refine ⟨fun _ hp => trial_germ hd hp,?_,?_⟩
  · intro r q
    simp only [trial,F,neg_div,even]
  exact fun p hp => lt_of_lt_of_le (by norm_num) (lower_bounds hd p hp).2

theorem trial_zero {r z : ℝ} (hr : 0 < r) :
    shape (trial 0) =ᶠ[𝓝 (r,z)] center := by
  filter_upwards [continuousAt_fst (p := (r,z)) (Ioi_mem_nhds hr)] with y hy
  have h : 0 < y.1 := hy
  rw [show center y = _ from center_eq y.1 y.2]
  change √y.1 * (factor y.1 * P (coord y.1) (y.1*y.2/(y.1+0))) = _
  rw [add_zero,mul_div_cancel_left₀ _ h.ne',← mul_assoc]
  unfold factor coord
  rw [← Real.sqrt_mul h.le,← mul_div_assoc,mul_comm y.1]

abbrev Triple := ℝ × ℝ × ℝ

def weighted (F : Function2) (r z t : ℝ) : Triple :=
  (√r * F (r,t*z),
    √r * (1-r) * (F (r,t*z) + 2*r*dr F (r,t*z) + 2*t*(1-t)*z*dt F (r,t*z)),
    √r * t * dt F (r,t*z))

def measure (b : Function2) (r z : ℝ) : Triple :=
  (b (r,z),2*r*(1-r)*dr b (r,z),dt b (r,z))

open Submission.Lib.CliffordTriangle.Cylinder (D D_split) in
theorem weighted_eq (G : Function2) {r δ : ℝ} (hr : 0 < r) (hd : 0 ≤ δ) (z : ℝ)
    (hs : ContDiffAt ℝ ∞ (shape (fun p => G (p.1,p.2/(p.1+δ)))) (r,z))
    (hf : DifferentiableAt ℝ G (r,r*z/(r+δ))) :
    measure (shape (fun p => G (p.1,p.2/(p.1+δ)))) r z = weighted G r z (r/(r+δ)) := by
  have hp : 0 < r+δ := by positivity
  let u : Function2 := fun p => G (p.1,p.2/(p.1+δ))
  have hsr : HasDerivAt (fun t => shape u (t,z)) (dr (shape u) (r,z)) r :=
    (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (l := shape u) r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const _ z))
  have hsz : HasDerivAt (fun t => shape u (r,t)) (dt (shape u) (r,z)) z :=
    (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (l := shape u) z
      ((hasDerivAt_const _ r).prodMk (hasDerivAt_id' z))
  have hfr := hf.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t,t*z/(t+δ))) r
    ((hasDerivAt_id' r).prodMk (((hasDerivAt_id' r).mul_const z).fun_div
      ((hasDerivAt_id' r).add_const δ) hp.ne'))
  have hfz := hf.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (r,r*t/(r+δ))) z
    ((hasDerivAt_const _ r).prodMk (((hasDerivAt_id' z).const_mul r).div_const _))
  have er := hsr.unique (((hasDerivAt_id' r).sqrt hr.ne').fun_mul hfr)
  have ez := hsz.unique (hfz.const_mul (√r))
  have deriv_split (v : ℝ × ℝ) : fderiv ℝ G (r,r*z/(r+δ)) v =
      v.1 * dr G (r,r*z/(r+δ)) + v.2 * dt G (r,r*z/(r+δ)) := D_split G v _
  simp only [deriv_split,one_mul,mul_one,zero_mul,zero_add] at er ez
  dsimp only [measure,weighted]
  rw [er,ez,div_mul_eq_mul_div r (r+δ) z]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · dsimp only [shape,u]
    have hr' := Real.sqrt_pos.mpr hr
    have hrew : 1/(2*√r) = √r/(2*r) := by
      field_simp
      nlinarith [Real.sq_sqrt hr.le]
    rw [hrew]
    field_simp
    ring
  · dsimp only
    ring

def first := weighted F

theorem trial_measure {r δ : ℝ} (hr : 0 < r) (hd : 0 ≤ δ) (z : ℝ) :
    measure (shape (trial δ)) r z = first r z (r/(r+δ)) := by
  have hp : 0 < r+δ := by positivity
  have hf := (F_smooth (r := r) (z := r*z/(r+δ))
    (by positivity)).differentiableAt (by simp)
  have hti : ContDiffAt ℝ ∞ (trial δ) (r,r*z) := trial_smooth (by dsimp; positivity) hp
  have hs : ContDiffAt ℝ ∞ (shape (trial δ)) (r,z) :=
    (contDiffAt_fst.sqrt hr.ne').mul
      (hti.comp (f := fun p : ℝ × ℝ => (p.1,p.1*p.2)) (r,z) (contDiffAt_fst.prodMk
          (contDiffAt_fst.mul contDiffAt_snd)))
  exact weighted_eq F hr hd z hs hf

theorem center_measure {r : ℝ} (hr : 0 < r) (z : ℝ) :
    measure center r z = first r z 1 := by
  have eq := trial_measure hr (le_refl (0 : ℝ)) z
  rw [add_zero,div_self hr.ne'] at eq
  have h := trial_zero (z := z) hr
  delta measure dr dt at eq ⊢
  rw [← h.self_of_nhds,← h.fderiv_eq]
  exact eq

theorem weighted_cont {r z t : ℝ} {G : Function2} (hf : ContDiffAt ℝ ∞ G (r,t*z)) :
    ContinuousAt (fun v : Triple => weighted G v.1 v.2.1 v.2.2) (r,z,t) := by
  let f (v : Triple) := (v.1,v.2.2*v.2.1)
  have h : ContinuousAt f (r,z,t) := by unfold f; fun_prop
  have hw : ContinuousAt (G ∘ f) (r,z,t) := hf.continuousAt.comp (f := f) h
  have hder := (hf.fderiv_right (m := ∞) (by simp)).continuousAt
  have hr : ContinuousAt (dr G ∘ f) (r,z,t) :=
    (hder.clm_apply (continuousAt_const (y := ((1,0) : ℝ × ℝ)))).comp (f := f) h
  have hz : ContinuousAt (dt G ∘ f) (r,z,t) :=
    (hder.clm_apply (continuousAt_const (y := ((0,1) : ℝ × ℝ)))).comp (f := f) h
  change ContinuousAt (fun v : Triple => (√v.1 * (G ∘ f) v,
    √v.1 * (1-v.1) * ((G ∘ f) v + 2*v.1*(dr G ∘ f) v +
      2*v.2.2*(1-v.2.2)*v.2.1*(dt G ∘ f) v),√v.1*v.2.2*(dt G ∘ f) v)) (r,z,t)
  have ca : ContinuousAt (fun v : Triple => √v.1) (r,z,t) := continuousAt_fst.sqrt
  have cb : ContinuousAt (fun v : Triple => √v.1 * (1-v.1)) (r,z,t) := by fun_prop
  have cc : ContinuousAt (fun v : Triple => 2*v.1) (r,z,t) := by fun_prop
  have cd : ContinuousAt (fun v : Triple => 2*v.2.2*(1-v.2.2)*v.2.1) (r,z,t) := by fun_prop
  have ce : ContinuousAt (fun v : Triple => √v.1*v.2.2) (r,z,t) := by fun_prop
  exact (ca.mul hw).prodMk_nhds ((cb.mul ((hw.add (cc.mul hr)).add (cd.mul hz))).prodMk_nhds
    (ce.mul hz))

def cube : Set Triple := Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc 0 1

/-- The ratio need not converge uniformly. Only the product r(1-t)
must vanish in the limit. -/
theorem ratio_limit {E : Triple → ℝ} (he : ∀ p ∈ cube, ContinuousAt E p)
    (hz : ∀ p ∈ cube, p.1 * (1-p.2.2) = 0 → E p = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 → E (r,z,r/(r+δ)) < ε := by
  let S := {p : ℝ × Triple | p.2.1 * (1-p.2.2.2) = p.1*p.2.2.2 → E p.2 < ε}
  have sub : ({0} : Set ℝ) ×ˢ cube ⊆ interior S := by
    rintro ⟨δ,p⟩ ⟨hδ,hp⟩
    obtain rfl : δ = 0 := hδ
    apply mem_interior_iff_mem_nhds.mpr
    by_cases h : p.1 * (1-p.2.2) = 0
    · have h' := (he p hp).tendsto.comp (continuous_snd.tendsto ((0 : ℝ),p))
      filter_upwards [h'.eventually (gt_mem_nhds (show E p < ε by rwa [hz p hp h]))] with y hy
      exact fun _ => hy
    · have hc : Continuous (fun v : ℝ × Triple => v.2.1*(1-v.2.2.2) - v.1*v.2.2.2) :=
        by fun_prop
      have hne : p.1*(1-p.2.2) - 0*p.2.2 ≠ 0 := by simpa only [zero_mul,sub_zero] using h
      filter_upwards [(hc.tendsto (0,p)).eventually (eventually_ne_nhds hne)] with y hy
      exact fun e => False.elim (hy (sub_eq_zero.mpr e))
  have hk : IsCompact cube := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨U,V,hu,_,hU,hV,h⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior sub
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (hU (mem_singleton 0))),
    self_mem_nhdsWithin] with δ hδ hpos
  intro r z hr hr' hm
  have hδ' : 0 < δ := hpos
  have hq : 0 < r+δ := by positivity
  have hp : (r,z,r/(r+δ)) ∈ cube :=
    ⟨⟨hr.le,hr'⟩,abs_le.mp hm,⟨by positivity,(div_le_iff₀ hq).mpr (by linarith)⟩⟩
  have hy : (δ,r,z,r/(r+δ)) ∈ S := interior_subset (h ⟨hδ,hV hp⟩)
  exact hy (by dsimp only; field_simp; ring)

theorem uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 →
      ‖measure (shape (trial δ)) r z - measure center r z‖ < ε := by
  let E (v : Triple) := ‖first v.1 v.2.1 v.2.2 - first v.1 v.2.1 1‖
  have hc (p : Triple) (hp : p ∈ cube) : ContinuousAt E p := by
    have hr := hp.1.1
    have ht : 0 < 1 + 7*p.1 := by positivity
    have h := weighted_cont (t := p.2.2) (z := p.2.1) (F_smooth ht)
    have h' := weighted_cont (t := 1) (z := p.2.1) (F_smooth ht)
    have ha : ContinuousAt (fun v : Triple => (v.1,v.2.1,(1:ℝ))) p := by fun_prop
    exact (h.sub (h'.comp (f := fun v : Triple => (v.1,v.2.1,(1:ℝ))) ha)).norm
  have hz (p : Triple) (_ : p ∈ cube) (h : p.1*(1-p.2.2)=0) : E p = 0 := by
    rcases mul_eq_zero.mp h with h'|h'
    · simp [E,first,weighted,h']
    · simp [E,(sub_eq_zero.mp h').symm]
  filter_upwards [ratio_limit hc hz hε,self_mem_nhdsWithin] with δ hd hδ
  intro r z hr hr' h
  rw [trial_measure hr (le_of_lt (show 0 < δ from hδ)),center_measure hr]
  exact hd r z hr hr' h

theorem window_of_bound {A : Function2}
    (h : ∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 →
      ‖measure (shape A) r z - measure center r z‖ < 1/100000) : Window A := by
  intro r z hr hr' hz
  have ht := h r z hr hr' hz
  simp only [measure,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_lt_iff,
    ← mul_sub] at ht
  exact ⟨ht.1.le,ht.2.1.le.trans (by norm_num),ht.2.2.le.trans (by norm_num)⟩

/-- Charts satisfying even the fixed numerical margins, with arbitrarily
small error in all three coordinates constrained by the window. -/
theorem approximate {ε : ℝ} (hε : 0 < ε) :
    ∃ A, Data A ∧ Submission.Lib.CliffordStripTrials.Margins (7/1000) A ∧
      ∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 →
        ‖measure (shape A) r z - measure center r z‖ < ε := by
  obtain ⟨δ,⟨ha,hb⟩,hδ⟩ := (((uniform hε).and (uniform (by norm_num : (0:ℝ) < 1/100000))).and
    self_mem_nhdsWithin).exists
  have hd : 0 < δ := hδ
  obtain ⟨A,hA,hw,he⟩ := (chart hd).with_window (window_of_bound hb)
  refine ⟨A,hA,⟨hA.even,?_,?_,?_,hw⟩,?_⟩
  · intro p hp
    rw [(he p hp).self_of_nhds]
    exact le_trans (by norm_num) (lower_bounds hd p hp).1
  · intro p hp
    have ht : time A =ᶠ[𝓝 p] time (trial δ) := by
      filter_upwards [he p hp] with x hx
      exact congrArg (x.2 * ·) hx
    delta dt
    rw [ht.fderiv_eq]
    exact le_trans (by norm_num) (lower_bounds hd p hp).2
  · intro p hp
    exact (upper hw hp.2 hp.1).trans (by norm_num)
  · intro r z hr hr' hz
    have ht := shape_germ he hr hr' hz
    delta measure dr dt
    rw [ht.self_of_nhds,ht.fderiv_eq]
    exact ha r z hr hr' hz

theorem compatible : ∃ A : Function2, Data A ∧ Window A := by
  obtain ⟨A,hA,hm,_⟩ := approximate (show (0:ℝ) < 1 by norm_num)
  exact ⟨A,hA,hm.window⟩

end Submission.Lib.CliffordWindowSeed
