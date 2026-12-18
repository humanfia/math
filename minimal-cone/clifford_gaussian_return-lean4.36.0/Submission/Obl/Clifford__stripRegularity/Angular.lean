import Submission.Obl.Clifford__stripRegularity.Match
/-! Local angular graph coordinates for a classical strip solution. -/
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordStripTrials
noncomputable section
namespace Submission.Obl.Clifford__stripRegularity

namespace Angular
open Cylinder
variable {c M l r z q : ℝ} {A G : Function2} {p : ℝ × ℝ}

structure Patch (A G : Function2) (p : ℝ × ℝ) : Prop where
  sm : ContDiffAt ℝ 3 G (chart A p)
  eq : G ∘ chart A =ᶠ[𝓝 p] target A

theorem chart_cd (ha : ContDiff ℝ 3 A) : ContDiff ℝ 3 (chart A) :=
  contDiff_fst.prodMk (contDiff_snd.mul ha)

theorem Patch.near (h : Patch A G p) (ha : ContDiff ℝ 3 A) :
    ∀ᶠ y in 𝓝 p, Patch A G y := by
  filter_upwards [(chart_cd ha).continuous.continuousAt.eventually
    (h.sm.eventually (by decide)),h.eq.eventuallyEq_nhds] with y hy hz using ⟨hy,hz⟩

theorem patches (ha : ContDiff ℝ 3 A) (h : 0 < dt (time A) p) :
    ∃ G : Function2, Patch A G p ∧ ∀ᶠ y in 𝓝 (chart A p),
      ∃ x, y = chart A x ∧ Patch A G x := by
  let f := fun w : (ℝ × ℝ) × ℝ => time A (w.1.1,w.2) - w.1.2
  have hs : ContDiff ℝ 3 (time A) := contDiff_snd.mul ha
  have hf : ContDiff ℝ 3 f := (hs.comp (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_fst.snd
  have hv : f (chart A p,p.2) = 0 := sub_self _
  have hd : HasDerivAt (fun s => f (chart A p,s)) (dt (time A) p) p.2 := by
    have ht := (hs.differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    exact ht.sub_const (time A p)
  obtain ⟨g,hg,hg',he,hi⟩ := implicit hf.contDiffAt (by decide) (hd.deriv.symm ▸ h.ne')
  rw [hv] at he hi
  let Y := fun y : ℝ × ℝ => (y.1,g y)
  have hc : ContDiffAt ℝ 3 Y (chart A p) := contDiffAt_fst.prodMk hg'
  have ht : ContDiff ℝ 3 (target A) := contDiff_snd.mul (contDiff_const.sub (contDiff_fst.mul (ha.pow 2)))
  have hP : Patch A (target A ∘ Y) p := by
    refine ⟨ht.contDiffAt.comp _ hc,?_⟩
    filter_upwards [((chart_cd ha).continuous.continuousAt.prodMk_nhds
      (continuousAt_snd (p := p))).eventually hi] with y hy
    change target A (y.1,g (chart A y)) = target A y
    rw [show g (chart A y) = y.2 from hy.mp (sub_self _)]
  refine ⟨_,hP,?_⟩
  have hY : Tendsto Y (𝓝 (chart A p)) (𝓝 p) := by
    simpa only [show Y (chart A p) = p by unfold Y; rw [hg]; rfl] using hc.continuousAt.tendsto
  filter_upwards [he,hY.eventually (hP.near ha)] with y hy hp
  exact ⟨Y y,Prod.ext rfl (sub_eq_zero.mp hy).symm,hp⟩

theorem Patch.slope (h : Patch A G p) (ha : ContDiff ℝ 3 A) :
    (dt G (chart A p)+2*p.1*A p) * dt (time A) p = 1+p.1*A p^2 := by
  have h1 := (ha.differentiable (by decide) p).hasFDerivAt
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fun_mul h1
  have h3 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fun_mul
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fun_mul (h1.pow 2)).const_sub 1)
  have hd := (h.sm.differentiableAt (by decide)).hasFDerivAt.comp p
    (hasFDerivAt_fst.prodMk h2)
  have eq := (hd.congr_of_eventuallyEq h.eq.symm).unique h3
  have e := DFunLike.congr_fun eq ((0,1) : ℝ × ℝ)
  have he (a : ℝ) : fderiv ℝ G (chart A p) (0,a) = a * dt G (chart A p) := by
    rw [show ((0,a) : ℝ × ℝ) = a • ((0,1) : ℝ × ℝ) by simp,map_smul]; rfl
  unfold time dt
  rw [h2.fderiv]
  norm_num at e ⊢
  rw [he] at e
  unfold dt at e
  linarith

theorem Patch.positive (h : Patch A G p) (ha : Low c M l A) (hc : 0 < c)
    (hp : p ∈ domain) : 0 < dt G (chart A p)+2*p.1*A p := by
  have hr := (abs_nonneg _).trans hp.1
  apply pos_of_mul_pos_left _ (hc.le.trans (ha.margins.slope p hp))
  rw [h.slope ha.regular]
  positivity

theorem Patch.gram_pos (h : Patch A G (r,q)) (ha : Low c M l A) (hc : 0 < c)
    (hp : (r,q) ∈ domain) (hr : 0 < r) :
    0 < gram (dt G (chart A (r,q))) r (time A (r,q)) (G (chart A (r,q))) := by
  have hq : |q| ≤ r := hp.1
  have hh : |q| *A (r,q)^2 < 1 := (ha.margins.upper _ hp).trans_lt (by linarith)
  have h1 : 0 ≤ r^2-q^2 := by nlinarith [abs_le.mp hq]
  have h2 : 0 < 1 - (q*A (r,q)^2)^2 := by
    rw [← sq_abs (q*A (r,q)^2),abs_mul,abs_of_nonneg (sq_nonneg (A (r,q)))]
    nlinarith [mul_nonneg (abs_nonneg q) (sq_nonneg (A (r,q)))]
  have e := h.slope ha.regular
  have he : G (chart A (r,q)) = target A (r,q) := h.eq.eq_of_nhds
  rw [he]
  apply pos_of_mul_pos_right _ (sq_nonneg (dt (time A) (r,q)))
  generalize dt G (chart A (r,q)) = d at e ⊢
  generalize dt (time A) (r,q) = b at e ⊢
  have h3 : 0 < (1+r*A (r,q)^2) * ((r^2-q^2)*(2*b-A (r,q))^2 +
      r*(1-(q*A (r,q)^2)^2)) := by positivity
  apply h3.trans_eq
  simp only [time,target,gram] at e ⊢
  linear_combination -((r-(q*A (r,q))^2)*(d*b+(1+r*A (r,q)^2-2*r*A (r,q)*b)) +
    4*q*(1-r*A (r,q)^2)*q*A (r,q)*b)*e

theorem shape_cd (ha : ContDiff ℝ 3 A) (hr : 0 < r) :
    ContDiffAt ℝ 2 (shape A) (r,z) :=
  (contDiffAt_fst.sqrt hr.ne').mul
    ((ha.of_le (show (2:WithTop ℕ∞) ≤ 3 by decide)).contDiffAt.comp (r,z)
      (contDiffAt_fst.prodMk (contDiffAt_fst.mul contDiffAt_snd)))

theorem time_scale (A : Function2) (hr : 0 < r) (z : ℝ) :
    √r * T A (r,z) = time A (r,r*z) := by
  unfold T time shape
  dsimp
  linear_combination z*A (r,r*z)*Real.sq_sqrt hr.le

theorem T_pos (ha : Low c M l A) (hc : 0 < c) (hr : 0 < r) (hp : (r,r*z) ∈ domain) :
    0 < dt (T A) (r,z) := by
  have ht := contDiffAt_snd.mul (shape_cd (z := z) ha.regular hr)
  have hd : HasDerivAt (fun w => T A (r,w)) (dt (T A) (r,z)) z :=
    (ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z r).prodMk (hasDerivAt_id' z))
  have hs : ContDiff ℝ 3 (time A) := contDiff_snd.mul ha.regular
  have h : HasDerivAt (fun w => time A (r,r*w)) (dt (time A) (r,r*z)*r) z := by
    have hd' := (hs.differentiable (by decide) (r,r*z)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z r).prodMk ((hasDerivAt_id' z).const_mul r))
    rw [mul_one,show ((0,r) : ℝ × ℝ) = r • ((0,1):ℝ × ℝ) by simp,map_smul,smul_eq_mul,mul_comm r] at hd'
    exact hd'
  have hte : (fun w => √r * T A (r,w)) = fun w => time A (r,r*w) := funext (time_scale A hr)
  have hd' := hd.const_mul (√r)
  rw [hte] at hd'
  exact pos_of_mul_pos_right ((hd'.unique h).symm ▸ mul_pos
    (hc.trans_le (ha.margins.slope _ hp)) hr) (Real.sqrt_nonneg _)

theorem scaled (h : Patch A G (r,r*z)) (hr : 0 < r) :
    (fun p : ℝ × ℝ => normal G (p.1,T A p)) =ᶠ[𝓝 (r,z)] Q A := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => (p.1,p.1*p.2)) (r,z) := by fun_prop
  filter_upwards [hc.eventually h.eq,continuousAt_fst (p := (r,z)) (lt_mem_nhds hr)]
    with ⟨a,b⟩ he hp
  change G (a,time A (a,a*b)) = a*b*(1-a*A (a,a*b)^2) at he
  change 0 < a at hp
  change G (a,√a * T A (a,b)) / a = Q A (a,b)
  rw [time_scale A hp,he,div_eq_iff hp.ne']
  unfold Q shape
  dsimp
  linear_combination a*b*A (a,a*b)^2 * Real.sq_sqrt hp.le

theorem normal_match {V U : Function2} (h : Patch A G (r,r*z)) (hr : 0 < r)
    (hV : Two (r,z) (T A) V) (hU : Two (chart A (r,r*z)) G U) :
    Two (r,z) (Q A) (fun p => normal U (p.1,V p)) := by
  have hm : Two (r,z) (fun p => (p.1,√p.1*T A p)) (fun p => (p.1,√p.1*V p)) :=
    (Two.refl contDiffAt_fst).prod ((Two.refl (contDiffAt_fst.sqrt hr.ne')).mul hV)
  have hf := hm.comp (a := G) (b := U) (by dsimp; rw [time_scale A hr]; exact hU)
  have hh : Two (r,z) (fun p => normal G (p.1,T A p)) (fun p => normal U (p.1,V p)) := by
    simpa only [Function.comp_def,normal,div_eq_mul_inv] using
      hf.mul (Two.refl (f := fun p : ℝ × ℝ => p.1⁻¹) (contDiffAt_fst.inv hr.ne'))
  exact hh.congr (scaled h hr)

theorem cylinder (ha : ContDiff ℝ 3 A) (h : Patch A G (r,r*z)) (hr : 0 < r) (l : ℝ) :
    r * op l r z (jet (shape A) (r,z)) =
      dt (T A) (r,z)^3 * value l (jet G (chart A (r,r*z))) r (time A (r,r*z))
        (G (chart A (r,r*z))) := by
  obtain ⟨U,hU,hu⟩ := approx2 (h.sm.of_le (show (2:WithTop ℕ∞) ≤ 3 by decide))
  obtain ⟨b,hb,hb'⟩ := approx2 (shape_cd (z := z) ha hr)
  let V := fun p : ℝ × ℝ => p.2 * b p
  have hV : Two (r,z) (T A) V := (Two.refl contDiffAt_snd).mul hb'
  have hv : ContDiff ℝ ∞ V := contDiff_snd.mul hb
  have ht : jet V (r,z) = latitude z (jet (shape A) (r,z)) := by
    unfold V
    rw [jet_prod contDiffAt_snd hb.contDiffAt,jet_snd,hb'.jet_eq]
    rfl
  have hq : jet (Q A) (r,z) = block z (jet (shape A) (r,z)) := by
    have he : Two (r,z) (Q A) (fun p => p.2 * (1-b p*b p)) :=
      (Two.refl contDiffAt_snd).mul ((hb'.mul hb').comp
        (Two.refl (f := fun a : ℝ => 1-a) (by fun_prop)))
    rw [he.jet_eq,jet_prod contDiffAt_snd (contDiffAt_const.sub (hb.contDiffAt.mul hb.contDiffAt)),
      jet_snd,jet_diff,jet_prod hb.contDiffAt hb.contDiffAt,hb'.jet_eq]
    rfl
  have hn := (normal_match h hr hV hu).jet_eq
  have hy := strip_for_graph (R := Prod.fst) (T := V) (p := normal U) (z := (r,z))
    (normal_smooth hU hr) contDiffAt_fst hv.contDiffAt (radial l r) (driftR l r) (halfDeriv l r)
  have h1 : dr Prod.fst (r,z) = 1 := by simp [dr,fderiv_fst]
  have h2 : dt Prod.fst (r,z) = 0 := by simp [dt,fderiv_fst]
  have h3 : dt V (r,z) = dt (T A) (r,z) := by rw [dt,dt,hV.d]
  rw [← hn,jet_fst,ht,hq,h1,h2,h3,one_mul,zero_mul,sub_zero,← hV.val] at hy
  have hc : op l r z (jet (shape A) (r,z)) =
      dt (T A) (r,z)^3 * compact l r (T A (r,z)) (jet (normal U) (r,T A (r,z))) := hy
  have e := normal_eq hU l (Real.sqrt_pos.mpr hr) (T A (r,z))
  rw [Real.sq_sqrt hr.le,time_scale A hr] at e
  rw [hc,hu.jet_eq,hu.val]
  unfold chart
  rw [e]
  ring

theorem Patch.solves (ha : Low c M l A) (hc : 0 < c) (hp : (r,q) ∈ domain)
    (h : Patch A G (r,q)) :
    value l (jet G (chart A (r,q))) r (time A (r,q)) (G (chart A (r,q))) = 0 := by
  have hq : |q| ≤ r := hp.1
  rcases ((abs_nonneg q).trans hq).eq_or_lt with he|hr
  · subst r
    obtain rfl := abs_nonpos_iff.mp hq
    have h0 : G (0,0) = 0 := by simpa [chart,time,target] using h.eq.eq_of_nhds
    have he : (fun s : ℝ => G (s,0)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [(tendsto_id.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ)))).eventually
        h.eq] with s hs
      simpa [chart,time,target] using hs
    have hs : ContDiffAt ℝ 3 G (0,0) := by simpa [chart,time] using h.sm
    have hd := (hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s,0)) (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ (0:ℝ)))
    have hd' : dr G (0,0) = 0 :=
      (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)
    simp only [chart,time,zero_mul,value,speed,drift,axial,jet,laplace,square,quadratic,
      difference,h0,hd']
    ring
  · obtain ⟨z,rfl⟩ : ∃ z : ℝ, q = r*z := ⟨q/r,(mul_div_cancel₀ _ hr.ne').symm⟩
    have hz : |z| ≤ 1 := by
      rw [abs_mul,abs_of_pos hr] at hq
      exact le_of_mul_le_mul_left (by rwa [mul_one]) hr
    have e := cylinder ha.regular h hr l
    rw [ha.equation _ _ hr hp.2 hz,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (T_pos ha hc hr hp).ne')

theorem domain_of_graph (h : Patch A G (r,q))
    (hp : |G (chart A (r,q))| ≤ r - time A (r,q)^2) : |q| ≤ r := by
  rw [show G (chart A (r,q)) = target A (r,q) from h.eq.eq_of_nhds,abs_le] at hp
  simp only [target,time] at hp
  rw [abs_le]
  constructor
  · by_contra! hq
    have hn : r+q < 0 := by linarith
    have hz : q < 0 := by nlinarith [sq_nonneg (q*A (r,q))]
    have hx := mul_neg_of_neg_of_pos hn
      (show 0 < 1-q*A (r,q)^2 by nlinarith [mul_nonpos_of_nonpos_of_nonneg hz.le (sq_nonneg (A (r,q)))])
    nlinarith
  · by_contra! hq
    have hz : 0 < q := by nlinarith [sq_nonneg (q*A (r,q))]
    have hx := mul_neg_of_neg_of_pos (sub_neg.mpr hq)
      (show 0 < 1+q*A (r,q)^2 by positivity)
    nlinarith
end Angular
end Submission.Obl.Clifford__stripRegularity
