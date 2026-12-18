import Submission.Lib.CliffordWindowBounds
import Submission.Lib.CliffordStripTrials

/-! # Extending smooth positive-slope triangle charts

We extend the derivative of the height function and then average it along
each segment from the axis. Both the amplitude and the derivative of
the height have a common global positive lower bound. The extension agrees
on a neighborhood of the entire closed triangle, including both corners
and the tip.
-/

open Filter Set MeasureTheory
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordWindow
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordWindowChart

structure LocalChart (A : Function2) : Prop where
  smooth : ∀ p ∈ domain, ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ A y
  even : ∀ r q : ℝ, A (r,-q) = A (r,q)
  slope : ∀ p ∈ domain, 0 < dt (time A) p

theorem compact : IsCompact domain := by
  have hs : IsClosed domain := (isClosed_le continuous_snd.abs continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)).of_isClosed_subset hs
  intro p hp
  exact ⟨⟨(abs_nonneg _).trans hp.1,hp.2⟩, abs_le.mp (hp.1.trans hp.2)⟩

variable {A : Function2}

theorem height_deriv {r q : ℝ} (h : ContDiffAt ℝ ∞ A (r,q)) :
    HasDerivAt (fun t => time A (r,t)) (dt (time A) (r,q)) q :=
  ((contDiffAt_snd.mul h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q
    ((hasDerivAt_const q r).prodMk (hasDerivAt_id' q))

theorem smooth_slope {p : ℝ × ℝ} (h : ContDiffAt ℝ ∞ A p) :
    ContDiffAt ℝ ∞ (dt (time A)) p :=
  ((contDiffAt_snd.mul h).fderiv_right (by simp)).clm_apply contDiffAt_const

open scoped Manifold in
theorem extend_pos {D : Function2} (h : ∀ p ∈ domain, ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ D y)
    (hD : ∀ p ∈ domain, 0 < D p) :
    ∃ (g : Function2) (c : ℝ), ContDiff ℝ ∞ g ∧ 0 < c ∧ (∀ p, c ≤ g p) ∧
      ∀ p ∈ domain, g =ᶠ[𝓝 p] D := by
  have hd (p) (hp : p ∈ domain) := (h p hp).self_of_nhds.continuousAt
  obtain ⟨a,ha,hm⟩ := compact.exists_forall_le' (fun p hp => (hd p hp).continuousWithinAt) hD
  let c := a / 2
  let U := interior {p | ContDiffAt ℝ ∞ D p ∧ c < D p}
  have hu : domain ⊆ U := by
    intro p hp
    apply mem_interior_iff_mem_nhds.mpr
    exact (h p hp).and ((hd p hp).eventually (lt_mem_nhds (show c < D p by
      dsimp only [c]
      linarith [hm p hp])))
  obtain ⟨b,h0,h1,hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ × ℝ)
    (n := ⊤) (show IsOpen U from isOpen_interior).isClosed_compl
      compact.isClosed (disjoint_right.mpr fun _ hp hx => hx (hu hp))
  refine ⟨fun y => c + b y * (D y - c), c,contDiff_iff_contDiffAt.mpr ?_,by
    unfold c; positivity,?_,?_⟩
  · intro p
    by_cases hp : p ∈ U
    · have h' : ContDiffAt ℝ ∞ D p := (interior_subset hp).1
      exact contDiffAt_const.add ((contMDiff_iff_contDiff.mp b.contMDiff).contDiffAt.mul
        (h'.sub contDiffAt_const))
    · apply (contDiffAt_const (c := c)).congr_of_eventuallyEq
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet (show p ∈ Uᶜ from hp))] with y hy
      rw [hy,zero_mul,add_zero]
  · intro p
    by_cases hp : p ∈ U
    · exact le_add_of_nonneg_right (mul_nonneg (hb p).1
        (sub_nonneg.mpr (interior_subset hp).2.le))
    · dsimp only
      rw [h0.self_of_nhdsSet p hp,zero_mul,add_zero]
  · intro p hp
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet hp)] with y hy
    rw [hy,one_mul,add_sub_cancel]

def average (D : Function2) (p : ℝ × ℝ) := ∫ t in (0 : ℝ)..1, D (p.1, t*p.2)

theorem average_smooth {D : Function2} (hd : ContDiff ℝ ∞ D) :
    ContDiff ℝ ∞ (average D) := by
  have h : ContDiff ℝ ∞ (fun v : (ℝ × ℝ) × ℝ => D (v.1.1,v.2*v.1.2)) :=
    hd.comp (contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd))
  exact h.parametric_intervalIntegral

theorem average_time (D : Function2) (r q : ℝ) :
    time (average D) (r,q) = ∫ t in (0 : ℝ)..q, D (r,t) := by
  change q * (∫ t in (0 : ℝ)..1, D (r,t*q)) = _
  rw [intervalIntegral.mul_integral_comp_mul_right (f := fun t => D (r,t)),one_mul,zero_mul]

theorem average_slope {D : Function2} (hd : ContDiff ℝ ∞ D) (p : ℝ × ℝ) :
    dt (time (average D)) p = D p := by
  have hc : Continuous (fun t => D (p.1,t)) :=
    hd.continuous.comp (continuous_const.prodMk continuous_id)
  have he := height_deriv (r := p.1) (q := p.2) (average_smooth hd).contDiffAt
  simp only [average_time] at he
  exact he.unique (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)

theorem average_bound {D : Function2} (hd : ContDiff ℝ ∞ D) {c : ℝ} (hb : ∀ p, c ≤ D p)
    (p : ℝ × ℝ) : c ≤ average D p := by
  have hc : Continuous (fun t => D (p.1,t*p.2)) :=
    hd.continuous.comp (continuous_const.prodMk (continuous_id.mul continuous_const))
  have hi := intervalIntegral.integral_mono_on (μ := volume) (show (0 : ℝ) ≤ 1 by simp)
    ((continuous_const (y := c)).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    (fun _ _ => hb _)
  simpa [average] using hi

theorem reproduce {D : Function2} (hd : ContDiff ℝ ∞ D) (p : ℝ × ℝ)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ A (p.1,t*p.2) ∧
      D (p.1,t*p.2) = dt (time A) (p.1,t*p.2)) :
    average D p = A p := by
  rcases p with ⟨r,q⟩
  dsimp only at he
  by_cases hq : q = 0
  · subst q
    obtain ⟨hx,ht⟩ := he 0 (by simp)
    rw [mul_zero] at hx ht
    have ha := (hx.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const 0 r).prodMk (hasDerivAt_id' 0))
    have h0 := (height_deriv hx).unique ((hasDerivAt_id' (0 : ℝ)).mul ha)
    simp only [one_mul,zero_mul,add_zero] at h0
    simp [average,ht,h0]
  apply mul_left_cancel₀ hq
  have hc : Continuous (fun t : ℝ => D (r,t*q) * q) :=
    (hd.continuous.comp (continuous_const.prodMk (continuous_id.mul continuous_const))).mul
      continuous_const
  have hs : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => time A (r,s*q))
      (D (r,t*q)*q) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    obtain ⟨hx,hy⟩ := he t ht
    rw [hy]
    have ht1 := (height_deriv hx).comp t ((hasDerivAt_id' t).mul_const q)
    rw [one_mul] at ht1
    exact ht1
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hs (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const,one_mul,zero_mul] at hi
  simpa [time,average,mul_comm q] using hi

theorem reproduce_germ {D : Function2} (hd : ContDiff ℝ ∞ D)
    (he : ∀ p ∈ domain, ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ A y ∧ D y = dt (time A) y)
    (p : ℝ × ℝ) (hp : p ∈ domain) : average D =ᶠ[𝓝 p] A := by
  let F := fun w : (ℝ × ℝ) × ℝ => (w.1.1,w.2*w.1.2)
  have hf : Continuous F := continuous_fst.fst.prodMk (continuous_snd.mul continuous_fst.snd)
  let V := interior {w | ContDiffAt ℝ ∞ A (F w) ∧ D (F w) = dt (time A) (F w)}
  have hsub : ({p} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1 ⊆ V := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    obtain rfl : x = p := hx
    have ha : F (x,t) ∈ domain := by
      refine ⟨?_,hp.2⟩
      change |t*x.2| ≤ x.1
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hp.1
    exact mem_interior_iff_mem_nhds.mpr (hf.continuousAt.preimage_mem_nhds (he _ ha))
  obtain ⟨U,W,hU,_,hu,hw,hs⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior hsub
  filter_upwards [hU.mem_nhds (hu (mem_singleton p))] with x hx
  apply reproduce hd
  exact fun t ht => interior_subset (hs (show (x,t) ∈ U ×ˢ W from ⟨hx,hw ht⟩))

theorem LocalChart.extend (ha : LocalChart A) (ht : ∀ r q, |q| ≤ r → r ≤ 1 →
      |q| * A (r,q)^2 < 1) :
    ∃ B, Data B ∧ ∀ p ∈ domain, B =ᶠ[𝓝 p] A := by
  obtain ⟨g,c,hg,hc,hb,he⟩ := extend_pos
    (fun p hp => (ha.smooth p hp).mono fun _ => smooth_slope) ha.slope
  let R (p : ℝ × ℝ) := (p.1,-p.2)
  have hr : ContDiff ℝ ∞ R := contDiff_fst.prodMk contDiff_snd.neg
  let D (p : ℝ × ℝ) := (g p + g (R p)) / 2
  have hd : ContDiff ℝ ∞ D := (hg.add (hg.comp hr)).div_const _
  have hl (p) : c ≤ D p := by unfold D; linarith [hb p,hb (R p)]
  have ht' (p) (hp : p ∈ domain) :
      ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ A y ∧ D y = dt (time A) y := by
    have hh : R p ∈ domain := ⟨by change |-p.2| ≤ p.1; rw [abs_neg]; exact hp.1,hp.2⟩
    filter_upwards [ha.smooth p hp,he p hp,
      hr.continuous.continuousAt.preimage_mem_nhds (he _ hh),
      hr.continuous.continuousAt.preimage_mem_nhds (ha.smooth _ hh)] with y hy hy' hneg hs
    refine ⟨hy,?_⟩
    have h1 := (height_deriv (r := y.1) (q := y.2) hy).neg
    have h2 := (height_deriv (r := y.1) (q := -y.2) hs).comp y.2 (hasDerivAt_id' y.2).neg
    have hh' : (fun t => time A (y.1,-t)) = (fun t => -time A (y.1,t)) := by
      ext t
      simp only [time,ha.even,neg_mul]
    change HasDerivAt (fun t => time A (y.1,-t)) (dt (time A) (R y) * -1) y.2 at h2
    rw [hh'] at h2
    have h3 : g (R y) = dt (time A) (R y) := hneg
    dsimp only [D]
    rw [hy',h3]
    linarith [h2.unique h1]
  have eq := reproduce_germ hd ht'
  refine ⟨average D,⟨average_smooth hd,?_,⟨c,hc,average_bound hd hl⟩,?_,?_⟩,eq⟩
  · intro r q
    apply intervalIntegral.integral_congr
    intro t _
    simp only [D,R,mul_neg,neg_neg,add_comm]
  · intro p
    rw [average_slope hd]
    exact hc.trans_le (hl p)
  · intro r q hq h1
    rw [(eq (r,q) ⟨hq,h1⟩).self_of_nhds]
    exact ht _ _ hq h1

theorem shape_germ {B : Function2} (he : ∀ p ∈ domain, B =ᶠ[𝓝 p] A)
    {r z : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hz : |z| ≤ 1) :
    shape B =ᶠ[𝓝 (r,z)] shape A := by
  have hm : (r,r*z) ∈ domain := by
    refine ⟨?_,hr'⟩
    change |r*z| ≤ r
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hz
  have hc : Continuous (fun p : ℝ × ℝ => (p.1,p.1*p.2)) :=
    continuous_fst.prodMk (continuous_fst.mul continuous_snd)
  filter_upwards [(hc.continuousAt (x := (r,z))).preimage_mem_nhds (he _ hm)] with p hp
  exact congrArg (√p.1 * ·) hp

theorem window_germ {B : Function2} (he : ∀ p ∈ domain, B =ᶠ[𝓝 p] A)
    (hw : Window A) : Window B := by
  intro r z hr hr' hz
  have hs := shape_germ he hr hr' hz
  delta dr dt
  rw [hs.self_of_nhds,hs.fderiv_eq]
  exact hw _ _ hr hr' hz

theorem equation_germ {B : Function2} (he : ∀ p ∈ domain, B =ᶠ[𝓝 p] A)
    {l : ℝ} (h : Equation l A) : Equation l B := by
  intro r z hr hr' hz
  rw [Cylinder.jet_congr (shape_germ he hr hr' hz)]
  exact h _ _ hr hr' hz

theorem LocalChart.with_window (ha : LocalChart A) (hw : Window A) :
    ∃ B, Data B ∧ Window B ∧ ∀ p ∈ domain, B =ᶠ[𝓝 p] A := by
  obtain ⟨B,hb,he⟩ := ha.extend fun _ _ hq hr =>
    (CliffordWindowBounds.upper hw hr hq).trans_lt (by norm_num)
  exact ⟨B,hb,window_germ he hw,he⟩

theorem normalized_slope {r z : ℝ} (hr : 0 < r) (hs : ContDiffAt ℝ ∞ A (r,r*z)) :
    √r * dt (time A) (r,r*z) = shape A (r,z) + z * dt (shape A) (r,z) := by
  have hg : ContDiffAt ℝ ∞ (shape A) (r,z) :=
    (contDiffAt_fst.sqrt hr.ne').mul (hs.comp (f := fun p : ℝ × ℝ => (p.1,p.1*p.2)) _
      (contDiffAt_fst.prodMk (contDiffAt_fst.mul contDiffAt_snd)))
  have hh : HasDerivAt (fun s => shape A (r,s)) (dt (shape A) (r,z)) z :=
    (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z r).prodMk (hasDerivAt_id' z))
  have hd := ((hasDerivAt_id' z).mul hh).const_mul (√r)
  have he := (height_deriv hs).comp z ((hasDerivAt_id' z).const_mul r)
  have ht : (fun s => √r * (s * shape A (r,s))) =
      ((fun t => time A (r,t)) ∘ fun s => r*s) := by
    ext s
    rw [Function.comp_apply]
    exact time_T _ _ hr
  simp only [Pi.mul_apply,one_mul] at hd
  rw [ht] at hd
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr hr).ne'
  rw [← mul_assoc,← pow_two,Real.sq_sqrt hr.le]
  rw [mul_one] at he
  rw [mul_comm r]
  exact he.unique hd

theorem slope_away (hw : Window A) {p : ℝ × ℝ} (hp : p ∈ domain)
    (hs : ContDiffAt ℝ ∞ A p) (hr : 1 / 1000000 ≤ p.1) : 0 < dt (time A) p := by
  rcases p with ⟨r,q⟩
  change 1 / 1000000 ≤ r at hr
  have hr' : r ≤ 1 := hp.2
  have hpos : 0 < r := by linarith
  obtain ⟨z,rfl⟩ : ∃ z, q = r*z := ⟨q/r, (mul_div_cancel₀ _ hpos.ne').symm⟩
  have hz : |z| ≤ 1 := by
    have h : |r*z| ≤ r := hp.1
    rw [abs_mul,abs_of_pos hpos] at h
    exact le_of_mul_le_mul_left (by rwa [mul_one]) hpos
  have hl : 2 / 1000 ≤ √(CliffordWindowBounds.coord r) := by
    apply Real.le_sqrt_of_sq_le
    unfold CliffordWindowBounds.coord
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨hv,_,hd⟩ := hw r z hpos hr' hz
  have ht : |z * (dt (shape A) (r,z) - dt center (r,z))| ≤ 1 / 10000 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans hd
  apply pos_of_mul_pos_right _ (Real.sqrt_nonneg r)
  rw [normalized_slope hpos hs]
  linarith [(abs_le.mp hv).1,(abs_le.mp ht).1,CliffordWindowBounds.center_slope hpos hr' hz]

/-- Slope only has to be checked in a tiny neighborhood of the tip.
No global extension or lower or upper bound is required. -/
theorem local_solution {l : ℝ}
    (hs : ∀ p ∈ domain, ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ A y)
    (he : ∀ r q : ℝ, A (r,-q) = A (r,q))
    (hp : ∀ p ∈ domain, p.1 < 1 / 1000000 → 0 < dt (time A) p)
    (hw : Window A) (h : Equation l A) :
    ∃ B, Data B ∧ Equation l B ∧ Window B := by
  have ha : LocalChart A := ⟨hs,he,fun p hm =>
    (lt_or_ge p.1 (1 / 1000000)).elim (hp p hm)
      (slope_away hw hm (hs p hm).self_of_nhds)⟩
  obtain ⟨B,hb,hw',h'⟩ := ha.with_window hw
  exact ⟨B,hb,equation_germ h' h,hw'⟩

end Submission.Lib.CliffordWindowChart
