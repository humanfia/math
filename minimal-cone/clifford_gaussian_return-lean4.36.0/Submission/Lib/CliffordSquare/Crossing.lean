import Submission.Lib.CliffordSquare.Extrema
import Submission.Lib.CliffordStripModel
import Submission.Lib.CliffordEven.Square

/-! # A positive solution must overshoot the Clifford level -/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordEven.Seeley (evenFactorization)
open Set
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSquare

variable {f : ℝ × ℝ → ℝ} {l : ℝ}

theorem ordinary (hf : Regular f) (hl : 0 ≤ l) (he : Solves l f)
    (hc : Continuous f) (hz : ∀ x ∈ I, f (0,x) = 0)
    (hp : ∃ p ∈ I ×ˢ I, 0 < f p) : ∃ p ∈ I ×ˢ I, 1 ≤ f p := by
  have hi : IsCompact I := isCompact_Icc
  obtain ⟨p,hp,hp'⟩ := hp
  obtain ⟨⟨r,x⟩,⟨hr,hx⟩,hm⟩ := (hi.prod hi).exists_isMaxOn ⟨p,hp⟩ hc.continuousOn
  change r ∈ I at hr
  dsimp only at hx
  have hy := lt_of_lt_of_le hp' (hm hp)
  have hr' : 0 < r := hr.1.lt_of_ne (by intro h; subst r; exact hy.ne (hz x hx).symm)
  refine ⟨(r,x),⟨hr,hx⟩,le_of_not_gt fun h => ?_⟩
  have h₁ := radial_peak (x := x) hf hl hr' hr.2 (fun _ h => hm ⟨h,hx⟩)
  have h₂ := unperturbed hf hr' hx (fun _ h => hm ⟨hr,h⟩) h
  exact (excludes_peak hx hy h.le h₁ h₂).ne (he r hr' hr.2 x hx)

theorem cutoff (hc : Continuous f) (ht : ∀ r ∈ I, f (r,1) < 1)
    (hp : ∃ p ∈ I ×ˢ I, 1 ≤ f p) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ (∀ r ∈ I, f (r,a) < 1) ∧
      ∃ p ∈ I ×ˢ Icc 0 a, 1 ≤ f p := by
  have hi : IsCompact I := isCompact_Icc
  have hk := (hi.prod hi).inter_right (isClosed_le (f := fun _ => (1 : ℝ)) continuous_const hc)
  obtain ⟨p,hp,hp'⟩ := hp
  obtain ⟨⟨r,x⟩,⟨⟨hr,hx⟩,h⟩,hm⟩ := hk.exists_isMaxOn ⟨p,hp,hp'⟩ continuous_snd.continuousOn
  change r ∈ I at hr
  dsimp only at hx
  have hx1 : x < 1 := hx.2.lt_of_ne (by intro h'; subst x; exact (ht r hr).not_ge h)
  obtain ⟨a,ha,ha'⟩ := exists_between hx1
  refine ⟨a,lt_of_le_of_lt hx.1 ha,ha',?_,(r,x),⟨hr,⟨hx.1,ha.le⟩⟩,h⟩
  intro t ht
  exact lt_of_not_ge fun h' => ha.not_ge (hm (a := (t,a)) ⟨⟨ht,hx.1.trans ha.le,ha'.le⟩,h'⟩)

theorem choose_boost {a : ℝ} (hc : Continuous f) (ha : a < 1)
    (hs : ∀ r ∈ I, f (r,a) < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ (1-a)^2/8 ∧
      (∀ x ∈ Icc 0 a, boost ε x < 1) ∧ ∀ r ∈ I, f (r,a) + boost ε a < 1 := by
  have hi : IsCompact I := isCompact_Icc
  have h0 : I.Nonempty := ⟨0,le_rfl,zero_le_one⟩
  have hf : Continuous fun r => f (r,a) := hc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨r,hr,hm⟩ := hi.exists_isMaxOn h0 hf.continuousOn
  have h1 := sub_pos.mpr ha
  have h2 := sub_pos.mpr (hs r hr)
  obtain ⟨ε,hε,he⟩ := exists_between (show 0 < min ((1-a)^2/8)
    (min (1-a) ((1-f (r,a))*(1-a))) from by positivity)
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  obtain ⟨he₂,he₃⟩ := lt_min_iff.mp he₂
  refine ⟨ε,hε,he₁.le,?_,?_⟩
  · intro x hx
    have hx' := sub_le_sub_left hx.2 (1 : ℝ)
    rw [boost,div_lt_iff₀ (h1.trans_le hx'),one_mul]
    exact he₂.trans_le hx'
  · intro t ht
    have ht' : f (t,a) ≤ f (r,a) := hm ht
    have hb := (div_lt_iff₀ h1).mpr he₃
    unfold boost
    linarith

theorem crossing (hf : Regular f) (hl : 0 ≤ l) (he : Solves l f)
    (hc : Continuous f) (hz : ∀ x ∈ I, f (0,x) = 0)
    (ht : ∀ r ∈ I, f (r,1) < 1) (hp : ∃ p ∈ I ×ˢ I, 0 < f p) :
    ∃ p ∈ I ×ˢ I, 1 < f p := by
  obtain ⟨a,ha,ha',hs,p,hp,hp'⟩ := cutoff hc ht (ordinary hf hl he hc hz hp)
  obtain ⟨ε,hε,he',h0,h1⟩ := choose_boost hc ha' hs
  let g (p : ℝ × ℝ) := f p + boost ε p.2
  have hg : ContinuousOn g (I ×ˢ Icc 0 a) :=
    hc.continuousOn.add (continuousOn_const.div
      (continuousOn_const.sub continuous_snd.continuousOn)
      (fun t ht => (sub_pos.mpr (lt_of_le_of_lt ht.2.2 ha')).ne'))
  have hi : IsCompact I := isCompact_Icc
  obtain ⟨⟨r,x⟩,⟨hr,hx⟩,hm⟩ := (hi.prod isCompact_Icc).exists_isMaxOn ⟨p,hp⟩ hg
  change r ∈ I at hr
  dsimp only at hx
  have hpp : 0 < boost ε p.2 := div_pos hε (sub_pos.mpr (lt_of_le_of_lt hp.2.2 ha'))
  have hv : 1 < f (r,x)+boost ε x := lt_of_lt_of_le (lt_add_of_le_of_pos hp' hpp) (hm hp)
  have hr' : 0 < r := by
    refine hr.1.lt_of_ne fun h => ?_
    subst r
    rw [hz x ⟨hx.1,hx.2.trans ha'.le⟩,zero_add] at hv
    exact hv.not_ge (h0 x hx).le
  have hx' : x < a := hx.2.lt_of_ne (by intro h; subst x; exact hv.not_ge (h1 r hr).le)
  have hy : 0 < f (r,x) := by linarith [h0 x hx]
  have hXI : x ∈ I := ⟨hx.1,hx.2.trans ha'.le⟩
  refine ⟨(r,x),⟨hr,hXI⟩,lt_of_not_ge fun h => ?_⟩
  have h₁ := radial_peak (x := x) hf hl hr' hr.2 (by
    intro t ht
    have hh : f (t,x)+boost ε x ≤ f (r,x)+boost ε x := hm (a := (t,x)) ⟨ht,hx⟩
    change f (t,x) ≤ f (r,x)
    linarith)
  have h₂ := perturbed hf hr' hx.1 hx' ha' hε he' (fun t ht => hm (a := (r,t)) ⟨hr,ht⟩)
  exact (excludes_peak hXI hy h h₁ h₂).ne (he r hr' hr.2 x hXI)

open Filter
open scoped Topology

theorem positive_angle (hf : Regular f) (hl : 0 ≤ l) (he : Solves l f)
    (hc : Continuous f) (hz : ∀ x ∈ I, f (0,x) = 0)
    (ht : ∀ r ∈ I, f (r,1) < 1) (hp : ∃ p ∈ I ×ˢ I, 0 < f p) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ x ∈ Ioo (0 : ℝ) 1, 1 < f (r,x) := by
  obtain ⟨⟨r,x⟩,⟨hr,hx⟩,h⟩ := crossing hf hl he hc hz ht hp
  change r ∈ I at hr
  change x ∈ I at hx
  have hr' : 0 < r := hr.1.lt_of_ne (by
    intro h0
    subst r
    linarith [hz x hx])
  have hx' : x < 1 := hx.2.lt_of_ne (by intro h'; subst x; exact h.not_ge (ht r hr).le)
  refine ⟨r,⟨hr',hr.2⟩,?_⟩
  have hh : Continuous fun y => f (r,y) := hc.comp (continuous_const.prodMk continuous_id)
  have hh' : ∀ᶠ y in 𝓝[>] x, x < y ∧ y < 1 ∧ 1 < f (r,y) := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hx'),
      eventually_nhdsWithin_of_eventually_nhds (hh.continuousAt.eventually (lt_mem_nhds h))] with y hy hy' hfy
    exact ⟨hy,hy',hfy⟩
  obtain ⟨y,hy,hy',hy''⟩ := hh'.exists
  exact ⟨y,⟨lt_of_le_of_lt hx.1 hy,hy'⟩,hy''⟩

open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordStripModel.Scalar (iff_equation)

theorem square_field {A : Shape} (ha : Good A) :
    ∃ f : ℝ × ℝ → ℝ, Regular f ∧ Continuous f ∧ even f = shape A := by
  let u (z : ℝ × ℝ × ℝ) := A (z.2.1,z.2.1*z.1)
  have hu : ContDiff ℝ ∞ u := ha.smooth.comp
    ((contDiff_fst.comp contDiff_snd).prodMk ((contDiff_fst.comp contDiff_snd).mul contDiff_fst))
  obtain ⟨w,hw,he⟩ := evenFactorization u hu (by
    intro a b y
    simp only [u,mul_neg,ha.even])
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => w (p.2,p.1,0)) :=
    hw.comp (contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const))
  refine ⟨fun p => √p.1*w (p.2,p.1,0),fun r hr x =>
    (contDiffAt_fst.sqrt hr.ne').mul h.contDiffAt,continuous_fst.sqrt.mul h.continuous,?_⟩
  funext z
  exact congrArg (√z.1 * ·) (he z.2 z.1 0).symm

theorem triangle_crossing {A : Shape} (ha : Good A) (hl : 0 ≤ l) (he : Triangle l A) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ q ∈ Ioo (0 : ℝ) r, 1 < r*A (r,q)^2 := by
  obtain ⟨f,hf,hc,h⟩ := square_field ha
  have hs : Solves l f := by
    rw [solves_iff hf,h]
    exact (iff_equation l ha.smooth).mp he
  have hh (r x : ℝ) (hx : 0 ≤ x) : f (r,x) = √r*A (r,r*√x) := by
    have hh' := congrFun h (r,√x)
    simpa only [even,shape,Real.sq_sqrt hx] using hh'
  have hz (x : ℝ) (hx : x ∈ I) : f (0,x) = 0 := by rw [hh 0 x hx.1,Real.sqrt_zero,zero_mul]
  have ht (r : ℝ) (hr : r ∈ I) : f (r,1) < 1 := by
    rw [hh r 1 zero_le_one,Real.sqrt_one,mul_one]
    have hb := ha.bound r r (le_of_eq (abs_of_nonneg hr.1)) hr.2
    rw [abs_of_nonneg hr.1] at hb
    have hq : (√r * A (r,r))^2 < 1 := by
      rw [mul_pow,Real.sq_sqrt hr.1]
      exact hb
    nlinarith
  have hp : 0 < f (1,0) := by
    rw [hh 1 0 le_rfl,Real.sqrt_one,Real.sqrt_zero,one_mul,mul_zero]
    exact ha.pos 1 0 (by simp) le_rfl
  obtain ⟨r,hr,x,hx,hy⟩ := positive_angle hf hl hs hc hz ht
    ⟨(1,0),⟨⟨zero_le_one,le_rfl⟩,⟨le_rfl,zero_le_one⟩⟩,hp⟩
  refine ⟨r,hr,r*√x,⟨mul_pos hr.1 (Real.sqrt_pos.mpr hx.1),
    mul_lt_of_lt_one_right hr.1 (by nlinarith [hx.2,Real.sq_sqrt hx.1.le])⟩,?_⟩
  have hy' : 1 < f (r,x)^2 := by nlinarith
  rwa [hh r x hx.1.le,mul_pow,Real.sq_sqrt hr.1.le] at hy'

theorem fold {A : Shape} (ha : Good A) (hl : 0 ≤ l) (he : Triangle l A) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ q ∈ Ioo (0 : ℝ) r,
      Submission.Lib.CliffordSupport.Quadratic.D A (r,q) < 0 ∧ 0 < Submission.Lib.CliffordSupport.Quadratic.D A (r,r) := by
  obtain ⟨r,hr,q,hq,hb⟩ := triangle_crossing ha hl he
  have hu := ha.bound r r (le_of_eq (abs_of_nonneg hr.1.le)) hr.2
  rw [abs_of_nonneg hr.1.le] at hu
  exact ⟨r,hr,q,hq,mul_neg_of_pos_of_neg hq.1 (sub_neg.mpr hb),
    mul_pos hr.1 (sub_pos.mpr hu)⟩

end Submission.Lib.CliffordSquare
