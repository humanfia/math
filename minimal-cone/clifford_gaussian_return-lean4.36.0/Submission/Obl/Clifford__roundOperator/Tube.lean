import Submission.Obl.Clifford__interiorJetBounds.Height
import Submission.Lib.CliffordRound
import Submission.Lib.CliffordGraph.Geometry
import Submission.Lib.CliffordMean.Gaussian

/-! A uniform height strip and local inversion at all perturbed zeros. -/
open CliffordGaussianReturn hiding disk
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordReturn Submission.Lib.CliffordRound
  Submission.Lib.CliffordSobolev
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Submission.Obl.Clifford__roundOperator

open Submission.Obl.Clifford__interiorJetBounds
open Submission.Lib.CliffordJacobi (regular_near)
variable {H V U B : Profile} {δ e t a r s : ℝ} {J : Y → X} {k : ℕ}
  {q : Point} {y : Y} {p : Pt k} {x : W k}


theorem foot_disk (hp : p ∈ shell k) : foot p ∈ disk := by
  have h : dot (foot p) (foot p) + dot (axial p) (axial p) = 1 :=
    (Fintype.sum_sum_type (fun i => p i * p i)).symm.trans hp
  exact le_of_add_le_of_nonneg_left h.le (dot_nonneg _)

theorem foot_height (hp : p ∈ shell k) :
    dot (axial p) (axial p) = 1 - dot (foot p) (foot p) := by
  exact eq_sub_of_add_eq' ((Fintype.sum_sum_type (fun i => p i * p i)).symm.trans hp)

theorem shell_of_disk (hk : 2 ≤ k) (hy : y ∈ disk) : ∃ p ∈ shell k, foot p = y := by
  let i : Fin k := ⟨0,by omega⟩
  let z := Real.sqrt (1-dot y y) • axis i
  refine ⟨Sum.elim y z,?_,rfl⟩
  change dot (Sum.elim y z) (Sum.elim y z) = 1
  rw [dot_def,Fintype.sum_sum_type]
  change dot y y + dot z z = 1
  unfold z
  rw [dot_left,dot_right,dot_of_axis,show axis i i = 1 from Pi.single_eq_same _ _,
    mul_one,← sq,Real.sq_sqrt (sub_nonneg.mpr hy)]
  ring

theorem varH (hh : Admissible H) : Variation H :=
  ⟨hh.smooth,hh.homog,hh.blocks,hh.odd⟩

theorem var_add (hu : Variation U) (hv : Variation V) (s : ℝ) : Variation (U + s • V) := by
  refine ⟨hu.1.add (hv.1.const_smul s),?_,?_,?_⟩
  · intro x r hr a ha
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hu.2.1 x r hr a ha,hv.2.1 x r hr a ha]
    ring
  · intro x y r hr h
    simp only [Pi.add_apply,Pi.smul_apply,hu.2.2.1 x y r hr h,hv.2.2.1 x y r hr h]
  · intro x r hr
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hu.2.2.2 x r hr,hv.2.2.2 x r hr]
    ring

theorem trace_bound (hv : InBall H δ V) (hq : q ∈ unitSection) : |V q| ≤ 1 := by
  have h := hv.2.2.2 0 (by decide) q hq
  rwa [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h

theorem tube_bound (hv : InBall H δ V) (hq : q ∈ Frame.base H) (hr : |r| < δ) :
    |V (tube H q r)| ≤ 1 := by
  rw [hv.2.1 q hq.1 hq.2 r hr,abs_mul,abs_of_nonneg (sub_nonneg.mpr
    (Real.smoothTransition.le_one _))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (Real.smoothTransition.nonneg _))).trans
    (trace_bound hv hq.1)

theorem inner_trace (hv : InBall H δ V) (hq : q ∈ Frame.base H) (hr : |r| < δ/2) :
    V (tube H q r) = V q := by
  have hd : 0 < δ := by linarith [abs_nonneg r]
  have ha : |r/δ| < 1/2 := by
    rw [abs_div,abs_of_pos hd,div_lt_iff₀ hd]
    linarith
  have h : 4*(r/δ)^2-1 ≤ 0 := by nlinarith [sq_abs (r/δ),abs_nonneg (r/δ)]
  rw [hv.2.1 _ hq.1 hq.2 _ (by linarith),Real.smoothTransition.zero_of_nonpos h,
    sub_zero,one_mul]

def Nice (H : Profile) (δ : ℝ) (g : Point × ℝ → ℝ) (q : Point) (s : ℝ) :=
  (∀ᶠ z in 𝓝 (q,s), ContDiffAt ℝ ∞ (Coordinates.lift H g) z) ∧
  H (Coordinates.lift H g (q,s)) = s ∧ |g (q,s)| < δ/2 ∧ Coordinates.lift H g (q,s) ≠ 0

structure Geo (H : Profile) (δ : ℝ) (J : Y → X) (k : ℕ) (e : ℝ) where
  hh : Admissible H
  tubeChart : TubeChart H δ J
  hk : 2 ≤ k
  he : 0 < e
  sq : e^2 = scale k
  g : Point × ℝ → ℝ
  G : Point → Y × ℝ × ℝ
  nice : ∀ q ∈ Frame.base H, ∀ s : ℝ, |s| < 2*e → Nice H δ g q s
  left : ∀ y ∈ disk, ∀ r : ℝ, |r| < δ → ∀ a : ℝ, 0 < a →
    G (frame H J (y,r,a)) = (y,r,a)
  right : ∀ y ∈ disk, ∀ r : ℝ, |r| < δ → ∀ a : ℝ, 0 < a →
    ∀ᶠ p in 𝓝 (frame H J (y,r,a)), frame H J (G p) = p ∧ ContDiffAt ℝ ∞ G p

theorem geo_exists (hh : Admissible H) (ht : Transverse H) (hc : TubeChart H δ J) :
    ∀ᶠ k in atTop, Nonempty (Geo H δ J k (Real.sqrt (scale k))) := by
  obtain ⟨G,hG⟩ := hc.inverse
  obtain ⟨g,hg,hg'⟩ := Coordinates.exists_height hh ht
  have h (q) (hq : q ∈ Frame.base H) : ∀ᶠ z in 𝓝 (q,(0:ℝ)), Nice H δ g z.1 z.2 := by
    have hn := Frame.section_ne hq.1
    have h₀ := eventually_nhdsSet_iff_forall.mp hg' (q,0) ⟨hq,rfl⟩
    have hd : Continuous Frame.den := by
      delta Frame.den Frame.tau dot
      have := Real.smoothTransition.continuous
      fun_prop
    have hs : ∀ᶠ z in 𝓝 (q,(0:ℝ)), ContDiffAt ℝ ∞ (Coordinates.lift H g) z := by
      filter_upwards [h₀,continuousAt_fst.eventually (isOpen_compl_singleton.mem_nhds hn),
        (hd.comp continuous_fst).continuousAt.eventually (lt_mem_nhds (Frame.den_pos hq.1))]
        with z hz hz₁ hz₂
      exact (Frame.smooth_tube (r := g z) hh hz₁ hz₂).comp
        (f := fun z : Point × ℝ => (z.1,g z)) z (contDiffAt_fst.prodMk hz.1)
    have h₁ : |g (q,0)| < δ/2 := by rw [hg q hq,abs_zero]; exact half_pos hc.width
    have h₂ : Coordinates.lift H g (q,0) ≠ 0 := by
      unfold Coordinates.lift
      rw [hg _ hq,Frame.tube_zero]
      exact hn
    filter_upwards [h₀,hs.eventually_nhds,h₀.self_of_nhds.1.continuousAt.abs.eventually
      (gt_mem_nhds h₁),hs.self_of_nhds.continuousAt.eventually
      (isOpen_compl_singleton.mem_nhds h₂)] with z h₃ h₄ h₅ h₆ using ⟨h₄,h₃.2,h₅,h₆⟩
  obtain ⟨b,hb,hs⟩ := Coordinates.uniform (P := Nice H δ g) hh h
  have hl : Tendsto (fun n => 2 * Real.sqrt (scale n)) atTop (𝓝 0) := by
    simpa using (Submission.Lib.CliffordMean.scale_limit.sqrt.const_mul 2)
  filter_upwards [eventually_ge_atTop 2,hl.eventually (gt_mem_nhds hb)] with k hk hkb
  exact ⟨⟨hh,hc,hk,Real.sqrt_pos.mpr (scale_pos hk),Real.sq_sqrt (scale_pos hk).le,g,G,
    fun q hq s h₁ => hs q hq s (lt_trans h₁ hkb),
    fun y hy r hr a ha => (hG y hy r hr a ha).1.self_of_nhds,
    fun y hy r hr a ha => (hG y hy r hr a ha).2⟩⟩

namespace Geo
variable (C : Geo H δ J k e)
include C

theorem on_base (hy : y ∈ disk) : base J y ∈ Frame.base H := C.tubeChart.bij.mapsTo hy

theorem unique (hy : y ∈ disk) (hr : |r| < δ) (hs : |s| < δ)
    (h : H (tube H (base J y) r) = H (tube H (base J y) s)) : r = s := by
  obtain ⟨b,hb,hb'⟩ := C.tubeChart.transverse
  let f (r : ℝ) := H (tube H (base J y) r)
  have hd (r) (hr : r ∈ Ioo (-δ) δ) : 0 < deriv f r :=
    hb.trans_le (hb' y hy r (abs_lt.mpr hr))
  have hm : StrictMonoOn f (Ioo (-δ) δ) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun r h₁ => (differentiableAt_of_deriv_ne_zero (hd r h₁).ne').continuousAt.continuousWithinAt)
      (fun r h₁ => hd r (interior_subset h₁))
  exact hm.injOn (abs_lt.mp hr) (abs_lt.mp hs) h

def atHeight (y : Y) (s : ℝ) := Coordinates.lift H C.g (base J y,s)

theorem near (hy : y ∈ disk) (hs : |s| < 2*e) : Nice H δ C.g (base J y) s :=
  C.nice _ (C.on_base hy) s hs

theorem val (hy : y ∈ disk) (hs : |s| < 2*e) : H (C.atHeight y s) = s :=
  (C.near hy hs).2.1

theorem small (hy : y ∈ disk) (hs : |s| < 2*e) : |C.g (base J y,s)| < δ/2 :=
  (C.near hy hs).2.2.1

theorem ne (hy : y ∈ disk) (hs : |s| < 2*e) : C.atHeight y s ≠ 0 :=
  (C.near hy hs).2.2.2

theorem trace (hy : y ∈ disk) (hs : |s| < 2*e) (hv : InBall H δ V) :
    V (C.atHeight y s) = V (base J y) :=
  inner_trace hv (C.on_base hy) (C.small hy hs)

theorem atHeight_eq (hy : y ∈ disk) (hr : |r| < δ) (hs : |s| < 2*e)
    (h : H (tube H (base J y) r) = s) : r = C.g (base J y,s) :=
  C.unique hy hr ((C.small hy hs).trans (half_lt_self C.tubeChart.width))
    (h.trans (C.val hy hs).symm)


theorem base_sm (hy : y ∈ disk) : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ (base J) z := by
  filter_upwards [C.tubeChart.smooth y hy] with z hz
  exact hz.prodMk (contDiffAt_const.sub Angular.dotCont.contDiffAt)

theorem ht_sm (hy : y ∈ disk) (hs : |s| < 2*e) :
    ∀ᶠ w in 𝓝 (y,s), ContDiffAt ℝ ∞ (fun z : Y × ℝ => C.atHeight z.1 z.2) w := by
  let f (z : Y × ℝ) := (base J z.1,z.2)
  have hf : ∀ᶠ w in 𝓝 (y,s), ContDiffAt ℝ ∞ f w := by
    filter_upwards [continuousAt_fst.eventually (C.base_sm hy)] with w hw
    exact (hw.comp w contDiffAt_fst).prodMk contDiffAt_snd
  filter_upwards [hf,hf.self_of_nhds.continuousAt.eventually (C.near hy hs).1] with w hw hw'
  exact hw'.comp w hw

theorem bound (hy : y ∈ disk) (hv : InBall H δ V) (hs : |s| < 1) :
    |-(e * (V (base J y) + s))| < 2*e := by
  rw [abs_neg,abs_mul,abs_of_pos C.he,mul_comm (2:ℝ)]
  exact mul_lt_mul_of_pos_left ((abs_add_le _ _).trans_lt (by
    linarith [trace_bound hv (C.on_base hy).1])) C.he

theorem g_at (hy : y ∈ disk) (hs : |s| < 2*e) (ha : 0 < a) :
    C.G (Frame.dilate a (C.atHeight y s)) = (y,C.g (base J y,s),a) :=
  C.left y hy _ ((C.small hy hs).trans (half_lt_self C.tubeChart.width)) _ ha

theorem g_near (hy : y ∈ disk) (hs : |s| < 2*e) (ha : 0 < a) :
    ∀ᶠ w in 𝓝 (Frame.dilate a (C.atHeight y s)), frame H J (C.G w) = w ∧
      ContDiffAt ℝ ∞ C.G w ∧ |(C.G w).2.1| < δ/2 ∧ 0 < (C.G w).2.2 ∧ w ≠ 0 := by
  have hr := C.right y hy _ ((C.small hy hs).trans (half_lt_self C.tubeChart.width)) _ ha
  have he := C.g_at hy hs ha
  let w := Frame.dilate a (C.atHeight y s)
  have hn : w ≠ 0 := Submission.Lib.CliffordGraph.move_ne
    Submission.Lib.CliffordStationary.trivial ha (C.ne hy hs)
  have hc : ContinuousAt C.G w := hr.self_of_nhds.2.continuousAt
  have h₁ : |(C.G w).2.1| < δ/2 := by rw [show C.G w = _ from he]; exact C.small hy hs
  have h₂ : 0 < (C.G w).2.2 := by rw [show C.G w = _ from he]; exact ha
  filter_upwards [hr,hc.snd.fst.abs.eventually (gt_mem_nhds h₁),
    hc.snd.snd.eventually (lt_mem_nhds h₂),isOpen_compl_singleton.mem_nhds hn]
    with p hp h₃ h₄ h₅ using ⟨hp.1,hp.2,h₃,h₄,h₅⟩

theorem from_section (hs : 0 ≤ q.2) (hn : q ≠ 0) (hz : H q = 0) :
    ∃ p ∈ Frame.base H, ∃ a : ℝ, 0 < a ∧ q = Frame.dilate a p := by
  have h : 0 < dot q.1 q.1 + q.2 := by
    by_cases hx : q.1 = 0
    · exact add_pos_of_nonneg_of_pos (dot_nonneg _) (hs.lt_of_ne
        (fun h => hn (Prod.ext hx h.symm)))
    exact add_pos_of_pos_of_nonneg ((dot_nonneg _).lt_of_ne (Ne.symm
      (mt (dot_eq_zero _).mp hx))) hs
  let a := Real.sqrt (dot q.1 q.1 + q.2)
  have ha : 0 < a := Real.sqrt_pos.mpr h
  have hsq : a ^ 2 = _ := Real.sq_sqrt h.le
  refine ⟨Frame.dilate a⁻¹ q,⟨⟨mul_nonneg (sq_nonneg _) hs,?_⟩,?_⟩,a,ha,?_⟩
  · change dot (a⁻¹ • q.1) (a⁻¹ • q.1) + (a⁻¹)^2 * q.2 = 1
    rw [dot_left,dot_right,← mul_assoc,← _root_.sq,← mul_add,← hsq,inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ ha.ne')]
  · exact (C.hh.homog q.1 q.2 hs _ (inv_pos.mpr ha)).trans (by rw [Prod.mk.eta,hz,mul_zero])
  · unfold Frame.dilate
    simp only [smul_inv_smul₀ ha.ne',inv_pow, mul_inv_cancel_left₀ (pow_ne_zero 2 ha.ne')]

def Represented (H : Profile) (δ : ℝ) (J : Y → X) (q : Point) :=
  ∃ y ∈ disk, ∃ r : ℝ, |r| < δ ∧ ∃ a : ℝ, 0 < a ∧ q = frame H J (y,r,a)

theorem from_support (hs : 0 ≤ q.2) (hv : InBall H δ V) (hn : V q ≠ 0) :
    Represented H δ J q := by
  obtain ⟨p,hp,hz,r,hr,a,ha,eq⟩ := hv.2.2.1 q hs hn
  obtain ⟨y,hy,rfl⟩ := C.tubeChart.bij.surjOn (show p ∈ Frame.base H from ⟨hp,hz⟩)
  exact ⟨y,hy,r,hr,a,ha,eq⟩

theorem represent (hv : InBall H δ V) (hw : InBall H δ B) (hs : |s| < e)
    (hq : 0 ≤ q.2) (hn : q ≠ 0) (hz : (H + e • V + s • B) q = 0) :
    ∃ y ∈ disk, ∃ a : ℝ, 0 < a ∧
      q = Frame.dilate a (C.atHeight y (-(e * V (base J y) + s * B (base J y)))) ∧
      |-(e * V (base J y) + s * B (base J y))| < 2*e := by
  have hr : Represented H δ J q := by
    by_cases hV : V q ≠ 0
    · exact C.from_support hq hv hV
    by_cases hB : B q ≠ 0
    · exact C.from_support hq hw hB
    simp only [not_not] at hV hB
    simp [hV,hB] at hz
    obtain ⟨p,hp,a,ha,he⟩ := C.from_section hq hn hz
    obtain ⟨y,hy,rfl⟩ := C.tubeChart.bij.surjOn hp
    refine ⟨y,hy,0,by simpa using C.tubeChart.width,a,ha,?_⟩
    simpa only [Frame.dilate,frame,Frame.tube_zero] using he
  obtain ⟨y,hy,r,hr,a,ha,rfl⟩ := hr
  let p := tube H (base J y) r
  have hp : 0 ≤ p.2 := (C.on_base hy).1.1
  have hu := var_add (var_add (varH C.hh) hv.1 e) hw.1 s
  have he : a * (H + e • V + s • B) p = 0 := (hu.2.1 _ _ hp a ha).symm.trans hz
  have h₀ := (mul_eq_zero.mp he).resolve_left ha.ne'
  have hi : H p = -(e * V p + s * B p) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h₀
    linarith
  have h₁ : |H p| < 2*e := by
    rw [hi, abs_neg]
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul,abs_mul,abs_of_pos C.he]
    have h₂ := mul_le_of_le_one_right C.he.le (tube_bound hv (C.on_base hy) hr)
    have h₃ := mul_le_of_le_one_right (abs_nonneg s) (tube_bound hw (C.on_base hy) hr)
    change e * |V p| ≤ e at h₂
    change |s| * |B p| ≤ |s| at h₃
    linarith
  have hr' := C.atHeight_eq hy hr h₁ rfl
  have hp' : p = C.atHeight y (H p) := congrArg (tube H (base J y)) hr'
  have h₂ : V p = V (base J y) := (congrArg V hp').trans (C.trace hy h₁ hv)
  have h₃ : B p = B (base J y) := (congrArg B hp').trans (C.trace hy h₁ hw)
  rw [h₂,h₃] at hi
  refine ⟨y,hy,a,ha,?_⟩
  rw [← hi]
  exact ⟨congrArg (Frame.dilate a) hp',h₁⟩

