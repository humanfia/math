import Submission.Obl.Clifford__roundOperator
import Submission.Lib.CliffordPrescribedPath
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! # Rescaling the reference profile

For operator scale l and permitted amplitude e, multiply the reference
profile by a = √l/e. The tube radius changes from δ to δ/a and the graph
directions are unchanged. The resulting geometry has amplitude √l. -/
open CliffordGaussianReturn hiding disk
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGauge (InBall unitSection Point tube)
open Submission.Lib.CliffordRound
open Submission.Lib.CliffordPrescribedPath (residual OnPath Detected Allowed)
open Submission.Obl.Clifford__roundOperator
open Submission.Obl.Clifford__interiorJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedRoundOperator.Round

variable {H V W : Profile} {δ e t a b r s : ℝ} {J : Y → X} {k N : ℕ}

theorem gx_scale (a : ℝ) (H : Profile) (p : Point) : gx (a • H) p = a • gx H p := by
  unfold gx
  rw [fderiv_const_smul_field]
  rfl

theorem tube_scale (a : ℝ) (H : Profile) (p : Point) (r : ℝ) :
    tube (a • H) p r = tube H p (a*r) := by
  have h : ∀ d : ℝ, a • gx H p - (d * dot p.1 (a • gx H p)) • p.1 =
      a • (gx H p - (d * dot p.1 (gx H p)) • p.1) := by
    intro d
    rw [dot_right,smul_sub,smul_smul,mul_left_comm d a]
  simp only [tube,gx_scale,h]
  simp only [dot_left,dot_right,smul_smul]
  congr 3
  all_goals ring_nf

theorem zero_iff (ha : 0 < a) (p : Point) : (a • H) p = 0 ↔ H p = 0 := by
  simp [ha.ne']

theorem scale_admissible (ha : 0 < a) (hh : Admissible H) : Admissible (a • H) := by
  refine ⟨contDiffOn_const.smul hh.smooth,?_,?_,?_,?_,?_⟩
  · intro x s hs c hc
    simp only [Pi.smul_apply,smul_eq_mul,hh.homog x s hs c hc,mul_left_comm a c]
  · intro x y s hs h
    simp only [Pi.smul_apply,hh.blocks x y s hs h]
  · intro x s hs
    simp only [Pi.smul_apply,hh.odd x s hs,smul_neg]
  · obtain ⟨x,hx,hx'⟩ := hh.nonflat
    exact ⟨x,(zero_iff ha _).mpr hx,hx'⟩
  · intro p hs hp hz
    rw [gx_scale,dot_left,dot_right]
    exact mul_pos ha (mul_pos ha (hh.regular p hs hp ((zero_iff ha _).mp hz)))

theorem tube_range (ha : 0 < a) (hr : |r| < δ/a) : |a*r| < δ := by
  rw [abs_mul,abs_of_pos ha,mul_comm]
  exact (lt_div_iff₀ ha).mp hr

theorem scale_ball (ha : 0 < a) (hv : InBall H δ V) : InBall (a • H) (δ/a) V := by
  refine ⟨hv.1,?_,?_,hv.2.2.2⟩
  · intro q hq hz r hr
    rw [tube_scale,hv.2.1 q hq ((zero_iff ha _).mp hz) _ (tube_range ha hr)]
    rw [div_div_eq_mul_div,mul_comm r]
  · intro p hs hp
    obtain ⟨q,hq,hz,r,hr,c,hc,eq⟩ := hv.2.2.1 p hs hp
    have h : |r/a| < δ/a := by rw [abs_div,abs_of_pos ha]; exact div_lt_div_of_pos_right hr ha
    refine ⟨q,hq,(zero_iff ha _).mpr hz,r/a,h,c,hc,?_⟩
    rw [tube_scale,mul_div_cancel₀ _ ha.ne']
    exact eq


def frameMap (a : ℝ) (z : Y × ℝ × ℝ) := (z.1,a*z.2.1,z.2.2)

theorem frameMap_smooth (a : ℝ) : ContDiff ℝ ∞ (frameMap a) := by unfold frameMap; fun_prop

theorem inverse_frameMap (ha : 0 < a) (z : Y × ℝ × ℝ) :
    frameMap a⁻¹ (frameMap a z) = z := by
  simp [frameMap,inv_mul_cancel_left₀ ha.ne']

theorem frame_scale (a : ℝ) (z : Y × ℝ × ℝ) :
    frame (a • H) J z = frame H J (frameMap a z) := by
  simp only [frame,frameMap,tube_scale]

theorem frame_right (ha : 0 < a) {G : Point → Y × ℝ × ℝ} {y : Y} {c : ℝ}
    (hg : ∀ᶠ p in 𝓝 (frame H J (y,a*r,c)),
      frame H J (G p) = p ∧ ContDiffAt ℝ ∞ G p) :
    ∀ᶠ p in 𝓝 (frame (a • H) J (y,r,c)),
      frame (a • H) J ((frameMap a⁻¹ ∘ G) p) = p ∧ ContDiffAt ℝ ∞ (frameMap a⁻¹ ∘ G) p := by
  rw [frame_scale]
  filter_upwards [hg] with p hp
  refine ⟨?_,(frameMap_smooth _).contDiffAt.comp p hp.2⟩
  rw [frame_scale,Function.comp_apply]
  simpa [frameMap,mul_inv_cancel_left₀ ha.ne'] using hp.1

theorem scale_chart (ha : 0 < a) (hc : TubeChart H δ J) :
    TubeChart (a • H) (δ/a) J := by
  refine ⟨div_pos hc.width ha,hc.smooth,?_,hc.blocks,hc.swap_eq,?_,?_⟩
  · simpa only [zero_iff ha] using hc.bij
  · obtain ⟨c,hc',hd⟩ := hc.transverse
    refine ⟨a*(a*c),by positivity,?_⟩
    intro y hy r hr
    let F := fun s => H (tube H (base J y) s)
    have h : (fun s => (a • H) (tube (a • H) (base J y) s)) =
        fun s => a * F (a*s) := by simp only [F,tube_scale,Pi.smul_apply,smul_eq_mul]
    rw [h,deriv_const_mul_field,deriv_comp_mul_left a F,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hd y hy _ (tube_range ha hr)) ha.le) ha.le
  · obtain ⟨G,hG⟩ := hc.inverse
    refine ⟨frameMap a⁻¹ ∘ G,?_⟩
    intro y hy r hr c hpos
    obtain ⟨hl,hu⟩ := hG y hy _ (tube_range ha hr) c hpos
    refine ⟨?_,frame_right ha hu⟩
    have ht := (frameMap_smooth a).continuous.tendsto (y,r,c)
    filter_upwards [ht.eventually hl] with z hz
    rw [frame_scale,Function.comp_apply,hz,inverse_frameMap ha]

def newHeight (a : ℝ) (g : Point × ℝ → ℝ) (z : Point × ℝ) := g (z.1,z.2/a) / a

theorem scale_nice (ha : 0 < a) {g : Point × ℝ → ℝ} {p : Point}
    (h : Nice H δ g p (s/a)) : Nice (a • H) (δ/a) (newHeight a g) p s := by
  let f : Point × ℝ → Point × ℝ := fun x => (x.1,x.2/a)
  have hL : Coordinates.lift (a • H) (newHeight a g) = Coordinates.lift H g ∘ f := by
    funext z
    simp only [Coordinates.lift,newHeight,tube_scale,mul_div_cancel₀ _ ha.ne',
      Function.comp_apply,f]
  unfold Nice
  rw [hL]
  refine ⟨?_,?_,?_,h.2.2.2⟩
  · have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
    filter_upwards [(hf.continuous.tendsto (p,s)).eventually h.1] with z hz
    exact hz.comp z hf.contDiffAt
  · change a * H (Coordinates.lift H g (p,s/a)) = s
    rw [h.2.1,mul_div_cancel₀ _ ha.ne']
  · change |g (p,s/a) / a| < _
    rw [abs_div,abs_of_pos ha,div_right_comm δ a]
    exact div_lt_div_of_pos_right h.2.2.1 ha


theorem rescale_geo {E : ℝ} (C : Geo H δ J N E) (ha : 0 < a) (he : 0 < e)
    (hb : e ≤ E) (hk : 2 ≤ k) (hsq : (a*e)^2 = scale k) :
    Nonempty (Geo (a • H) (δ/a) J k (a*e)) := by
  refine ⟨⟨scale_admissible ha C.hh,scale_chart ha C.tubeChart,hk,mul_pos ha he,hsq,
    newHeight a C.g,frameMap a⁻¹ ∘ C.G,?_,?_,?_⟩⟩
  · intro q hq s hs
    have h : q ∈ Frame.base H := ⟨hq.1,(zero_iff ha q).mp hq.2⟩
    apply scale_nice ha
    apply C.nice _ h
    rw [abs_div,abs_of_pos ha,div_lt_iff₀ ha]
    exact hs.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hb ha.le])
  · intro y hy r hr c hc
    rw [frame_scale,Function.comp_apply,show frameMap a (y,r,c) = (y,a*r,c) from rfl,
      C.left y hy (a*r) (tube_range ha hr) c hc]
    exact inverse_frameMap ha (y,r,c)
  · exact fun y hy _ hr _ hc => frame_right ha (C.right y hy _ (tube_range ha hr) _ hc)

theorem geometry (hh : Admissible H) (ht : Transverse H) (hc : TubeChart H δ J) :
    ∀ᶠ N in atTop, ∀ k e, Allowed N k e →
      ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ Nonempty (Geo (a • H) (δ/a) J k (a*e)) := by
  filter_upwards [geo_exists hh ht hc] with N hN k e h
  obtain ⟨C⟩ := hN
  have ha := div_pos (Real.sqrt_pos.mpr (scale_pos h.2.1)) h.2.2.1
  refine ⟨_,ha,(div_le_one h.2.2.1).mpr (Real.sqrt_le_iff.mpr ⟨h.2.2.1.le,h.2.2.2.2⟩),
    rescale_geo C ha h.2.2.1 h.2.2.2.1 h.2.1 ?_⟩
  rw [div_mul_cancel₀ _ h.2.2.1.ne',Real.sq_sqrt (scale_pos h.2.1).le]


theorem contract_ball (ha : 0 < a) (hle : a ≤ 1) (hv : InBall H δ V) :
    InBall H δ (a • V) := by
  refine ⟨⟨hv.1.1.const_smul a,?_,?_,?_⟩,?_,?_,?_⟩
  · intro x s hs c hc
    simp only [Pi.smul_apply,smul_eq_mul,hv.1.2.1 x s hs c hc,mul_left_comm a c]
  · intro x y s hs h
    simp only [Pi.smul_apply,hv.1.2.2.1 x y s hs h]
  · intro x s hs
    simp only [Pi.smul_apply,hv.1.2.2.2 x s hs,smul_neg]
  · intro q hq hz r hr
    simp only [Pi.smul_apply,smul_eq_mul,hv.2.1 q hq hz r hr,mul_left_comm a]
  · exact fun p hs hn => hv.2.2.1 p hs (fun h => hn ((zero_iff ha _).mpr h))
  · intro j hj p hp
    have h := (Submission.Lib.CliffordJacobi.regular_near hv.1.1
      (Frame.section_ne hp)).self_of_nhds
    rw [iteratedFDeriv_const_smul_apply (h.of_le (by simp)),norm_smul,Real.norm_eq_abs,
      abs_of_pos ha]
    exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans (hv.2.2.2 _ hj p hp)

theorem equation_scale (a l : ℝ) (H : Profile) (p : Point) :
    equation l (a • H) p = a^3 * equation l H p := by
  have hg : gx (a • H) = a • gx H := funext (gx_scale a H)
  have hd : ds (a • H) = a • ds H := by unfold ds; rw [fderiv_const_smul_field]; rfl
  have hv : velocity l (a • H) p = a • velocity l H p := by
    simp only [velocity,hg,hd,Pi.smul_apply,Prod.smul_mk,smul_eq_mul,mul_left_comm a]
  unfold equation normalSq normalTerm traceTerm
  rw [hv,hg,hd]
  simp only [fderiv_const_smul_field,Pi.smul_apply,smul_apply,
    map_smul,dot_left,dot_right,smul_eq_mul,← Finset.mul_sum]
  ring

variable {f : Submission.Lib.CliffordGraph.Scalar} {l u : ℝ}

theorem residual_scale (ha : 0 < a) (f : Submission.Lib.CliffordGraph.Scalar)
    (t : ℝ) (H : Profile) (l u b : ℝ) (V : Profile) (p : Point) :
    residual f t (a • H) l u b (a • V) p = a^3 * residual f t H l u b V p := by
  simp only [Submission.Lib.CliffordPrescribedPath.residual,Submission.Lib.CliffordGauge.residual,equation_scale,
    Submission.Lib.CliffordPrescribedPath.force,Submission.Lib.CliffordJacobi.Q,
    gx_scale,dot_left,dot_right]
  rw [← mul_assoc a a,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]
  ring

theorem scale_path (ha : 0 < a) :
    OnPath f t (a • H) l u b (a • H + (a*e) • V) ↔ OnPath f t H l u b (H + e • V) := by
  rw [mul_smul,← smul_add]
  simp only [OnPath,zero_iff ha,residual_scale ha,mul_eq_zero,pow_ne_zero 3 ha.ne',false_or]

theorem scale_test (ha : 0 < a) (hd : Detected f t H l u b (H+e • V) W) :
    Detected f t (a • H) l u b (a • H+(a*e) • V) (a • W) := by
  obtain ⟨q,hq,hz,hn⟩ := hd
  have h (s : ℝ) : a • H+(a*e) • V + s • a • W = a • (H + e • V + s • W) := by
    rw [smul_add,smul_add,mul_smul,smul_comm s a]
  refine ⟨q,hq,?_,?_⟩
  · simp only [h,zero_iff ha]; exact hz
  simp only [h,residual_scale ha]
  rw [deriv_const_mul_field]
  exact mul_ne_zero (pow_ne_zero _ ha.ne') hn


/-- The round operator conclusions, before or after a change of normalization. -/
def Conclusion (f : Submission.Lib.CliffordGraph.Scalar) (t : ℝ) (H : Profile)
    (δ : ℝ) (J : Y → X) (k : ℕ) (e s θ : ℝ) (V : Profile) : Prop :=
  ∃ Q : Operator k, Regular Q ∧
    (∀ v : Fn k, Edge v → (∀ p ∈ shell k, linear Q 0 0 v p = 0) →
      ∀ (W : Profile) (d : ℝ), 0 < d → InBall H δ W →
        (∀ p ∈ shell k, W (base J (foot p)) = d * v p) →
        ¬ Detected f t H (scale k) (θ*s) (1-θ) (H+e • V) W) ∧
    (∀ᶠ c in 𝓝[>] (0:ℝ), ∀ b : ℝ, |b| ≤ c → ∀ u : Fn k, UnitBall u →
      (∀ p ∈ shell k, applyOp Q (c*b) (c • u) p = 0) →
      ∀ V' : Profile, InBall H δ V' →
        (∀ p ∈ shell k, V' (base J (foot p)) = V (base J (foot p)) + c * u p) →
        OnPath f t H (scale k) ((θ+c*b)*s) (1-(θ+c*b)) (H+e • V'))

theorem unscale {θ : ℝ} (ha : 0 < a) (hle : a ≤ 1)
    (h : Conclusion f t (a • H) (δ/a) J k (a*e) s θ V) :
    Conclusion f t H δ J k e s θ V := by
  obtain ⟨Q,hq,hk,hp⟩ := h
  refine ⟨Q,hq,?_,?_⟩
  · intro v hv hz W d hd hw htr hdet
    apply hk v hv hz (a • W) (a*d) (mul_pos ha hd)
      (scale_ball ha (contract_ball ha hle hw)) _ (scale_test ha hdet)
    intro p hp
    rw [Pi.smul_apply,smul_eq_mul,htr p hp,mul_assoc]
  · filter_upwards [hp] with c hc b hb u hu hz V' hv htr
    exact (scale_path ha).mp (hc b hb u hu hz V' (scale_ball ha hv) htr)

/-- To prove the operator statement it suffices to construct the model
in one fixed geometry with the standard amplitude √(scale k). -/
theorem reduce_operator (f : Submission.Lib.CliffordGraph.Scalar) (t : ℝ)
    (h : ∀ {H δ J k e}, Geo H δ J k e → ∀ (s θ : ℝ) (V : Profile), InBall H δ V →
      OnPath f t H (scale k) (θ*s) (1-θ) (H+e • V) → Conclusion f t H δ J k e s θ V)
    (hh : Admissible H) (ht : Transverse H) (hc : TubeChart H δ J) :
    ∀ᶠ N in atTop, ∀ k e, Allowed N k e → ∀ s ∈ Icc 0 e, ∀ θ ∈ Icc (0:ℝ) 1,
      ∀ V, InBall H δ V → OnPath f t H (scale k) (θ*s) (1-θ) (H+e • V) →
        Conclusion f t H δ J k e s θ V := by
  filter_upwards [geometry hh ht hc] with N hN k e he s _ θ _ V hv ho
  obtain ⟨a,ha,hle,⟨C⟩⟩ := hN k e he
  exact unscale ha hle (h C s θ V (scale_ball ha hv) ((scale_path ha).mpr ho))

end Submission.Obl.Clifford__prescribedRoundOperator.Round
