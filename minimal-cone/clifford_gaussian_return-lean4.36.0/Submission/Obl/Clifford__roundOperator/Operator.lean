import Submission.Obl.Clifford__roundOperator.Model

/-! Construct the operator from a smooth family of sections of the spherical projection. -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordReturn Submission.Lib.CliffordRound
  Submission.Lib.CliffordSobolev
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Submission.Obl.Clifford__roundOperator


namespace Model
variable {k : ℕ} (M : Model k)

structure Chart (M : Model k) (e : ℝ) : Prop where
  pos : 0 < e
  sm : ∀ p ∈ shell k, ∀ᶠ w in 𝓝 (p,(0:ℝ)), ContDiffAt ℝ ∞ M.γ w
  good : ∀ p ∈ shell k, ∀ c : ℝ, |c| < 1 → M.Good (M.γ (p,c))
  proj : ∀ p ∈ shell k, ∀ c : ℝ, |c| < 1 → M.P (M.γ (p,c)) = p
  scale : ∀ p ∈ shell k, M.R (M.γ (p,0)) = e
  level : ∀ p ∈ shell k, ∀ c : ℝ, |c| < 1 → M.F (M.γ (p,c)) = -e * c

def sectionMap (p : Pt k) := M.γ (p,0)

def K (p : Pt k) (i : Spin k) :=
  fderiv ℝ M.sectionMap p (Angular.turn i p)

def corr (p : Pt k) :=
  completion (fun i => M.L i (M.sectionMap p)) (M.K p)

def point (z : Args k) := M.γ (z.2.1,z.2.2.1)

def op : Operator k where
  A z := M.main (M.point z) z.2.2.1 z.2.2.2 + M.corr z.2.1
  B z := pair (M.slope (M.point z) z.2.2.1 z.2.2.2) (M.lower (M.point z) z.2.2.1 z.2.2.2)
    - (M.t + z.1) * M.D (M.point z)

variable {M} {e : ℝ} {p : Pt k} {u : Fn k}

theorem Chart.good₀ (h : M.Chart e) (hp : p ∈ shell k) : M.Good (M.sectionMap p) :=
  h.good p hp 0 (by simp)

theorem Chart.sm₀ (h : M.Chart e) (hp : p ∈ shell k) :
    ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ M.sectionMap y := by
  have hs : ContDiff ℝ ∞ (fun y : Pt k => (y,(0:ℝ))) := by fun_prop
  filter_upwards [(hs.continuous.tendsto p).eventually (h.sm p hp)] with y hy
  exact hy.comp y hs.contDiffAt

theorem Chart.lift_rot (h : M.Chart e) (hp : p ∈ shell k) {f : W k → ℝ} {v : Fn k}
    (hf : ∀ q ∈ shell k, ContDiffAt ℝ ∞ f (M.sectionMap q)) (hv : Smooth v)
    (he : ∀ q ∈ shell k, f (M.sectionMap q) = v q) (i : Spin k) :
    fderiv ℝ f (M.sectionMap p) (M.K p i) = rot i v p := by
  have hd : Smooth (f ∘ M.sectionMap) := fun q hq =>
    (hf _ hq).comp q (h.sm₀ hq).self_of_nhds
  rw [rot, ← Submission.Lib.CliffordRotations.rot_congr hd hv he i hp]
  rw [Angular.rot, fderiv_comp p ((hf _ hp).differentiableAt (by simp))
    ((h.sm₀ hp).self_of_nhds.differentiableAt (by simp))]
  rfl

theorem Chart.tangent (h : M.Chart e) (hp : p ∈ shell k) (i : Spin k) :
    dot (M.K p i) (grad M.F (M.sectionMap p)) = 0 := by
  change dot _ (vec (fderiv ℝ M.F (M.sectionMap p))) = 0
  rw [vec_eval,h.lift_rot hp (v := 0) (fun _ hq => (h.good₀ hq).self_of_nhds.1.1)
    (fun _ _ => contDiffAt_const)
    (fun q hq => (h.level q hq 0 (by simp)).trans (mul_zero _)) i]
  simp [rot,Angular.rot]

theorem Chart.nonzero (h : M.Chart e) (hp : p ∈ shell k) :
    grad M.F (M.sectionMap p) ≠ 0 := by
  intro hz
  have hs := (h.sm p hp).self_of_nhds.differentiableAt (by simp)
  have hd := hs.hasFDerivAt.comp_hasDerivAt (f := fun c : ℝ => (p,c)) 0
    ((hasDerivAt_const (0:ℝ) p).prodMk (hasDerivAt_id' _))
  have hf := ((h.good₀ hp).self_of_nhds.1.1.differentiableAt (by simp)).hasFDerivAt
  have he : M.F ∘ (M.γ ∘ fun c : ℝ => (p,c)) =ᶠ[𝓝 (0:ℝ)] fun c => -e * c := by
    filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds
      (show |(0:ℝ)| < 1 by simp))] with c hc using h.level p hp c hc
  have he' := (hf.comp_hasDerivAt 0 hd).unique
    (((hasDerivAt_id' (0:ℝ)).const_mul (-e)).congr_of_eventuallyEq he)
  rw [← vec_eval,show vec (fderiv ℝ M.F (M.sectionMap p)) = 0 from hz] at he'
  simp [dot_def,h.pos.ne'] at he'

theorem Chart.relation (h : M.Chart e) (hp : p ∈ shell k) (hu : Smooth u) (i : Spin k) :
    (∑ j, rot j u p * M.L j (M.sectionMap p) (M.K p i)) = rot i u p := by
  have hd : ∀ q ∈ shell k, ContDiffAt ℝ ∞ (u ∘ M.P) (M.sectionMap q) := by
    intro q hq
    have hr := (h.good₀ hq).self_of_nhds
    exact (hu _ hr.2).comp _ hr.1.2.2.1
  have he (q) (hq : q ∈ shell k) : M.P (M.sectionMap q) = q := h.proj q hq 0 (by simp)
  rw [← h.lift_rot hp hd hu (fun q hq => congrArg u (he q hq)) i,
    (pull (h.good₀ hp) hu).fderiv,he p hp,sum_apply]
  rfl

theorem Chart.positive (h : M.Chart e) (hp : p ∈ shell k) (z : E (Spin k)) (hz : z ≠ 0) :
    0 < ∑ i, ∑ j, M.op.A (0,p,0,0) i j * z i * z j := by
  have hs : M.slope (M.sectionMap p) 0 0 = grad M.F (M.sectionMap p) := by simp [slope]
  change 0 < ∑ i, ∑ j, (symb (M.slope (M.sectionMap p) 0 0) (M.R (M.sectionMap p))
    (fun m => M.L m (M.sectionMap p)) i j + M.corr p i j) * z i * z j
  rw [hs]
  exact positive_matrix _ _ _ (M.K p) (h.nonzero hp) ((h.scale p hp).symm ▸ h.pos)
    (h.tangent hp) z hz

theorem Chart.eval (h : M.Chart e) (hp : p ∈ shell k) (hu : Smooth u) (hc : |u p| < 1)
    (r : ℝ) :
    applyOp M.op r u p =
      curvature (M.field u) (M.γ (p,u p)) - (M.t + r) * M.D (M.γ (p,u p)) := by
  have h₀ : (∑ i, ∑ j, M.corr p i j * rot i (rot j u) p) = 0 :=
    completion_null _ _ _ (fun m j => h.relation hp (Angular.smooth.rot hu j) m)
  rw [curvature_field (h.good _ hp _ hc) hu, h.proj _ hp _ hc]
  simp only [applyOp, op, point, Pi.add_apply, add_mul,Finset.sum_add_distrib,h₀,add_zero,
    ← add_sub_assoc]


section Smoothness
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {a : A} {x : A → W k}
  {c : A → ℝ} {z : A → E (Spin k)} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem smooth_rank {v : A → E ι} {l : A → Cov ι}
    (hv : ContDiffAt ℝ ∞ v a) (hl : ContDiffAt ℝ ∞ l a) :
    ContDiffAt ℝ ∞ (fun t => rank (v t) (l t)) a := by
  exact ((ContinuousLinearMap.smulRightL ℝ (E ι) (E ι)).contDiff.contDiffAt.comp a hl).clm_apply hv

theorem smooth_pair {v : A → E ι} {l : A → Endo ι}
    (hv : ContDiffAt ℝ ∞ v a) (hl : ContDiffAt ℝ ∞ l a) :
    ContDiffAt ℝ ∞ (fun t => pair (v t) (l t)) a := by
  change ContDiffAt ℝ ∞ (fun t => dot (v t) (v t) * (∑ i, l t (axis i) i) -
    dot (v t) (l t (v t))) a
  unfold dot
  fun_prop

theorem reg.sm_slope (h : M.reg (x a)) (hx : ContDiffAt ℝ ∞ x a)
    (hc : ContDiffAt ℝ ∞ c a) (hz : ContDiffAt ℝ ∞ z a) :
    ContDiffAt ℝ ∞ (fun t => M.slope (x t) (c t) (z t)) a := by
  apply (((smooth_grad h.1).comp a hx).add (hc.smul ((smooth_grad h.2.1).comp a hx))).add
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hz i).smul ((h.smoothRow i).comp a hx)

theorem reg.sm_lower (h : M.reg (x a)) (hx : ContDiffAt ℝ ∞ x a)
    (hc : ContDiffAt ℝ ∞ c a) (hz : ContDiffAt ℝ ∞ z a) :
    ContDiffAt ℝ ∞ (fun t => M.lower (x t) (c t) (z t)) a := by
  refine (((deriv_smooth (smooth_grad h.1)).comp a hx).add
    ((hc.smul ((deriv_smooth (smooth_grad h.2.1)).comp a hx)).add
    (smooth_rank ((smooth_grad h.2.1).comp a hx) ?_))).add ?_
  · exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hz i).smul ((h.smoothL i).comp a hx)
  · exact ContDiffAt.sum fun i _ =>
      (contDiffAt_pi.mp hz i).smul ((deriv_smooth (h.smoothRow i)).comp a hx)

theorem reg.sm_main (h : M.reg (x a)) (hx : ContDiffAt ℝ ∞ x a)
    (hc : ContDiffAt ℝ ∞ c a) (hz : ContDiffAt ℝ ∞ z a) :
    ContDiffAt ℝ ∞ (fun t => M.main (x t) (c t) (z t)) a :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    smooth_pair (h.sm_slope hx hc hz) (smooth_rank
      ((h.smoothRow j).comp a hx) ((h.smoothL i).comp a hx))

theorem reg.sm_corr (h : M.reg (M.sectionMap p)) (hs : ContDiffAt ℝ ∞ M.sectionMap p) :
    ContDiffAt ℝ ∞ M.corr p := by
  have hk (i : Spin k) : ContDiffAt ℝ ∞ (fun q => M.K q i) p :=
    (deriv_smooth hs).clm_apply (show ContDiffAt ℝ ∞ (Angular.turn i) p by
      unfold Angular.turn; fun_prop)
  have hr (j i : Spin k) :
      ContDiffAt ℝ ∞ (fun q => rel (fun m => M.L m (M.sectionMap q)) (M.K q) j i) p :=
    contDiffAt_const.sub (((h.smoothL i).comp p hs).clm_apply (hk j))
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    ContDiffAt.sum fun m _ => (hr m i).mul (hr m j)

theorem Chart.coeffs (h : M.Chart e) (hp : p ∈ shell k) :
    ∀ᶠ z in 𝓝 ((0,p,0,0) : Args k), ContDiffAt ℝ ∞ M.op.A z ∧ ContDiffAt ℝ ∞ M.op.B z := by
  let w : Args k := (0,p,0,0)
  have hs : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ M.point z := by
    have ht : ContDiff ℝ ∞ (fun z : Args k => (z.2.1,z.2.2.1)) := by fun_prop
    filter_upwards [(ht.continuous.tendsto w).eventually (h.sm p hp)] with z hz
    exact hz.comp z ht.contDiffAt
  have hp' : ContDiffAt ℝ ∞ (fun z : Args k => z.2.1) w := by fun_prop
  have hg := h.good₀ hp
  have hi : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ M.corr q := by
    filter_upwards [h.sm₀ hp,(h.sm₀ hp).self_of_nhds.continuousAt.eventually hg] with q hq hq'
    exact hq'.1.sm_corr hq
  filter_upwards [hs,hs.self_of_nhds.continuousAt.eventually hg,
    hp'.continuousAt.eventually hi] with z hz h₀ h₁
  have hc : ContDiffAt ℝ ∞ (fun z : Args k => z.2.2.1) z := by fun_prop
  have hv : ContDiffAt ℝ ∞ (fun z : Args k => z.2.2.2) z := by fun_prop
  exact ⟨(h₀.1.sm_main hz hc hv).add (h₁.comp z contDiffAt_snd.fst),
    (smooth_pair (h₀.1.sm_slope hz hc hv) (h₀.1.sm_lower hz hc hv)).sub
      ((contDiffAt_const.add contDiffAt_fst).mul (h₀.1.2.2.2.comp z hz))⟩

end Smoothness

