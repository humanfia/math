import Submission.Obl.Clifford__collarJetBounds.Collar.Energy
import Submission.Lib.CliffordStationary.Multiplier

/-!
# Physical height coordinates near a rim zero

Use the radius and section point of a general base point, retaining all five
spatial coordinates. Adjoining its level makes the map square. This also
gives a smooth ambient extension at negative heights.
-/
open Submission.Lib
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Filter Set Metric
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.Collar

open Submission.Lib.CliffordJets Submission.Lib.CliffordReturn

variable {H V : Profile} {p : Point} {δ r a : ℝ}

def scalePoint (a : ℝ) (p : Point) : Point := (a • p.1, a^2 * p.2)

def flow (H : Profile) (u : Point) (r : ℝ) : Point :=
  (radius u • (tube H (project u) r).1, u.2)

def straight (H : Profile) (z : Point × ℝ) : Point × ℝ :=
  (flow H z.1 z.2, H z.1)

def rim : Set Point := {p | p ∈ unitSection ∧ p.2 = 0}

theorem compact_rim : IsCompact rim := section_compact.inter_right
  (isClosed_eq continuous_snd continuous_const)

theorem section_radius (hp : p ∈ unitSection) : radius p = 1 := by
  delta radius
  rw [hp.2,Real.sqrt_one]

theorem project_section (hp : p ∈ unitSection) : project p = p := by
  simp [project,section_radius hp]

theorem tube_zero (H : Profile) (p : Point) : tube H p 0 = p := by
  delta tube; simp

theorem flow_zero (H : Profile) (hr : 0 < radius p) : flow H p 0 = p := by
  simp [flow,tube_zero,project,smul_smul,mul_inv_cancel₀ hr.ne']

theorem radius_scale (ha : 0 < a) (p : Point) : radius (scalePoint a p) = a * radius p := by
  change Real.sqrt (dot (a • p.1) (a • p.1) + a^2 * p.2) = _
  rw [dot_left,dot_right,← mul_assoc,← sq,← mul_add, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq ha.le]
  rfl

theorem scale_flow (H : Profile) (hp : p ∈ unitSection) (ha : 0 < a) (r : ℝ) :
    flow H (scalePoint a p) r = scalePoint a (tube H p r) := by
  have h : radius (scalePoint a p) = a := by rw [radius_scale ha,section_radius hp,mul_one]
  have hu : project (scalePoint a p) = p := by
    delta project
    rw [h]
    change (a⁻¹ • a • p.1, a⁻¹ ^ 2 * (a^2 * p.2)) = p
    rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul,← mul_assoc,inv_pow,
      inv_mul_cancel₀ (sq_pos_of_pos ha).ne',one_mul]
  rw [flow,hu,h]
  rfl

def beta (p : Point) := (dot p.1 p.1 + Real.smoothTransition (2*p.2-1))⁻¹

theorem denom_pos (hp : p ∈ unitSection) :
    0 < dot p.1 p.1 + Real.smoothTransition (2*p.2-1) := by
  rcases (dot_nonneg p.1).eq_or_lt with h | h
  · have he : p.2 = 1 := by linarith [hp.2]
    rw [he,Real.smoothTransition.one_of_one_le (by norm_num),← h]
    norm_num
  · exact add_pos_of_pos_of_nonneg h (Real.smoothTransition.nonneg _)

theorem transition_smooth : ContDiff ℝ ∞ Real.smoothTransition :=
  Real.smoothTransition.contDiff

theorem tube_smooth (hh : Admissible H) (hp : p ∈ unitSection) :
    ∀ᶠ z in 𝓝 (p,(0:ℝ)), ContDiffAt ℝ ∞ (fun y : Point × ℝ => tube H y.1 y.2) z := by
  have hc : Continuous (fun y : Point × ℝ =>
      dot y.1.1 y.1.1 + Real.smoothTransition (2*y.1.2-1)) := by
    have := transition_smooth.continuous
    delta dot
    fun_prop
  have hd := (hc.tendsto (p,0)).eventually (lt_mem_nhds (denom_pos hp))
  filter_upwards [hd,continuousAt_fst.eventually
    (CliffordJacobi.regular_near hh.smooth (section_ne hp))] with z hz hq
  have hg := (CliffordStationary.gx_smooth hq).comp z
    (contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := z))
  have hb : ContDiffAt ℝ ∞ (fun y : Point × ℝ => beta y.1) z := by
    have := transition_smooth
    have ht : ContDiffAt ℝ ∞ (fun y : Point × ℝ => dot y.1.1 y.1.1 +
        Real.smoothTransition (2*y.1.2-1)) z := by
      clear *- z this; delta dot; fun_prop
    exact ht.inv (ne_of_gt hz)
  let v (y : Point × ℝ) := gx H y.1 - (beta y.1 * dot y.1.1 (gx H y.1)) • y.1.1
  have hg' : ContDiffAt ℝ ∞ (fun y : Point × ℝ => gx H y.1) z := hg
  have hv : ContDiffAt ℝ ∞ v z := by
    have hd : ContDiff ℝ ∞ (fun t : X × X => dot t.1 t.2) := by clear *-; delta dot; fun_prop
    exact hg'.sub ((hb.mul (hd.contDiffAt.comp z (contDiffAt_fst.fst.prodMk hg'))).smul contDiffAt_fst.fst)
  let b (y : Point × ℝ) := 1 + beta y.1 * y.2^2 * dot (v y) (v y)
  have hb' : ContDiffAt ℝ ∞ b z := by
    have hd : ContDiff ℝ ∞ (fun t : X => dot t t) := by clear *-; delta dot; fun_prop
    exact contDiffAt_const.add ((hb.mul (contDiffAt_snd.pow 2)).mul (hd.contDiffAt.comp z hv))
  have hp' : 0 < b z := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (mul_nonneg (inv_pos.mpr hz).le (sq_nonneg _)) (dot_nonneg _))
  have h₁ := (hb'.sqrt hp'.ne').inv (Real.sqrt_pos.mpr hp').ne'
  exact (h₁.smul ((contDiffAt_fst.fst).add (contDiffAt_snd.smul hv))).prodMk contDiffAt_fst.snd

theorem straight_smooth (hh : Admissible H) (hp : p ∈ unitSection) :
    ∀ᶠ z in 𝓝 (p,(0:ℝ)), ContDiffAt ℝ ∞ (straight H) z := by
  have hr : 0 < radius p := (section_radius hp).symm ▸ zero_lt_one
  have h := project_pull (S := ∅) (by simp) hr
  let f : Point × ℝ → Point × ℝ := fun z => (project z.1,z.2)
  have ht : Tendsto f (𝓝 (p,0)) (𝓝 (p,0)) := by
    have hf : ContinuousAt f (p,0) :=
      (h.smooth.self_of_nhds.2.continuousAt.tendsto.comp (continuous_fst.tendsto (p,(0:ℝ)))).prodMk_nhds (continuous_snd.tendsto _)
    simpa only [f,project_section hp] using hf.tendsto
  filter_upwards [ht.eventually (tube_smooth hh hp),continuousAt_fst.eventually h.smooth,
    continuousAt_fst.eventually (CliffordJacobi.regular_near hh.smooth (section_ne hp))]
    with z ht' hs hq
  have hf : ContDiffAt ℝ ∞ f z := (hs.2.comp z contDiffAt_fst).prodMk contDiffAt_snd
  exact (((hs.1.comp z contDiffAt_fst).smul (ht'.comp z hf).fst).prodMk
    contDiffAt_fst.snd).prodMk (hq.comp z contDiffAt_fst)

theorem flow_deriv (hh : Admissible H) (hp : p ∈ rim) (hz : H p = 0) :
    HasDerivAt (flow H p) ((gx H p,0) : Point) 0 := by
  have h := (CliffordJacobi.regular_near hh.smooth (section_ne hp.1)).self_of_nhds
  have h₁ := euler (x := p.1) (s := p.2) hh.homog hp.1.1 (h.differentiableAt (by simp))
  have he : dot p.1 (gx H p) = 0 := by
    change dot p.1 (gx H p) + 2 * p.2 * ds H p = H p at h₁
    rw [hz,hp.2,mul_zero,zero_mul,add_zero] at h₁
    exact h₁
  let g := gx H p
  let R (r : ℝ) := 1 + beta p * r^2 * dot g g
  have hR : HasDerivAt R 0 0 := by
    simpa [R] using ((((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (beta p)).mul_const
      (dot g g)).const_add 1
  have h₀ : R 0 = 1 := by simp [R]
  have hi : HasDerivAt (fun r => (Real.sqrt (R r))⁻¹) 0 0 := by
    simpa only [Pi.inv_def,zero_div,neg_zero] using
      ((hR.sqrt (by simp [h₀])).inv (by simp [h₀]))
  have h₂ : HasDerivAt (fun r : ℝ => p.1 + r • g) g 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const g).const_add p.1
  have hf : flow H p = fun r => ((Real.sqrt (R r))⁻¹ • (p.1 + r • g),p.2) := by
    funext r
    rw [flow,project_section hp.1,section_radius hp.1,one_smul]
    delta tube
    simp only [he,mul_zero,
      zero_smul,sub_zero,R,beta,g]
  rw [hf]
  simpa [h₀] using (hi.smul h₂).prodMk (hasDerivAt_const (0:ℝ) p.2)

theorem straight_deriv (hh : Admissible H) (hp : p ∈ rim) (hz : H p = 0)
    (w : Point × ℝ) :
    fderiv ℝ (straight H) (p,0) w =
      (w.1 + w.2 • (gx H p,(0:ℝ)),fderiv ℝ H p w.1) := by
  have hs := ((straight_smooth hh hp.1).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h := (CliffordJacobi.regular_near hh.smooth (section_ne hp.1)).self_of_nhds
  have hr : 0 < radius p := by rw [section_radius hp.1]; exact one_pos
  have he : (fun q : Point => (q,H q)) =ᶠ[𝓝 p] straight H ∘ fun q => (q,0) := by
    filter_upwards [(radius_smooth (Real.sqrt_pos.mp hr)).continuousAt.eventually (lt_mem_nhds hr)]
      with q hq
    exact Prod.ext (flow_zero H hq).symm rfl
  have hx := (hs.comp p (hasFDerivAt_prodMk_left p (0:ℝ))).congr_of_eventuallyEq he
  have hx' : fderiv ℝ (straight H) (p,0) (w.1,0) = (w.1,fderiv ℝ H p w.1) :=
    DFunLike.congr_fun (hx.unique ((hasFDerivAt_id _).prodMk
      (h.differentiableAt (by simp)).hasFDerivAt)) w.1
  have ht : fderiv ℝ (straight H) (p,0) (0,1) = ((gx H p,0),0) :=
    (hs.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) p).prodMk
      (hasDerivAt_id' 0))).unique ((flow_deriv hh hp hz).prodMk (hasDerivAt_const _ (H p)))
  have hw : w = (w.1,0) + w.2 • ((0,1) : Point × ℝ) := by simp [Prod.mk_add_mk]
  calc
    _ = fderiv ℝ (straight H) (p,0) ((w.1,0) + w.2 • ((0,1) : Point × ℝ)) := congrArg _ hw
    _ = _ := by rw [map_add,map_smul,hx',ht]; simp [Prod.mk_add_mk]

theorem straight_inj (hh : Admissible H) (hp : p ∈ rim) (hz : H p = 0) :
    Function.Injective (fderiv ℝ (straight H) (p,0)) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [straight_deriv hh hp hz] at hw
  have h₁ : w.1 + w.2 • (gx H p,(0:ℝ)) = 0 := congrArg Prod.fst hw
  have h₂ : fderiv ℝ H p w.1 = 0 := congrArg Prod.snd hw
  have h₃ := congrArg (fderiv ℝ H p) h₁
  rw [map_add,map_smul,map_zero,h₂,zero_add,smul_eq_mul,fderiv_dot] at h₃
  have ht := (mul_eq_zero.mp h₃).resolve_right
    (hh.regular p hp.1.1 (section_ne hp.1) hz).ne'
  rw [ht,zero_smul,add_zero] at h₁
  exact Prod.ext h₁ ht

theorem inverse_near {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] {L : T → T} {x : T}
    (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ L y)
    (hi : Function.Injective (fderiv ℝ L x)) :
    ∃ g : T → T, (∀ᶠ y in 𝓝 x, g (L y) = y) ∧
      ∀ᶠ z in 𝓝 (L x), L (g z) = z ∧ ContDiffAt ℝ ∞ g z := by
  have h := hs.self_of_nhds
  let d := fderiv ℝ L x
  have hj : Function.Surjective d.toLinearMap := LinearMap.injective_iff_surjective.mp hi
  let D := ContinuousLinearEquiv.ofBijective d (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hj)
  have he : HasFDerivAt L (D : T →L[ℝ] T) x := (h.differentiableAt (by simp)).hasFDerivAt
  let e := h.toOpenPartialHomeomorph L he (by simp)
  have ht : L x ∈ e.target := h.image_mem_toOpenPartialHomeomorph_target he (by simp)
  have hp : e.symm (L x) = x := e.left_inv (h.mem_toOpenPartialHomeomorph_source he (by simp))
  have hd : d.IsInvertible := ⟨D,rfl⟩
  have hv := (deriv_smooth h).continuousAt.eventually hd.eventually_nhds
  have hu : Tendsto e.symm (𝓝 (L x)) (𝓝 x) := by
    have hv' := (e.symm.continuousAt ht).tendsto
    rw [hp] at hv'
    exact hv'
  refine ⟨e.symm, (h.hasStrictFDerivAt he (by simp)).eventually_left_inverse,?_⟩
  filter_upwards [e.open_target.mem_nhds ht,hu.eventually hs,hu.eventually hv] with y hy h₁ h₂
  obtain ⟨E,hE⟩ := h₂
  refine ⟨e.right_inv hy,e.contDiffAt_symm (f₀' := E) hy ?_ h₁⟩
  rw [hE]
  exact (h₁.differentiableAt (by simp)).hasFDerivAt

end Submission.Obl.Clifford__collarJetBounds.Collar
