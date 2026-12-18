import Submission.Lib.CliffordSobolev

/-! # Annular integration by parts

Approximate the closed shell from outside by smooth radial weights.
Each weight has zero rotational derivative. Integration by parts for
coordinate derivatives applies to the radially extended integrands.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordRotations

open Real.smoothTransition

def ramp (n : ℕ) (t : ℝ) := Real.smoothTransition (1 + t * ((n:ℝ) + 2))

theorem ramp_nonneg (n : ℕ) (t : ℝ) : 0 ≤ ramp n t := nonneg _

theorem ramp_diff (n : ℕ) : ContDiff ℝ ∞ (ramp n) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_id.mul contDiff_const))

theorem ramp_one (n : ℕ) {t : ℝ} (h : 0 ≤ t) : ramp n t = 1 :=
  one_of_one_le (le_add_of_nonneg_right (by positivity))

theorem ramp_zero (n : ℕ) {t : ℝ} (h : t ≤ -(1/2)) : ramp n t = 0 :=
  zero_of_nonpos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

theorem ramp_antitone (n : ℕ) (t : ℝ) : ramp n t ≤ ramp 0 t := by
  rcases le_total 0 t with h | h
  · rw [ramp_one n h,ramp_one 0 h]
  · exact Real.smoothTransition.monotone (by
      simp only [Nat.cast_zero,zero_add]
      nlinarith [Nat.cast_nonneg (α := ℝ) n])

theorem ramp_limit {t : ℝ} (h : t < 0) : ∀ᶠ n in atTop, ramp n t = 0 := by
  have hd : Tendsto (fun n : ℕ => (n:ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [((hd.const_mul_atTop (neg_pos.mpr h)).eventually (eventually_ge_atTop 1))]
    with n hn
  apply Real.smoothTransition.zero_of_nonpos
  linarith

def radial (n : ℕ) (t : ℝ) := ramp n (t - 1) * ramp n (2 - t)

theorem radial_diff (n : ℕ) : ContDiff ℝ ∞ (radial n) :=
  ((ramp_diff n).comp (contDiff_id.sub contDiff_const)).mul
    ((ramp_diff n).comp (contDiff_const.sub contDiff_id))


theorem radial_nonneg (n : ℕ) (t : ℝ) : 0 ≤ radial n t :=
  mul_nonneg (ramp_nonneg _ _) (ramp_nonneg _ _)

theorem radial_le (n : ℕ) (t : ℝ) : radial n t ≤ radial 0 t :=
  mul_le_mul (ramp_antitone _ _) (ramp_antitone _ _) (ramp_nonneg _ _) (ramp_nonneg _ _)

theorem radial_inside (n : ℕ) {t : ℝ} (ha : 1 ≤ t) (hb : t ≤ 2) : radial n t = 1 := by
  rw [radial,ramp_one _ (sub_nonneg.mpr ha),ramp_one _ (sub_nonneg.mpr hb),one_mul]

theorem radial_outside {t : ℝ} (h : ¬(1 ≤ t ∧ t ≤ 2)) : ∀ᶠ n in atTop, radial n t = 0 := by
  by_cases ht : t < 1
  · filter_upwards [ramp_limit (sub_neg.mpr ht)] with n hn
    rw [radial,hn,zero_mul]
  · have ht' := lt_of_not_ge (fun he => h ⟨le_of_not_gt ht,he⟩)
    filter_upwards [ramp_limit (sub_neg.mpr ht')] with n hn
    rw [radial,hn,mul_zero]

variable {ι : Type} [Fintype ι] {g : E ι → ℝ}

theorem coordinate_integral (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (i : ι) (v : E ι) :
    Integrable (fun x => x i * fderiv ℝ g x v) ∧
    (∫ x, x i * fderiv ℝ g x v) = -(v i * ∫ x, g x) := by
  have hi := hg.continuous.integrable_of_hasCompactSupport (μ := volume) hs
  have hj : Integrable (fun x => x i * fderiv ℝ g x v) :=
    ((continuous_apply i).mul
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_left
          ((hs.fderiv ℝ).comp_left (g := fun L : E ι →L[ℝ] ℝ => L v) rfl))
  have hk : Integrable (fun x => x i * g x) :=
    ((continuous_apply i).mul hg.continuous).integrable_of_hasCompactSupport hs.mul_left
  have he : (fun x : E ι => fderiv ℝ (fun p : E ι => p i) x v * g x) =
      (fun x => v i * g x) := by
    funext x
    rw [(hasFDerivAt_apply i x).fderiv]
    rfl
  refine ⟨hj,?_⟩
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun x : E ι => x i) (g := g) (v := v) (by rw [he]; exact hi.const_mul _) hj hk
    (fun x _ => (hasFDerivAt_apply i x).differentiableAt)
    (fun x _ => hg.differentiable (by simp) x), he,integral_const_mul]


open Submission.Lib.CliffordSobolev.Angular Submission.Lib.CliffordProfile

def approx (n : ℕ) (u : E ι → ℝ) (x : E ι) := radial n (dot x x) * u (proj x)

theorem approx_small (n : ℕ) (u : E ι → ℝ) {x : E ι} (hx : dot x x < 1/2) :
    approx n u =ᶠ[𝓝 x] 0 := by
  filter_upwards [dotCont.continuous.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  have hy' : dot y y < 1/2 := hy
  rw [approx,radial,ramp_zero _ (by linarith),zero_mul,zero_mul]
  rfl

theorem approx_diff (n : ℕ) (hu : smooth g) : ContDiff ℝ ∞ (approx n g) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : 0 < dot x x
  · exact ((radial_diff n).comp dotCont).contDiffAt.mul
      ((hu _ (proj_mem hx)).comp x (proj_smooth hx))
  exact contDiffAt_const.congr_of_eventuallyEq (approx_small n g (by linarith))

theorem approx_support (n : ℕ) (u : E ι → ℝ) : HasCompactSupport (approx n u) := by
  refine HasCompactSupport.intro
    (isCompact_pi_infinite (s := fun _ : ι => Icc (-2:ℝ) 2) (fun _ => isCompact_Icc))
    fun x hx => ?_
  have hb : 3 < dot x x := by
    by_contra! he
    apply hx
    intro i
    have hi : x i * x i ≤ dot x x :=
      Finset.single_le_sum (f := fun j => x j * x j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    constructor <;> nlinarith
  rw [approx,radial,ramp_zero _ (t := 2 - dot x x) (by linarith),mul_zero,zero_mul]

def mean (u : E ι → ℝ) := ∫ x in band ι, u (proj x)

theorem approx_integral (hu : smooth g) :
    Tendsto (fun n => ∫ x, approx n g x) atTop (𝓝 (mean g)) := by
  change Tendsto _ _ (𝓝 (∫ x in band ι, (g ∘ proj) x))
  rw [← integral_indicator band_compact.measurableSet]
  refine tendsto_integral_of_dominated_convergence (F := fun n => approx n g)
    (fun x => |approx 0 g x|) (fun n => (approx_diff n hu).continuous.aestronglyMeasurable)
    ((approx_diff 0 hu).continuous.integrable_of_hasCompactSupport (approx_support 0 g)).abs
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · simp only [approx,Real.norm_eq_abs,abs_mul,abs_of_nonneg (radial_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (radial_le _ _) (abs_nonneg _)
  · by_cases hx : x ∈ band ι
    · rw [indicator_of_mem hx]
      exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n => by
        change g (proj x) = approx n g x
        rw [approx,radial_inside n hx.1 hx.2,one_mul]))
    · rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [radial_outside hx] with n hn
      rw [approx,hn,zero_mul]

variable [DecidableEq ι]

theorem rot_integral (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (i : ι × ι) : (∫ x, rot i g x) = 0 := by
  obtain ⟨h₁,e₁⟩ := coordinate_integral hg hs i.1 (basisDir i.2)
  obtain ⟨h₂,e₂⟩ := coordinate_integral hg hs i.2 (basisDir i.1)
  delta rot turn
  simp only [map_sub,map_smul,smul_eq_mul]
  rw [integral_sub h₁ h₂,e₁,e₂]
  delta basisDir axis
  simp [Pi.single_apply,eq_comm]


theorem dproj_rotation {x : E ι} (hx : 0 < dot x x) (i : ι × ι) :
    fderiv ℝ proj x (turn i x) = turn i (proj x) := by
  delta turn
  rw [map_sub,map_smul,map_smul,dproj hx,dproj hx]
  ext j
  delta proj
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem rotation_dot (i : ι × ι) (x : E ι) :
    fderiv ℝ (fun p : E ι => dot p p) x (turn i x) = 0 := by
  have hd (j : ι) := hasFDerivAt_apply (𝕜 := ℝ) j x
  have hq := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hd j).fun_mul (hd j))
  have he (j : ι) : fderiv ℝ (fun p : E ι => dot p p) x (basisDir j) = x j + x j := by
    rw [show fderiv ℝ (fun p : E ι => dot p p) x = _ from hq.fderiv]
    simp only [sum_apply,add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.proj_apply,
      Finset.sum_add_distrib, ← dot_def,dot_basisDir]
  delta turn
  rw [map_sub,map_smul,map_smul,he,he,smul_eq_mul,smul_eq_mul]
  ring

theorem rot_approx (n : ℕ) (hu : smooth g) (i : ι × ι) :
    rot i (approx n g) = approx n (rot i g) := by
  funext x
  by_cases hx : 0 < dot x x
  · have hp := (proj_smooth hx).differentiableAt (by simp)
    have hd := (hu _ (proj_mem hx)).differentiableAt (by simp)
    have hr := (radial_diff n).differentiable (by simp) (dot x x)
    have hq := dotCont.differentiable (by simp) x
    change fderiv ℝ (fun p => (radial n ∘ (fun y : E ι => dot y y)) p * (g ∘ proj) p) x
      (turn i x) = _
    rw [fderiv_fun_mul (hr.comp (f := fun p : E ι => dot p p) x hq) (hd.comp x hp),fderiv_comp x hd hp,fderiv_comp (f := fun p : E ι => dot p p) x hr hq]
    simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,rotation_dot,
      map_zero,mul_zero,add_zero,dproj_rotation hx,Function.comp_apply]
    rfl
  · have h : dot x x < 1/2 := by linarith
    delta rot
    rw [(approx_small n g h).fderiv_eq,(approx_small n _ h).eq_of_nhds]
    simp

theorem mean_rot (hu : smooth g) (i : ι × ι) : mean (rot i g) = 0 := by
  have h := approx_integral (hu.rot i)
  have hz (n : ℕ) : (∫ x, approx n (rot i g) x) = 0 := by
    rw [← rot_approx n hu i]
    exact rot_integral (approx_diff n hu) (approx_support n g) i
  simp_rw [hz] at h
  exact tendsto_nhds_unique h tendsto_const_nhds


variable {f : E ι → ℝ}

omit [DecidableEq ι] in
theorem smooth_mul (hf : smooth f) (hg : smooth g) : smooth (f * g) :=
  fun p hp => (hf p hp).mul (hg p hp)

omit [DecidableEq ι] in
theorem mean_add (hf : smooth f) (hg : smooth g) :
    mean (f + g) = mean f + mean g := by
  exact integral_add (hf.projected.integrableOn_compact band_compact)
    (hg.projected.integrableOn_compact band_compact)

omit [DecidableEq ι] in
theorem mean_congr (he : ∀ p, dot p p = 1 → f p = g p) : mean f = mean g :=
  setIntegral_congr_fun band_compact.measurableSet (fun _ hp =>
    he _ (proj_mem (lt_of_lt_of_le zero_lt_one hp.1)))

theorem rot_mul (hf : smooth f) (hg : smooth g) (i : ι × ι)
    {x : E ι} (hx : dot x x = 1) :
    rot i (f * g) x = (f * rot i g + rot i f * g) x := by
  delta rot
  rw [fderiv_mul ((hf x hx).differentiableAt (by simp)) ((hg x hx).differentiableAt (by simp))]
  simp only [add_apply,smul_apply,smul_eq_mul,Pi.mul_apply,Pi.add_apply]
  ring

theorem ibp (hf : smooth f) (hg : smooth g) (i : ι × ι) :
    mean (f * rot i g) = -mean (rot i f * g) := by
  have h := mean_rot (smooth_mul hf hg) i
  rw [mean_congr (fun _ hx => rot_mul hf hg i hx),
    mean_add (smooth_mul hf (hg.rot i)) (smooth_mul (hf.rot i) hg)] at h
  exact eq_neg_of_add_eq_zero_left h

theorem smooth_word (hf : smooth f) (I : List (ι × ι)) : smooth (word I f) := by
  induction I with
  | nil => exact hf
  | cons i I ih => exact ih.rot i

theorem rot_projected (hf : smooth f) (i : ι × ι)
    {x : E ι} (hx : dot x x = 1) :
    rot i (f ∘ proj) x = rot i f x := by
  have hp : 0 < dot x x := by rw [hx]; exact zero_lt_one
  have hproj : proj x = x := by delta proj; rw [hx,Real.sqrt_one,inv_one,one_smul]
  delta rot
  rw [fderiv_comp x ((hf _ (proj_mem hp)).differentiableAt (by simp))
    ((proj_smooth hp).differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    dproj_rotation hp,hproj]

theorem rot_congr (hf : smooth f) (hg : smooth g) (he : ∀ p, dot p p = 1 → f p = g p)
    (i : ι × ι) {x : E ι} (hx : dot x x = 1) : rot i f x = rot i g x := by
  have h : f ∘ proj =ᶠ[𝓝 x] g ∘ proj := by
    have hp : 0 < dot x x := by rw [hx]; exact zero_lt_one
    filter_upwards [dotCont.continuous.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact he _ (proj_mem hy)
  rw [← rot_projected hf i hx, ← rot_projected hg i hx]
  delta rot
  rw [h.fderiv_eq]

end Submission.Lib.CliffordRotations
