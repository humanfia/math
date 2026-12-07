import Submission.Obl.Surgery__localizedTetrahedronTori.HopfPlacement
import Submission.Obl.Surgery__localizedTetrahedronTori.PageCompression
import Submission.Obl.Surgery__localizedTetrahedronTori.LinkedSpines

/-! Normal coordinates for simultaneous compression of the three holes of a
page. The longitudinal coordinate is stretched before smoothing any of the
outward unit vectors. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace PageRadial

open Submission.Lib.TetrahedronIntegral Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

def pt (t y z w : ℝ) : E := WithLp.toLp 2 ![t,y,z,w]
def axis : E := EuclideanSpace.single 0 1

def keep (b : Bool) (x : E) : E := pt (x 0) (x 1) (if b then 0 else x 2) 0

def proj (b : Bool) : E →L[ℝ] E := LinearMap.toContinuousLinearMap
  { toFun := keep b
    map_add' := fun x y ↦ by
      ext i
      fin_cases i <;> cases b <;> simp [keep,pt,PiLp.add_apply]
    map_smul' := fun a x ↦ by
      ext i
      fin_cases i <;> cases b <;> simp [keep,pt,PiLp.smul_apply] }

theorem proj_adjoint (b : Bool) : (proj b).adjoint = proj b := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff ..).2
  intro x y
  change ⟪keep b x,y⟫ = ⟪x,keep b y⟫
  cases b <;> simp [PiLp.inner_apply,Fin.sum_univ_four,keep,pt]

def long (k : ℝ) (x : E) : E := pt (k*x 0) (x 1) (x 2) (x 3)

theorem smooth_long (k : ℝ) : ContDiff ℝ ∞ (long k) := by
  apply contDiff_euclidean.mpr
  intro j
  fin_cases j <;> simp [long,pt] <;> fun_prop

def stretch (k : ℝ) (hk : k ≠ 0) : SmoothPlacement E E := SmoothPlacement.ofHomeomorph
  { toFun := long k
    invFun := long k⁻¹
    left_inv := fun x ↦ by ext i; fin_cases i <;> simp [long,pt,hk]
    right_inv := fun x ↦ by ext i; fin_cases i <;> simp [long,pt,hk]
    continuous_toFun := (smooth_long k).continuous
    continuous_invFun := (smooth_long k⁻¹).continuous } (smooth_long k) (smooth_long k⁻¹)

theorem stretch_apply (k : ℝ) (hk : k ≠ 0) (x : E) : (stretch k hk).chart x = long k x := rfl

private theorem trans_apply (A B : SmoothPlacement E E) (x : E) :
    (A.trans B).chart x = B.chart (A.chart x) := rfl

def raw (b : Bool) (c : E) (a : ℝ) (x : E) : E := a⁻¹ • keep b (long a⁻¹ (x-c))
def unit (b : Bool) (c : E) (a : ℝ) (x : E) : E := OpenPartialHomeomorph.univUnitBall (raw b c a x)

private theorem keep_raw (b : Bool) (c : E) (a : ℝ) (x : E) :
    keep b (raw b c a x) = raw b c a x := by
  ext j
  fin_cases j <;> cases b <;> simp [keep,pt,raw,PiLp.smul_apply]

theorem keep_unit (b : Bool) (c : E) (a : ℝ) (x : E) : keep b (unit b c a x) = unit b c a x := by
  change proj b (unit b c a x) = unit b c a x
  simp only [unit,OpenPartialHomeomorph.univUnitBall_apply,map_smul]
  rw [show proj b (raw b c a x) = raw b c a x from keep_raw ..]

theorem unit_norm_lt (b : Bool) (c : E) (a : ℝ) (x : E) : ‖unit b c a x‖ < 1 :=
  mem_ball_zero_iff.mp (OpenPartialHomeomorph.univUnitBall.map_source (show raw b c a x ∈ Set.univ from trivial))

theorem rescale {r : ℝ} (hr : 0 < r) (v : E) :
    OpenPartialHomeomorph.univUnitBall (r⁻¹ • v) = (Real.sqrt (r^2+‖v‖^2))⁻¹ • v := by
  rw [OpenPartialHomeomorph.univUnitBall_apply,smul_smul,← mul_inv]
  congr 2
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hr.le) (Real.sqrt_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)]
  field_simp

def scaled (b : Bool) (c : E) (a : ℝ) (x : E) : E :=
  pt (x 0-c 0) (a*(x 1-c 1)) (if b then 0 else a*(x 2-c 2)) 0

theorem scaled_continuous (b : Bool) (c : E) : Continuous (fun z : ℝ × E ↦ scaled b c z.1 z.2) := by
  apply (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph.isInducing.continuous_iff.mpr
  apply continuous_pi
  intro k
  fin_cases k <;> cases b <;> simp [scaled,pt] <;> fun_prop

private theorem raw_scaled (b : Bool) (c : E) {a : ℝ} (ha : 0 < a) (x : E) :
    raw b c a x = (a^2)⁻¹ • scaled b c a x := by
  ext k
  fin_cases k <;> cases b <;> simp [raw,scaled,pt,keep,long,PiLp.smul_apply,PiLp.sub_apply,
    pow_two,← mul_assoc,ha.ne']

theorem unit_scaled (b : Bool) (c : E) {a : ℝ} (ha : 0 < a) (x : E) :
    unit b c a x = (Real.sqrt ((a^2)^2+‖scaled b c a x‖^2))⁻¹ • scaled b c a x := by
  rw [unit,raw_scaled _ _ ha,rescale (sq_pos_of_pos ha)]

theorem scaled_zero (b : Bool) (c x : E) : scaled b c 0 x = (x 0-c 0) • axis := by
  ext k
  fin_cases k <;> cases b <;> simp [scaled,pt,axis,PiLp.smul_apply]

theorem unit_off_center {α : Type*} {F : Filter α} {a : α → ℝ} (ha : ∀ i, 0 < a i)
    (h₀ : Tendsto a F (𝓝 0)) {x : α → E} {p : E} (hx : Tendsto x F (𝓝 p))
    (b : Bool) (c : E) (hne : p 0 ≠ c 0) :
    Tendsto (fun i ↦ unit b c (a i) (x i)) F (𝓝 ((SignType.sign (p 0-c 0) : ℝ) • axis)) := by
  have hs := (scaled_continuous b c).continuousAt.tendsto.comp (h₀.prodMk_nhds hx)
  change Tendsto (fun i ↦ scaled b c (a i) (x i)) F (𝓝 (scaled b c 0 p)) at hs
  rw [scaled_zero] at hs
  have H := (((h₀.pow 2).pow 2).add (hs.norm.pow 2)).sqrt
  have hg : ‖axis‖ = 1 := by simp [axis]
  have hn : p 0-c 0 ≠ 0 := sub_ne_zero.mpr hne
  simp [norm_smul,hg,Real.norm_eq_abs] at H
  rw [Real.sqrt_sq_eq_abs] at H
  have hp := (H.inv₀ (abs_ne_zero.mpr hn)).smul hs
  have hsign : |p 0-c 0|⁻¹ * (p 0-c 0) = (SignType.sign (p 0-c 0) : ℝ) := by
    rcases lt_or_gt_of_ne hn with hl | hl
    · rw [abs_of_neg hl,inv_neg,neg_mul,inv_mul_cancel₀ hn]
      simp [hl]
    · simp [hl,abs_of_pos hl,hn]
  rw [smul_smul,hsign] at hp
  simpa only [unit_scaled _ _ (ha _)] using hp

theorem limit_on_plane {α : Type*} {F : Filter α} [NeBot F] {a : α → ℝ} {x : α → E}
    {b : Bool} {c u : E} (hu : Tendsto (fun i ↦ unit b c (a i) (x i)) F (𝓝 u)) :
    keep b u = u ∧ ‖u‖ ≤ 1 := by
  refine ⟨?_,le_of_tendsto_of_tendsto' hu.norm tendsto_const_nhds fun _ ↦ (unit_norm_lt ..).le⟩
  apply tendsto_nhds_unique_of_eventuallyEq ((proj b).continuous.continuousAt.tendsto.comp hu) hu
  exact Eventually.of_forall fun i ↦ keep_unit .. 

theorem limit_on_sphere {α : Type*} {F : Filter α} [NeBot F] {a : α → ℝ} (ha : ∀ i, 0 < a i)
    (h₀ : Tendsto a F (𝓝 0)) {x : α → E} {p : E} (hx : Tendsto x F (𝓝 p)) {b : Bool} {c u : E}
    (hu : Tendsto (fun i ↦ unit b c (a i) (x i)) F (𝓝 u)) (he : p 0 = c 0)
    (haway : keep b (p-c) ≠ 0) : ‖u‖ = 1 := by
  apply (limit_on_plane hu).2.antisymm
  by_contra! hlt
  have hmem : u ∈ OpenPartialHomeomorph.univUnitBall.target := mem_ball_zero_iff.mpr hlt
  have hinv := OpenPartialHomeomorph.univUnitBall.continuousAt_symm hmem
  have hr := hinv.tendsto.comp hu
  change Tendsto (fun i ↦ OpenPartialHomeomorph.univUnitBall.symm (OpenPartialHomeomorph.univUnitBall _))
    F _ at hr
  simp only [OpenPartialHomeomorph.univUnitBall.left_inv (show _ ∈ Set.univ from trivial)] at hr
  have hmul := h₀.smul hr
  rw [zero_smul] at hmul
  let strip (v : E) := pt 0 (v 1) (if b then 0 else v 2) 0
  have hcont : Continuous strip := by
    apply (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph.isInducing.continuous_iff.mpr
    apply continuous_pi
    intro j
    fin_cases j <;> cases b <;> simp [strip,pt] <;> fun_prop
  have heq (i) : strip (a i • raw b c (a i) (x i)) = strip (x i-c) := by
    ext k
    fin_cases k <;> cases hb : b <;> simp [strip,hb,raw,keep,long,pt,PiLp.sub_apply,(ha i).ne']
  have huniq := tendsto_nhds_unique_of_eventuallyEq (hcont.continuousAt.tendsto.comp (hx.sub_const c))
    (hcont.continuousAt.tendsto.comp hmul) (Eventually.of_forall fun i ↦ (heq i).symm)
  apply haway
  have hstrip : strip (p-c) = 0 := by simpa [strip,pt] using huniq
  convert hstrip using 1
  ext k
  fin_cases k <;> cases hb : b <;> simp [keep,strip,pt,he,PiLp.sub_apply,hb]

variable {ι : Type*} [Fintype ι]

/-- The entire filled page has one nonsingular chart, including the centers
of all its holes. The same chart is used for every subset of filled holes. -/
def linearPage (b : ι → Bool) (c : ι → E) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (d : ℝ → ℝ) (hd : ContDiff ℝ ∞ d) (hm : Monotone d) {a : ℝ} (ha : 0 < a) :
    SmoothPlacement E E :=
  (stretch a⁻¹ (inv_ne_zero ha.ne')).trans (PageCompression.withDrift
    (fun j ↦ proj (b j)) (fun j ↦ keep (b j) (long a⁻¹ (c j))) w hw axis (fun t ↦ d (a*t))
    (hd.comp (contDiff_const.mul contDiff_id)) (hm.comp (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha.le))
    (ε := a^2) (sq_pos_of_pos ha) (inv_pos.mpr ha))

theorem linearPage_apply (b : ι → Bool) (c : ι → E) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (d : ℝ → ℝ) (hd : ContDiff ℝ ∞ d) (hm : Monotone d) {a : ℝ} (ha : 0 < a) (x : E) :
    (linearPage b c w hw d hd hm ha).chart x =
      a^2 • long a⁻¹ x + (d (x 0) • axis + ∑ j, w j • unit (b j) (c j) a x) := by
  rw [linearPage,trans_apply,stretch_apply,PageCompression.withDrift_apply]
  have hax : ⟪axis,long a⁻¹ x⟫ = a⁻¹*x 0 := by simp [axis,EuclideanSpace.inner_single_left,long,pt]
  rw [hax,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  apply congrArg (fun y : E ↦ a^2 • long a⁻¹ x + (d (x 0) • axis + y))
  unfold PageCompression.spread
  apply Finset.sum_congr rfl
  intro j _
  rw [proj_adjoint]
  have he : a⁻¹ • (proj (b j) (long a⁻¹ x) - keep (b j) (long a⁻¹ (c j))) = raw (b j) (c j) a x := by
    congr 1
    ext k
    fin_cases k <;> cases hj : b j <;>
      simp [proj,keep,pt,long,PiLp.sub_apply,mul_sub]
  change w j • proj (b j) (OpenPartialHomeomorph.univUnitBall _) = _
  rw [he]
  exact congrArg (fun z ↦ w j • z) (keep_unit ..)

end
end PageRadial
end Submission.Obl.Surgery__localizedTetrahedronTori
