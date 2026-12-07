-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Complex/ConformalBoundary.lean, DifferentialGeometry/Analysis/Complex/SquareRoot.lean, DifferentialGeometry/Analysis/Complex/GradientRegularity.lean, DifferentialGeometry/Analysis/Complex/ConformalGradientHolder.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/ConformalBoundaryRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Operator.Bilinear
import Submission.DG.Analysis.InnerProductSpace.ConformalPair
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Gradient.Basic
import Submission.DG.Analysis.Elliptic.ComplexPlane.Gradient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.Compact
import Submission.DG.Analysis.Schauder.Holder.Bilinear
import Submission.DG.Analysis.Elliptic.ComplexPlane.TangentialRegularity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Complex/ConformalBoundary.lean ======
section


noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

private theorem coordinate_eq_zero_of_conformal_smul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {l : V →L[ℝ] ℝ} {t v : V} {a : ℝ}
    (hB : LinearMap.IsPosSemidef B.toBilinForm) (ht : B t t ≠ 0)
    (hl : ∀ w, B t w = B t t * l w)
    (ho : B (a • t) v = 0) (he : B (a • t) (a • t) = B v v) : l v = 0 := by
  have h := hB.apply_eq_zero_of_conformal_smul ho he
  change B t v = 0 at h
  rw [hl] at h
  exact (mul_eq_zero.mp h).resolve_left ht

private theorem fderivWithin_apply_one_eq_zero_of_trace
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set ℂ} {Y : ℂ → V} {x a b : ℝ}
    (hY : DifferentiableWithinAt ℝ Y s (x : ℂ))
    (hx : x ∈ Ioo a b) (hseg : ∀ r ∈ Ioo a b, (r : ℂ) ∈ s)
    (hzero : ∀ r ∈ Ioo a b, Y (r : ℂ) = 0) :
    fderivWithin ℝ Y s (x : ℂ) 1 = 0 := by
  have hmem : ∀ᶠ r : ℝ in 𝓝 x, (r : ℂ) ∈ s := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with r hr
    exact hseg r hr
  have hd := hY.hasFDerivWithinAt.comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt hmem
  change HasDerivAt (fun r : ℝ => Y (r : ℂ)) (fderivWithin ℝ Y s (x : ℂ) 1) x at hd
  have he : (fun r : ℝ => Y (r : ℂ)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with r hr
    exact hzero r hr
  exact hd.unique ((hasDerivAt_const x (0 : V)).congr_of_eventuallyEq he)

theorem fderivWithin_normal_eq_zero_of_conformal_trace
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set ℂ} {X : ℂ → V} {x a b : ℝ}
    (hX : DifferentiableWithinAt ℝ X s (x : ℂ)) (hu : UniqueDiffWithinAt ℝ s (x : ℂ))
    (hx : x ∈ Ioo a b) (hseg : ∀ r ∈ Ioo a b, (r : ℂ) ∈ s)
    {l : V →L[ℝ] ℝ} {t : V}
    (htrace : ∀ r ∈ Ioo a b, X (r : ℂ) - l (X (r : ℂ)) • t = 0)
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : LinearMap.IsPosSemidef B.toBilinForm) (ht : B t t ≠ 0)
    (hl : ∀ w, B t w = B t t * l w)
    (ho : B (fderivWithin ℝ X s (x : ℂ) 1) (fderivWithin ℝ X s (x : ℂ) Complex.I) = 0)
    (he : B (fderivWithin ℝ X s (x : ℂ) 1) (fderivWithin ℝ X s (x : ℂ) 1) =
      B (fderivWithin ℝ X s (x : ℂ) Complex.I) (fderivWithin ℝ X s (x : ℂ) Complex.I)) :
    fderivWithin ℝ (fun z => l (X z)) s (x : ℂ) Complex.I = 0 := by
  have hf := l.hasFDerivAt.comp_hasFDerivWithinAt (x : ℂ) hX.hasFDerivWithinAt
  change HasFDerivWithinAt (fun z => l (X z)) (l.comp (fderivWithin ℝ X s (x : ℂ))) s (x : ℂ) at hf
  have hY := hX.hasFDerivWithinAt.sub (hf.smul_const t)
  change HasFDerivWithinAt (fun z => X z - l (X z) • t)
    (fderivWithin ℝ X s (x : ℂ) - (l.comp (fderivWithin ℝ X s (x : ℂ))).smulRight t) s (x : ℂ) at hY
  have hzero := fderivWithin_apply_one_eq_zero_of_trace hY.differentiableWithinAt hx hseg htrace
  rw [hY.fderivWithin hu] at hzero
  change fderivWithin ℝ X s (x : ℂ) 1 - l (fderivWithin ℝ X s (x : ℂ) 1) • t = 0 at hzero
  have htan := sub_eq_zero.mp hzero
  have ho' := ho
  have he' := he
  rw [htan] at ho' he'
  have hn := coordinate_eq_zero_of_conformal_smul hB ht hl ho' he'
  rw [hf.fderivWithin hu]
  exact hn

theorem fderivWithin_normal_eq_zero_of_conformal_interior
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set ℂ} (hs : IsOpen s) (hu : UniqueDiffOn ℝ (closure s))
    {X : ℂ → V} (hX : ContDiffOn ℝ 1 X (closure s)) {x a b : ℝ}
    (hx : x ∈ Ioo a b) (hseg : ∀ r ∈ Ioo a b, (r : ℂ) ∈ closure s)
    {l : V →L[ℝ] ℝ} {t : V}
    (htrace : ∀ r ∈ Ioo a b, X (r : ℂ) - l (X (r : ℂ)) • t = 0)
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} (hg : ContinuousOn g (X '' closure s))
    (hB : LinearMap.IsPosSemidef (g (X (x : ℂ))).toBilinForm)
    (ht : g (X (x : ℂ)) t t ≠ 0)
    (hl : ∀ w, g (X (x : ℂ)) t w = g (X (x : ℂ)) t t * l w)
    (ho : ∀ z ∈ s, g (X z) (fderiv ℝ X z 1) (fderiv ℝ X z Complex.I) = 0)
    (he : ∀ z ∈ s, g (X z) (fderiv ℝ X z 1) (fderiv ℝ X z 1) =
      g (X z) (fderiv ℝ X z Complex.I) (fderiv ℝ X z Complex.I)) :
    fderivWithin ℝ (fun z => l (X z)) (closure s) (x : ℂ) Complex.I = 0 := by
  let D := fderivWithin ℝ X (closure s)
  have hD : ContinuousOn D (closure s) := hX.continuousOn_fderivWithin hu (by norm_num)
  have hv : ContinuousOn (fun z => D z 1) (closure s) := hD.clm_apply continuousOn_const
  have hw : ContinuousOn (fun z => D z Complex.I) (closure s) := hD.clm_apply continuousOn_const
  have hgX : ContinuousOn (fun z => g (X z)) (closure s) :=
    hg.comp hX.continuousOn (fun z hz => mem_image_of_mem X hz)
  have horthc := (hgX.clm_apply hv).clm_apply hw
  have hvc := (hgX.clm_apply hv).clm_apply hv
  have hwc := (hgX.clm_apply hw).clm_apply hw
  have hDi (z : ℂ) (hz : z ∈ s) : D z = fderiv ℝ X z :=
    fderivWithin_of_mem_nhds (mem_of_superset (hs.mem_nhds hz) subset_closure)
  have hoi : EqOn (fun z => g (X z) (D z 1) (D z Complex.I)) (fun _ => 0) s := by
    intro z hz
    dsimp only
    rw [hDi z hz]
    exact ho z hz
  have hei : EqOn (fun z => g (X z) (D z 1) (D z 1))
      (fun z => g (X z) (D z Complex.I) (D z Complex.I)) s := by
    intro z hz
    dsimp only
    rw [hDi z hz]
    exact he z hz
  have hxc := hseg x hx
  exact fderivWithin_normal_eq_zero_of_conformal_trace
    ((hX.differentiableOn (by norm_num)) (x : ℂ) hxc) (hu (x : ℂ) hxc) hx hseg htrace hB ht hl
    (hoi.of_subset_closure horthc continuousOn_const subset_closure Subset.rfl hxc)
    (hei.of_subset_closure hvc hwc subset_closure Subset.rfl hxc)

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Complex/ConformalBoundary.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/SquareRoot.lean ======
section


open Set Filter Metric
open scoped Topology NNReal

theorem Complex.sq_sqrt (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  exact Complex.cpow_nat_inv_pow z (by norm_num : (2 : ℕ) ≠ 0)

theorem Complex.exists_tendsto_of_sq_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x : E} {f : E → ℂ} {q : ℂ}
    (hs : Convex ℝ s) (hf : ContinuousOn f s)
    (hlim : Tendsto (fun y => f y ^ 2) (𝓝[s] x) (𝓝 q)) :
    ∃ a : ℂ, a ^ 2 = q ∧ Tendsto f (𝓝[s] x) (𝓝 a) := by
  by_cases hq : q = 0
  · refine ⟨0, by simp [hq], ?_⟩
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hlim.norm
    simpa only [hq, norm_zero, norm_pow, Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hh
  let a := Complex.sqrt q
  have ha : a ^ 2 = q := Complex.sq_sqrt q
  have hratio : Tendsto (fun y => f y ^ 2 / q) (𝓝[s] x) (𝓝 1) := by
    simpa only [div_self hq] using hlim.div_const q
  have hpos : ∀ᶠ y in 𝓝[s] x, 0 < (f y ^ 2 / q).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hratio).eventually
      (lt_mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re))
  obtain ⟨δ, hδ, hδpos⟩ := Metric.mem_nhdsWithin_iff.mp hpos
  let T := ball x δ ∩ s
  have hT : IsPreconnected T := ((convex_ball x δ).inter hs).isPreconnected
  have hTmem : T ∈ 𝓝[s] x := inter_mem
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)) self_mem_nhdsWithin
  let g (y : E) := a * Complex.sqrt (f y ^ 2 / q)
  have hgsq (y : E) : g y ^ 2 = f y ^ 2 := by
    dsimp only [g]
    rw [mul_pow, ha, Complex.sq_sqrt]
    field_simp [hq]
  have hg : ContinuousOn g T := by
    intro y hy
    have hh := ((hf.mono inter_subset_right) y hy).pow 2
    exact continuousWithinAt_const.mul
      ((Complex.continuousAt_sqrt (.inl (hδpos hy).le)).comp_continuousWithinAt (hh.div_const q))
  have hgn {y : E} (hy : y ∈ T) : g y ≠ 0 := by
    intro hz
    have hh := hgsq y
    rw [hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hh
    have hn : 0 < (f y ^ 2 / q).re := hδpos hy
    rw [← hh, zero_div, Complex.zero_re] at hn
    exact lt_irrefl 0 hn
  have hgLim : Tendsto g (𝓝[s] x) (𝓝 a) := by
    have hh := (tendsto_const_nhds (x := a)).mul
      ((Complex.continuousAt_sqrt (.inl (by simp : (0 : ℝ) ≤ (1 : ℂ).re))).tendsto.comp hratio)
    simpa only [Complex.sqrt_one, mul_one, Function.comp_def, g] using hh
  rcases hT.eq_or_eq_neg_of_sq_eq (hf.mono inter_subset_right) hg
    (fun y _ => (hgsq y).symm) hgn with hp | hn
  · refine ⟨a, ha, ?_⟩
    apply (tendsto_congr' (show f =ᶠ[𝓝[s] x] g from ?_)).mpr hgLim
    filter_upwards [hTmem] with y hy using hp hy
  · refine ⟨-a, by simpa only [neg_sq] using ha, ?_⟩
    apply (tendsto_congr' (show f =ᶠ[𝓝[s] x] -g from ?_)).mpr hgLim.neg
    filter_upwards [hTmem] with y hy using hn hy

theorem Complex.exists_continuousOn_extension_of_sq_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f q : E → ℂ} (hs : Convex ℝ s) (hf : ContinuousOn f s)
    (hq : ContinuousOn q (closure s)) (hsq : EqOn (fun y => f y ^ 2) q s) :
    ∃ g : E → ℂ, ContinuousOn g (closure s) ∧ EqOn g f s ∧
      EqOn (fun y => g y ^ 2) q (closure s) := by
  have hlim (x : E) (hx : x ∈ closure s) :
      ∃ a : ℂ, a ^ 2 = q x ∧ Tendsto f (𝓝[s] x) (𝓝 a) := by
    apply Complex.exists_tendsto_of_sq_tendsto hs hf
    have hh : Tendsto q (𝓝[s] x) (𝓝 (q x)) := (hq x hx).mono subset_closure
    apply (tendsto_congr' (show (fun y => f y ^ 2) =ᶠ[𝓝[s] x] q from ?_)).mpr hh
    filter_upwards [self_mem_nhdsWithin] with y hy using hsq hy
  refine ⟨extendFrom s f, continuousOn_extendFrom Subset.rfl ?_, extendFrom_extends hf, ?_⟩
  · intro x hx
    obtain ⟨a, _, ha⟩ := hlim x hx
    exact ⟨a, ha⟩
  · intro x hx
    obtain ⟨a, ha, ht⟩ := hlim x hx
    change extendFrom s f x ^ 2 = q x
    rw [extendFrom_eq hx ht]
    exact ha

private theorem sq_norm_sub_le_norm_sq_sub {a b : ℂ}
    (h : 0 ≤ a.re * b.re + a.im * b.im) : ‖a - b‖ ^ 2 ≤ ‖a ^ 2 - b ^ 2‖ := by
  have hab : ‖a - b‖ ≤ ‖a + b‖ := by
    have hs : ‖a - b‖ ^ 2 ≤ ‖a + b‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im]
      nlinarith
    nlinarith [norm_nonneg (a - b), norm_nonneg (a + b)]
  calc
    ‖a - b‖ ^ 2 ≤ ‖a - b‖ * ‖a + b‖ := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hab (norm_nonneg (a - b))
    _ = ‖a ^ 2 - b ^ 2‖ := by rw [← norm_mul]; congr 1; ring

private theorem sq_norm_le_norm_sq_sub_of_orthogonal {a b : ℂ}
    (h : a.re * b.re + a.im * b.im = 0) : ‖b‖ ^ 2 ≤ ‖a ^ 2 - b ^ 2‖ := by
  have hn : ‖b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  exact hn.trans (sq_norm_sub_le_norm_sq_sub h.ge)

private theorem sq_norm_sub_le_of_sq_sub_le
    {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {f : X → ℂ} (hf : ContinuousOn f s) {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    {M : ℝ} (hM : ∀ z ∈ s, ‖f z ^ 2 - f x ^ 2‖ ≤ M) :
    ‖f y - f x‖ ^ 2 ≤ 6 * M := by
  have hM0 : 0 ≤ M := by simpa only [sub_self, norm_zero] using hM x hx
  by_cases hpos : 0 ≤ (f y).re * (f x).re + (f y).im * (f x).im
  · exact (sq_norm_sub_le_norm_sq_sub hpos).trans ((hM y hy).trans (by linarith))
  have hcont : ContinuousOn (fun z => (f z).re * (f x).re + (f z).im * (f x).im) s :=
    ((Complex.continuous_re.comp_continuousOn hf).mul_const _).add
      ((Complex.continuous_im.comp_continuousOn hf).mul_const _)
  have hzero : (0 : ℝ) ∈ Icc
      ((f y).re * (f x).re + (f y).im * (f x).im)
      ((f x).re * (f x).re + (f x).im * (f x).im) := by
    constructor
    · exact (lt_of_not_ge hpos).le
    · nlinarith [sq_nonneg (f x).re, sq_nonneg (f x).im]
  obtain ⟨z, hz, horth⟩ := hs.intermediate_value hy hx hcont hzero
  have hxn : ‖f x‖ ^ 2 ≤ M := (sq_norm_le_norm_sq_sub_of_orthogonal horth).trans (hM z hz)
  have hyn : ‖f y‖ ^ 2 ≤ 2 * M := by
    calc
      ‖f y‖ ^ 2 = ‖f y ^ 2‖ := (norm_pow _ _).symm
      _ ≤ ‖f y ^ 2 - f x ^ 2‖ + ‖f x ^ 2‖ := norm_le_norm_sub_add _ _
      _ ≤ M + M := add_le_add (hM y hy) (by simpa only [norm_pow] using hxn)
      _ = 2 * M := by ring
  have ht := norm_sub_le (f y) (f x)
  nlinarith [sq_nonneg (‖f y‖ - ‖f x‖), norm_nonneg (f y - f x), norm_nonneg (f y), norm_nonneg (f x)]

theorem Complex.holderOnWith_of_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℂ} (hf : ContinuousOn f s)
    {C α : ℝ≥0} (hq : HolderOnWith C α (fun z => f z ^ 2) s) :
    HolderOnWith (NNReal.sqrt (6 * C)) (α / 2) f s := by
  intro x hx y hy
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ (α / 2).coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simp only [coe_nndist, NNReal.coe_mul, NNReal.coe_rpow, Real.coe_sqrt,
    NNReal.coe_div, NNReal.coe_ofNat]
  have hseg : segment ℝ x y ⊆ s := hs.segment_subset hx hy
  have hbound : ‖f y - f x‖ ^ 2 ≤ 6 * ((C : ℝ) * dist x y ^ (α : ℝ)) := by
    apply sq_norm_sub_le_of_sq_sub_le (convex_segment x y).isPreconnected
      (hf.mono hseg) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    intro z hz
    have hd : dist z x ≤ dist x y := segment_subset_closedBall_left x y hz
    simpa only [dist_eq_norm] using hq.dist_le_of_le (hseg hz) hx hd
  have hp : (dist x y ^ ((α : ℝ) / 2)) ^ 2 = dist x y ^ (α : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
    congr 1
    norm_num
  have hC : 0 ≤ 6 * (C : ℝ) := by positivity
  have hh : (Real.sqrt (6 * (C : ℝ)) * dist x y ^ ((α : ℝ) / 2)) ^ 2 =
      6 * ((C : ℝ) * dist x y ^ (α : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt hC, hp]
    ring
  have hnon : 0 ≤ Real.sqrt (6 * (C : ℝ)) * dist x y ^ ((α : ℝ) / 2) := by positivity
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [norm_nonneg (f y - f x)]


theorem Complex.exists_holderOnWith_extension_of_sq_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f q : E → ℂ} {C α : ℝ≥0} (hs : Convex ℝ s)
    (hf : ContinuousOn f s) (hα : 0 < α) (hq : HolderOnWith C α q (closure s))
    (hsq : EqOn (fun y => f y ^ 2) q s) :
    ∃ g : E → ℂ, HolderOnWith (NNReal.sqrt (6 * C)) (α / 2) g (closure s) ∧
      EqOn g f s ∧ EqOn (fun y => g y ^ 2) q (closure s) := by
  obtain ⟨g, hg, hgf, hgq⟩ :=
    Complex.exists_continuousOn_extension_of_sq_eq hs hf (hq.continuousOn hα) hsq
  have hpow : HolderOnWith C α (fun y => g y ^ 2) (closure s) := by
    intro x hx y hy
    change edist (g x ^ 2) (g y ^ 2) ≤ _
    rw [show g x ^ 2 = q x from hgq hx, show g y ^ 2 = q y from hgq hy]
    exact hq.edist_le hx hy
  exact ⟨g, Complex.holderOnWith_of_sq hs.closure hg hpow, hgf, hgq⟩
end
-- ====== end DifferentialGeometry/Analysis/Complex/SquareRoot.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/GradientRegularity.lean ======
section


noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem contDiffOn_one_closure_of_sq_gradient_add_eq
    {s : Set ℂ} (hs : Convex ℝ s) (ho : IsOpen s)
    {f : ℂ → ℝ} {a q : ℂ → ℂ}
    (hf : ContinuousOn f (closure s)) (hd : ContDiffOn ℝ 1 f s)
    (ha : ContinuousOn a (closure s)) (hq : ContinuousOn q (closure s))
    (hsq : EqOn (fun y => (gradient f y + a y) ^ 2) q s) :
    ContDiffOn ℝ 1 f (closure s) := by
  have hD : ContinuousOn (fderiv ℝ f) s := by
    intro z hz
    exact ((hd z hz).contDiffAt (ho.mem_nhds hz)).continuousAt_fderiv (by norm_num) |>.continuousWithinAt
  have hg : ContinuousOn (fun y => gradient f y + a y) s :=
    ((toDual ℝ ℂ).symm.continuous.comp_continuousOn hD).add (ha.mono subset_closure)
  obtain ⟨v, hv, he, _⟩ := Complex.exists_continuousOn_extension_of_sq_eq hs hg hq hsq
  let D (z : ℂ) : ℂ →L[ℝ] ℝ := toDual ℝ ℂ (v z - a z)
  have hDc : ContinuousOn D (closure s) := (toDual ℝ ℂ).continuous.comp_continuousOn (hv.sub ha)
  have hDe : EqOn (fderiv ℝ f) D s := by
    intro z hz
    dsimp only [D]
    rw [he hz, add_sub_cancel_right]
    exact ((toDual ℝ ℂ).apply_symm_apply (fderiv ℝ f z)).symm
  have hhas (z : ℂ) (hz : z ∈ closure s) : HasFDerivWithinAt f (D z) (closure s) z := by
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (hd.differentiableOn (by norm_num)) hs ho
      (fun y hy => (hf y hy).mono subset_closure)
    have hh : Tendsto D (𝓝[s] z) (𝓝 (D z)) := (hDc z hz).mono subset_closure
    apply (tendsto_congr' (show fderiv ℝ f =ᶠ[𝓝[s] z] D from ?_)).mpr hh
    filter_upwards [self_mem_nhdsWithin] with y hy using hDe hy
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt (by simp : (0 : ℕ∞ω) ≠ ∞)]
  intro z hz
  refine ⟨closure s, ?_, by simp, D, hhas, contDiffOn_zero.mpr hDc⟩
  simpa only [insert_eq_of_mem hz] using (self_mem_nhdsWithin : closure s ∈ 𝓝[closure s] z)

theorem sq_add_eq_of_conformal_pair
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : B.toBilinForm.IsSymm)
    (v w t : V) (p q : ℝ) (ht : B t t ≠ 0)
    (horth : B (v + p • t) (w + q • t) = 0)
    (heq : B (v + p • t) (v + p • t) = B (w + q • t) (w + q • t)) :
    ((p : ℂ) + (q : ℂ) * Complex.I +
      ((B v t / B t t : ℝ) : ℂ) + ((B w t / B t t : ℝ) : ℂ) * Complex.I) ^ 2 =
    (((B v t / B t t) ^ 2 - (B w t / B t t) ^ 2 - (B v v - B w w) / B t t : ℝ) : ℂ) +
      ((2 * (B v t / B t t) * (B w t / B t t) - 2 * B v w / B t t : ℝ) : ℂ) * Complex.I := by
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul] at horth heq
  rw [show B t w = B w t from hB.eq t w] at horth
  rw [show B t v = B v t from hB.eq t v,
    show B t w = B w t from hB.eq t w] at heq
  apply Complex.ext <;>
    simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, add_zero, sub_zero]
  · field_simp
    nlinarith only [congrArg (fun r : ℝ => r * B t t) heq]
  · field_simp
    nlinarith only [congrArg (fun r : ℝ => r * B t t) horth]

theorem contDiffOn_one_closure_of_conformal_pair
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set ℂ} (hs : Convex ℝ s) (ho : IsOpen s)
    {f : ℂ → ℝ} (hf : ContinuousOn f (closure s)) (hd : ContDiffOn ℝ 1 f s)
    {B : ℂ → V →L[ℝ] V →L[ℝ] ℝ} {v w t : ℂ → V}
    (hB : ContinuousOn B (closure s)) (hv : ContinuousOn v (closure s))
    (hw : ContinuousOn w (closure s)) (ht : ContinuousOn t (closure s))
    (hBs : ∀ z ∈ s, (B z).toBilinForm.IsSymm)
    (hBt : ∀ z ∈ closure s, B z (t z) (t z) ≠ 0)
    (horth : ∀ z ∈ s, B z (v z + fderiv ℝ f z 1 • t z)
      (w z + fderiv ℝ f z Complex.I • t z) = 0)
    (heq : ∀ z ∈ s, B z (v z + fderiv ℝ f z 1 • t z)
      (v z + fderiv ℝ f z 1 • t z) = B z (w z + fderiv ℝ f z Complex.I • t z)
      (w z + fderiv ℝ f z Complex.I • t z)) :
    ContDiffOn ℝ 1 f (closure s) := by
  let k (z : ℂ) := B z (t z) (t z)
  let a (z : ℂ) := B z (v z) (t z) / k z
  let b (z : ℂ) := B z (w z) (t z) / k z
  let A (z : ℂ) := (a z : ℂ) + (b z : ℂ) * Complex.I
  let Q (z : ℂ) := ((a z ^ 2 - b z ^ 2 - (B z (v z) (v z) - B z (w z) (w z)) / k z : ℝ) : ℂ) +
    ((2 * a z * b z - 2 * B z (v z) (w z) / k z : ℝ) : ℂ) * Complex.I
  have hkc : ContinuousOn k (closure s) := (hB.clm_apply ht).clm_apply ht
  have hac : ContinuousOn a (closure s) := ((hB.clm_apply hv).clm_apply ht).div hkc hBt
  have hbc : ContinuousOn b (closure s) := ((hB.clm_apply hw).clm_apply ht).div hkc hBt
  have hAc : ContinuousOn A (closure s) :=
    (Complex.continuous_ofReal.comp_continuousOn hac).add
      ((Complex.continuous_ofReal.comp_continuousOn hbc).mul_const _)
  have hQr : ContinuousOn (fun z => a z ^ 2 - b z ^ 2 -
      (B z (v z) (v z) - B z (w z) (w z)) / k z) (closure s) :=
    ((hac.pow 2).sub (hbc.pow 2)).sub
      ((((hB.clm_apply hv).clm_apply hv).sub ((hB.clm_apply hw).clm_apply hw)).div hkc hBt)
  have hQi : ContinuousOn (fun z => 2 * a z * b z - 2 * B z (v z) (w z) / k z) (closure s) :=
    ((hac.const_mul 2).mul hbc).sub ((((hB.clm_apply hv).clm_apply hw).const_mul 2).div hkc hBt)
  have hQc : ContinuousOn Q (closure s) :=
    (Complex.continuous_ofReal.comp_continuousOn hQr).add
      ((Complex.continuous_ofReal.comp_continuousOn hQi).mul_const _)
  apply contDiffOn_one_closure_of_sq_gradient_add_eq hs ho hf hd hAc hQc
  intro z hz
  have hh := sq_add_eq_of_conformal_pair (B z) (hBs z hz)
    (v z) (w z) (t z) (fderiv ℝ f z 1) (fderiv ℝ f z Complex.I)
    (hBt z (subset_closure hz)) (horth z hz) (heq z hz)
  change (gradient f z + A z) ^ 2 = Q z
  dsimp only [A, Q, a, b, k]
  simpa only [← gradient_complex_re, ← gradient_complex_im, Complex.re_add_im, add_assoc] using hh


end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Complex/GradientRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/ConformalGradientHolder.lean ======
section


noncomputable section
open Set InnerProductSpace
open scoped NNReal

namespace DifferentialGeometry.Analysis

private theorem holderOn_of_dist_le
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {s : Set E} {C α : ℝ≥0} {f : E → F}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (α : ℝ)) :
    HolderOnWith C α f s := by
  intro x hx y hy
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simpa only [coe_nndist, NNReal.coe_mul, NNReal.coe_rpow] using h x hx y hy

private theorem holderOn_add
    {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F]
    {s : Set E} {C D α : ℝ≥0} {f g : E → F}
    (hf : HolderOnWith C α f s) (hg : HolderOnWith D α g s) :
    HolderOnWith (C + D) α (fun x => f x + g x) s :=
  HolderWith.restrict_iff.mp (hf.holderWith.add hg.holderWith)

private theorem holderOn_sub
    {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F]
    {s : Set E} {C D α : ℝ≥0} {f g : E → F}
    (hf : HolderOnWith C α f s) (hg : HolderOnWith D α g s) :
    HolderOnWith (C + D) α (fun x => f x - g x) s :=
  HolderWith.restrict_iff.mp (Schauder.holderWith_sub hf.holderWith hg.holderWith)

private theorem holderOn_bilinear
    {E V W U : Type*} [MetricSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {s : Set E} {C D M N α : ℝ≥0}
    (L : V →L[ℝ] W →L[ℝ] U) (hL : ∀ v w, ‖L v w‖ ≤ ‖v‖ * ‖w‖)
    {f : E → V} {g : E → W}
    (hf : HolderOnWith C α f s) (hg : HolderOnWith D α g s)
    (hfn : ∀ x ∈ s, ‖f x‖ ≤ M) (hgn : ∀ x ∈ s, ‖g x‖ ≤ N) :
    HolderOnWith (M * D + N * C) α (fun x => L (f x) (g x)) s :=
  HolderWith.restrict_iff.mp (Schauder.holderWith_bilinear_of_norm_le L hL
    hf.holderWith hg.holderWith (fun x => hfn x x.2) (fun x => hgn x x.2))

private theorem holderOn_mul
    {E : Type*} [MetricSpace E] {s : Set E} {C D M N α : ℝ≥0}
    {f g : E → ℝ} (hf : HolderOnWith C α f s) (hg : HolderOnWith D α g s)
    (hfn : ∀ x ∈ s, ‖f x‖ ≤ M) (hgn : ∀ x ∈ s, ‖g x‖ ≤ N) :
    HolderOnWith (M * D + N * C) α (fun x => f x * g x) s :=
  holderOn_bilinear (ContinuousLinearMap.mul ℝ ℝ)
    (fun v w => by simp only [ContinuousLinearMap.mul_apply', norm_mul]; rfl)
    hf hg hfn hgn

private theorem holderOn_clm_apply
    {E V W : Type*} [MetricSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {s : Set E} {C D M N α : ℝ≥0}
    {f : E → V →L[ℝ] W} {g : E → V}
    (hf : HolderOnWith C α f s) (hg : HolderOnWith D α g s)
    (hfn : ∀ x ∈ s, ‖f x‖ ≤ M) (hgn : ∀ x ∈ s, ‖g x‖ ≤ N) :
    HolderOnWith (M * D + N * C) α (fun x => f x (g x)) s :=
  holderOn_bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
    (fun f v => f.le_opNorm v) hf hg hfn hgn

private theorem holderOn_linear_isometry
    {E V W : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {s : Set E} {C α : ℝ≥0} (L : V →ₗᵢ[ℝ] W)
    {f : E → V} (hf : HolderOnWith C α f s) :
    HolderOnWith C α (fun x => L (f x)) s := by
  intro x hx y hy
  simpa only [L.isometry.edist_eq] using hf x hx y hy

private theorem holderOn_inv
    {E : Type*} [PseudoMetricSpace E] {s : Set E} {C α l : ℝ≥0}
    {f : E → ℝ} (hl : 0 < l) (hf : HolderOnWith C α f s)
    (hfn : ∀ x ∈ s, (l : ℝ) ≤ f x) :
    HolderOnWith (C / l ^ 2) α (fun x => (f x)⁻¹) s := by
  apply holderOn_of_dist_le
  intro x hx y hy
  have hlr : (0 : ℝ) < l := hl
  have hxpos := hlr.trans_le (hfn x hx)
  have hypos := hlr.trans_le (hfn y hy)
  rw [dist_eq_norm, inv_sub_inv hxpos.ne' hypos.ne', norm_div, norm_mul,
    Real.norm_of_nonneg hxpos.le, Real.norm_of_nonneg hypos.le, norm_sub_rev]
  calc
    ‖f x - f y‖ / (f x * f y) ≤
      ((C : ℝ) * dist x y ^ (α : ℝ)) / ((l : ℝ) ^ 2) := by
      apply div_le_div₀ (by positivity) _ (by positivity)
      · simpa only [pow_two] using mul_le_mul (hfn x hx) (hfn y hy) hlr.le hxpos.le
      · simpa only [dist_eq_norm] using hf.dist_le hx hy
    _ = ((C / l ^ 2 : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring

private theorem norm_inv_le
    {l a : ℝ} (hl : 0 < l) (ha : l ≤ a) : ‖a⁻¹‖ ≤ l⁻¹ := by
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (hl.le.trans ha))]
  exact inv_anti₀ hl ha

private theorem holderOn_bilin_apply
    {E V : Type*} [MetricSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set E} {C H J G M N α : ℝ≥0}
    {B : E → V →L[ℝ] V →L[ℝ] ℝ} {u v : E → V}
    (hB : HolderOnWith C α B s) (hu : HolderOnWith H α u s)
    (hv : HolderOnWith J α v s)
    (hBn : ∀ x ∈ s, ‖B x‖ ≤ G) (hun : ∀ x ∈ s, ‖u x‖ ≤ M)
    (hvn : ∀ x ∈ s, ‖v x‖ ≤ N) :
    HolderOnWith (G * M * J + N * (G * H + M * C)) α
      (fun x => B x (u x) (v x)) s := by
  apply holderOn_clm_apply (holderOn_clm_apply hB hu hBn hun) hv
  · intro x hx
    exact ((B x).le_opNorm (u x)).trans
      (mul_le_mul (hBn x hx) (hun x hx) (norm_nonneg _) G.coe_nonneg)
  · exact hvn

private theorem norm_bilin_apply_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {u v : V} {G M N : ℝ≥0}
    (hB : ‖B‖ ≤ G) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ N) :
    ‖B u v‖ ≤ (G : ℝ) * M * N := by
  exact (B.le_opNorm₂ u v).trans
    (mul_le_mul (mul_le_mul hB hu (norm_nonneg _) G.coe_nonneg) hv
      (norm_nonneg _) (mul_nonneg G.coe_nonneg M.coe_nonneg))

private theorem holderOn_div
    {E : Type*} [MetricSpace E] {s : Set E} {C D M α l : ℝ≥0}
    {f g : E → ℝ} (hl : 0 < l)
    (hf : HolderOnWith C α f s) (hg : HolderOnWith D α g s)
    (hfn : ∀ x ∈ s, ‖f x‖ ≤ M) (hgn : ∀ x ∈ s, (l : ℝ) ≤ g x) :
    HolderOnWith (C / l + M * D / l ^ 2) α (fun x => f x / g x) s := by
  have hi : ∀ x ∈ s, ‖(g x)⁻¹‖ ≤ (l⁻¹ : ℝ≥0) :=
    fun x hx => norm_inv_le (show (0 : ℝ) < l from hl) (hgn x hx)
  have h := holderOn_mul hf (holderOn_inv hl hg hgn) hfn hi
  have he : C / l + M * D / l ^ 2 = M * (D / l ^ 2) + l⁻¹ * C := by ring
  rw [he]
  simpa only [div_eq_mul_inv] using h

private theorem holderOn_complex_pair
    {E : Type*} [PseudoMetricSpace E] {s : Set E} {C D α : ℝ≥0}
    {a b : E → ℝ} (ha : HolderOnWith C α a s) (hb : HolderOnWith D α b s) :
    HolderOnWith (C + D) α (fun z => (a z : ℂ) + (b z : ℂ) * Complex.I) s := by
  apply holderOn_of_dist_le
  intro x hx y hy
  rw [dist_eq_norm]
  have he : ((a x : ℂ) + (b x : ℂ) * Complex.I) -
      ((a y : ℂ) + (b y : ℂ) * Complex.I) =
      ((a x - a y : ℝ) : ℂ) + ((b x - b y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he]
  calc
    _ ≤ ‖((a x - a y : ℝ) : ℂ)‖ + ‖((b x - b y : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = dist (a x) (a y) + dist (b x) (b y) := by
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, dist_eq_norm]
    _ ≤ (C : ℝ) * dist x y ^ (α : ℝ) + D * dist x y ^ (α : ℝ) :=
      add_le_add (ha.dist_le hx hy) (hb.dist_le hx hy)
    _ = ((C + D : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring

private theorem holderOn_twice
    {E : Type*} [PseudoMetricSpace E] {s : Set E} {C α : ℝ≥0}
    {f : E → ℝ} (hf : HolderOnWith C α f s) :
    HolderOnWith (2 * C) α (fun z => 2 * f z) s := by
  convert holderOn_add hf hf using 1 <;> simp only [two_mul]

private theorem toDual_complex_pair (D : ℂ →L[ℝ] ℝ) :
    toDual ℝ ℂ ((D 1 : ℂ) + (D Complex.I : ℂ) * Complex.I) = D := by
  have hr := (toDual ℝ ℂ).apply_symm_apply D
  have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) hr
  have hi := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) hr
  simp only [toDual_apply_apply, Complex.inner, one_mul, Complex.conj_re] at h1
  simp only [toDual_apply_apply, Complex.inner, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.conj_re, Complex.conj_im, zero_mul, one_mul, zero_sub,
    neg_neg] at hi
  rw [← h1, ← hi, Complex.re_add_im]
  exact hr

private theorem holderOn_fderivWithin_of_sq_add_eq
    {s : Set ℂ} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f s)
    {a q : ℂ → ℂ} {C A α D : ℝ≥0} (hα : 0 < α)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ D)
    (ha : HolderOnWith A α a s) (hq : HolderOnWith C α q s)
    (he : ∀ z ∈ s, ((fderivWithin ℝ f s z 1 : ℂ) +
      (fderivWithin ℝ f s z Complex.I : ℂ) * Complex.I + a z) ^ 2 = q z) :
    HolderOnWith (NNReal.sqrt (6 * C) + A * D ^ ((α : ℝ) - (α / 2 : ℝ≥0)))
      (α / 2) (fderivWithin ℝ f s) s := by
  let grad (z : ℂ) := (fderivWithin ℝ f s z 1 : ℂ) +
    (fderivWithin ℝ f s z Complex.I : ℂ) * Complex.I
  have hgc : ContinuousOn grad s := by
    have hdf := hf.continuousOn_fderivWithin hu (by norm_num)
    exact (Complex.continuous_ofReal.comp_continuousOn
      (hdf.clm_apply continuousOn_const)).add
      ((Complex.continuous_ofReal.comp_continuousOn
        (hdf.clm_apply continuousOn_const)).mul_const _)
  have hsq : HolderOnWith C α (fun z => (grad z + a z) ^ 2) s := by
    intro x hx y hy
    change edist ((grad x + a x) ^ 2) ((grad y + a y) ^ 2) ≤ _
    rw [he x hx, he y hy]
    exact hq x hx y hy
  have hh := Complex.holderOnWith_of_sq hs (hgc.add (ha.continuousOn hα)) hsq
  have hw := ha.of_le hdiam (show α / 2 ≤ α by exact div_le_self (by positivity) (by norm_num))
  have hg : HolderOnWith (NNReal.sqrt (6 * C) + A * D ^ ((α : ℝ) - (α / 2 : ℝ≥0)))
      (α / 2) grad s := by
    simpa only [Pi.add_apply, add_sub_cancel_right] using holderOn_sub hh hw
  have hD := holderOn_linear_isometry (toDual ℝ ℂ).toLinearIsometry hg
  simpa only [grad, LinearIsometryEquiv.coe_toLinearIsometry, toDual_complex_pair] using hD

theorem holderOnWith_fderivWithin_of_conformal_pair
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set ℂ} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f s)
    {B : ℂ → V →L[ℝ] V →L[ℝ] ℝ} {v w : ℂ → V} {t : V}
    {C H G M l α D : ℝ≥0} (hl : 0 < l) (hα : 0 < α)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ D)
    (hB : HolderOnWith C α B s) (hv : HolderOnWith H α v s)
    (hw : HolderOnWith H α w s)
    (hBn : ∀ z ∈ s, ‖B z‖ ≤ G) (hvn : ∀ z ∈ s, ‖v z‖ ≤ M)
    (hwn : ∀ z ∈ s, ‖w z‖ ≤ M) (ht : ‖t‖ ≤ 1)
    (hBs : ∀ z ∈ s, (B z).toBilinForm.IsSymm)
    (hBt : ∀ z ∈ s, (l : ℝ) ≤ B z t t)
    (horth : ∀ z ∈ s, B z (v z + fderivWithin ℝ f s z 1 • t)
      (w z + fderivWithin ℝ f s z Complex.I • t) = 0)
    (heq : ∀ z ∈ s, B z (v z + fderivWithin ℝ f s z 1 • t)
      (v z + fderivWithin ℝ f s z 1 • t) =
      B z (w z + fderivWithin ℝ f s z Complex.I • t)
        (w z + fderivWithin ℝ f s z Complex.I • t)) :
    let K := G * M / l
    let A := (G * H + M * C) / l + G * M * C / l ^ 2
    let R := (G * M * H + M * (G * H + M * C)) / l + G * M * M * C / l ^ 2
    HolderOnWith (NNReal.sqrt (6 * (8 * K * A + 4 * R)) +
      (2 * A) * D ^ ((α : ℝ) - (α / 2 : ℝ≥0))) (α / 2)
      (fderivWithin ℝ f s) s := by
  dsimp only
  let K := G * M / l
  let A := (G * H + M * C) / l + G * M * C / l ^ 2
  let R := (G * M * H + M * (G * H + M * C)) / l + G * M * M * C / l ^ 2
  let k (z : ℂ) := B z t t
  let a (z : ℂ) := B z (v z) t / k z
  let b (z : ℂ) := B z (w z) t / k z
  let Rvv (z : ℂ) := B z (v z) (v z) / k z
  let Rww (z : ℂ) := B z (w z) (w z) / k z
  let Rvw (z : ℂ) := B z (v z) (w z) / k z
  have hc : HolderOnWith 0 α (fun _ : ℂ => t) s := by
    intro x hx y hy
    simp only [edist_self, zero_le]
  have htn : ∀ z ∈ s, ‖(fun _ : ℂ => t) z‖ ≤ (1 : ℝ≥0) := fun _ _ => ht
  have hk : HolderOnWith C α k s := by
    simpa only [k, mul_one, mul_zero, add_zero, zero_add, one_mul] using
      holderOn_bilin_apply hB hc hc hBn htn htn
  have hnum (u : ℂ → V) (hun : ∀ z ∈ s, ‖u z‖ ≤ M) (z : ℂ) (hz : z ∈ s) :
      ‖B z (u z) t‖ ≤ ((G * M : ℝ≥0) : ℝ) := by
    simpa only [mul_one, NNReal.coe_mul, NNReal.coe_one] using
      norm_bilin_apply_le (hBn z hz) (hun z hz) (show ‖t‖ ≤ (1 : ℝ≥0) from ht)
  have ha : HolderOnWith A α a s := by
    simpa only [A, a, mul_zero, add_zero, zero_add, one_mul] using
      holderOn_div hl (holderOn_bilin_apply hB hv hc hBn hvn htn) hk (hnum v hvn) hBt
  have hb : HolderOnWith A α b s := by
    simpa only [A, b, mul_zero, add_zero, zero_add, one_mul] using
      holderOn_div hl (holderOn_bilin_apply hB hw hc hBn hwn htn) hk (hnum w hwn) hBt
  have hnorm (u : ℂ → V) (hun : ∀ z ∈ s, ‖u z‖ ≤ M) (z : ℂ) (hz : z ∈ s) :
      ‖B z (u z) t / k z‖ ≤ (K : ℝ) := by
    rw [norm_div, Real.norm_of_nonneg ((show (0 : ℝ) < l from hl).le.trans (hBt z hz))]
    exact div_le_div₀ (by positivity) (hnum u hun z hz) (show (0 : ℝ) < l from hl) (hBt z hz)
  have han : ∀ z ∈ s, ‖a z‖ ≤ K := hnorm v hvn
  have hbn : ∀ z ∈ s, ‖b z‖ ≤ K := hnorm w hwn
  have hr (u v' : ℂ → V) (hu' : HolderOnWith H α u s) (hv' : HolderOnWith H α v' s)
      (hun : ∀ z ∈ s, ‖u z‖ ≤ M) (hvn' : ∀ z ∈ s, ‖v' z‖ ≤ M) :
      HolderOnWith R α (fun z => B z (u z) (v' z) / k z) s := by
    apply holderOn_div hl (holderOn_bilin_apply hB hu' hv' hBn hun hvn') hk
    · intro z hz
      simpa only [NNReal.coe_mul] using norm_bilin_apply_le (hBn z hz) (hun z hz) (hvn' z hz)
    · exact hBt
  have hvv : HolderOnWith R α Rvv s := hr v v hv hv hvn hvn
  have hww : HolderOnWith R α Rww s := hr w w hw hw hwn hwn
  have hvw : HolderOnWith R α Rvw s := hr v w hv hw hvn hwn
  have haa : HolderOnWith (2 * K * A) α (fun z => a z ^ 2) s := by
    convert holderOn_mul ha ha han han using 1 <;> (try simp only [pow_two])
    ring
  have hbb : HolderOnWith (2 * K * A) α (fun z => b z ^ 2) s := by
    convert holderOn_mul hb hb hbn hbn using 1 <;> (try simp only [pow_two])
    ring
  have hab : HolderOnWith (2 * K * A) α (fun z => a z * b z) s := by
    convert holderOn_mul ha hb han hbn using 1
    ring
  have hreal := holderOn_add (holderOn_sub (holderOn_sub haa hbb) hvv) hww
  have himag := holderOn_sub (holderOn_twice hab) (holderOn_twice hvw)
  have hQ : HolderOnWith (8 * K * A + 4 * R) α
      (fun z => ((a z ^ 2 - b z ^ 2 - Rvv z + Rww z : ℝ) : ℂ) +
        ((2 * (a z * b z) - 2 * Rvw z : ℝ) : ℂ) * Complex.I) s := by
    convert holderOn_complex_pair hreal himag using 1
    ring
  have hA : HolderOnWith (2 * A) α (fun z => (a z : ℂ) + (b z : ℂ) * Complex.I) s := by
    simpa only [two_mul] using holderOn_complex_pair ha hb
  apply holderOn_fderivWithin_of_sq_add_eq hs hu hf hα hdiam hA hQ
  intro z hz
  have hh := sq_add_eq_of_conformal_pair (B z) (hBs z hz) (v z) (w z) t
    (fderivWithin ℝ f s z 1) (fderivWithin ℝ f s z Complex.I)
    ((show (0 : ℝ) < l from hl).trans_le (hBt z hz)).ne' (horth z hz) (heq z hz)
  dsimp only [a, b, k, Rvv, Rww, Rvw]
  convert hh using 1 <;> push_cast <;> ring

private theorem lipschitzOnWith_comp_of_derivative_bounds
    {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {s : Set E} (hs : Convex ℝ s) {X : E → V} {g : V → W}
    (hX : DifferentiableOn ℝ X s) (hg : ∀ z ∈ s, DifferentiableAt ℝ g (X z))
    {G L : ℝ≥0} (hDX : ∀ z ∈ s, ‖fderivWithin ℝ X s z‖ ≤ L)
    (hDg : ∀ z ∈ s, ‖fderiv ℝ g (X z)‖ ≤ G) :
    LipschitzOnWith (G * L) (g ∘ X) s := by
  apply hs.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun z hz => (hg z hz).hasFDerivAt.comp_hasFDerivWithinAt z (hX z hz).hasFDerivWithinAt)
  intro z hz
  apply NNReal.coe_le_coe.mp
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hDg z hz) (hDX z hz) (norm_nonneg _) G.coe_nonneg)

private theorem holderOn_clm_apply_unit
    {E V W : Type*} [MetricSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {s : Set E} {C α : ℝ≥0} {f : E → V →L[ℝ] W} {v : V}
    (hf : HolderOnWith C α f s) (hv : ‖v‖ ≤ 1) :
    HolderOnWith C α (fun z => f z v) s := by
  apply holderOn_of_dist_le
  intro x hx y hy
  calc
    dist (f x v) (f y v) = ‖(f x - f y) v‖ := by rw [dist_eq_norm]; rfl
    _ ≤ ‖f x - f y‖ * ‖v‖ := (f x - f y).le_opNorm v
    _ ≤ ‖f x - f y‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ ≤ C * dist x y ^ (α : ℝ) := by simpa only [dist_eq_norm] using hf.dist_le hx hy

private theorem fderivWithin_sub_smul_const_add
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set ℂ} (hu : UniqueDiffOn ℝ s) {X : ℂ → V} {f : ℂ → ℝ}
    (hX : DifferentiableOn ℝ X s) (hf : DifferentiableOn ℝ f s) (t : V)
    {z : ℂ} (hz : z ∈ s) :
    fderivWithin ℝ (fun z => X z - f z • t) s z + (fderivWithin ℝ f s z).smulRight t =
      fderivWithin ℝ X s z := by
  have h := ((hX z hz).hasFDerivWithinAt.sub ((hf z hz).hasFDerivWithinAt.smul_const t)).fderivWithin (hu z hz)
  change fderivWithin ℝ (fun z => X z - f z • t) s z = _ at h
  rw [h]
  exact sub_add_cancel _ _

private theorem holderOn_recover_derivative
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set ℂ} (hu : UniqueDiffOn ℝ s) {X : ℂ → V} {f : ℂ → ℝ} {t : V}
    (hX : DifferentiableOn ℝ X s) (hf : DifferentiableOn ℝ f s)
    {A C α : ℝ≥0} (ht : ‖t‖ ≤ 1)
    (hY : HolderOnWith A α (fderivWithin ℝ (fun z => X z - f z • t) s) s)
    (hZ : HolderOnWith C α (fderivWithin ℝ f s) s) :
    HolderOnWith (A + C) α (fderivWithin ℝ X s) s := by
  apply holderOn_of_dist_le
  intro x hx y hy
  rw [dist_eq_norm, ← fderivWithin_sub_smul_const_add hu hX hf t hx,
    ← fderivWithin_sub_smul_const_add hu hX hf t hy]
  have he :
      (fderivWithin ℝ (fun z => X z - f z • t) s x + (fderivWithin ℝ f s x).smulRight t) -
        (fderivWithin ℝ (fun z => X z - f z • t) s y + (fderivWithin ℝ f s y).smulRight t) =
      (fderivWithin ℝ (fun z => X z - f z • t) s x - fderivWithin ℝ (fun z => X z - f z • t) s y) +
        (fderivWithin ℝ f s x - fderivWithin ℝ f s y).smulRight t := by
    ext u
    simp only [add_apply, sub_apply, ContinuousLinearMap.smulRight_apply, sub_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖fderivWithin ℝ (fun z => X z - f z • t) s x - fderivWithin ℝ (fun z => X z - f z • t) s y‖ +
      ‖(fderivWithin ℝ f s x - fderivWithin ℝ f s y).smulRight t‖ := norm_add_le _ _
    _ ≤ (A : ℝ) * dist x y ^ (α : ℝ) + C * dist x y ^ (α : ℝ) := by
      apply add_le_add
      · simpa only [dist_eq_norm] using hY.dist_le hx hy
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        calc
          _ ≤ ‖fderivWithin ℝ f s x - fderivWithin ℝ f s y‖ := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (norm_nonneg _)
          _ ≤ _ := by simpa only [dist_eq_norm] using hZ.dist_le hx hy
    _ = ((A + C : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
private local instance : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance

theorem holderOnWith_fderivWithin_of_conformal_transverse
    {s : Set ℂ} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    {X : ℂ → V} {f : ℂ → ℝ} (hX : DifferentiableOn ℝ X s) (hf : ContDiffOn ℝ 1 f s)
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {t : V}
    {G G' L H M l α D : ℝ≥0} (hl : 0 < l) (hα : 0 < α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ D)
    (hg : ∀ z ∈ s, DifferentiableAt ℝ g (X z))
    (hDg : ∀ z ∈ s, ‖fderiv ℝ g (X z)‖ ≤ (G' : ℝ))
    (hDX : ∀ z ∈ s, ‖fderivWithin ℝ X s z‖ ≤ L)
    (hY : HolderOnWith H α (fderivWithin ℝ (fun z => X z - f z • t) s) s)
    (hDY : ∀ z ∈ s, ‖fderivWithin ℝ (fun z => X z - f z • t) s z‖ ≤ M)
    (hgn : ∀ z ∈ s, ‖g (X z)‖ ≤ G) (ht : ‖t‖ ≤ 1)
    (hgs : ∀ z ∈ s, (g (X z)).toBilinForm.IsSymm)
    (hgt : ∀ z ∈ s, (l : ℝ) ≤ g (X z) t t)
    (horth : ∀ z ∈ s, g (X z) (fderivWithin ℝ X s z 1) (fderivWithin ℝ X s z Complex.I) = 0)
    (heq : ∀ z ∈ s, g (X z) (fderivWithin ℝ X s z 1) (fderivWithin ℝ X s z 1) =
      g (X z) (fderivWithin ℝ X s z Complex.I) (fderivWithin ℝ X s z Complex.I)) :
    let C := G' * L * D ^ ((1 : ℝ) - (α : ℝ))
    let K := G * M / l
    let A := (G * H + M * C) / l + G * M * C / l ^ 2
    let R := (G * M * H + M * (G * H + M * C)) / l + G * M * M * C / l ^ 2
    let Z := NNReal.sqrt (6 * (8 * K * A + 4 * R)) + (2 * A) * D ^ ((α : ℝ) - (α / 2 : ℝ≥0))
    HolderOnWith Z (α / 2) (fderivWithin ℝ f s) s ∧
      HolderOnWith (H * D ^ ((α : ℝ) - (α / 2 : ℝ≥0)) + Z) (α / 2) (fderivWithin ℝ X s) s := by
  dsimp only
  let B := g ∘ X
  let v (z : ℂ) := fderivWithin ℝ (fun z => X z - f z • t) s z 1
  let w (z : ℂ) := fderivWithin ℝ (fun z => X z - f z • t) s z Complex.I
  have hXd := hX
  have hfd := hf.differentiableOn (by norm_num)
  have hB := (lipschitzOnWith_comp_of_derivative_bounds hs hXd hg hDX hDg).holderOnWith.of_le hdiam hα1
  have hv : HolderOnWith H α v s := holderOn_clm_apply_unit hY (by simp)
  have hw : HolderOnWith H α w s := holderOn_clm_apply_unit hY (by simp)
  have hnorm (u : ℂ) (hun : ‖u‖ ≤ 1) (z : ℂ) (hz : z ∈ s) :
      ‖fderivWithin ℝ (fun z => X z - f z • t) s z u‖ ≤ M := by
    calc
      _ ≤ ‖fderivWithin ℝ (fun z => X z - f z • t) s z‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M : ℝ) * 1 := mul_le_mul (hDY z hz) hun (norm_nonneg _) M.coe_nonneg
      _ = M := mul_one _
  have hdec (z : ℂ) (hz : z ∈ s) (u : ℂ) :
      fderivWithin ℝ (fun z => X z - f z • t) s z u + fderivWithin ℝ f s z u • t =
        fderivWithin ℝ X s z u := by
    exact congrArg (fun L : ℂ →L[ℝ] V => L u) (fderivWithin_sub_smul_const_add hu hXd hfd t hz)
  have ho (z : ℂ) (hz : z ∈ s) : B z (v z + fderivWithin ℝ f s z 1 • t)
      (w z + fderivWithin ℝ f s z Complex.I • t) = 0 := by
    dsimp only [v, w, B, Function.comp_def]
    rw [hdec z hz, hdec z hz]
    exact horth z hz
  have he (z : ℂ) (hz : z ∈ s) : B z (v z + fderivWithin ℝ f s z 1 • t)
      (v z + fderivWithin ℝ f s z 1 • t) =
      B z (w z + fderivWithin ℝ f s z Complex.I • t) (w z + fderivWithin ℝ f s z Complex.I • t) := by
    dsimp only [v, w, B, Function.comp_def]
    rw [hdec z hz, hdec z hz]
    exact heq z hz
  have hfH := holderOnWith_fderivWithin_of_conformal_pair hs hu hf hl hα hdiam hB hv hw hgn
    (hnorm 1 (by simp)) (hnorm Complex.I (by simp)) ht hgs hgt ho he
  refine ⟨?_, ?_⟩
  · simpa only [NNReal.coe_one] using hfH
  · apply holderOn_recover_derivative hu hXd hfd ht
      (hY.of_le hdiam (show α / 2 ≤ α from div_le_self (by positivity) (by norm_num)))
    simpa only [NNReal.coe_one] using hfH

end

section

open Filter
open scoped Topology ContDiff

private theorem uniqueDiffOn_closure_of_open_convex {s : Set ℂ}
    (hs : Convex ℝ s) (ho : IsOpen s) : UniqueDiffOn ℝ (closure s) := by
  by_cases he : s = ∅
  · simpa only [he, closure_empty] using (uniqueDiffOn_empty (𝕜 := ℝ) (E := ℂ))
  · exact uniqueDiffOn_convex hs.closure ((Set.nonempty_iff_ne_empty.mpr he).mono
      (ho.subset_interior_iff.mpr subset_closure))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
private local instance : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance

private theorem contDiffOn_closure_of_conformal_transverse
    {s : Set ℂ} (hs : Convex ℝ s) (ho : IsOpen s)
    {X : ℂ → V} {f : ℂ → ℝ} {t : V}
    (hf : ContinuousOn f (closure s)) (hfi : ContDiffOn ℝ 1 f s)
    (hXi : ContDiffOn ℝ 1 X s)
    (hY : ContDiffOn ℝ 1 (fun z => X z - f z • t) (closure s))
    {B : ℂ → V →L[ℝ] V →L[ℝ] ℝ} (hB : ContinuousOn B (closure s))
    (hBs : ∀ z ∈ s, (B z).toBilinForm.IsSymm)
    (hBt : ∀ z ∈ closure s, B z t t ≠ 0)
    (horth : ∀ z ∈ s, B z (fderiv ℝ X z 1) (fderiv ℝ X z Complex.I) = 0)
    (heq : ∀ z ∈ s, B z (fderiv ℝ X z 1) (fderiv ℝ X z 1) =
      B z (fderiv ℝ X z Complex.I) (fderiv ℝ X z Complex.I)) :
    ContDiffOn ℝ 1 f (closure s) ∧ ContDiffOn ℝ 1 X (closure s) := by
  have hu := uniqueDiffOn_closure_of_open_convex hs ho
  let Y := fun z => X z - f z • t
  let v := fun z => fderivWithin ℝ Y (closure s) z 1
  let w := fun z => fderivWithin ℝ Y (closure s) z Complex.I
  have hD : ContinuousOn (fderivWithin ℝ Y (closure s)) (closure s) :=
    hY.continuousOn_fderivWithin hu (by norm_num)
  have hdec (z : ℂ) (hz : z ∈ s) (u : ℂ) :
      fderivWithin ℝ Y (closure s) z u + fderiv ℝ f z u • t = fderiv ℝ X z u := by
    rw [fderivWithin_of_mem_nhds (mem_of_superset (ho.mem_nhds hz) subset_closure)]
    have hdX := (hXi.contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num)
    have hdf := (hfi.contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num)
    have hdY := (hdX.hasFDerivAt.sub (hdf.hasFDerivAt.smul_const t)).fderiv
    change fderiv ℝ Y z = _ at hdY
    rw [hdY]
    simp
  have hfc : ContDiffOn ℝ 1 f (closure s) := by
    apply DifferentialGeometry.Analysis.contDiffOn_one_closure_of_conformal_pair hs ho hf hfi hB
      (hD.clm_apply continuousOn_const) (hD.clm_apply continuousOn_const) continuousOn_const hBs hBt
    · intro z hz
      change B z (v z + fderiv ℝ f z 1 • t) (w z + fderiv ℝ f z Complex.I • t) = 0
      dsimp only [v, w]
      rw [hdec z hz, hdec z hz]
      exact horth z hz
    · intro z hz
      change B z (v z + fderiv ℝ f z 1 • t) (v z + fderiv ℝ f z 1 • t) =
        B z (w z + fderiv ℝ f z Complex.I • t) (w z + fderiv ℝ f z Complex.I • t)
      dsimp only [v, w]
      rw [hdec z hz, hdec z hz]
      exact heq z hz
  refine ⟨hfc, ?_⟩
  have hsum : ContDiffOn ℝ 1 (fun z => (X z - f z • t) + f z • t) (closure s) :=
    hY.add (hfc.smul contDiffOn_const)
  simpa only [sub_add_cancel] using hsum

private theorem exists_nnreal_bound_of_compact
    {A F : Type*} [TopologicalSpace A] [NormedAddCommGroup F]
    {s : Set A} (hs : IsCompact s) {F₀ : A → F} (hF : ContinuousOn F₀ s) :
    ∃ C : ℝ≥0, ∀ z ∈ s, ‖F₀ z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hF
  exact ⟨Real.toNNReal C, fun z hz => (hC z hz).trans (Real.le_coe_toNNReal C)⟩

private theorem exists_holderOnWith_closure_unit
    {s : Set ℂ} (hs : Convex ℝ s) (ho : IsOpen s) (hc : IsCompact (closure s))
    {X : ℂ → V} {f : ℂ → ℝ} {t : V} (ht : ‖t‖ ≤ 1)
    (hX : ContDiffOn ℝ 1 X (closure s)) (hf : ContDiffOn ℝ 1 f (closure s))
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {Ω : Set V} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 1 g Ω) (hXs : MapsTo X (closure s) Ω)
    (hgs : ∀ x ∈ Ω, (g x).toBilinForm.IsSymm)
    (hgt : ∀ z ∈ closure s, 0 < g (X z) t t)
    {H α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hY : HolderOnWith H α (fderivWithin ℝ (fun z => X z - f z • t) (closure s)) (closure s))
    (horth : ∀ z ∈ s, g (X z) (fderiv ℝ X z 1) (fderiv ℝ X z Complex.I) = 0)
    (heq : ∀ z ∈ s, g (X z) (fderiv ℝ X z 1) (fderiv ℝ X z 1) =
      g (X z) (fderiv ℝ X z Complex.I) (fderiv ℝ X z Complex.I)) :
    ∃ C : ℝ≥0, HolderOnWith C (α / 2) (fderivWithin ℝ X (closure s)) (closure s) := by
  have hu := uniqueDiffOn_closure_of_open_convex hs ho
  have hgc : ContinuousOn (fun z => g (X z)) (closure s) :=
    hg.continuousOn.comp hX.continuousOn hXs
  have hDgc : ContinuousOn (fun z => fderiv ℝ g (X z)) (closure s) :=
    (hg.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).comp hX.continuousOn hXs
  have hDXc := hX.continuousOn_fderivWithin hu (by norm_num)
  obtain ⟨G, hG⟩ := exists_nnreal_bound_of_compact hc hgc
  obtain ⟨G', hG'⟩ := exists_nnreal_bound_of_compact hc hDgc
  obtain ⟨L, hL⟩ := exists_nnreal_bound_of_compact hc hDXc
  have hYc : ContDiffOn ℝ 1 (fun z => X z - f z • t) (closure s) :=
    hX.sub (hf.smul contDiffOn_const)
  obtain ⟨M, hM⟩ := exists_nnreal_bound_of_compact hc
    (hYc.continuousOn_fderivWithin hu (by norm_num))
  obtain ⟨l, hl, hgl⟩ := hc.exists_forall_le'
    ((hgc.clm_apply continuousOn_const).clm_apply continuousOn_const) hgt
  let l₀ : ℝ≥0 := ⟨l, hl.le⟩
  obtain ⟨R, hR⟩ := exists_nnreal_bound_of_compact hc (continuous_id.continuousOn : ContinuousOn id (closure s))
  have hdiam : ∀ x ∈ closure s, ∀ y ∈ closure s, edist x y ≤ (2 * R : ℝ≥0) := by
    intro x hx y hy
    have hd : dist x y ≤ (2 * R : ℝ≥0) := by
      calc
        dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add_norm _ _
        _ ≤ R + R := add_le_add (hR x hx) (hR y hy)
        _ = (2 * R : ℝ≥0) := by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; ring
    simpa only [edist_dist, ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hd
  let D := fderivWithin ℝ X (closure s)
  have hv : ContinuousOn (fun z => D z 1) (closure s) := hDXc.clm_apply continuousOn_const
  have hw : ContinuousOn (fun z => D z Complex.I) (closure s) := hDXc.clm_apply continuousOn_const
  have hDi (z : ℂ) (hz : z ∈ s) : D z = fderiv ℝ X z :=
    fderivWithin_of_mem_nhds (mem_of_superset (ho.mem_nhds hz) subset_closure)
  have hoi : EqOn (fun z => g (X z) (D z 1) (D z Complex.I)) (fun _ => 0) s := by
    intro z hz
    dsimp only
    rw [hDi z hz]
    exact horth z hz
  have hei : EqOn (fun z => g (X z) (D z 1) (D z 1))
      (fun z => g (X z) (D z Complex.I) (D z Complex.I)) s := by
    intro z hz
    dsimp only
    rw [hDi z hz]
    exact heq z hz
  have horth' : ∀ z ∈ closure s, g (X z) (D z 1) (D z Complex.I) = 0 :=
    fun z hz => hoi.of_subset_closure ((hgc.clm_apply hv).clm_apply hw) continuousOn_const
      subset_closure Subset.rfl hz
  have heq' : ∀ z ∈ closure s, g (X z) (D z 1) (D z 1) =
      g (X z) (D z Complex.I) (D z Complex.I) :=
    fun z hz => hei.of_subset_closure ((hgc.clm_apply hv).clm_apply hv) ((hgc.clm_apply hw).clm_apply hw)
      subset_closure Subset.rfl hz
  have hfinal := DifferentialGeometry.Analysis.holderOnWith_fderivWithin_of_conformal_transverse
    hs.closure hu (hX.differentiableOn (by norm_num)) hf (l := l₀) hl hα hα1 hdiam
    (fun z hz => (hg.contDiffAt (hΩ.mem_nhds (hXs hz))).differentiableAt (by norm_num))
    hG' hL hY hM hG ht (fun z hz => hgs _ (hXs hz)) hgl horth' heq'
  exact ⟨_, hfinal.2⟩

theorem contDiffOn_one_closure_and_holderOnWith_of_conformal_transverse
    {s : Set ℂ} (hs : Convex ℝ s) (ho : IsOpen s) (hc : IsCompact (closure s))
    {X : ℂ → V} {f : ℂ → ℝ} {t : V}
    (hf : ContinuousOn f (closure s)) (hfi : ContDiffOn ℝ 1 f s)
    (hY : ContDiffOn ℝ 1 (fun z => X z - f z • t) (closure s))
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {Ω : Set V} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 1 g Ω) (hXs : MapsTo X (closure s) Ω)
    (hgs : ∀ x ∈ Ω, (g x).toBilinForm.IsSymm)
    (hgt : ∀ z ∈ closure s, 0 < g (X z) t t)
    {H α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hYH : HolderOnWith H α (fderivWithin ℝ (fun z => X z - f z • t) (closure s)) (closure s))
    (horth : ∀ z ∈ s, g (X z) (fderiv ℝ X z 1) (fderiv ℝ X z Complex.I) = 0)
    (heq : ∀ z ∈ s, g (X z) (fderiv ℝ X z 1) (fderiv ℝ X z 1) =
      g (X z) (fderiv ℝ X z Complex.I) (fderiv ℝ X z Complex.I)) :
    ContDiffOn ℝ 1 f (closure s) ∧ ContDiffOn ℝ 1 X (closure s) ∧
      ∃ C : ℝ≥0, HolderOnWith C (α / 2) (fderivWithin ℝ X (closure s)) (closure s) := by
  have hXc : ContinuousOn X (closure s) := by
    have hsum : ContinuousOn (fun z => (X z - f z • t) + f z • t) (closure s) :=
      hY.continuousOn.add (hf.smul continuousOn_const)
    simpa only [sub_add_cancel] using hsum
  have hXi : ContDiffOn ℝ 1 X s := by
    have hsum : ContDiffOn ℝ 1 (fun z => (X z - f z • t) + f z • t) s :=
      (hY.mono subset_closure).add (hfi.smul contDiffOn_const)
    simpa only [sub_add_cancel] using hsum
  obtain ⟨hfc, hX⟩ := contDiffOn_closure_of_conformal_transverse hs ho hf hfi hXi hY
    (hg.continuousOn.comp hXc hXs) (fun z hz => hgs _ (hXs (subset_closure hz)))
    (fun z hz => (hgt z hz).ne') horth heq
  refine ⟨hfc, hX, ?_⟩
  let c : ℝ := max ‖t‖ 1
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let t' := c⁻¹ • t
  let f' := fun z => c * f z
  have ht' : ‖t'‖ ≤ 1 := by
    calc
      ‖t'‖ = ‖t‖ / c := by
        simp only [t', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcpos.le), div_eq_mul_inv, mul_comm]
      _ ≤ 1 := (div_le_one hcpos).mpr (le_max_left _ _)
  have hscale (z : ℂ) : f' z • t' = f z • t := by
    dsimp only [f', t']
    rw [smul_smul]
    congr 1
    calc
      (c * f z) * c⁻¹ = (c * c⁻¹) * f z := by ring
      _ = f z := by rw [mul_inv_cancel₀ hcpos.ne', one_mul]
  have hYeq : (fun z => X z - f' z • t') = (fun z => X z - f z • t) := by
    funext z
    rw [hscale]
  have hgt' : ∀ z ∈ closure s, 0 < g (X z) t' t' := by
    intro z hz
    change 0 < g (X z) (c⁻¹ • t) (c⁻¹ • t)
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hcpos) (mul_pos (inv_pos.mpr hcpos) (hgt z hz))
  have hf' : ContDiffOn ℝ 1 f' (closure s) := contDiffOn_const.mul hfc
  have hYH' : HolderOnWith H α (fderivWithin ℝ (fun z => X z - f' z • t') (closure s))
      (closure s) := by rw [hYeq]; exact hYH
  exact exists_holderOnWith_closure_unit hs ho hc ht' hX hf'
    hΩ hg hXs hgs hgt' hα hα1 hYH' horth heq

end

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Complex/ConformalGradientHolder.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/ConformalBoundaryRegularity.lean ======
section


noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.Analysis

private theorem halfDisk_geometry {R : ℝ} (hR : 0 < R) :
    Convex ℝ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} ∧
      UniqueDiffOn ℝ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} ∧
      closure {z : ℂ | ‖z‖ < R ∧ 0 < z.im} = {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} := by
  let K : Set ℂ := {z | ‖z‖ ≤ R ∧ 0 ≤ z.im}
  have hKeq : K = closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im} := by
    ext z
    simp [K]
  have hc : Convex ℝ K := by
    rw [hKeq]
    exact (convex_closedBall (0 : ℂ) R).inter (convex_halfSpace_im_ge 0)
  have hclosed : IsClosed K := (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_im)
  have hi : interior K = {z : ℂ | ‖z‖ < R ∧ 0 < z.im} := by
    rw [hKeq, interior_inter, interior_closedBall _ hR.ne', Complex.interior_setOfPred_le_im]
    ext z
    simp
  have hne : (interior K).Nonempty := by
    rw [hi]
    refine ⟨((R / 2 : ℝ) : ℂ) * Complex.I, ?_⟩
    simp only [mem_ofPred_eq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < R / 2), Complex.mul_I_im,
      Complex.ofReal_re]
    constructor <;> linarith
  refine ⟨hc, uniqueDiffOn_convex hc hne, ?_⟩
  rw [← hi, hc.closure_interior_eq_closure_of_nonempty_interior hne, hclosed.closure_eq]

private theorem contDiffOn_one_and_holder_halfDisk_of_conformal_transverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : ℂ → E} (l : E →L[ℝ] ℝ) (t : E) {R β : ℝ} (hR : 0 < R) (hβ : 0 ≤ β)
    (hX : ContinuousOn X {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hXi : ContDiffOn ℝ ∞ X {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (htrace : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → X z - l (X z) • t = 0)
    (hΔ : ∀ z : ℂ, ‖z‖ < R → 0 < z.im →
      ‖Laplacian.laplacian (fun w => X w - l (X w) • t) z‖ ≤
        β * ‖fderiv ℝ (fun w => X w - l (X w) • t) z‖ ^ 2)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hB : ContDiffOn ℝ 1 B Ω) (hXs : MapsTo X {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} Ω)
    (hBs : ∀ x ∈ Ω, (B x).toBilinForm.IsSymm)
    (hBt : ∀ z ∈ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}, 0 < B (X z) t t)
    (ho : ∀ z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.im},
      B (X z) (fderiv ℝ X z 1) (fderiv ℝ X z Complex.I) = 0)
    (he : ∀ z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.im},
      B (X z) (fderiv ℝ X z 1) (fderiv ℝ X z 1) =
        B (X z) (fderiv ℝ X z Complex.I) (fderiv ℝ X z Complex.I)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧
      ContDiffOn ℝ 1 X {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} ∧
      ∃ C : ℝ≥0, HolderOnWith C (1 / 4) (fderivWithin ℝ X
        {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} := by
  let Y := fun z => X z - l (X z) • t
  let K : Set ℂ := {z | ‖z‖ ≤ R ∧ 0 ≤ z.im}
  let S : Set ℂ := {z | ‖z‖ < R ∧ 0 < z.im}
  have hSO : IsOpen S := (isOpen_lt continuous_norm (continuous_const (y := R))).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im)
  have hYi : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ContDiffAt ℝ 2 Y z := by
    intro z hz hi
    have hd : ContDiffAt ℝ 2 X z :=
      ((contDiffOn_infty.mp hXi 2).contDiffAt (hSO.mem_nhds ⟨hz, hi⟩))
    exact hd.sub ((l.contDiff.contDiffAt.comp z hd).smul contDiffAt_const)
  obtain ⟨ρ, hρ, hρR, u, C, hu, hDu, hue⟩ :=
    exists_contDiff_one_extension_of_norm_laplacian_le_mul_norm_fderiv_sq hR hβ
      (hX.sub ((l.continuous.comp_continuousOn hX).smul continuousOn_const)) hYi hΔ htrace
      (α := 1 / 2) (by norm_num) (by norm_num)
  let Kρ : Set ℂ := {z | ‖z‖ ≤ ρ ∧ 0 ≤ z.im}
  let Sρ : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}
  have hKD : UniqueDiffOn ℝ Kρ := (halfDisk_geometry hρ).2.1
  have hcl : closure Sρ = Kρ := (halfDisk_geometry hρ).2.2
  have hKsub : Kρ ⊆ K := fun z hz => ⟨hz.1.trans hρR.le, hz.2⟩
  have hSsub : Sρ ⊆ S := fun z hz => ⟨hz.1.trans hρR, hz.2⟩
  have hSρO : IsOpen Sρ := (isOpen_lt continuous_norm (continuous_const (y := ρ))).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im)
  have hSρC : Convex ℝ Sρ := by
    have hs : Sρ = ball (0 : ℂ) ρ ∩ {z : ℂ | 0 < z.im} := by ext z; simp [Sρ]
    rw [hs]
    exact (convex_ball (0 : ℂ) ρ).inter (convex_halfSpace_im_gt 0)
  have hKcompact : IsCompact Kρ := by
    apply (isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_im))
    intro z hz
    simpa using hz.1
  change EqOn u Y Kρ at hue
  have hY : ContDiffOn ℝ 1 Y Kρ := hu.contDiffOn.congr hue.symm
  have hYH : HolderOnWith C (1 / 2) (fderivWithin ℝ Y Kρ) Kρ := by
    have hder (z : ℂ) (hz : z ∈ Kρ) : fderivWithin ℝ Y Kρ z = fderiv ℝ u z := by
      rw [fderivWithin_congr hue.symm (hue hz).symm]
      exact (hu.differentiable (by norm_num) z).fderivWithin (hKD z hz)
    intro x hx y hy
    rw [hder x hx, hder y hy]
    exact hDu x y
  have hrec := contDiffOn_one_closure_and_holderOnWith_of_conformal_transverse
    hSρC hSρO (by rwa [hcl])
    (f := fun z => l (X z)) (t := t)
    (by rw [hcl]; exact l.continuous.comp_continuousOn (hX.mono hKsub))
    (l.contDiff.comp_contDiffOn ((contDiffOn_infty.mp hXi 1).mono hSsub))
    (by rwa [hcl]) hΩ hB (by rw [hcl]; exact hXs.mono hKsub (Subset.refl _)) hBs
    (by rw [hcl]; exact fun z hz => hBt z (hKsub hz))
    (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num) (by rwa [hcl])
    (fun z hz => ho z (hSsub hz)) (fun z hz => he z (hSsub hz))
  rw [hcl] at hrec
  obtain ⟨_, hXC, D, hD⟩ := hrec
  refine ⟨ρ, hρ, hρR, hXC, D, ?_⟩
  norm_num at hD ⊢
  exact hD

theorem exists_contDiffOn_halfDisk_of_conformal_transverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : ℂ → E} (l : E →L[ℝ] ℝ) (t : E) {R β : ℝ} (hR : 0 < R) (hβ : 0 ≤ β)
    (hX : ContinuousOn X {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hXi : ContDiffOn ℝ ∞ X {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (htrace : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → X z - l (X z) • t = 0)
    (hΔ : ∀ z : ℂ, ‖z‖ < R → 0 < z.im →
      ‖Laplacian.laplacian (fun w => X w - l (X w) • t) z‖ ≤
        β * ‖fderiv ℝ (fun w => X w - l (X w) • t) z‖ ^ 2)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hB : ContDiffOn ℝ 1 B Ω) (hXs : MapsTo X {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} Ω)
    (hBp : ∀ x ∈ Ω, LinearMap.IsPosSemidef (B x).toBilinForm)
    (hBt : ∀ z ∈ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}, 0 < B (X z) t t)
    (hBa : ∀ x : ℝ, |x| ≤ R → ∀ v : E,
      B (X (x : ℂ)) t v = B (X (x : ℂ)) t t * l v)
    (ho : ∀ z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.im},
      B (X z) (fderiv ℝ X z 1) (fderiv ℝ X z Complex.I) = 0)
    (he : ∀ z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.im},
      B (X z) (fderiv ℝ X z 1) (fderiv ℝ X z 1) =
        B (X z) (fderiv ℝ X z Complex.I) (fderiv ℝ X z Complex.I))
    {F : (E × (ℂ →L[ℝ] E)) → E} (hF : ContDiffOn ℝ ∞ F (Ω ×ˢ univ))
    (hPDE : EqOn (Laplacian.laplacian X) (fun z => F (X z, fderiv ℝ X z))
      {z : ℂ | ‖z‖ < R ∧ 0 < z.im}) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧
      ContDiffOn ℝ ∞ X {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} := by
  obtain ⟨ρ, hρ, hρR, hXC, C, hDC⟩ :=
    contDiffOn_one_and_holder_halfDisk_of_conformal_transverse l t hR hβ hX hXi htrace hΔ
      hΩ hB hXs (fun x hx => LinearMap.BilinForm.isSymm_iff.mpr (hBp x hx).1) hBt ho he
  let K : Set ℂ := {z | ‖z‖ ≤ ρ ∧ 0 ≤ z.im}
  let S : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}
  let T : Set ℂ := {z | ‖z‖ ≤ ρ / 2 ∧ 0 ≤ z.im}
  have hhalf : 0 < ρ / 2 := half_pos hρ
  have hquarter : 0 < ρ / 4 := by positivity
  have hqr : ρ / 4 < ρ / 2 := by linarith
  have hSO : IsOpen S := (isOpen_lt continuous_norm (continuous_const (y := ρ))).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im)
  have hKD : UniqueDiffOn ℝ K := (halfDisk_geometry hρ).2.1
  have hTD : UniqueDiffOn ℝ T := (halfDisk_geometry hhalf).2.1
  have hcl : closure S = K := (halfDisk_geometry hρ).2.2
  have hTK : T ⊆ K := fun z hz => ⟨hz.1.trans (by linarith), hz.2⟩
  have hKR : K ⊆ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} :=
    fun z hz => ⟨hz.1.trans hρR.le, hz.2⟩
  have hTR := hTK.trans hKR
  let Q : E →L[ℝ] E := l.smulRight t
  let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - Q
  have hPQ : P + Q = ContinuousLinearMap.id ℝ E := sub_add_cancel _ _
  have hN : ∀ x : ℝ, |x| ≤ ρ / 2 → Q (fderivWithin ℝ X T (x : ℂ) Complex.I) = 0 := by
    intro x hx
    have hxT : (x : ℂ) ∈ T := by simpa [T] using hx
    have hxK := hTK hxT
    have hxi : x ∈ Ioo (-ρ) ρ := by
      have hle := abs_le.mp hx
      constructor <;> linarith
    have hseg : ∀ r ∈ Ioo (-ρ) ρ, (r : ℂ) ∈ closure S := by
      intro r hr
      rw [hcl]
      change ‖(r : ℂ)‖ ≤ ρ ∧ 0 ≤ (r : ℂ).im
      have har : |r| ≤ ρ := abs_le.mpr ⟨hr.1.le, hr.2.le⟩
      simpa using har
    have hscalar := fderivWithin_normal_eq_zero_of_conformal_interior hSO
      (by rwa [hcl]) (by rwa [hcl]) hxi hseg
      (l := l) (t := t) (fun r hr => htrace (r : ℂ)
        (by have hrK := hseg r hr; rw [hcl] at hrK; exact (hKR hrK).1) (by simp))
      (hB.continuousOn.mono (by
        rintro y ⟨z, hz, rfl⟩
        rw [hcl] at hz
        exact hXs (hKR hz)))
      (hBp _ (hXs (hKR hxK))) (hBt _ (hKR hxK)).ne'
      (hBa x ((hx.trans (by linarith : ρ / 2 ≤ ρ)).trans hρR.le))
      (fun z hz => ho z ⟨hz.1.trans hρR, hz.2⟩)
      (fun z hz => he z ⟨hz.1.trans hρR, hz.2⟩)
    rw [hcl] at hscalar
    have hL : fderivWithin ℝ (fun z => l (X z)) K (x : ℂ) =
        l.comp (fderivWithin ℝ X K (x : ℂ)) :=
      (l.hasFDerivAt.comp_hasFDerivWithinAt _
        ((hXC _ hxK).differentiableWithinAt (by norm_num)).hasFDerivWithinAt).fderivWithin
        (hKD _ hxK)
    rw [hL] at hscalar
    change l (fderivWithin ℝ X K (x : ℂ) Complex.I) = 0 at hscalar
    rw [fderivWithin_subset hTK (hTD _ hxT)
      ((hXC _ hxK).differentiableWithinAt (by norm_num))]
    change l (fderivWithin ℝ X K (x : ℂ) Complex.I) • t = 0
    rw [hscalar, zero_smul]
  have hDT : HolderOnWith C (1 / 4) (iteratedFDerivWithin ℝ 1 X T) T := by
    have hD (z : ℂ) (hz : z ∈ T) : fderivWithin ℝ X T z = fderivWithin ℝ X K z :=
      fderivWithin_subset hTK (hTD z hz) ((hXC z (hTK hz)).differentiableWithinAt (by norm_num))
    intro x hx y hy
    simpa only [edist_dist, dist_iteratedFDerivWithin_one X X (hTD x hx) (hTD y hy), hD x hx, hD y hy]
      using hDC x (hTK hx) y (hTK hy)
  let U : Set (ℂ × E × (ℂ →L[ℝ] E)) := univ ×ˢ (Ω ×ˢ univ)
  have hU : IsOpen U := isOpen_univ.prod (hΩ.prod isOpen_univ)
  have hFU : ContDiffOn ℝ ∞ (fun p : ℂ × E × (ℂ →L[ℝ] E) => F p.2) U :=
    hF.comp contDiffOn_snd (fun p hp => hp.2)
  have hTI : {z : ℂ | ‖z‖ < ρ / 2 ∧ 0 < z.im} ⊆
      {z : ℂ | ‖z‖ < R ∧ 0 < z.im} :=
    fun z hz => ⟨hz.1.trans (by linarith), hz.2⟩
  obtain ⟨hnew, _⟩ := contDiffOn_halfDisk_of_semilinear_mixed_boundary P Q hPQ hquarter hqr
    (hXC.mono hTK) (hXi.mono hTI) (by norm_num : (0 : ℝ≥0) < 1 / 4) (by norm_num) hDT
    hU (fun z hz => ⟨mem_univ _, hXs (hTR hz), mem_univ _⟩) hFU (hPDE.mono hTI)
    (fun x hx => by
      change X (x : ℂ) - l (X (x : ℂ)) • t = 0
      exact htrace (x : ℂ) (by simpa using hx.trans (by linarith : ρ / 2 ≤ R)) (by simp)) hN
  exact ⟨ρ / 4, hquarter, by linarith, hnew⟩

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/ConformalBoundaryRegularity.lean ======
