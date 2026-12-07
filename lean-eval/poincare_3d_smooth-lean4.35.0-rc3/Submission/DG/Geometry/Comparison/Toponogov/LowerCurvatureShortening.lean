-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/HyperbolicSupport.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/HyperbolicComparisonAngle.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/LowerCurvatureDistanceSupport.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/LowerCurvatureCoshSupport.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/LowerCurvatureShortening.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.Positivity
import Submission.DG.Geometry.Comparison.Toponogov.ComparisonAngle
import Submission.DG.Geometry.Comparison.RadialHessianLowerBound
import Submission.DG.Geometry.Comparison.Toponogov.CalabiTail
import Submission.DG.Analysis.Calculus.Derivative.Curve
import Submission.DG.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import Submission.DG.Geometry.Comparison.Toponogov.CompleteShortening

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/HyperbolicSupport.lean ======
section


open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.ODE

private theorem second_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x : ℝ}
    (hmin : IsLocalMin f x) (hc : ContinuousAt f x) : 0 ≤ deriv (deriv f) x := by
  by_contra h
  have hneg : deriv (deriv f) x < 0 := lt_of_not_ge h
  have hmax : IsLocalMax f x := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmax, hmin] with y h1 h2
    exact le_antisymm h1 h2
  have hzero : deriv (deriv f) x = 0 := by
    simpa only [deriv_const', deriv_const] using heq.deriv.deriv_eq
  exact (ne_of_lt hneg) hzero

theorem le_of_second_deriv_upper_support {f h : ℝ → ℝ} {a b c : ℝ}
    (hc : 0 < c) (hf : ContinuousOn f (Icc a b))
    (hh : ContDiffOn ℝ 2 h (Icc a b)) (hha : h a ≤ f a) (hhb : h b ≤ f b)
    (hode : ∀ x ∈ Ioo a b, deriv (deriv h) x = c * h x)
    (hsupport : ∀ x ∈ Ioo a b, ∀ ε : ℝ, 0 < ε → ∃ ψ : ℝ → ℝ,
      ContDiffAt ℝ 2 ψ x ∧ ψ x = f x ∧
        (∀ᶠ y in 𝓝 x, f y ≤ ψ y) ∧ deriv (deriv ψ) x ≤ c * f x + ε) :
    ∀ x ∈ Icc a b, h x ≤ f x := by
  intro x hx
  by_contra hbad
  have hgap : f x - h x < 0 := sub_neg.mpr (lt_of_not_ge hbad)
  let G : ℝ → ℝ := fun t => f t - h t
  have hGD : ContinuousOn G (Icc a b) := hf.sub hh.continuousOn
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx⟩ hGD
  have hGm : G m < 0 := lt_of_le_of_lt (hmin hx) hgap
  have ham : a < m := by
    refine lt_of_le_of_ne hm.1 ?_
    intro heq
    rw [← heq] at hGm
    dsimp only [G] at hGm
    linarith
  have hmb : m < b := by
    refine lt_of_le_of_ne hm.2 ?_
    intro heq
    rw [heq] at hGm
    dsimp only [G] at hGm
    linarith
  let ε : ℝ := -(c * G m) / 2
  have hε : 0 < ε := by dsimp only [ε]; nlinarith [mul_neg_of_pos_of_neg hc hGm]
  obtain ⟨ψ, hψC, hcontact, habove, hsecond⟩ := hsupport m ⟨ham, hmb⟩ ε hε
  let φ : ℝ → ℝ := fun t => ψ t - h t
  have hminloc : IsLocalMin G m := hmin.isLocalMin (Icc_mem_nhds ham hmb)
  have hφmin : IsLocalMin φ m := by
    filter_upwards [hminloc, habove] with t ht hle
    dsimp only [φ, G] at *
    rw [hcontact]
    linarith
  have hhC : ContDiffAt ℝ 2 h m := (hh m hm).contDiffAt (Icc_mem_nhds ham hmb)
  have hhDiff : ∀ᶠ t in 𝓝 m, DifferentiableAt ℝ h t :=
    (hhC.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  have hψDiff : ∀ᶠ t in 𝓝 m, DifferentiableAt ℝ ψ t :=
    (hψC.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  have hφ_deriv : deriv φ =ᶠ[𝓝 m] fun t => deriv ψ t - deriv h t := by
    filter_upwards [hψDiff, hhDiff] with t ht hht
    exact deriv_sub ht hht
  have hψSecond : DifferentiableAt ℝ (deriv ψ) m :=
    (hψC.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hhSecond : DifferentiableAt ℝ (deriv h) m :=
    (hhC.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hφ_second : deriv (deriv φ) m = deriv (deriv ψ) m - c * h m := by
    rw [hφ_deriv.deriv_eq]
    simpa only [Pi.sub_apply, hode m ⟨ham, hmb⟩] using! (hψSecond.hasDerivAt.sub hhSecond.hasDerivAt).deriv
  have hnonneg := second_deriv_nonneg_of_isLocalMin hφmin
    (hψC.continuousAt.sub hhC.continuousAt)
  rw [hφ_second] at hnonneg
  dsimp only [ε, G] at hsecond hGm
  nlinarith [mul_neg_of_pos_of_neg hc hGm]

private theorem hyperbolic_linear_combination_second_deriv (k u v x : ℝ) :
    deriv (deriv (fun t => Real.cosh (k * t) * u + Real.sinh (k * t) * v)) x =
      k ^ 2 * (Real.cosh (k * x) * u + Real.sinh (k * x) * v) := by
  have hd (t : ℝ) : HasDerivAt
      (fun t => Real.cosh (k * t) * u + Real.sinh (k * t) * v)
      (Real.sinh (k * t) * k * u + Real.cosh (k * t) * k * v) t := by
    simpa only [mul_one] using!
      ((((hasDerivAt_id t).const_mul k).cosh).mul_const u).add
        ((((hasDerivAt_id t).const_mul k).sinh).mul_const v)
  have hd_eq : deriv (fun t => Real.cosh (k * t) * u + Real.sinh (k * t) * v) =
      fun t => Real.sinh (k * t) * k * u + Real.cosh (k * t) * k * v :=
    funext fun t => (hd t).deriv
  rw [hd_eq]
  have hdd := (((((hasDerivAt_id x).const_mul k).sinh).mul_const k).mul_const u).add
    (((((hasDerivAt_id x).const_mul k).cosh).mul_const k).mul_const v)
  convert! hdd.deriv using 1
  simp only [mul_one, id_eq]
  ring

theorem hyperbolic_chord_le_of_second_deriv_upper_support {f : ℝ → ℝ} {k A : ℝ}
    (hk : 0 < k) (hA : 0 < A) (hf : ContinuousOn f (Icc 0 A))
    (hsupport : ∀ x ∈ Ioo 0 A, ∀ ε : ℝ, 0 < ε → ∃ ψ : ℝ → ℝ,
      ContDiffAt ℝ 2 ψ x ∧ ψ x = f x ∧
        (∀ᶠ y in 𝓝 x, f y ≤ ψ y) ∧ deriv (deriv ψ) x ≤ k ^ 2 * f x + ε)
    {a : ℝ} (ha : a ∈ Icc 0 A) :
    Real.cosh (k * a) * f 0 + Real.sinh (k * a) / Real.sinh (k * A) *
      (f A - Real.cosh (k * A) * f 0) ≤ f a := by
  let v := (f A - Real.cosh (k * A) * f 0) / Real.sinh (k * A)
  have hsinh : Real.sinh (k * A) ≠ 0 :=
    ne_of_gt (Real.sinh_pos_iff.mpr (mul_pos hk hA))
  have h := le_of_second_deriv_upper_support (f := f)
    (h := fun t => Real.cosh (k * t) * f 0 + Real.sinh (k * t) * v)
    (sq_pos_of_pos hk) hf (by fun_prop) (by simp) (by
      dsimp only [v]
      field_simp
      ring_nf
      exact le_refl _)
    (fun x _ => hyperbolic_linear_combination_second_deriv k (f 0) v x)
    hsupport a ha
  convert h using 1
  dsimp only [v]
  ring

theorem hyperbolic_quotient_mono_of_second_deriv_upper_support
    {f : ℝ → ℝ} {k A a : ℝ}
    (hk : 0 < k) (hA : 0 < A) (hf : ContinuousOn f (Icc 0 A))
    (hsupport : ∀ x ∈ Ioo 0 A, ∀ ε : ℝ, 0 < ε → ∃ ψ : ℝ → ℝ,
      ContDiffAt ℝ 2 ψ x ∧ ψ x = f x ∧
        (∀ᶠ y in 𝓝 x, f y ≤ ψ y) ∧ deriv (deriv ψ) x ≤ k ^ 2 * f x + ε)
    (ha : 0 < a) (haA : a ≤ A) :
    (Real.cosh (k * a) * f 0 - f a) / Real.sinh (k * a) ≤
      (Real.cosh (k * A) * f 0 - f A) / Real.sinh (k * A) := by
  have h := hyperbolic_chord_le_of_second_deriv_upper_support hk hA hf hsupport ⟨ha.le, haA⟩
  have hsa : 0 < Real.sinh (k * a) := Real.sinh_pos_iff.mpr (mul_pos hk ha)
  have hsA : 0 < Real.sinh (k * A) := Real.sinh_pos_iff.mpr (mul_pos hk hA)
  rw [div_le_div_iff₀ hsa hsA]
  have hmul := mul_le_mul_of_nonneg_right h hsA.le
  field_simp at hmul
  nlinarith

end DifferentialGeometry.Analysis.ODE
end
-- ====== end DifferentialGeometry/Analysis/ODE/HyperbolicSupport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/HyperbolicComparisonAngle.lean ======
section


section
namespace DifferentialGeometry.Geometry.Comparison.Toponogov

noncomputable def hyperbolicComparisonCosine (k a b c : ℝ) : ℝ :=
  (Real.cosh (k * a) * Real.cosh (k * b) - Real.cosh (k * c)) /
    (Real.sinh (k * a) * Real.sinh (k * b))

noncomputable def hyperbolicComparisonAngle (k a b c : ℝ) : ℝ :=
  Real.arccos (hyperbolicComparisonCosine k a b c)

theorem hyperbolicComparisonCosine_comm (k a b c : ℝ) :
    hyperbolicComparisonCosine k a b c = hyperbolicComparisonCosine k b a c := by
  unfold hyperbolicComparisonCosine
  rw [mul_comm (Real.cosh _), mul_comm (Real.sinh _)]

theorem hyperbolicComparisonAngle_comm (k a b c : ℝ) :
    hyperbolicComparisonAngle k a b c = hyperbolicComparisonAngle k b a c := by
  unfold hyperbolicComparisonAngle
  rw [hyperbolicComparisonCosine_comm]

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

section
open Filter
open scoped Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

private theorem sinh_dslope_identity (x : ℝ) :
    x * dslope Real.sinh 0 x = Real.sinh x := by
  simpa only [sub_zero, smul_eq_mul, Real.sinh_zero] using sub_smul_dslope Real.sinh 0 x

private theorem cosh_sub_eq_two_sinh (x y z : ℝ) :
    Real.cosh z - Real.cosh x * Real.cosh y + Real.sinh x * Real.sinh y =
      2 * Real.sinh ((z + x - y) / 2) * Real.sinh ((z - x + y) / 2) := by
  have hs : (z + x - y) / 2 + (z - x + y) / 2 = z := by ring
  have hd : (z + x - y) / 2 - (z - x + y) / 2 = x - y := by ring
  have hadd := Real.cosh_add ((z + x - y) / 2) ((z - x + y) / 2)
  have hsub := Real.cosh_sub ((z + x - y) / 2) ((z - x + y) / 2)
  rw [hs] at hadd
  rw [hd, Real.cosh_sub] at hsub
  linarith

private theorem comparison_cosine_difference_identity {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.cosh x * Real.cosh y - Real.cosh z) / (Real.sinh x * Real.sinh y) -
      (x ^ 2 + y ^ 2 - z ^ 2) / (2 * x * y) =
    ((z ^ 2 - (x - y) ^ 2) / (2 * x * y)) *
      (1 - dslope Real.sinh 0 ((z + x - y) / 2) *
        dslope Real.sinh 0 ((z - x + y) / 2) /
        (dslope Real.sinh 0 x * dslope Real.sinh 0 y)) := by
  have hsx : Real.sinh x ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hx)
  have hsy : Real.sinh y ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hy)
  rw [dslope_of_ne Real.sinh hx.ne', dslope_of_ne Real.sinh hy.ne']
  simp only [slope_def_field, sub_zero, Real.sinh_zero]
  have h := cosh_sub_eq_two_sinh x y z
  have hu := sinh_dslope_identity ((z + x - y) / 2)
  have hv := sinh_dslope_identity ((z - x + y) / 2)
  rw [← hu, ← hv] at h
  field_simp
  nlinarith [h]

private theorem comparison_cosine_complement_bounds {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hlower : |x - y| ≤ z) (hupper : z ≤ x + y) :
    0 ≤ (z ^ 2 - (x - y) ^ 2) / (2 * x * y) ∧
      (z ^ 2 - (x - y) ^ 2) / (2 * x * y) ≤ 2 := by
  have hden : 0 < 2 * x * y := by positivity
  have hz : 0 ≤ z := (abs_nonneg _).trans hlower
  constructor
  · apply div_nonneg _ hden.le
    nlinarith [sq_abs (x - y), mul_self_le_mul_self (abs_nonneg _) hlower]
  · rw [div_le_iff₀ hden]
    nlinarith [mul_self_le_mul_self hz hupper]

private theorem tendsto_dimensionless_comparison_difference
    {ι : Type*} {l : Filter ι} {x y z : ι → ℝ}
    (hgood : ∀ᶠ i in l, 0 < x i ∧ 0 < y i ∧ |x i - y i| ≤ z i ∧ z i ≤ x i + y i)
    (hx : Tendsto x l (𝓝 0)) (hy : Tendsto y l (𝓝 0)) :
    Tendsto (fun i =>
      (Real.cosh (x i) * Real.cosh (y i) - Real.cosh (z i)) /
        (Real.sinh (x i) * Real.sinh (y i)) -
      (x i ^ 2 + y i ^ 2 - z i ^ 2) / (2 * x i * y i)) l (𝓝 0) := by
  have hz : Tendsto z l (𝓝 0) := squeeze_zero'
    (hgood.mono fun i hi => (abs_nonneg _).trans hi.2.2.1)
    (hgood.mono fun i hi => hi.2.2.2) (by simpa using hx.add hy)
  have hu : Tendsto (fun i => (z i + x i - y i) / 2) l (𝓝 0) := by
    simpa using ((hz.add hx).sub hy).div_const 2
  have hv : Tendsto (fun i => (z i - x i + y i) / 2) l (𝓝 0) := by
    simpa using ((hz.sub hx).add hy).div_const 2
  have hcont : ContinuousAt (dslope Real.sinh 0) 0 :=
    continuousAt_dslope_same.mpr Real.differentiableAt_sinh
  have hdslope : dslope Real.sinh 0 0 = 1 := by simp [Real.deriv_sinh]
  have hsu : Tendsto (fun i => dslope Real.sinh 0 ((z i + x i - y i) / 2)) l (𝓝 1) := by
    simpa only [hdslope, Function.comp_def] using hcont.tendsto.comp hu
  have hsv : Tendsto (fun i => dslope Real.sinh 0 ((z i - x i + y i) / 2)) l (𝓝 1) := by
    simpa only [hdslope, Function.comp_def] using hcont.tendsto.comp hv
  have hsx : Tendsto (fun i => dslope Real.sinh 0 (x i)) l (𝓝 1) := by
    simpa only [hdslope, Function.comp_def] using hcont.tendsto.comp hx
  have hsy : Tendsto (fun i => dslope Real.sinh 0 (y i)) l (𝓝 1) := by
    simpa only [hdslope, Function.comp_def] using hcont.tendsto.comp hy
  let R : ι → ℝ := fun i =>
    dslope Real.sinh 0 ((z i + x i - y i) / 2) *
      dslope Real.sinh 0 ((z i - x i + y i) / 2) /
        (dslope Real.sinh 0 (x i) * dslope Real.sinh 0 (y i))
  have hR : Tendsto R l (𝓝 1) := by
    simpa only [R, mul_one, div_one, Pi.div_apply] using! (hsu.mul hsv).div (hsx.mul hsy) (by norm_num)
  have hzero : Tendsto (fun i => 2 * ‖1 - R i‖) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hR).norm).const_mul 2
  apply squeeze_zero_norm' _ hzero
  filter_upwards [hgood] with i hi
  rw [comparison_cosine_difference_identity hi.1 hi.2.1, norm_mul]
  have hb := comparison_cosine_complement_bounds hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)

theorem tendsto_hyperbolic_comparison_cosine_sub_euclidean
    {ι : Type*} {l : Filter ι} {k a b c : ι → ℝ}
    (hgood : ∀ᶠ i in l,
      0 < k i ∧ 0 < a i ∧ 0 < b i ∧ |a i - b i| ≤ c i ∧ c i ≤ a i + b i)
    (hsmall : Tendsto (fun i => k i * max (a i) (b i)) l (𝓝 0)) :
    Tendsto (fun i =>
      (Real.cosh (k i * a i) * Real.cosh (k i * b i) - Real.cosh (k i * c i)) /
        (Real.sinh (k i * a i) * Real.sinh (k i * b i)) -
      (a i ^ 2 + b i ^ 2 - c i ^ 2) / (2 * a i * b i)) l (𝓝 0) := by
  have hx : Tendsto (fun i => k i * a i) l (𝓝 0) := squeeze_zero'
    (hgood.mono fun i hi => mul_nonneg hi.1.le hi.2.1.le)
    (hgood.mono fun i hi => mul_le_mul_of_nonneg_left (le_max_left _ _) hi.1.le) hsmall
  have hy : Tendsto (fun i => k i * b i) l (𝓝 0) := squeeze_zero'
    (hgood.mono fun i hi => mul_nonneg hi.1.le hi.2.2.1.le)
    (hgood.mono fun i hi => mul_le_mul_of_nonneg_left (le_max_right _ _) hi.1.le) hsmall
  have hscaled : ∀ᶠ i in l,
      0 < k i * a i ∧ 0 < k i * b i ∧
        |k i * a i - k i * b i| ≤ k i * c i ∧
        k i * c i ≤ k i * a i + k i * b i := by
    filter_upwards [hgood] with i hi
    refine ⟨mul_pos hi.1 hi.2.1, mul_pos hi.1 hi.2.2.1, ?_, ?_⟩
    · rw [← mul_sub, abs_mul, abs_of_pos hi.1]
      exact mul_le_mul_of_nonneg_left hi.2.2.2.1 hi.1.le
    · simpa only [mul_add] using mul_le_mul_of_nonneg_left hi.2.2.2.2 hi.1.le
  have h := tendsto_dimensionless_comparison_difference hscaled hx hy
  apply h.congr'
  filter_upwards [hgood] with i hi
  congr 1
  field_simp [ne_of_gt hi.1, ne_of_gt hi.2.1, ne_of_gt hi.2.2.1]

private theorem tendsto_arccos_sub_of_tendsto_sub
    {ι : Type*} {l : Filter ι} {x y : ι → ℝ}
    (hy : ∀ᶠ i in l, y i ∈ Set.Icc (-1) 1)
    (hclose : Tendsto (fun i => x i - y i) l (𝓝 0)) :
    Tendsto (fun i => Real.arccos (x i) - Real.arccos (y i)) l (𝓝 0) := by
  have hunit : ∀ᶠ i in l, |x i - y i| < 1 := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hclose 1 zero_lt_one
  have hbound : ∀ᶠ i in l, x i ∈ Set.Icc (-2) 2 ∧ y i ∈ Set.Icc (-2) 2 := by
    filter_upwards [hy, hunit] with i hi hdist
    have ha := abs_lt.mp hdist
    exact ⟨⟨by linarith [hi.1], by linarith [hi.2]⟩,
      ⟨by linarith [hi.1], by linarith [hi.2]⟩⟩
  have huc : UniformContinuousOn Real.arccos (Set.Icc (-2) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_arccos.continuousOn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [hbound, Metric.tendsto_nhds.mp hclose δ hδ] with i hb hd
  have hxy : dist (x i) (y i) < δ := by simpa only [Real.dist_eq, sub_zero] using hd
  simpa only [Real.dist_eq, sub_zero] using hcontrol (x i) hb.1 (y i) hb.2 hxy

theorem tendsto_hyperbolic_comparison_angle_sub_euclidean
    {ι : Type*} {l : Filter ι} {k a b c : ι → ℝ}
    (hgood : ∀ᶠ i in l,
      0 < k i ∧ 0 < a i ∧ 0 < b i ∧ |a i - b i| ≤ c i ∧ c i ≤ a i + b i)
    (hsmall : Tendsto (fun i => k i * max (a i) (b i)) l (𝓝 0)) :
    Tendsto (fun i =>
      Real.arccos ((Real.cosh (k i * a i) * Real.cosh (k i * b i) - Real.cosh (k i * c i)) /
        (Real.sinh (k i * a i) * Real.sinh (k i * b i))) -
      comparisonAngle (a i) (b i) (c i)) l (𝓝 0) := by
  apply tendsto_arccos_sub_of_tendsto_sub _
    (tendsto_hyperbolic_comparison_cosine_sub_euclidean hgood hsmall)
  filter_upwards [hgood] with i hi
  exact comparison_cosine_mem_Icc hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2

theorem eventually_comparisonAngle_ge_half_of_hyperbolic_comparison
    {ι : Type*} {l : Filter ι} {k a b c a' b' c' : ι → ℝ} {θ : ℝ}
    (hθ : 0 < θ)
    (hgood : ∀ᶠ i in l,
      0 < k i ∧ 0 < a i ∧ 0 < b i ∧ |a i - b i| ≤ c i ∧ c i ≤ a i + b i)
    (hgood' : ∀ᶠ i in l,
      0 < k i ∧ 0 < a' i ∧ 0 < b' i ∧ |a' i - b' i| ≤ c' i ∧ c' i ≤ a' i + b' i)
    (hsmall : Tendsto (fun i => k i * max (a i) (b i)) l (𝓝 0))
    (hsmall' : Tendsto (fun i => k i * max (a' i) (b' i)) l (𝓝 0))
    (hlong : ∀ᶠ i in l, θ ≤ comparisonAngle (a i) (b i) (c i))
    (hangle : ∀ᶠ i in l,
      Real.arccos ((Real.cosh (k i * a i) * Real.cosh (k i * b i) - Real.cosh (k i * c i)) /
        (Real.sinh (k i * a i) * Real.sinh (k i * b i))) ≤
      Real.arccos ((Real.cosh (k i * a' i) * Real.cosh (k i * b' i) - Real.cosh (k i * c' i)) /
        (Real.sinh (k i * a' i) * Real.sinh (k i * b' i)))) :
    ∀ᶠ i in l, θ / 2 ≤ comparisonAngle (a' i) (b' i) (c' i) := by
  have hε : 0 < θ / 4 := by positivity
  have h1 := Metric.tendsto_nhds.mp
    (tendsto_hyperbolic_comparison_angle_sub_euclidean hgood hsmall) (θ / 4) hε
  have h2 := Metric.tendsto_nhds.mp
    (tendsto_hyperbolic_comparison_angle_sub_euclidean hgood' hsmall') (θ / 4) hε
  filter_upwards [hlong, hangle, h1, h2] with i hl ha he he'
  simp only [Real.dist_eq, sub_zero] at he he'
  have hb := abs_lt.mp he
  have hb' := abs_lt.mp he'
  linarith

end DifferentialGeometry.Geometry.Comparison.Toponogov

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/HyperbolicComparisonAngle.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/LowerCurvatureDistanceSupport.lean ======
section


noncomputable section
open Bundle Filter Manifold Set Topology
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem calabiDist_sharp_hess_support_of_sectional_lower_bound_on_minimizing_lens
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} {K : ℝ} (hK : K ≤ 0)
    (hsec : ∀ y : M, riemannianEDist I O y + riemannianEDist I y x =
        riemannianEDist I O x →
      SectionalBoundedBelowAt (I := I) g y K)
    (hOx : O ≠ x) (hfin : riemannianEDist I O x ≠ (⊤ : ENNReal))
    (s : Real) (hs : 0 < s) (hs_half : s ≤ 1 / 2) :
    let r := (riemannianEDist I O x).toReal
    ∃ rho : M → Real, ∃ U : Set M,
      IsOpen U ∧ x ∈ U ∧ ContMDiffOn I 𝓘(Real, Real) ∞ rho U ∧
      rho x = r ∧
      (∀ᶠ y in nhds x, (riemannianEDist I O y).toReal ≤ rho y) ∧
      g.inner x (gradientFun (I := I) g rho x)
        (gradientFun (I := I) g rho x) = 1 ∧
      ∀ Y : TangentSpace I x,
        hessFun (I := I) g rho x Y Y ≤
          modelRadialLogDeriv K ((1 - s) * r) *
            (g.inner x Y Y -
              (g.inner x (gradientFun (I := I) g rho x) Y) ^ 2) := by
  dsimp only
  let r : Real := (riemannianEDist I O x).toReal
  have hdist_ne : riemannianEDist I O x ≠ 0 := by
    intro hzero
    exact hOx (riemannianEDist_eq_zero_imp_eq (I := I) O x hzero)
  have hr : 0 < r := ENNReal.toReal_pos hdist_ne hfin
  obtain ⟨v, hexp, hlen⟩ := minExp_of_ne_top (I := I) g hEnorm O x hfin
  obtain ⟨tail, _hleft, hell⟩ :=
    exists_calabiTail_fraction (I := I) g hEnorm v hexp hlen hr rfl s hs hs_half
  let rho : M → Real := fun y =>
    tail.initialLength + branchRadius (I := I) g tail.branch y
  have hrad_x :
      branchRadius (I := I) g tail.branch x = tail.terminalLength := by
    calc
      branchRadius (I := I) g tail.branch x =
          branchRadius (I := I) g tail.branch
            (expMapIntrinsic (I := I) g hEnorm tail.splitPoint tail.endpointVector) :=
        congrArg (branchRadius (I := I) g tail.branch) tail.exp_eq.symm
      _ = Real.sqrt (g.inner tail.splitPoint tail.endpointVector tail.endpointVector) :=
        branchRadius_exp (I := I) tail.branch tail.source_mem
      _ = tail.terminalLength := tail.endpointVector_norm
  have hrho_x : rho x = r := by
    dsimp only [rho]
    rw [hrad_x, tail.length_sum]
  have hupper : ∀ᶠ y in nhds x, (riemannianEDist I O y).toReal ≤ rho y := by
    filter_upwards [tail.branch.hom.open_target.mem_nhds tail.target_mem] with y hy
    have hdist : riemannianEDist I O y ≤
        ENNReal.ofReal tail.initialLength + ENNReal.ofReal (branchRadius (I := I) g tail.branch y) :=
      Manifold.riemannianEDist_triangle.trans
        (add_le_add tail.initial_edist.le (tail.branch.edist_le_radius hy))
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hdist
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal tail.initialLength_nonneg,
      ENNReal.toReal_ofReal (show 0 ≤ branchRadius (I := I) g tail.branch y
        from Real.sqrt_nonneg _)] at hreal
  have hpx_upper :
      riemannianEDist I tail.splitPoint x ≤ ENNReal.ofReal tail.terminalLength := by
    have h := tail.branch.edist_le_radius tail.target_mem
    rw [hrad_x] at h
    exact h
  have hfull : riemannianEDist I O x = ENNReal.ofReal r := by
    dsimp only [r]
    exact (ENNReal.ofReal_toReal hfin).symm
  have hsplit :
      ENNReal.ofReal r =
        ENNReal.ofReal tail.initialLength + ENNReal.ofReal tail.terminalLength := by
    rw [← ENNReal.ofReal_add tail.initialLength_nonneg tail.terminalLength_pos.le, tail.length_sum]
  have hpx_lower :
      ENNReal.ofReal tail.terminalLength ≤ riemannianEDist I tail.splitPoint x := by
    apply (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    calc
      ENNReal.ofReal tail.initialLength + ENNReal.ofReal tail.terminalLength =
          ENNReal.ofReal r := hsplit.symm
      _ = riemannianEDist I O x := hfull.symm
      _ ≤ riemannianEDist I O tail.splitPoint + riemannianEDist I tail.splitPoint x :=
        riemannianEDist_triangle
      _ = ENNReal.ofReal tail.initialLength + riemannianEDist I tail.splitPoint x := by
        rw [tail.initial_edist]
  have hpx :
      riemannianEDist I tail.splitPoint x = ENNReal.ofReal tail.terminalLength :=
    le_antisymm hpx_upper hpx_lower
  have hu_sq : g.inner tail.splitPoint tail.endpointVector tail.endpointVector = tail.terminalLength ^ 2 := by
    have hsq := Real.sq_sqrt
      (gInner_self_nonneg (I := I) g tail.splitPoint tail.endpointVector)
    rw [tail.endpointVector_norm] at hsq
    exact hsq.symm
  let e : TangentSpace I tail.splitPoint := tail.terminalLength⁻¹ • tail.endpointVector
  have he_unit : g.inner tail.splitPoint e e = 1 := by
    dsimp only [e]
    rw [gInner_smul_self (I := I) g tail.splitPoint, hu_sq]
    field_simp [tail.terminalLength_pos.ne']
  have hscale : tail.terminalLength • e = tail.endpointVector := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_smul]
  let gamma : Real → M :=
    intrinsicGeodesic (I := I) g hEnorm tail.splitPoint e
  have hend : gamma tail.terminalLength = x := by
    dsimp only [gamma]
    rw [← intrinsicGeodesic_smul (I := I) g hEnorm tail.splitPoint e tail.terminalLength,
      hscale, ← expMapIntrinsic_def]
    exact tail.exp_eq
  have hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Set.Icc 0 tail.terminalLength) →
      eta 0 = tail.splitPoint → eta tail.terminalLength = gamma tail.terminalLength →
      arcLength (I := I) g gamma 0 tail.terminalLength ≤
        arcLength (I := I) g eta 0 tail.terminalLength := by
    intro eta heta heta0 hetaell
    have heta_end : eta tail.terminalLength = x := hetaell.trans hend
    have heta_nonneg : 0 ≤ arcLength (I := I) g eta 0 tail.terminalLength := by
      unfold arcLength
      exact intervalIntegral.integral_nonneg tail.terminalLength_pos.le
        (fun _ _ => Real.sqrt_nonneg _)
    have hed :
        riemannianEDist I (eta 0) (eta tail.terminalLength) ≤
          ENNReal.ofReal (arcLength (I := I) g eta 0 tail.terminalLength) :=
      Geometry.Riemannian.Geodesic.riemannianEDist_le_arcLength
        (I := I) g tail.terminalLength_pos.le heta
        (fun t _ => hEnorm (eta t) _)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    have hell_le : tail.terminalLength ≤ arcLength (I := I) g eta 0 tail.terminalLength := by
      rw [heta0, heta_end, hpx, ENNReal.toReal_ofReal tail.terminalLength_pos.le,
        ENNReal.toReal_ofReal heta_nonneg] at hreal
      exact hreal
    dsimp only [gamma]
    rw [arcLength_radial (I := I) g hEnorm tail.splitPoint e,
      he_unit, Real.sqrt_one, sub_zero, mul_one]
    exact hell_le
  have hsrc :
      tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint
          (tail.terminalLength • e) ∈ tail.branch.hom.source := by
    rw [hscale]
    with_unfolding_all exact tail.source_mem
  have hsec_tail : ∀ t ∈ Set.Icc (0 : Real) tail.terminalLength,
      SectionalBoundedBelowAt (I := I) g (gamma t) K := by
    intro t ht
    apply hsec (gamma t)
    have hleft : riemannianEDist I tail.splitPoint (gamma t) ≤ ENNReal.ofReal t := by
      simpa only [intrinsicGeodesic_zero, he_unit, Real.sqrt_one, one_mul, sub_zero] using
        intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm tail.splitPoint e
          (s := (0 : ℝ)) (t := t) ht.1
    have hright : riemannianEDist I (gamma t) x ≤ ENNReal.ofReal (tail.terminalLength - t) := by
      calc
        riemannianEDist I (gamma t) x =
            riemannianEDist I (gamma t) (gamma tail.terminalLength) :=
          congrArg (riemannianEDist I (gamma t)) hend.symm
        _ ≤ ENNReal.ofReal (tail.terminalLength - t) := by
          simpa only [he_unit, Real.sqrt_one, one_mul] using
            intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm tail.splitPoint e
              (s := t) (t := tail.terminalLength) ht.2
    refine le_antisymm ?_ Manifold.riemannianEDist_triangle
    have htriangle : riemannianEDist I O (gamma t) ≤
        riemannianEDist I O tail.splitPoint +
          riemannianEDist I tail.splitPoint (gamma t) :=
      Manifold.riemannianEDist_triangle
    calc
      _ ≤ (riemannianEDist I O tail.splitPoint + riemannianEDist I tail.splitPoint (gamma t)) +
          riemannianEDist I (gamma t) x :=
        add_le_add htriangle (le_refl _)
      _ ≤ (ENNReal.ofReal tail.initialLength + ENNReal.ofReal t) +
          ENNReal.ofReal (tail.terminalLength - t) :=
        add_le_add (add_le_add tail.initial_edist.le hleft) hright
      _ = ENNReal.ofReal (tail.initialLength + tail.terminalLength) := by
        rw [← ENNReal.ofReal_add tail.initialLength_nonneg ht.1,
          ← ENNReal.ofReal_add (add_nonneg tail.initialLength_nonneg ht.1) (sub_nonneg.mpr ht.2)]
        congr 1
        ring
      _ = riemannianEDist I O x := by rw [tail.length_sum]; exact hfull.symm
  have hend' :
      intrinsicGeodesic (I := I) g hEnorm tail.splitPoint (tail.terminalLength • e) 1 = x := by
    rw [hscale, ← expMapIntrinsic_def]
    exact tail.exp_eq
  have hcomp :=
    Geometry.Riemannian.branchHess_gradient_le_of_minimizing_of_sectional_lower_bound
      (I := I) g hEnorm tail.splitPoint e tail.terminalLength K tail.branch hK tail.terminalLength_pos he_unit
        hsrc hmin hsec_tail
  rw [hend'] at hcomp
  obtain ⟨U, hUopen, hxU, hbrU⟩ :=
    branchRadius_open (I := I) tail.branch tail.source_mem
      (Real.sqrt_pos.mp (tail.endpointVector_norm.symm ▸ tail.terminalLength_pos))
  rw [tail.exp_eq] at hxU
  have hhess := hessFun_add_const (I := I) g tail.initialLength hUopen hbrU hxU
  have hbrDiff := (hbrU x hxU).contMDiffAt (hUopen.mem_nhds hxU) |>.mdifferentiableAt
    (by simp)
  have hgrad : gradientFun (I := I) g rho x =
      gradientFun (I := I) g (branchRadius (I := I) g tail.branch) x := by
    dsimp only [rho]
    rw [gradientFun_add (I := I) g mdifferentiableAt_const hbrDiff,
      gradientFun_const, zero_add]
  let velocityAtOne : TangentSpace I
      (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector 1) :=
    (mfderiv 𝓘(Real, Real) I
      (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector) 1) 1
  let velocityE : E :=
    tangentSpaceModelContinuousLinearEquiv (I := I)
      (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector 1) velocityAtOne
  let Vx : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
      velocityE
  have hgrad_br :
      gradientFun (I := I) g
          (branchRadius (I := I) g tail.branch) x =
        (Real.sqrt (g.inner tail.splitPoint tail.endpointVector tail.endpointVector))⁻¹ •
          Vx := by
    have h :=
      grad_branchRadius
        (I := I) tail.branch tail.source_mem
        (Real.sqrt_pos.mp (tail.endpointVector_norm.symm ▸ tail.terminalLength_pos))
    rw [tail.exp_eq] at h
    dsimp only [Vx, velocityE, velocityAtOne]
    with_unfolding_all
      convert h using 1
      all_goals rfl
  have hspeed :
      g.inner x Vx Vx =
        g.inner tail.splitPoint tail.endpointVector tail.endpointVector := by
    have h :=
      intrinsicGeodesic_speedSq_eq
        (I := I) g hEnorm tail.splitPoint tail.endpointVector 1
    rw [← expMapIntrinsic_def, tail.exp_eq] at h
    dsimp only [Vx, velocityE, velocityAtOne]
    convert h using 1
    all_goals rfl
  have hgrad_norm :
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) = 1 := by
    rw [hgrad, hgrad_br,
      gInner_smul_self (I := I) g x, hspeed, tail.endpointVector_norm,
      hu_sq]
    field_simp [tail.terminalLength_pos.ne']
  refine ⟨rho, U, hUopen, hxU, contMDiffOn_const.add hbrU,
    hrho_x, hupper, hgrad_norm, ?_⟩
  intro Y
  change hessFun (I := I) g
    (fun y => tail.initialLength + branchRadius (I := I) g tail.branch y) x Y Y ≤ _
  rw [hhess, hgrad, ← hell]
  exact hcomp Y

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/LowerCurvatureDistanceSupport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/LowerCurvatureCoshSupport.lean ======
section


noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry

private theorem second_deriv_cosh_comp {f : ℝ → ℝ} {x k : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun t => Real.cosh (k * f t))) x =
      k ^ 2 * Real.cosh (k * f x) * (deriv f x) ^ 2 +
        k * Real.sinh (k * f x) * deriv (deriv f) x := by
  have hfDiff : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
    (hf.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  have hfirst : deriv (fun t => Real.cosh (k * f t)) =ᶠ[𝓝 x]
      fun t => Real.sinh (k * f t) * (k * deriv f t) := by
    filter_upwards [hfDiff] with t ht
    exact (ht.hasDerivAt.const_mul k |>.cosh).deriv
  have hsecond : DifferentiableAt ℝ (deriv f) x :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd := (((hf.differentiableAt (by norm_num)).hasDerivAt.const_mul k).sinh).mul
    (hsecond.hasDerivAt.const_mul k)
  rw [hfirst.deriv_eq]
  convert! hd.deriv using 1; ring

private theorem modelRadialLogDeriv_neg_sq {k r : ℝ} (hk : 0 < k) :
    modelRadialLogDeriv (-k ^ 2) r = k * Real.cosh (k * r) / Real.sinh (k * r) := by
  rw [modelRadialLogDeriv_of_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hk.ne')),
    neg_neg, Real.sqrt_sq hk.le]
  ring

private theorem exists_small_fraction_modelRadialLogDeriv {K r delta : ℝ}
    (hK : K ≤ 0) (hr : 0 < r) (hdelta : 0 < delta) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 2 ∧
      modelRadialLogDeriv K ((1 - s) * r) ≤ modelRadialLogDeriv K r + delta := by
  have hc : ContinuousAt (modelRadialLogDeriv K) r :=
    (continuous_modelRadialDeriv K).continuousAt.div
      (continuous_modelRadial K).continuousAt (modelRadial_pos hK hr).ne'
  have ht : Tendsto (fun s : ℝ => modelRadialLogDeriv K ((1 - s) * r)) (𝓝 0)
      (𝓝 (modelRadialLogDeriv K r)) := by
    apply hc.tendsto.comp
    convert! (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0))).mul_const r) using 1; simp
  have he := ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hdelta))
  have hi : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 / 2 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨s, hs, hb, hm⟩ := (hp.and (hi.and (he.filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨s, hs, hb.le, hm.le⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem metric_inner_sq_le_one (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) :
    (g.inner x u v) ^ 2 ≤ 1 := by
  have h := gInner_self_nonneg (I := I) g x (v - (g.inner x u v) • u)
  simp only [map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul] at h
  rw [hu, hv, g.symm x v u] at h
  nlinarith

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem unit_intrinsic_dist_le_abs
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q : M) (u : TangentSpace I q) (hu : g.inner q u u = 1) (s t : ℝ) :
    (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm q u s)
      (intrinsicGeodesic (I := I) g hEnorm q u t)).toReal ≤ |t - s| := by
  have hbound : riemannianEDist I
      (intrinsicGeodesic (I := I) g hEnorm q u s)
      (intrinsicGeodesic (I := I) g hEnorm q u t) ≤ ENNReal.ofReal |t - s| := by
    rcases le_total s t with hst | hts
    · simpa only [hu, Real.sqrt_one, one_mul, abs_of_nonneg (sub_nonneg.mpr hst)] using
        intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm q u hst
    · rw [riemannianEDist_comm]
      simpa only [hu, Real.sqrt_one, one_mul,
        abs_of_nonpos (sub_nonpos.mpr hts), neg_sub] using
        intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm q u hts
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h


theorem cosh_distance_upper_support_of_sectional_lower_bound_on_minimizing_lens
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p q : M) (u : TangentSpace I q) (hu : g.inner q u u = 1)
    {k : ℝ} (hk : 0 < k) (x : ℝ)
    (hfin : riemannianEDist I p (intrinsicGeodesic (I := I) g hEnorm q u x) ≠ ⊤)
    (hsec : ∀ y : M,
      riemannianEDist I p y +
        riemannianEDist I y (intrinsicGeodesic (I := I) g hEnorm q u x) =
        riemannianEDist I p (intrinsicGeodesic (I := I) g hEnorm q u x) →
      SectionalBoundedBelowAt (I := I) g y (-k ^ 2))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ psi : ℝ → ℝ,
      ContDiffAt ℝ 2 psi x ∧
      psi x = Real.cosh (k * (riemannianEDist I p
        (intrinsicGeodesic (I := I) g hEnorm q u x)).toReal) ∧
      (∀ᶠ t in 𝓝 x,
        Real.cosh (k * (riemannianEDist I p
          (intrinsicGeodesic (I := I) g hEnorm q u t)).toReal) ≤ psi t) ∧
      deriv (deriv psi) x ≤ k ^ 2 * psi x + epsilon := by
  let gamma : ℝ → M := intrinsicGeodesic (I := I) g hEnorm q u
  have hgamma : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm q u
  have hgeo : Geometry.Riemannian.Geodesic.IsGeodesic (I := I) g gamma :=
    intrinsicGeodesic_isGeodesic (I := I) g hEnorm q u
  have hspeed (t : ℝ) : g.inner (gamma t)
      (curveVelocity (I := I) gamma t) (curveVelocity (I := I) gamma t) = 1 :=
    (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm q u t).trans hu
  by_cases hpx : p = gamma x
  · refine ⟨fun t => Real.cosh (k * (t - x)), by fun_prop, ?_, ?_, ?_⟩
    · change Real.cosh (k * (x - x)) = Real.cosh (k * (riemannianEDist I p (gamma x)).toReal)
      rw [hpx, riemannianEDist_self, ENNReal.toReal_zero, sub_self]
    · apply Filter.Eventually.of_forall
      intro t
      apply Real.cosh_le_cosh.mpr
      rw [abs_mul, abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg k)
      rw [hpx]
      exact unit_intrinsic_dist_le_abs g hEnorm q u hu x t
    · have hd : deriv (fun t => Real.cosh (k * (t - x))) =
          fun t => Real.sinh (k * (t - x)) * k := by
        funext t
        simpa using ((((hasDerivAt_id t).sub_const x).const_mul k).cosh).deriv
      have hdd : deriv (fun t => Real.sinh (k * (t - x)) * k) x = k ^ 2 := by
        have hh := (((((hasDerivAt_id x).sub_const x).const_mul k).sinh).mul_const k).deriv
        simpa [pow_two] using hh
      simp only [hd, hdd, sub_self, mul_zero, Real.cosh_zero, mul_one]
      exact le_add_of_nonneg_right hepsilon.le
  · let r : ℝ := (riemannianEDist I p (gamma x)).toReal
    have hr : 0 < r := ENNReal.toReal_pos
      (fun hz => hpx (riemannianEDist_eq_zero_imp_eq (I := I) p (gamma x) hz)) hfin
    have hksinh : 0 < k * Real.sinh (k * r) :=
      mul_pos hk (Real.sinh_pos_iff.mpr (mul_pos hk hr))
    let delta : ℝ := epsilon / (k * Real.sinh (k * r))
    have hdelta : 0 < delta := div_pos hepsilon hksinh
    obtain ⟨s, hs, hs_half, hsmodel⟩ :=
      exists_small_fraction_modelRadialLogDeriv (neg_nonpos.mpr (sq_nonneg k)) hr hdelta
    obtain ⟨rho, U, hU, hxU, hrho, hvalue, hupper, hgrad, hhess⟩ :=
      calabiDist_sharp_hess_support_of_sectional_lower_bound_on_minimizing_lens
        (I := I) g hEnorm (neg_nonpos.mpr (sq_nonneg k)) hsec hpx hfin s hs hs_half
    let w : ℝ → ℝ := fun t => rho (gamma t)
    have hw : ContDiffAt ℝ 2 w x := by
      have h := ((hrho (gamma x) hxU).contMDiffAt (hU.mem_nhds hxU)).comp
        x hgamma.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp h).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    change w x = r at hvalue
    refine ⟨fun t => Real.cosh (k * w t), (contDiffAt_const.mul hw).cosh, ?_, ?_, ?_⟩
    · change Real.cosh (k * w x) = Real.cosh (k * r)
      rw [hvalue]
    · filter_upwards [hgamma.continuous.continuousAt.eventually hupper] with t ht
      apply Real.cosh_le_cosh.mpr
      rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg (ENNReal.toReal_nonneg.trans ht)]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg k)
    · have hfirst : deriv w x =
          g.inner (gamma x) (gradientFun (I := I) g rho (gamma x))
            (curveVelocity (I := I) gamma x) := by
        rw [inner_gradientFun]
        have hd := DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along
          I rho gamma x
          (((hrho (gamma x) hxU).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))
          (hgamma.contMDiffAt.mdifferentiableAt (by simp))
        with_unfolding_all exact hd.deriv
      have hsecond : deriv (deriv w) x =
          hessFun (I := I) g rho (gamma x)
            (curveVelocity (I := I) gamma x) (curveVelocity (I := I) gamma x) :=
        deriv2_comp_geo_on (I := I) g hU hrho hgamma hgeo hxU
      have hwsq : (deriv w x) ^ 2 ≤ 1 := by
        rw [hfirst]
        exact metric_inner_sq_le_one g (gamma x) _ _ hgrad (hspeed x)
      have hb := hhess (curveVelocity (I := I) gamma x)
      rw [hspeed x, ← hfirst, ← hsecond] at hb
      have hb' : deriv (deriv w) x ≤
          (modelRadialLogDeriv (-k ^ 2) r + delta) * (1 - (deriv w x) ^ 2) :=
        hb.trans (mul_le_mul_of_nonneg_right hsmodel (sub_nonneg.mpr hwsq))
      rw [modelRadialLogDeriv_neg_sq hk] at hb'
      have hmul := mul_le_mul_of_nonneg_left hb' hksinh.le
      have hcancel : k * Real.sinh (k * r) *
          (k * Real.cosh (k * r) / Real.sinh (k * r) + delta) =
          k ^ 2 * Real.cosh (k * r) + epsilon := by
        dsimp [delta]
        field_simp [(Real.sinh_pos_iff.mpr (mul_pos hk hr)).ne', hk.ne']
      rw [← mul_assoc, hcancel] at hmul
      change deriv (deriv (fun t => Real.cosh (k * w t))) x ≤
        k ^ 2 * Real.cosh (k * w x) + epsilon
      rw [second_deriv_cosh_comp hw, hvalue]
      nlinarith [mul_nonneg hepsilon.le (sq_nonneg (deriv w x))]

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/LowerCurvatureCoshSupport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/LowerCurvatureShortening.lean ======
section


noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem hyperbolicComparisonCosine_shorten_first
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (o : M) (u v : TangentSpace I o) (k a1 a2 b : ℝ)
    (hk : 0 < k) (ha1 : 0 < a1) (ha12 : a1 ≤ a2) (hb : 0 < b)
    (hu : g.inner o u u = 1)
    (hminB : (riemannianEDist I o (intrinsicGeodesic (I := I) g hEnorm o v b)).toReal = b)
    (hsec : ∀ s ∈ Ioo (0 : ℝ) a2, ∀ y : M,
      riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o v b) y +
        riemannianEDist I y (intrinsicGeodesic (I := I) g hEnorm o u s) =
        riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o v b)
          (intrinsicGeodesic (I := I) g hEnorm o u s) →
      SectionalBoundedBelowAt (I := I) g y (-k ^ 2)) :
    hyperbolicComparisonCosine k a1 b
      (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u a1)
        (intrinsicGeodesic (I := I) g hEnorm o v b)).toReal ≤
    hyperbolicComparisonCosine k a2 b
      (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u a2)
        (intrinsicGeodesic (I := I) g hEnorm o v b)).toReal := by
  let p := intrinsicGeodesic (I := I) g hEnorm o v b
  let gamma := intrinsicGeodesic (I := I) g hEnorm o u
  let f : ℝ → ℝ := fun s => Real.cosh (k * (riemannianEDist I p (gamma s)).toReal)
  have hpo : riemannianEDist I p o ≠ ⊤ := by
    intro htop
    rw [riemannianEDist_comm, htop, ENNReal.toReal_top] at hminB
    linarith
  have hfin (s : ℝ) : riemannianEDist I p (gamma s) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (riemannianEDist_triangle (y := o))
    apply ENNReal.add_ne_top.mpr
    refine ⟨hpo, ?_⟩
    rcases le_total 0 s with hs | hs
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
        simpa only [intrinsicGeodesic_zero, hu, Real.sqrt_one, one_mul, sub_zero] using
          intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm o u hs)
    · rw [riemannianEDist_comm]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
        simpa only [intrinsicGeodesic_zero, hu, Real.sqrt_one, one_mul] using
          intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm o u hs)
  have hdist : Continuous (fun s => (riemannianEDist I p (gamma s)).toReal) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    apply (ENNReal.continuousAt_toReal (hfin s)).comp
      (f := fun t : ℝ => riemannianEDist I p (gamma t))
    simpa only [Function.comp_def, riemannianEDist_comm] using
      ((continuous_riemannianEDist_to (I := I) p).comp
        (intrinsicGeodesic_contMDiff (I := I) g hEnorm o u).continuous).continuousAt
  have hf : ContinuousOn f (Icc 0 a2) :=
    (Real.continuous_cosh.comp (continuous_const.mul hdist)).continuousOn
  have hsupp : ∀ s ∈ Ioo 0 a2, ∀ epsilon : ℝ, 0 < epsilon → ∃ psi : ℝ → ℝ,
      ContDiffAt ℝ 2 psi s ∧ psi s = f s ∧
      (∀ᶠ t in 𝓝 s, f t ≤ psi t) ∧ deriv (deriv psi) s ≤ k ^ 2 * f s + epsilon := by
    intro s hs epsilon hepsilon
    obtain ⟨psi, hpsi, hvalue, hupper, hsecond⟩ :=
      cosh_distance_upper_support_of_sectional_lower_bound_on_minimizing_lens
        (I := I) g hEnorm p o u hu hk s (hfin s) (hsec s hs) hepsilon
    exact ⟨psi, hpsi, hvalue, hupper, by rwa [hvalue] at hsecond⟩
  have hzero : f 0 = Real.cosh (k * b) := by
    dsimp [f, gamma, p]
    rw [intrinsicGeodesic_zero, riemannianEDist_comm, hminB]
  have h := Analysis.ODE.hyperbolic_quotient_mono_of_second_deriv_upper_support
    hk (ha1.trans_le ha12) hf hsupp ha1 ha12
  have hdiv := div_le_div_of_nonneg_right h
    ((Real.sinh_pos_iff.mpr (mul_pos hk hb)).le)
  rw [hzero] at hdiv
  dsimp only [hyperbolicComparisonCosine]
  simpa only [div_div, f, gamma, p, riemannianEDist_comm] using hdiv

theorem hyperbolicComparisonAngle_shortening_of_sectional_lower_bound_on_minimizing_lenses
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (o : M) (u v : TangentSpace I o) (k a1 a2 b1 b2 : ℝ)
    (hk : 0 < k) (ha1 : 0 < a1) (ha12 : a1 ≤ a2) (hb1 : 0 < b1) (hb12 : b1 ≤ b2)
    (hu : g.inner o u u = 1) (hv : g.inner o v v = 1)
    (hminA : (riemannianEDist I o (intrinsicGeodesic (I := I) g hEnorm o u a2)).toReal = a2)
    (hminB : (riemannianEDist I o (intrinsicGeodesic (I := I) g hEnorm o v b2)).toReal = b2)
    (hsec : ∀ s ∈ Icc (0 : ℝ) a2, ∀ t ∈ Icc (0 : ℝ) b2, ∀ y : M,
      riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u s) y +
        riemannianEDist I y (intrinsicGeodesic (I := I) g hEnorm o v t) =
        riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u s)
          (intrinsicGeodesic (I := I) g hEnorm o v t) →
      SectionalBoundedBelowAt (I := I) g y (-k ^ 2)) :
    hyperbolicComparisonAngle k a2 b2
      (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u a2)
        (intrinsicGeodesic (I := I) g hEnorm o v b2)).toReal ≤
    hyperbolicComparisonAngle k a1 b1
      (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u a1)
        (intrinsicGeodesic (I := I) g hEnorm o v b1)).toReal := by
  have hminA1 := unit_intrinsic_subsegment_dist (I := I) g hEnorm o u hu a2 a1
    (ha1.trans_le ha12) ha1.le ha12 hminA
  have hfirst := hyperbolicComparisonCosine_shorten_first (I := I) g hEnorm o u v
    k a1 a2 b2 hk ha1 ha12 (hb1.trans_le hb12) hu hminB (by
      intro s hs y hy
      apply hsec s ⟨hs.1.le, hs.2.le⟩ b2 ⟨(hb1.trans_le hb12).le, le_rfl⟩ y
      simpa only [riemannianEDist_comm, add_comm] using hy)
  have hsecond := hyperbolicComparisonCosine_shorten_first (I := I) g hEnorm o v u
    k b1 b2 a1 hk hb1 hb12 ha1 hv hminA1 (by
      intro t ht y hy
      exact hsec a1 ⟨ha1.le, ha12⟩ t ⟨ht.1.le, ht.2.le⟩ y hy)
  rw [hyperbolicComparisonCosine_comm k b2 a1, hyperbolicComparisonCosine_comm k b1 a1,
    riemannianEDist_comm (I := I)
      (x := intrinsicGeodesic (I := I) g hEnorm o v b2),
    riemannianEDist_comm (I := I)
      (x := intrinsicGeodesic (I := I) g hEnorm o v b1)] at hsecond
  exact Real.arccos_le_arccos (hsecond.trans hfirst)

end DifferentialGeometry.Geometry.Comparison.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/LowerCurvatureShortening.lean ======
