-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Toponogov/Convexity.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/SupportAlgebra.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/RiemannianComparisonAngle.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/ConvexityBridge.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/RealizedConnectors.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/ConnectorSmooth.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/SquaredDistanceSupport.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/SquaredDistanceDefectConvexity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Submission.DG.Geometry.Comparison.Toponogov.MetricComparisonAngle
import Submission.DG.Geometry.Metric.Comparison.DistanceScaling
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Submission.DG.Geometry.Exponential.MinimizingGeodesic
import Submission.DG.Analysis.Calculus.Cutoff.Clamp.Smooth
import Submission.DG.Geometry.Exponential.Intrinsic.Geodesic.Basic
import Submission.DG.Geometry.Comparison.Variation.Curve.SpeedDerivative
import Submission.DG.Geometry.Geodesic.Chart.Regularity
import Submission.DG.Geometry.Curvature.Nonnegative
import Submission.DG.Geometry.Metric.Comparison.CurveEnergy
import Submission.DG.Geometry.Comparison.Variation.RadialEndpoint
import Submission.DG.Geometry.Comparison.Distance.Continuity
import Submission.DG.Geometry.Metric.CurveEnergy

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/Convexity.lean ======
section


open Filter Set Topology

namespace DifferentialGeometry.Toponogov

structure LowerSupportAt (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) where

  support : ℝ → ℝ

  supportDeriv : ℝ → ℝ

  supportSecondDeriv : ℝ

  domain : Set ℝ
  domain_mem_nhds : domain ∈ 𝓝 x
  domain_subset : domain ⊆ I
  support_le : ∀ y ∈ domain, support y ≤ f y
  support_eq : support x = f x
  hasDerivAt_support : ∀ y ∈ domain, HasDerivAt support (supportDeriv y) y
  hasDerivAt_supportDeriv : HasDerivAt supportDeriv supportSecondDeriv x
  supportSecondDeriv_nonneg : 0 ≤ supportSecondDeriv

private lemma secondDeriv_nonpos_of_isLocalMax
    {φ φ' : ℝ → ℝ} {x d : ℝ} {U : Set ℝ} (hmax : IsLocalMax φ x)
    (hU : U ∈ 𝓝 x) (hφ : ∀ y ∈ U, HasDerivAt φ (φ' y) y)
    (hφ' : HasDerivAt φ' d x) : d ≤ 0 := by
  by_contra hd
  have hd_pos : 0 < d := lt_of_not_ge hd
  have hxU : x ∈ U := mem_of_mem_nhds hU
  have hφ'x : φ' x = 0 := hmax.hasDerivAt_eq_zero (hφ x hxU)
  have hslope : ∀ᶠ y in 𝓝[≠] x, 0 < slope φ' x y :=
    hφ'.tendsto_slope.eventually (eventually_gt_nhds hd_pos)
  have hφ'_pos : ∀ᶠ y in 𝓝[>] x, 0 < φ' y := by
    filter_upwards [hslope.filter_mono (nhdsWithin_mono x (by
        intro y hy
        simpa only [mem_compl_iff, mem_singleton_iff] using hy.ne')),
      self_mem_nhdsWithin] with y hy hxy
    rw [slope_def_field, hφ'x, sub_zero, div_pos_iff] at hy
    rcases hy with hy | hy
    · exact hy.1
    · exfalso
      have hxy' : x < y := hxy
      linarith
  have hgood : ∀ᶠ y in 𝓝[>] x, y ∈ U ∧ φ y ≤ φ x ∧ 0 < φ' y := by
    filter_upwards [(show ∀ᶠ y in 𝓝 x, y ∈ U from hU).filter_mono nhdsWithin_le_nhds,
      hmax.filter_mono nhdsWithin_le_nhds, hφ'_pos] with y hyU hymax hypos
    exact ⟨hyU, hymax, hypos⟩
  obtain ⟨b, hxb, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hgood
  obtain ⟨c, hxc, hcb⟩ := exists_between (show x < b from hxb)
  have hcgood := hb ⟨hxc, hcb⟩
  have hIccU : Icc x c ⊆ U := by
    intro y hy
    rcases hy.1.eq_or_lt with rfl | hxy
    · exact hxU
    · exact (hb ⟨hxy, hy.2.trans_lt hcb⟩).1
  have hcont : ContinuousOn φ (Icc x c) := fun y hy =>
    (hφ y (hIccU hy)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (Ioo x c) := fun y hy =>
    (hφ y (hIccU ⟨hy.1.le, hy.2.le⟩)).differentiableAt.differentiableWithinAt
  obtain ⟨y, hy, hyderiv⟩ := exists_deriv_eq_slope φ hxc hcont hdiff
  have hygood := hb ⟨hy.1, hy.2.trans hcb⟩
  have hypos : 0 < deriv φ y := by
    rw [(hφ y hygood.1).deriv]
    exact hygood.2.2
  have hslope_pos : 0 < (φ c - φ x) / (c - x) := hyderiv ▸ hypos
  have hφxc : φ x < φ c := by
    rcases div_pos_iff.mp hslope_pos with hslope | hslope
    · exact sub_pos.mp hslope.1
    · exfalso
      linarith
  exact (not_lt_of_ge hcgood.2.1) hφxc

theorem convexOn_of_lowerSupport {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I)
    (hf : ContinuousOn f I)
    (hsupport : ∀ x ∈ interior I, LowerSupportAt f I x) : ConvexOn ℝ I f := by
  refine convexOn_of_slope_mono_adjacent hI ?_
  intro x y z hx hz hxy hyz
  by_contra hslopes
  have hslopes_gt : (f z - f y) / (z - y) < (f y - f x) / (y - x) :=
    lt_of_not_ge hslopes
  have hxz : x < z := hxy.trans hyz
  have hxz_ne : z - x ≠ 0 := sub_ne_zero.mpr hxz.ne'
  let m : ℝ := (f z - f x) / (z - x)
  let line : ℝ → ℝ := fun s => f x + (s - x) * m
  have hline_x : line x = f x := by simp [line]
  have hline_z : line z = f z := by
    dsimp [line, m]
    field_simp [hxz_ne]
    ring
  have hgap : 0 < f y - line y := by
    have hcross_lt : (f z - f y) * (y - x) < (f y - f x) * (z - y) :=
      (div_lt_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hxy)).mp hslopes_gt
    have hcross : 0 < (z - y) * (f y - f x) - (y - x) * (f z - f y) := by
      rw [sub_pos]
      simpa [mul_comm] using hcross_lt
    have hnum : 0 < (f y - f x) * (z - x) - (y - x) * (f z - f x) := by
      convert hcross using 1
      ring
    dsimp [line, m]
    have hterm :
      (y - x) * ((f z - f x) / (z - x)) =
          ((y - x) * (f z - f x)) / (z - x) := by ring
    rw [hterm]
    have hquotient : ((y - x) * (f z - f x)) / (z - x) < f y - f x :=
      (div_lt_iff₀ (sub_pos.mpr hxz)).2 (by linarith)
    linarith
  have hbump : 0 < (y - x) * (z - y) := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hyz)
  let η : ℝ := (f y - line y) / (2 * ((y - x) * (z - y)))
  have hη : 0 < η := by
    exact div_pos hgap (mul_pos (by norm_num) hbump)
  let bump : ℝ → ℝ := fun s => (s - x) * (z - s)
  let g : ℝ → ℝ := fun s => f s - line s - η * bump s
  have hg_y : 0 < g y := by
    dsimp [g, bump, η]
    have heq :
        f y - line y - (f y - line y) / (2 * ((y - x) * (z - y))) *
            ((y - x) * (z - y)) = (f y - line y) / 2 := by
      field_simp [hbump.ne']
      ring
    rw [heq]
    exact div_pos hgap (by norm_num)
  have hg_x : g x = 0 := by simp [g, bump, hline_x]
  have hg_z : g z = 0 := by simp [g, bump, hline_z]
  have hxzI : Icc x z ⊆ I := hI.ordConnected.out hx hz
  have hline_cont : Continuous line := by fun_prop
  have hbump_cont : Continuous bump := by fun_prop
  have hg_cont : ContinuousOn g (Icc x z) :=
    ((hf.mono hxzI).sub hline_cont.continuousOn).sub
      (continuous_const.mul hbump_cont).continuousOn
  obtain ⟨r, hr, hrmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨y, hxy.le, hyz.le⟩ hg_cont
  have hg_r : 0 < g r := hg_y.trans_le (hrmax ⟨hxy.le, hyz.le⟩)
  have hr_ne_x : r ≠ x := by
    intro hrx
    rw [hrx, hg_x] at hg_r
    exact hg_r.false
  have hr_ne_z : r ≠ z := by
    intro hrz
    rw [hrz, hg_z] at hg_r
    exact hg_r.false
  have hxr : x < r := lt_of_le_of_ne hr.1 hr_ne_x.symm
  have hrz : r < z := lt_of_le_of_ne hr.2 hr_ne_z
  have hIoo_interior : Ioo x z ⊆ interior I :=
    subset_sUnion_of_mem ⟨isOpen_Ioo, Ioo_subset_Icc_self.trans hxzI⟩
  let S := hsupport r (hIoo_interior ⟨hxr, hrz⟩)
  have hg_localMax : IsLocalMax g r :=
    hrmax.isLocalMax (mem_of_superset (Ioo_mem_nhds hxr hrz) Ioo_subset_Icc_self)
  let k : ℝ → ℝ := fun s => S.support s - line s - η * bump s
  have hk_le_g : k ≤ᶠ[𝓝 r] g := by
    filter_upwards [(show ∀ᶠ s in 𝓝 r, s ∈ S.domain from S.domain_mem_nhds)] with s hs
    dsimp [k, g]
    linarith [S.support_le s hs]
  have hgk_r : g r = k r := by simp only [g, k, S.support_eq]
  have hk_localMax : IsLocalMax k r := hk_le_g.isLocalMax hgk_r hg_localMax
  let k' : ℝ → ℝ := fun s =>
    S.supportDeriv s - m - η * ((z - s) - (s - x))
  have hline_deriv (s : ℝ) : HasDerivAt line m s := by
    dsimp [line]
    convert (hasDerivAt_const s (f x)).add
      (((hasDerivAt_id s).sub_const x).mul_const m) using 1
    · rfl
    · ring
  have hbump_deriv (s : ℝ) : HasDerivAt bump ((z - s) - (s - x)) s := by
    dsimp [bump]
    convert ((hasDerivAt_id s).sub_const x).mul
      ((hasDerivAt_const s z).sub (hasDerivAt_id s)) using 1
    · rfl
    · simp
      ring
  have hk_deriv (s : ℝ) (hs : s ∈ S.domain) : HasDerivAt k (k' s) s := by
    dsimp [k, k']
    exact ((S.hasDerivAt_support s hs).sub (hline_deriv s)).sub
      ((hbump_deriv s).const_mul η)
  have hlinear_deriv : HasDerivAt (fun s : ℝ => (z - s) - (s - x)) (-2) r := by
    convert ((hasDerivAt_const r z).sub (hasDerivAt_id r)).sub
      ((hasDerivAt_id r).sub_const x) using 1
    · rfl
    · ring
  have hk'_deriv : HasDerivAt k' (S.supportSecondDeriv + 2 * η) r := by
    dsimp [k']
    convert (S.hasDerivAt_supportDeriv.sub_const m).sub
      (hlinear_deriv.const_mul η) using 1
    ring
  have hk''_nonpos : S.supportSecondDeriv + 2 * η ≤ 0 :=
    secondDeriv_nonpos_of_isLocalMax hk_localMax S.domain_mem_nhds hk_deriv hk'_deriv
  linarith [S.supportSecondDeriv_nonneg, hη]

theorem convex_div_mono_of_zero {T s₁ s₂ : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (hf : ConvexOn ℝ (Icc 0 T) f) (hf_zero : f 0 = 0)
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂T : s₂ ≤ T) :
    f s₁ / s₁ ≤ f s₂ / s₂ := by
  have hs₂ : 0 < s₂ := hs₁.trans_le hs₁₂
  have h := hf.secant_mono (by simp [hT.le]) ⟨hs₁.le, hs₁₂.trans hs₂T⟩
    ⟨hs₂.le, hs₂T⟩ hs₁.ne' hs₂.ne' hs₁₂
  simpa [hf_zero] using h

theorem convex_endpoint_ge_of_lower_support {T ε d : ℝ} {f ψ : ℝ → ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hεT : ε ≤ T) (hf : ConvexOn ℝ (Icc 0 T) f)
    (hψ_le : ∀ r ∈ Ico 0 ε, ψ r ≤ f r) (hψ_zero : ψ 0 = f 0)
    (hψ_deriv : HasDerivWithinAt ψ d (Ioi 0) 0) :
    f 0 + T * d ≤ f T := by
  have hd_slope : d ≤ slope f 0 T := by
    apply le_of_tendsto
      ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hψ_deriv)
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    have hrT : r ≤ T := hr.2.le.trans hεT
    have hsecant : slope f 0 r ≤ slope f 0 T :=
      by simpa only [slope_def_field, sub_zero] using
        hf.secant_mono (by simp [hT.le]) ⟨hr.1.le, hrT⟩ (by simp [hT.le])
          hr.1.ne' hT.ne' hrT
    have hsupport : slope ψ 0 r ≤ slope f 0 r := by
      rw [slope_def_field, slope_def_field, hψ_zero]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hψ_le r ⟨hr.1.le, hr.2⟩) _)
        (sub_nonneg.mpr hr.1.le)
    exact hsupport.trans hsecant
  rw [slope_def_field, sub_zero] at hd_slope
  have := (le_div_iff₀ hT).mp hd_slope
  linarith

end DifferentialGeometry.Toponogov
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/Convexity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/SupportAlgebra.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter Topology

namespace DifferentialGeometry.Toponogov

def lowerSupportAtSqSubSqOfEnergy
    {distance energy energyDeriv : ℝ → ℝ} {J U : Set ℝ}
    {r₀ L energySecond : ℝ}
    (hU : U ∈ 𝓝 r₀) (hUJ : U ⊆ J)
    (hmajor : ∀ r ∈ U, distance r ^ 2 ≤ L * energy r)
    (hcontact : distance r₀ ^ 2 = L * energy r₀)
    (henergy : ∀ r ∈ U, HasDerivAt energy (energyDeriv r) r)
    (henergy' : HasDerivAt energyDeriv energySecond r₀)
    (hsecond : L * energySecond ≤ 2) :
    LowerSupportAt (fun r ↦ r ^ 2 - distance r ^ 2) J r₀ := by
  refine
    { support := fun r ↦ r ^ 2 - L * energy r
      supportDeriv := fun r ↦ 2 * r - L * energyDeriv r
      supportSecondDeriv := 2 - L * energySecond
      domain := U
      domain_mem_nhds := hU
      domain_subset := hUJ
      support_le := ?_
      support_eq := ?_
      hasDerivAt_support := ?_
      hasDerivAt_supportDeriv := ?_
      supportSecondDeriv_nonneg := ?_ }
  · intro r hr
    nlinarith [hmajor r hr]
  · nlinarith [hcontact]
  · intro r hr
    convert! (hasDerivAt_pow 2 r).sub ((henergy r hr).const_mul L) using 1
    all_goals ring
  · convert! ((hasDerivAt_id r₀).const_mul 2).sub
      (henergy'.const_mul L) using 1
    all_goals ring
  · linarith

def lowerSupportAtSqSubSqOfZero
    {distance : ℝ → ℝ} {J U : Set ℝ} {r₀ : ℝ}
    (hU : U ∈ 𝓝 r₀) (hUJ : U ⊆ J)
    (hdistance_nonneg : ∀ r ∈ U, 0 ≤ distance r)
    (hdistance_le : ∀ r ∈ U, distance r ≤ |r - r₀|)
    (hdistance_zero : distance r₀ = 0) :
    LowerSupportAt (fun r ↦ r ^ 2 - distance r ^ 2) J r₀ := by
  refine
    { support := fun r ↦ 2 * r₀ * r - r₀ ^ 2
      supportDeriv := fun _ ↦ 2 * r₀
      supportSecondDeriv := 0
      domain := U
      domain_mem_nhds := hU
      domain_subset := hUJ
      support_le := ?_
      support_eq := ?_
      hasDerivAt_support := ?_
      hasDerivAt_supportDeriv := ?_
      supportSecondDeriv_nonneg := le_rfl }
  · intro r hr
    have hsquare : distance r ^ 2 ≤ |r - r₀| ^ 2 :=
      (sq_le_sq₀ (hdistance_nonneg r hr) (abs_nonneg _)).2
        (hdistance_le r hr)
    rw [sq_abs] at hsquare
    nlinarith
  · rw [hdistance_zero]
    ring
  · intro r _hr
    convert! ((hasDerivAt_id r).const_mul (2 * r₀)).sub_const (r₀ ^ 2) using 1
    all_goals ring
  · exact hasDerivAt_const r₀ (2 * r₀)

end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/SupportAlgebra.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/RiemannianComparisonAngle.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped ENNReal Manifold ContDiff Topology

namespace DifferentialGeometry.Toponogov

open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

def riemannianDistance (g : SmoothRiemannianMetric I M) (x y : M) : ℝ :=
  (riemannianEDistOf (I := I) g x y).toReal

def riemannianComparisonAngle (g : SmoothRiemannianMetric I M)
    (x o y : M) : ℝ :=
  comparisonAngle (riemannianDistance (I := I) g o x)
    (riemannianDistance (I := I) g o y)
    (riemannianDistance (I := I) g x y)

theorem riemannianDistance_scale_sq (g : SmoothRiemannianMetric I M)
    {scale : ℝ} (hscale : 0 < scale) (x y : M) :
    riemannianDistance (I := I)
        (scaleMetric (I := I) (scale ^ 2) (sq_pos_of_pos hscale) g) x y =
      scale * riemannianDistance (I := I) g x y := by
  unfold riemannianDistance
  rw [edistOf_scale, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg (scale ^ 2)),
    Real.sqrt_sq hscale.le]

theorem riemannianComparisonAngle_scale_sq
    (g : SmoothRiemannianMetric I M) {scale : ℝ} (hscale : 0 < scale)
    {x o y : M} :
    riemannianComparisonAngle (I := I)
        (scaleMetric (I := I) (scale ^ 2) (sq_pos_of_pos hscale) g) x o y =
      riemannianComparisonAngle (I := I) g x o y := by
  unfold riemannianComparisonAngle
  rw [riemannianDistance_scale_sq (I := I) g hscale o x,
    riemannianDistance_scale_sq (I := I) g hscale o y,
    riemannianDistance_scale_sq (I := I) g hscale x y]
  exact comparisonAngle_scale hscale

end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/RiemannianComparisonAngle.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/ConvexityBridge.lean ======
section


open Set Topology

noncomputable section

namespace DifferentialGeometry.Toponogov

structure C2LowerSupportAt (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) where

  left : ℝ

  right : ℝ

  center_mem : x ∈ Ioo left right

  interval_subset : Ioo left right ⊆ I

  support : ℝ → ℝ

  contDiffOn_support : ContDiffOn ℝ 2 support (Ioo left right)

  support_le : ∀ y ∈ Ioo left right, support y ≤ f y

  support_eq : support x = f x

  secondDeriv_nonneg : 0 ≤ deriv (deriv support) x

def C2LowerSupportAt.toLowerSupportAt {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (S : C2LowerSupportAt f I x) : LowerSupportAt f I x where
  support := S.support
  supportDeriv := deriv S.support
  supportSecondDeriv := deriv (deriv S.support) x
  domain := Ioo S.left S.right
  domain_mem_nhds := Ioo_mem_nhds S.center_mem.1 S.center_mem.2
  domain_subset := S.interval_subset
  support_le := S.support_le
  support_eq := S.support_eq
  hasDerivAt_support := by
    intro y hy
    exact ((S.contDiffOn_support.differentiableOn (by norm_num)) y hy).differentiableAt
      (isOpen_Ioo.mem_nhds hy) |>.hasDerivAt
  hasDerivAt_supportDeriv := by
    have hderiv : ContDiffOn ℝ 1 (deriv S.support) (Ioo S.left S.right) :=
      S.contDiffOn_support.deriv_of_isOpen isOpen_Ioo (by norm_num)
    exact ((hderiv.differentiableOn (by norm_num)) x S.center_mem).differentiableAt
      (isOpen_Ioo.mem_nhds S.center_mem) |>.hasDerivAt
  supportSecondDeriv_nonneg := S.secondDeriv_nonneg

theorem convexOn_of_c2LowerSupport {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hf : ContinuousOn f I)
    (hsupport : ∀ x ∈ interior I, C2LowerSupportAt f I x) :
    ConvexOn ℝ I f := by
  exact convexOn_of_lowerSupport hI hf fun x hx ↦ (hsupport x hx).toLowerSupportAt

end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/ConvexityBridge.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/RealizedConnectors.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ENNReal Manifold ContDiff Topology

namespace DifferentialGeometry.Toponogov

open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]

structure RealizedMinimizingConnector
    (g : SmoothRiemannianMetric I M) (p q : M) where
  curve : ℝ → M
  length : ℝ
  length_nonneg : 0 ≤ length
  source : curve 0 = p
  target : curve length = q
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 curve (Set.Icc 0 length)
  geodesic : IsGeodesicOn (I := I) g curve (Set.Icc 0 length)
  unitSpeed : ∀ t ∈ Set.Ioo (0 : ℝ) length,
    g.inner (curve t) (mfderiv 𝓘(ℝ, ℝ) I curve t 1)
        (mfderiv 𝓘(ℝ, ℝ) I curve t 1) = 1
  realizes : riemannianEDistOf (I := I) g p q = ENNReal.ofReal length

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem RealizedMinimizingConnector.constant_on_of_length_eq_zero
    {g : SmoothRiemannianMetric I M} {p q : M}
    (c : RealizedMinimizingConnector (I := I) g p q)
    (hc : c.length = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) c.length, c.curve t = p := by
  intro t ht
  have ht0 : t = 0 := by
    rw [hc] at ht
    exact le_antisymm ht.2 ht.1
  simpa [ht0] using c.source

def RealizedConnectors (g : SmoothRiemannianMetric I M) (p : M)
    (β : ℝ → M) (J : Set ℝ) : Prop :=
  ∀ r ∈ J, Nonempty (RealizedMinimizingConnector (I := I) g p (β r))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem RealizedConnectors.exists_connector
    {g : SmoothRiemannianMetric I M} {p : M} {β : ℝ → M} {J : Set ℝ}
    (h : RealizedConnectors (I := I) g p β J) {r : ℝ} (hr : r ∈ J) :
    Nonempty (RealizedMinimizingConnector (I := I) g p (β r)) :=
  h r hr

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem RealizedConnectors.mono
    {g : SmoothRiemannianMetric I M} {p : M} {β : ℝ → M} {J K : Set ℝ}
    (h : RealizedConnectors (I := I) g p β J) (hKJ : K ⊆ J) :
    RealizedConnectors (I := I) g p β K := by
  intro r hr
  exact h r (hKJ hr)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem nonempty_realizedMinimizingConnector_of_complete
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (p q : M) :
    Nonempty (RealizedMinimizingConnector (I := I) g p q) := by
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M :=
    (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  obtain ⟨γ, L, hL, hγ0, hγL, hγsmooth, hγgeo, hγunit, hdist⟩ :=
    exists_unit_speed_minimizing_geodesic_between_points
      (I := I) (M := M) g hEnorm p q
  refine ⟨⟨γ, L, hL, hγ0, hγL, hγsmooth, hγgeo, hγunit, ?_⟩⟩
  simpa only [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm] using hdist

theorem realizedConnectors_of_complete
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (p : M) (β : ℝ → M) (J : Set ℝ) :
    RealizedConnectors (I := I) g p β J := by
  intro r _
  exact nonempty_realizedMinimizingConnector_of_complete
    (I := I) g hcomplete p (β r)

end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/RealizedConnectors.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/ConnectorSmooth.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Filter
open scoped ENNReal Manifold ContDiff Topology

namespace DifferentialGeometry.Toponogov

open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]

structure SmoothRepresentative
    {g : SmoothRiemannianMetric I M} {p q : M}
    (c : RealizedMinimizingConnector (I := I) g p q) where
  curve : ℝ → M
  smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ curve
  agrees : Set.EqOn curve c.curve (Set.Icc 0 c.length)

structure SmoothNeighborhoodExtension
    {g : SmoothRiemannianMetric I M} {p q : M}
    (c : RealizedMinimizingConnector (I := I) g p q) where
  curve : ℝ → M
  margin : ℝ
  margin_pos : 0 < margin
  smoothOn : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ curve
    (Set.Ioo (-margin) (c.length + margin))
  agrees : Set.EqOn curve c.curve (Set.Icc 0 c.length)

structure SmoothGeodesicRepresentative
    {g : SmoothRiemannianMetric I M} {p q : M}
    (c : RealizedMinimizingConnector (I := I) g p q) where
  curve : ℝ → M
  smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ curve
  agrees : Set.EqOn curve c.curve (Set.Icc 0 c.length)
  geodesicOn : IsGeodesicOn (I := I) g curve (Set.Icc 0 c.length)


structure SmoothGeodesicNeighborhoodExtension
    {g : SmoothRiemannianMetric I M} {p q : M}
    (c : RealizedMinimizingConnector (I := I) g p q) where
  curve : ℝ → M
  margin : ℝ
  margin_pos : 0 < margin
  smoothOn : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ curve
    (Set.Ioo (-margin) (c.length + margin))
  geodesicOn : IsGeodesicOn (I := I) g curve
    (Set.Ioo (-margin) (c.length + margin))
  agrees : Set.EqOn curve c.curve (Set.Icc 0 c.length)


def SmoothGeodesicRepresentative.toSmoothRepresentative
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q}
    (r : SmoothGeodesicRepresentative c) : SmoothRepresentative c where
  curve := r.curve
  smooth := r.smooth
  agrees := r.agrees


def SmoothGeodesicNeighborhoodExtension.toSmoothNeighborhoodExtension
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q}
    (e : SmoothGeodesicNeighborhoodExtension c) :
    SmoothNeighborhoodExtension c where
  curve := e.curve
  margin := e.margin
  margin_pos := e.margin_pos
  smoothOn := e.smoothOn
  agrees := e.agrees

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem SmoothRepresentative.source
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q}
    (r : SmoothRepresentative c) : r.curve 0 = p := by
  exact (r.agrees ⟨le_rfl, c.length_nonneg⟩).trans c.source

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem SmoothRepresentative.target
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q}
    (r : SmoothRepresentative c) : r.curve c.length = q := by
  exact (r.agrees ⟨c.length_nonneg, le_rfl⟩).trans c.target

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem SmoothRepresentative.eventuallyEq_at_of_mem_Ioo
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q}
    (r : SmoothRepresentative c) {t : ℝ} (ht : t ∈ Set.Ioo 0 c.length) :
    r.curve =ᶠ[nhds t] c.curve := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact r.agrees ⟨hs.1.le, hs.2.le⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem SmoothRepresentative.mfderiv_eq_of_mem_Ioo
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q}
    (r : SmoothRepresentative c) {t : ℝ} (ht : t ∈ Set.Ioo 0 c.length) :
    mfderiv 𝓘(ℝ, ℝ) I r.curve t =
      mfderiv 𝓘(ℝ, ℝ) I c.curve t :=
  (r.eventuallyEq_at_of_mem_Ioo ht).mfderiv_eq

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem SmoothRepresentative.isGeodesicOn_Ioo
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q}
    (r : SmoothRepresentative c) :
    IsGeodesicOn (I := I) g r.curve (Set.Ioo 0 c.length) := by
  intro t ht
  have heq := r.eventuallyEq_at_of_mem_Ioo ht
  exact HasGeodesicEquationAt.congr_of_eventuallyEq_at
    heq.self_of_nhds heq (c.geodesic t ⟨ht.1.le, ht.2.le⟩)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem SmoothRepresentative.unitSpeed
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q}
    (r : SmoothRepresentative c) {t : ℝ} (ht : t ∈ Set.Ioo 0 c.length) :
    g.inner (r.curve t) (mfderiv 𝓘(ℝ, ℝ) I r.curve t 1)
        (mfderiv 𝓘(ℝ, ℝ) I r.curve t 1) = 1 := by
  have heq := r.eventuallyEq_at_of_mem_Ioo ht
  rw [show r.curve t = c.curve t from heq.self_of_nhds]
  rw [heq.mfderiv_eq]
  exact c.unitSpeed t ht

def SmoothRepresentative.ofConnector
    {g : SmoothRiemannianMetric I M} {p q : M}
    (c : RealizedMinimizingConnector (I := I) g p q)
    (h : ContMDiff 𝓘(ℝ, ℝ) I ∞ c.curve) : SmoothRepresentative c where
  curve := c.curve
  smooth := h
  agrees := fun _ _ ↦ rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem exists_smoothRepresentative_of_length_eq_zero
    {g : SmoothRiemannianMetric I M} {p q : M}
    (c : RealizedMinimizingConnector (I := I) g p q)
    (hL : c.length = 0) : Nonempty (SmoothRepresentative c) := by
  refine ⟨⟨fun _ ↦ p, contMDiff_const, ?_⟩⟩
  intro t ht
  exact (c.constant_on_of_length_eq_zero hL t ht).symm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem SmoothNeighborhoodExtension.exists_smoothRepresentative
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q}
    (e : SmoothNeighborhoodExtension c) :
    Nonempty (SmoothRepresentative c) := by
  let A : ℝ := -e.margin / 2
  let D : ℝ := c.length + e.margin / 2
  let ε : ℝ := e.margin / 4
  have hAD : A < D := by
    dsimp only [A, D]
    linarith [c.length_nonneg, e.margin_pos]
  have hε : 0 < ε := by
    dsimp only [ε]
    linarith [e.margin_pos]
  obtain ⟨ρ, hρsmooth, hρid, _hρderiv, hρrange⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp A D ε hAD hε
  have hρrange' : ∀ t : ℝ,
      ρ t ∈ Set.Ioo (-e.margin) (c.length + e.margin) := by
    intro t
    have ht := hρrange t
    dsimp only [A, D, ε] at ht
    constructor
    · linarith [ht.1, e.margin_pos]
    · linarith [ht.2, e.margin_pos]
  have hcomp : ContMDiff 𝓘(ℝ, ℝ) I ∞ (e.curve ∘ ρ) :=
    e.smoothOn.comp_contMDiff hρsmooth.contMDiff hρrange'
  refine ⟨⟨e.curve ∘ ρ, hcomp, ?_⟩⟩
  intro t ht
  have htAD : t ∈ Set.Icc A D := by
    dsimp only [A, D]
    constructor <;> linarith [ht.1, ht.2, e.margin_pos]
  change e.curve (ρ t) = c.curve t
  rw [hρid t htAD]
  exact e.agrees ht

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem SmoothGeodesicNeighborhoodExtension.exists_smoothGeodesicRepresentative
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q}
    (e : SmoothGeodesicNeighborhoodExtension c) :
    Nonempty (SmoothGeodesicRepresentative c) := by
  let A : ℝ := -e.margin / 2
  let D : ℝ := c.length + e.margin / 2
  let ε : ℝ := e.margin / 4
  have hAD : A < D := by
    dsimp only [A, D]
    linarith [c.length_nonneg, e.margin_pos]
  have hε : 0 < ε := by
    dsimp only [ε]
    linarith [e.margin_pos]
  obtain ⟨ρ, hρsmooth, hρid, _hρderiv, hρrange⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp A D ε hAD hε
  have hρrange' : ∀ t : ℝ,
      ρ t ∈ Set.Ioo (-e.margin) (c.length + e.margin) := by
    intro t
    have ht := hρrange t
    dsimp only [A, D, ε] at ht
    constructor
    · linarith [ht.1, e.margin_pos]
    · linarith [ht.2, e.margin_pos]
  have hcomp : ContMDiff 𝓘(ℝ, ℝ) I ∞ (e.curve ∘ ρ) :=
    e.smoothOn.comp_contMDiff hρsmooth.contMDiff hρrange'
  have hagrees : Set.EqOn (e.curve ∘ ρ) c.curve
      (Set.Icc 0 c.length) := by
    intro t ht
    have htAD : t ∈ Set.Icc A D := by
      dsimp only [A, D]
      constructor <;> linarith [ht.1, ht.2, e.margin_pos]
    change e.curve (ρ t) = c.curve t
    rw [hρid t htAD]
    exact e.agrees ht
  refine ⟨⟨e.curve ∘ ρ, hcomp, hagrees, ?_⟩⟩
  intro t ht
  have htAD : t ∈ Set.Ioo A D := by
    dsimp only [A, D]
    constructor <;> linarith [ht.1, ht.2, e.margin_pos]
  have heq : (e.curve ∘ ρ) =ᶠ[nhds t] e.curve := by
    filter_upwards [isOpen_Ioo.mem_nhds htAD] with s hs
    change e.curve (ρ s) = e.curve s
    rw [hρid s ⟨hs.1.le, hs.2.le⟩]
  have htDomain : t ∈ Set.Ioo (-e.margin) (c.length + e.margin) := by
    constructor <;> linarith [ht.1, ht.2, e.margin_pos]
  exact HasGeodesicEquationAt.congr_of_eventuallyEq_at
    heq.self_of_nhds heq (e.geodesicOn t htDomain)

def SmoothGeodesicRepresentative.toRealizedMinimizingConnector
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q}
    (r : SmoothGeodesicRepresentative c) :
    RealizedMinimizingConnector (I := I) g p q where
  curve := r.curve
  length := c.length
  length_nonneg := c.length_nonneg
  source := (r.agrees ⟨le_rfl, c.length_nonneg⟩).trans c.source
  target := (r.agrees ⟨c.length_nonneg, le_rfl⟩).trans c.target
  smooth := (r.smooth.of_le (by norm_num)).contMDiffOn
  geodesic := r.geodesicOn
  unitSpeed := by
    intro t ht
    exact r.toSmoothRepresentative.unitSpeed ht
  realizes := c.realizes

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem SmoothGeodesicRepresentative.toRealizedMinimizingConnector_agrees
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q}
    (r : SmoothGeodesicRepresentative c) :
    Set.EqOn r.toRealizedMinimizingConnector.curve c.curve
      (Set.Icc 0 c.length) :=
  r.agrees

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem SmoothGeodesicRepresentative.toRealizedMinimizingConnector_smooth_global
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q}
    (r : SmoothGeodesicRepresentative c) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ r.toRealizedMinimizingConnector.curve :=
  r.smooth

def SmoothRepresentative.toNeighborhoodExtension
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q}
    (r : SmoothRepresentative c) : SmoothNeighborhoodExtension c where
  curve := r.curve
  margin := 1
  margin_pos := by norm_num
  smoothOn := r.smooth.contMDiffOn
  agrees := r.agrees

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem nonempty_smoothRepresentative_iff_neighborhoodExtension
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q} :
    Nonempty (SmoothRepresentative c) ↔
      Nonempty (SmoothNeighborhoodExtension c) := by
  constructor
  · rintro ⟨r⟩
    exact ⟨r.toNeighborhoodExtension⟩
  · rintro ⟨e⟩
    exact e.exists_smoothRepresentative

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem hasEndpointContinuation_of_unitSpeed
    (g : SmoothRiemannianMetric I M) {gamma : ℝ → M} {a b : ℝ}
    (y : M) (hab : a < b)
    (hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Set.Ioo a b))
    (hunit : ∀ t ∈ Set.Ioo a b,
      g.inner (gamma t) (mfderiv 𝓘(ℝ, ℝ) I gamma t 1)
        (mfderiv 𝓘(ℝ, ℝ) I gamma t 1) = 1)
    (hgeo : IsGeodesicOn (I := I) g gamma (Set.Ioo a b))
    (hlim : Tendsto gamma (nhdsWithin b (Set.Iio b)) (nhds y)) :
    HasEndpointContinuation (I := I) g gamma b := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  apply endpointCont_of_lim (I := I) g (c := 1) y hab (by norm_num)
  · exact hsmooth
  · intro t ht
    let v : TangentSpace I (gamma t) :=
      mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)
    change ‖v‖ₑ ≤ ENNReal.ofReal 1
    have hvnorm :
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner (gamma t) v v)) :=
      tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) g (gamma t) v
    rw [hvnorm]
    change ENNReal.ofReal (Real.sqrt
      (g.inner (gamma t)
        (mfderiv 𝓘(ℝ, ℝ) I gamma t 1)
        (mfderiv 𝓘(ℝ, ℝ) I gamma t 1))) ≤ ENNReal.ofReal 1
    rw [hunit t ht]
    norm_num
  · intro t ht
    rw [hunit t ht]
    norm_num
  · exact hgeo
  · exact hlim

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] in
theorem mfderiv_comp_neg_apply_one
    {gamma : ℝ → M} {t : ℝ}
    (hgamma : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma (-t)) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ gamma (-s)) t 1 =
      -(mfderiv 𝓘(ℝ, ℝ) I gamma (-t) 1) := by
  have hneg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ -s)
      t (-ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t)) := by
    exact ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ gamma (-s)) t
      ((mfderiv 𝓘(ℝ, ℝ) I gamma (-t)).comp
        (-ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t))) :=
    hgamma.hasMFDerivAt.comp t hneg
  rw [hcomp.mfderiv]
  change (mfderiv 𝓘(ℝ, ℝ) I gamma (-t))
    ((-ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t)) 1) =
      -(mfderiv 𝓘(ℝ, ℝ) I gamma (-t) 1)
  rw [neg_apply, ContinuousLinearMap.id_apply]
  exact map_neg (mfderiv 𝓘(ℝ, ℝ) I gamma (-t)) 1

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem unitSpeed_comp_neg
    (g : SmoothRiemannianMetric I M) {gamma : ℝ → M} {a b t : ℝ}
    (hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b,
      g.inner (gamma s) (mfderiv 𝓘(ℝ, ℝ) I gamma s 1)
        (mfderiv 𝓘(ℝ, ℝ) I gamma s 1) = 1)
    (ht : -t ∈ Set.Ioo a b) :
    g.inner (gamma (-t))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ gamma (-s)) t 1)
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ gamma (-s)) t 1) = 1 := by
  have hgamma : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma (-t) :=
    (hsmooth (-t) ht).mdifferentiableWithinAt (by norm_num) |>.mdifferentiableAt
      (isOpen_Ioo.mem_nhds ht)
  rw [mfderiv_comp_neg_apply_one hgamma]
  simpa only [map_neg, neg_apply, neg_neg] using hunit (-t) ht

omit [T2Space (TangentBundle I M)] in
theorem RealizedMinimizingConnector.hasEndpointContinuation_comp_neg
    {g : SmoothRiemannianMetric I M} {p q : M}
    (c : RealizedMinimizingConnector (I := I) g p q)
    (hL : 0 < c.length) :
    HasEndpointContinuation (I := I) g (fun t : ℝ ↦ c.curve (-t)) 0 := by
  let gammaRev : ℝ → M := fun t ↦ c.curve (-t)
  have hmapsOpen : MapsTo (fun t : ℝ ↦ -t) (Set.Ioo (-c.length) 0)
      (Set.Icc 0 c.length) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hsmoothRev : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gammaRev
      (Set.Ioo (-c.length) 0) := by
    exact c.smooth.comp contDiff_neg.contMDiff.contMDiffOn hmapsOpen
  have hunitRev : ∀ t ∈ Set.Ioo (-c.length) 0,
      g.inner (gammaRev t) (mfderiv 𝓘(ℝ, ℝ) I gammaRev t 1)
        (mfderiv 𝓘(ℝ, ℝ) I gammaRev t 1) = 1 := by
    intro t ht
    apply unitSpeed_comp_neg g
      (c.smooth.mono (fun _ hs ↦ ⟨hs.1.le, hs.2.le⟩)) c.unitSpeed
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hgeoRev : IsGeodesicOn (I := I) g gammaRev
      (Set.Ioo (-c.length) 0) := by
    have hcgeo : IsGeodesicOn (I := I) g c.curve (Set.Ioo 0 c.length) :=
      c.geodesic.mono (by
        intro t ht
        exact ⟨ht.1.le, ht.2.le⟩)
    have h := isGeodesicOn_comp_neg (I := I) hcgeo
    exact h.mono (by
      intro t ht
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hcontClosed : ContinuousOn gammaRev (Set.Icc (-c.length) 0) := by
    exact c.smooth.continuousOn.comp continuous_neg.continuousOn (by
      intro t ht
      constructor <;> linarith [ht.1, ht.2])
  have hlim : Tendsto gammaRev (nhdsWithin 0 (Set.Iio 0))
      (nhds (gammaRev 0)) := by
    have hc' := hcontClosed 0 ⟨by linarith, le_rfl⟩
    apply hc'.mono_left
    intro s hs
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hs ⊢
    obtain ⟨u, hu, hus⟩ := hs
    refine ⟨u ∩ Set.Ioi (-c.length),
      inter_mem hu (Ioi_mem_nhds (by linarith)), ?_⟩
    intro t ht
    exact hus ⟨ht.1.1, ⟨ht.1.2.le, ht.2.le⟩⟩
  have hlimP : Tendsto gammaRev (nhdsWithin 0 (Set.Iio 0)) (nhds p) := by
    have htarget : nhds (gammaRev 0) = nhds p := by
      apply congrArg nhds
      simpa [gammaRev] using c.source
    exact htarget ▸ hlim
  exact hasEndpointContinuation_of_unitSpeed g p (by linarith)
    hsmoothRev hunitRev hgeoRev hlimP

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem hasEndpointContinuation_congr_left
    (g : SmoothRiemannianMetric I M) {gamma gamma' : ℝ → M} {b : ℝ}
    (h : HasEndpointContinuation (I := I) g gamma b)
    (heq : gamma' =ᶠ[nhdsWithin b (Set.Iio b)] gamma) :
    HasEndpointContinuation (I := I) g gamma' b := by
  obtain ⟨eta, delta, hdelta, hgeo, hmdiff, hmatch⟩ := h
  exact ⟨eta, delta, hdelta, hgeo, hmdiff, heq.trans hmatch⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem RealizedMinimizingConnector.exists_smoothGeodesicNeighborhoodExtension
    {g : SmoothRiemannianMetric I M} {p q : M}
    (c : RealizedMinimizingConnector (I := I) g p q) :
    Nonempty (SmoothGeodesicNeighborhoodExtension c) := by
  rcases eq_or_lt_of_le c.length_nonneg with hzero | hL
  · refine ⟨⟨fun _ ↦ p, 1, by norm_num, contMDiff_const.contMDiffOn,
        (isGeodesic_const (I := I) g p).isGeodesicOn _, ?_⟩⟩
    intro t ht
    exact (c.constant_on_of_length_eq_zero hzero.symm t ht).symm
  let gammaRev : ℝ → M := fun t ↦ c.curve (-t)
  have hrevSmooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gammaRev
      (Set.Ioo (-c.length) 0) := by
    exact c.smooth.comp contDiff_neg.contMDiff.contMDiffOn (by
      intro t ht
      constructor <;> linarith [ht.1, ht.2])
  have hrevGeo : IsGeodesicOn (I := I) g gammaRev
      (Set.Ioo (-c.length) 0) := by
    have hcgeo : IsGeodesicOn (I := I) g c.curve (Set.Ioo 0 c.length) :=
      c.geodesic.mono (by
        intro t ht
        exact ⟨ht.1.le, ht.2.le⟩)
    have h := isGeodesicOn_comp_neg (I := I) hcgeo
    exact h.mono (by
      intro t ht
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hrevCont : ContinuousOn gammaRev (Set.Ioo (-c.length) 0) :=
    hrevSmooth.continuousOn
  have hleftEndpoint := c.hasEndpointContinuation_comp_neg hL
  obtain ⟨gammaRevExt, bLeft, hbLeft, hrevExtGeo, hrevExtCont,
      hrevExtAgree⟩ :=
    isGeodesicOn_Ioo_extend (I := I) g
      (by linarith : -c.length < (0 : ℝ))
      hrevGeo hrevCont hleftEndpoint
  let gammaLeft : ℝ → M := fun t ↦ gammaRevExt (-t)
  have hleftGeo : IsGeodesicOn (I := I) g gammaLeft
      (Set.Ioo (-bLeft) c.length) := by
    have h := isGeodesicOn_comp_neg (I := I) hrevExtGeo
    exact h.mono (by
      intro t ht
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hleftCont : ContinuousOn gammaLeft
      (Set.Ioo (-bLeft) c.length) := by
    exact hrevExtCont.comp continuous_neg.continuousOn (by
      intro t ht
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hleftAgree : Set.EqOn gammaLeft c.curve
      (Set.Ioo 0 c.length) := by
    intro t ht
    have hagree := hrevExtAgree (-t) (by linarith [ht.1])
    simpa only [gammaLeft, gammaRev, neg_neg] using hagree
  have hrightEndpoint :
      HasEndpointContinuation (I := I) g c.curve c.length := by
    apply hasEndpointContinuation_of_unitSpeed g q hL
    · exact c.smooth.mono (fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩)
    · exact c.unitSpeed
    · exact c.geodesic.mono (fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩)
    · have hc : Tendsto c.curve
          (nhdsWithin c.length (Set.Iio c.length))
          (nhds (c.curve c.length)) := by
        have hc' := c.smooth.continuousOn c.length ⟨hL.le, le_rfl⟩
        apply hc'.mono_left
        intro s hs
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hs ⊢
        obtain ⟨u, hu, hus⟩ := hs
        refine ⟨u ∩ Set.Ioi 0, inter_mem hu (Ioi_mem_nhds hL), ?_⟩
        intro t ht
        exact hus ⟨ht.1.1, ⟨ht.1.2.le, ht.2.le⟩⟩
      have htarget : nhds (c.curve c.length) = nhds q :=
        congrArg nhds c.target
      exact htarget ▸ hc
  have hleftEventually :
      gammaLeft =ᶠ[nhdsWithin c.length (Set.Iio c.length)] c.curve := by
    filter_upwards [Ioo_mem_nhdsLT hL] with t ht
    exact hleftAgree ht
  have hrightForLeft :
      HasEndpointContinuation (I := I) g gammaLeft c.length :=
    hasEndpointContinuation_congr_left g hrightEndpoint hleftEventually
  obtain ⟨gammaFinal, bRight, hbRight, hfinalGeo, hfinalCont,
      hfinalAgreeLeft⟩ :=
    isGeodesicOn_Ioo_extend (I := I) g
      (by linarith : -bLeft < c.length)
      hleftGeo hleftCont hrightForLeft
  have hfinalAgreeOpen : Set.EqOn gammaFinal c.curve
      (Set.Ioo 0 c.length) := by
    intro t ht
    exact (hfinalAgreeLeft t ht.2).trans (hleftAgree ht)
  have hIccSubset : Set.Icc (0 : ℝ) c.length ⊆
      Set.Ioo (-bLeft) bRight := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2, hbLeft, hbRight]
  have hfinalAgreeClosed : Set.EqOn gammaFinal c.curve
      (Set.Icc 0 c.length) := by
    apply hfinalAgreeOpen.of_subset_closure
      (hfinalCont.mono hIccSubset) c.smooth.continuousOn
      (fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩)
    rw [closure_Ioo hL.ne]
  have hfinalSmooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ gammaFinal
      (Set.Ioo (-bLeft) bRight) :=
    isGeodesicOn_contMDiffOn_infty
      (I := I) g isOpen_Ioo hfinalGeo hfinalCont
  let margin : ℝ := min bLeft (bRight - c.length)
  have hmargin : 0 < margin := by
    exact lt_min hbLeft (sub_pos.mpr hbRight)
  let ext : SmoothGeodesicNeighborhoodExtension c :=
    { curve := gammaFinal
      margin := margin
      margin_pos := hmargin
      smoothOn := hfinalSmooth.mono (by
        intro t ht
        constructor
        · dsimp only [margin] at ht ⊢
          linarith [ht.1, min_le_left bLeft (bRight - c.length)]
        · dsimp only [margin] at ht ⊢
          linarith [ht.2, min_le_right bLeft (bRight - c.length)])
      geodesicOn := hfinalGeo.mono (by
        intro t ht
        constructor
        · dsimp only [margin] at ht ⊢
          linarith [ht.1, min_le_left bLeft (bRight - c.length)]
        · dsimp only [margin] at ht ⊢
          linarith [ht.2, min_le_right bLeft (bRight - c.length)])
      agrees := hfinalAgreeClosed }
  exact ⟨ext⟩

omit [T2Space (TangentBundle I M)] in
theorem RealizedMinimizingConnector.exists_smoothNeighborhoodExtension
    {g : SmoothRiemannianMetric I M} {p q : M}
    (c : RealizedMinimizingConnector (I := I) g p q) :
    Nonempty (SmoothNeighborhoodExtension c) := by
  obtain ⟨e⟩ := c.exists_smoothGeodesicNeighborhoodExtension
  exact ⟨e.toSmoothNeighborhoodExtension⟩

omit [T2Space (TangentBundle I M)] in
theorem RealizedMinimizingConnector.exists_smoothGeodesicRepresentative
    {g : SmoothRiemannianMetric I M} {p q : M}
    (c : RealizedMinimizingConnector (I := I) g p q) :
    Nonempty (SmoothGeodesicRepresentative c) := by
  obtain ⟨e⟩ := c.exists_smoothGeodesicNeighborhoodExtension
  exact e.exists_smoothGeodesicRepresentative

omit [T2Space (TangentBundle I M)] in
theorem RealizedMinimizingConnector.exists_globallySmooth_replacement
    {g : SmoothRiemannianMetric I M} {p q : M}
    (c : RealizedMinimizingConnector (I := I) g p q) :
    ∃ c' : RealizedMinimizingConnector (I := I) g p q,
      ContMDiff 𝓘(ℝ, ℝ) I ∞ c'.curve ∧
      c'.length = c.length ∧
      Set.EqOn c'.curve c.curve (Set.Icc 0 c.length) := by
  obtain ⟨r⟩ := c.exists_smoothGeodesicRepresentative
  exact ⟨r.toRealizedMinimizingConnector, r.smooth, rfl, r.agrees⟩

omit [T2Space (TangentBundle I M)] in
theorem RealizedMinimizingConnector.exists_smoothRepresentative
    {g : SmoothRiemannianMetric I M} {p q : M}
    (c : RealizedMinimizingConnector (I := I) g p q) :
    Nonempty (SmoothRepresentative c) := by
  obtain ⟨r⟩ := c.exists_smoothGeodesicRepresentative
  exact ⟨r.toSmoothRepresentative⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem SmoothGeodesicRepresentative.unitSpeed_Icc
    {g : SmoothRiemannianMetric I M} {p q : M}
    {c : RealizedMinimizingConnector (I := I) g p q}
    (r : SmoothGeodesicRepresentative c) (hL : 0 < c.length) :
    ∀ t ∈ Set.Icc (0 : ℝ) c.length,
      g.inner (r.curve t)
        (mfderiv 𝓘(ℝ, ℝ) I r.curve t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I r.curve t (1 : ℝ)) = 1 := by
  let f : ℝ → ℝ → M := fun _ t ↦ r.curve t
  have hf : IsSmoothVariation (I := I) f := by
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (8 : ℕ)
      (fun z : ℝ × ℝ ↦ r.curve z.2)
    have h8le : ((8 : ℕ) : WithTop ℕ∞) ≤
        ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact WithTop.coe_le_coe.mpr (le_top : ((8 : ℕ) : ℕ∞) ≤ ⊤)
    exact (r.smooth.of_le h8le).comp contMDiff_snd
  have hcontinuous : Continuous (fun t : ℝ ↦ speedSq (I := I) g f 0 t) :=
    (speedSq_contDiff (I := I) (M := M) g f hf).continuous.comp
      (show Continuous (fun t : ℝ ↦ ((0 : ℝ), t)) from
        continuous_const.prodMk continuous_id)
  have heq : Set.EqOn (fun t : ℝ ↦ speedSq (I := I) g f 0 t)
      (fun _ : ℝ ↦ 1) (Set.Ioo 0 c.length) := by
    intro t ht
    change g.inner (r.curve t)
      (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ r.curve u) t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ r.curve u) t (1 : ℝ)) = 1
    rw [show (fun u : ℝ ↦ r.curve u) = r.curve by funext u; rfl]
    exact r.toSmoothRepresentative.unitSpeed ht
  have heqClosed := heq.closure hcontinuous continuous_const
  rw [closure_Ioo hL.ne] at heqClosed
  intro t ht
  simpa only [f, speedSq] using heqClosed ht

end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/ConnectorSmooth.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/SquaredDistanceSupport.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set
open scoped ENNReal Manifold ContDiff Topology
open DifferentialGeometry

namespace DifferentialGeometry.Toponogov

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [BoundarylessManifold I M]

def squaredRiemannianDistanceDefect (g : SmoothRiemannianMetric I M)
    (p : M) (β : ℝ → M) (r : ℝ) : ℝ :=
  r ^ 2 - riemannianDistance (I := I) g p (β r) ^ 2

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
    [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
private theorem riemannianEDistOf_toReal_sq_le_curveEnergy_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hE : IntegrableOn (fun t : ℝ => g.inner (γ t)
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) (Icc a b) (MeasureTheory.volume)) :
    (riemannianEDistOf (I := I) g (γ a) (γ b)).toReal ^ 2 ≤
      (b - a) * curveEnergy (I := I) g γ a b := by
  have hENN := edistOf_le_energy (I := I) g hab hγ hE
  have hright : ENNReal.ofReal (Real.sqrt (b - a) *
      Real.sqrt (curveEnergy (I := I) g γ a b)) ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hleft : riemannianEDistOf (I := I) g (γ a) (γ b) ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top hright hENN
  have hreal := (ENNReal.toReal_le_toReal hleft hright).2 hENN
  rw [ENNReal.toReal_ofReal
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hreal
  have hlen : 0 ≤ b - a := sub_nonneg.mpr hab
  have henergy : 0 ≤ curveEnergy (I := I) g γ a b := by
    apply intervalIntegral.integral_nonneg hab
    intro t _ht
    let v := mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
    rcases eq_or_ne v 0 with hv | hv
    · simp only [v, hv, map_zero]
      exact le_rfl
    · exact (g.pos (γ t) v hv).le
  have hsquare := (sq_le_sq₀ ENNReal.toReal_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 hreal
  calc
    (riemannianEDistOf (I := I) g (γ a) (γ b)).toReal ^ 2 ≤
        (Real.sqrt (b - a) * Real.sqrt (curveEnergy (I := I) g γ a b)) ^ 2 := hsquare
    _ = (b - a) * curveEnergy (I := I) g γ a b := by
      rw [mul_pow, Real.sq_sqrt hlen, Real.sq_sqrt henergy]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
    [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
private theorem inner_congr_of_base_eq (g : SmoothRiemannianMetric I M) {a b : M}
    {v w : TangentSpace I a} {v' w' : TangentSpace I b}
    (hab : a = b) (hv : v = v') (hw : w = w') :
    g.inner a v w = g.inner b v' w' := by
  subst hab
  rw [hv, hw]

omit [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] in
theorem exists_squaredDistanceLowerSupport_of_positive
    (g : SmoothRiemannianMetric I M)
    (hsec : HasNonnegativeSectionalCurvature (I := I) g)
    (p : M) (β γ : ℝ → M) (J : Set ℝ) (r₀ L : ℝ)
    (hJ : r₀ ∈ interior J) (hL : 0 < L)
    (hγsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγgeo : IsGeodesicOn (I := I) g γ (Icc 0 L))
    (hγunit : ∀ t ∈ Icc (0 : ℝ) L,
      g.inner (γ t)
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 1)
    (hγ0 : γ 0 = p) (hγL : γ L = β r₀)
    (hdist : riemannianDistance (I := I) g p (β r₀) = L)
    (vL : TangentSpace I (γ L))
    (hvLunit : g.inner (γ L) vL vL = 1)
    (hβgeo : IsGeodesicAt (I := I) g (fun s : ℝ ↦ β (r₀ + s)) 0)
    (hβvel : (mfderiv 𝓘(ℝ, ℝ) I
      (fun s : ℝ ↦ β (r₀ + s)) 0 (1 : ℝ) : E) = vL) :
    ∃ S : LowerSupportAt
        (squaredRiemannianDistanceDefect (I := I) g p β) J r₀,
      S.supportDeriv r₀ =
        2 * r₀ - 2 * L * g.inner (γ L)
          (mfderiv 𝓘(ℝ, ℝ) I γ L (1 : ℝ))
          vL ∧
      ∃ C : C2LowerSupportAt
          (squaredRiemannianDistanceDefect (I := I) g p β) J r₀,
        deriv C.support r₀ =
          2 * r₀ - 2 * L * g.inner (γ L)
            (mfderiv 𝓘(ℝ, ℝ) I γ L (1 : ℝ)) vL := by
  classical
  let β' : ℝ → M := fun s : ℝ => β (r₀ + s)
  have hβ'0 : β' 0 = γ L := by
    simp only [β', add_zero]
    exact hγL.symm
  obtain ⟨D⟩ := exists_radialEndpointVariation (I := I) g γ β' L hL hγsmooth hγgeo
    hγunit vL hvLunit hβgeo hβ'0 hβvel
  let E : ℝ → ℝ := fun σ : ℝ => curveEnergy (I := I) g (fun t : ℝ => D.variation σ t) 0 L
  let energy : ℝ → ℝ := fun r : ℝ => E (r - r₀)
  have hE_deriv : ∀ σ : ℝ, HasDerivAt E
      (∫ t in (0 : ℝ)..L, firstEnergyDensity (I := I) g D.variation σ t) σ :=
    fun σ => curveEnergy_hasDerivAt (I := I) g D.variation D.smooth 0 L σ
  have hE_deriv2 : ∀ σ : ℝ, HasDerivAt (deriv E)
      (∫ t in (0 : ℝ)..L, secondEnergyDensity (I := I) g D.variation σ t) σ :=
    fun σ => curveEnergy_deriv_hasDerivAt (I := I) g D.variation D.smooth 0 L σ
  have hE_deriv' : ∀ σ : ℝ, HasDerivAt E (deriv E σ) σ :=
    fun σ => (hE_deriv σ).congr_deriv (hE_deriv σ).deriv.symm
  have hE_deriv2'' : ∀ σ : ℝ, HasDerivAt (deriv E) (deriv (deriv E) σ) σ :=
    fun σ => (hE_deriv2 σ).congr_deriv (hE_deriv2 σ).deriv.symm
  have hE_deriv2' : HasDerivAt (deriv E) (deriv (deriv E) 0) 0 := hE_deriv2'' 0
  have hderiv2E : deriv (deriv E) = fun σ : ℝ => ∫ t in (0 : ℝ)..L,
      secondEnergyDensity (I := I) g D.variation σ t :=
    funext fun σ => (hE_deriv2 σ).deriv
  have hcont2 : Continuous (deriv (deriv E)) := by
    rw [hderiv2E]
    refine continuous_iff_continuousAt.mpr fun σ => ?_
    have hcd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
        secondEnergyDensity (I := I) g D.variation p.1 p.2) (Set.univ ×ˢ Set.univ) :=
      ((secondEnergyDensity_contDiff (I := I) (M := M) g D.variation D.smooth).contDiffOn).of_le
        (by norm_num)
    exact (DifferentialGeometry.Analysis.Calculus.hasFDerivAt_paramInt
      (fun σ t : ℝ => secondEnergyDensity (I := I) g D.variation σ t)
      Set.univ isOpen_univ 0 L Set.univ isOpen_univ (by simp) σ (by simp) hcd).continuousAt
  have hE_contDiffOn : ContDiffOn ℝ 2 E Set.univ := by
    change ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) E Set.univ
    rw [contDiffOn_succ_iff_deriv_of_isOpen (s := Set.univ) isOpen_univ]
    refine ⟨fun x _ => (hE_deriv x).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · intro h
      exact absurd h (by simp)
    · rw [contDiffOn_one_iff_derivWithin uniqueDiffOn_univ]
      refine ⟨fun x _ => (hE_deriv2 x).differentiableAt.differentiableWithinAt, ?_⟩
      rw [derivWithin_univ]
      exact hcont2.continuousOn
  have henergy_contDiff : ContDiff ℝ 2 energy := by
    have hcomp : ContDiff ℝ 2 (fun r : ℝ => E (r - r₀)) :=
      (contDiffOn_univ.mp hE_contDiffOn).comp (contDiff_id.sub contDiff_const)
    simpa only [energy] using hcomp
  have hE0 : deriv E 0 = 2 * g.inner (γ L)
      (mfderiv 𝓘(ℝ, ℝ) I γ L (1 : ℝ)) vL := by
    have hfirst := firstVariation_curveEnergy_geodesic_fixedInitial (I := I) g
      (fun t : ℝ => D.variation 0 t) D.variation L D.smooth hL D.centralGeodesic
      (fun _ => rfl) D.fixedInitial D.centralUnitSpeed
    have hbaseL : D.variation 0 L = γ L := by
      rw [D.central L, D.agrees L ⟨hL.le, le_rfl⟩]
    have hbaseGerm : (fun t : ℝ => D.variation 0 t) =ᶠ[𝓝 L] γ := by
      filter_upwards [D.agreesGerm L ⟨hL.le, le_rfl⟩] with t ht
      rw [D.central t, ht]
    have hvelbase : mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => D.variation 0 t) L (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) I γ L (1 : ℝ) := by
      rw [hbaseGerm.mfderiv_eq]
      rfl
    have hvelterm : mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => D.variation u L) 0 (1 : ℝ) = vL := by
      rw [D.terminalGerm.mfderiv_eq]
      exact hβvel
    have hinner := inner_congr_of_base_eq (I := I) g hbaseL hvelterm hvelbase
    rw [← g.symm (γ L) (mfderiv 𝓘(ℝ, ℝ) I γ L (1 : ℝ)) vL] at hinner
    change deriv (fun s : ℝ => curveEnergy (I := I) g (fun t : ℝ => D.variation s t) 0 L) 0 = _
    rw [hfirst.deriv, hinner]
  have henergy_r₀ : energy r₀ = L := by
    have hcurve : energy r₀ = curveEnergy (I := I) g (fun t : ℝ => D.variation 0 t) 0 L := by
      simp only [energy, E, sub_self]
    rw [hcurve, curveEnergy_slice_eq_integral_speedSq]
    have hInt : (∫ t in (0 : ℝ)..L, speedSq (I := I) g D.variation 0 t) =
        ∫ _t in (0 : ℝ)..L, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hL.le] at ht
      simpa only [speedSq] using D.centralUnitSpeed t ht
    rw [hInt, intervalIntegral.integral_const]
    ring
  have hslice_smooth : ∀ σ : ℝ, ContMDiffOn 𝓘(ℝ, ℝ) I 1
      (fun t : ℝ => D.variation σ t) (Icc (0 : ℝ) L) := by
    intro σ
    have h : ContMDiff 𝓘(ℝ, ℝ) I 8 (fun t : ℝ => D.variation σ t) :=
      (D.smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 8
        (fun p : ℝ × ℝ => D.variation p.1 p.2)).comp
        (contMDiff_const.prodMk contMDiff_id)
    exact h.contMDiffOn.of_le (by norm_num)
  have hV_bound : ∀ r : ℝ, D.variation (r - r₀) L = β r →
      riemannianDistance (I := I) g p (β r) ^ 2 ≤ L * energy r := by
    intro r hr
    have hc0 : (fun t : ℝ => D.variation (r - r₀) t) 0 = p := by
      change D.variation (r - r₀) 0 = p
      rw [D.fixedInitial (r - r₀), D.central 0, D.agrees 0 ⟨le_rfl, hL.le⟩, hγ0]
    have hbound := riemannianEDistOf_toReal_sq_le_curveEnergy_of_contMDiffOn (I := I) g
      (γ := fun t : ℝ => D.variation (r - r₀) t) hL.le (hslice_smooth (r - r₀))
      (integrableOn_inner_mfderiv_self_of_contMDiffOn (I := I) g (hslice_smooth (r - r₀)))
    have hbound' : (riemannianEDistOf (I := I) g p (β r)).toReal ^ 2 ≤
        (L - 0) * curveEnergy (I := I) g
          (fun t : ℝ => D.variation (r - r₀) t) 0 L := by
      simpa only [hc0, hr] using hbound
    change (riemannianEDistOf (I := I) g p (β r)).toReal ^ 2 ≤ L * energy r
    simpa only [sub_zero, energy, E] using hbound'
  have hgerm_nhds : {r : ℝ | D.variation (r - r₀) L = β r} ∈ 𝓝 r₀ := by
    have htend : Tendsto (fun r : ℝ => r - r₀) (𝓝 r₀) (𝓝 0) := by
      have h : Tendsto (fun r : ℝ => r - r₀) (𝓝 r₀) (𝓝 (r₀ - r₀)) :=
        tendsto_id.sub_const r₀
      simpa using h
    have hg := D.terminalGerm.comp_tendsto htend
    filter_upwards [hg] with r hr
    simp only [Function.comp_apply] at hr
    rw [hr]
    change β (r₀ + (r - r₀)) = β r
    congr 1
    ring
  have hU : interior J ∩ {r : ℝ | D.variation (r - r₀) L = β r} ∈ 𝓝 r₀ :=
    inter_mem (isOpen_interior.mem_nhds hJ) hgerm_nhds
  have hUJ : interior J ∩ {r : ℝ | D.variation (r - r₀) L = β r} ⊆ J :=
    fun _ hr => interior_subset hr.1
  have hmajor : ∀ r ∈ interior J ∩ {r : ℝ | D.variation (r - r₀) L = β r},
      riemannianDistance (I := I) g p (β r) ^ 2 ≤ L * energy r :=
    fun r hr => hV_bound r hr.2
  have hcontact : riemannianDistance (I := I) g p (β r₀) ^ 2 = L * energy r₀ := by
    rw [hdist, henergy_r₀]
    ring
  have henergy_deriv : ∀ r ∈ interior J ∩ {r : ℝ | D.variation (r - r₀) L = β r},
      HasDerivAt energy (deriv E (r - r₀)) r := by
    intro r _
    exact (hE_deriv' (r - r₀)).comp_sub_const r r₀
  have henergy_deriv2 : HasDerivAt (fun r : ℝ => deriv E (r - r₀))
      (deriv (deriv E) 0) r₀ := by
    have h := (hE_deriv2'' (r₀ - r₀)).comp_sub_const r₀ r₀
    rw [sub_self] at h
    exact h
  have hsecond : L * deriv (deriv E) 0 ≤ 2 := by
    have hbound := RadialEndpointVariation.secondVariation_half_energy_le_inv (I := I) D hL (by
      intro t _
      let R := (Curvature.riemannOp (Connection.LeviCivita (I := I) g) (D.variation 0 t))
        (D.parallelField t)
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => D.variation 0 u) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => D.variation 0 u) t (1 : ℝ))
      have hnn : 0 ≤ g.inner (D.variation 0 t) (D.parallelField t) R :=
        riemann_contraction_nonneg (I := I) (M := M) hsec (D.variation 0 t)
          (D.parallelField t)
          (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => D.variation 0 u) t (1 : ℝ))
      change 0 ≤ g.inner (D.variation 0 t) R (D.parallelField t)
      rw [g.symm (D.variation 0 t) R (D.parallelField t)]
      exact hnn)
    have hhalf : deriv (deriv (fun r : ℝ => (1 / 2 : ℝ) * E r)) 0 =
        (1 / 2 : ℝ) * deriv (deriv E) 0 := by
      have h1 : deriv (fun r : ℝ => (1 / 2 : ℝ) * E r) =
          fun r : ℝ => (1 / 2 : ℝ) * deriv E r := by
        funext r
        exact deriv_const_mul (c := (1 / 2 : ℝ)) ((hE_deriv' r).differentiableAt)
      rw [h1]
      exact deriv_const_mul (c := (1 / 2 : ℝ)) ((hE_deriv2' ).differentiableAt)
    rw [hhalf] at hbound
    have h2 : deriv (deriv E) 0 ≤ 2 / L := by
      have h := mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 2)
      have hd : (2 : ℝ) * ((1 / 2 : ℝ) * deriv (deriv E) 0) = deriv (deriv E) 0 := by
        ring
      have hR : (2 : ℝ) * (1 / L) = 2 / L := by ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hL.le
    have h4 : L * (2 / L) = 2 := by
      field_simp
    linarith
  obtain ⟨a₁, b₁, hcenter₁, hsub₁⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hJ)
  obtain ⟨a₂, b₂, hcenter₂, hsub₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp hgerm_nhds
  let left : ℝ := max a₁ a₂
  let right : ℝ := min b₁ b₂
  have hcenter : r₀ ∈ Ioo left right :=
    ⟨max_lt hcenter₁.1 hcenter₂.1, lt_min hcenter₁.2 hcenter₂.2⟩
  have hsubJ : Ioo left right ⊆ J := by
    intro r hr
    exact interior_subset (hsub₁ ⟨lt_of_le_of_lt (le_max_left _ _) hr.1,
      lt_of_lt_of_le hr.2 (min_le_left _ _)⟩)
  have hsubV : Ioo left right ⊆ {r : ℝ | D.variation (r - r₀) L = β r} := by
    intro r hr
    exact hsub₂ ⟨lt_of_le_of_lt (le_max_right _ _) hr.1,
      lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
  have hsupport_le : ∀ y ∈ Ioo left right,
      y ^ 2 - L * energy y ≤ (squaredRiemannianDistanceDefect (I := I) g p β) y := by
    intro y hy
    have hy' := hV_bound y (hsubV hy)
    unfold squaredRiemannianDistanceDefect
    linarith
  have hsupport_eq : r₀ ^ 2 - L * energy r₀ =
      (squaredRiemannianDistanceDefect (I := I) g p β) r₀ := by
    unfold squaredRiemannianDistanceDefect
    rw [henergy_r₀, hdist]
    ring
  have hsupport_contDiff : ContDiffOn ℝ 2 (fun r : ℝ => r ^ 2 - L * energy r)
      (Ioo left right) := by
    have h2 : ContDiff ℝ 2 (fun r : ℝ => L * energy r) := by
      simpa only [smul_eq_mul] using
        ContDiff.const_smul (𝕜 := ℝ) (n := 2) (f := energy) L henergy_contDiff
    exact ((contDiff_id.pow 2).sub h2).contDiffOn
  have hsupport_deriv : deriv (fun r : ℝ => r ^ 2 - L * energy r) =
      fun r : ℝ => 2 * r - L * deriv E (r - r₀) := by
    funext x
    have hd : DifferentiableAt ℝ energy x :=
      (differentiableAt_comp_sub_const (f := E) (a := x) (b := r₀)).mpr
        (hE_deriv' (x - r₀)).differentiableAt
    have hcomp : deriv energy x = deriv E (x - r₀) := by
      simpa only [energy] using deriv_comp_sub_const (f := E) (a := r₀) (x := x)
    rw [show deriv (fun r : ℝ => r ^ 2 - L * energy r) x
        = deriv (fun r : ℝ => r ^ 2) x - deriv (fun r : ℝ => L * energy r) x
        from deriv_sub (differentiableAt_id.pow 2) (hd.const_mul L)]
    rw [deriv_pow_field (x := x) 2, deriv_const_mul (c := L) hd, hcomp]
    ring
  have hsupport_deriv2 : deriv (deriv (fun r : ℝ => r ^ 2 - L * energy r)) r₀ =
      2 - L * deriv (deriv E) 0 := by
    rw [hsupport_deriv]
    have hd2 : DifferentiableAt ℝ (fun r : ℝ => deriv E (r - r₀)) r₀ :=
      (differentiableAt_comp_sub_const (f := deriv E) (a := r₀) (b := r₀)).mpr
        (by simpa only [sub_self] using (hE_deriv2'' 0).differentiableAt)
    rw [show deriv (fun r : ℝ => 2 * r - L * deriv E (r - r₀)) r₀
        = deriv (fun r : ℝ => 2 * r) r₀
          - deriv (fun r : ℝ => L * deriv E (r - r₀)) r₀
        from deriv_sub (differentiableAt_id.const_mul 2) (hd2.const_mul L)]
    have hlin : deriv (fun r : ℝ => 2 * r) r₀ = 2 := by
      simp
    have hcomp2 : deriv (fun r : ℝ => deriv E (r - r₀)) r₀ = deriv (deriv E) 0 := by
      rw [deriv_comp_sub_const, sub_self]
    rw [hlin, deriv_const_mul (c := L) hd2, hcomp2]
  have hsupport_second_nonneg :
      0 ≤ deriv (deriv (fun r : ℝ => r ^ 2 - L * energy r)) r₀ := by
    rw [hsupport_deriv2]
    linarith
  let S : LowerSupportAt (squaredRiemannianDistanceDefect (I := I) g p β) J r₀ :=
    lowerSupportAtSqSubSqOfEnergy
      (distance := fun r : ℝ => riemannianDistance (I := I) g p (β r))
      (energy := energy) (energyDeriv := fun r : ℝ => deriv E (r - r₀))
      (energySecond := deriv (deriv E) 0) (L := L) hU hUJ hmajor hcontact henergy_deriv
      henergy_deriv2 hsecond
  have hSval : S.supportDeriv r₀ = 2 * r₀ - L * deriv E (r₀ - r₀) := rfl
  have hS : S.supportDeriv r₀ = 2 * r₀ - 2 * L * g.inner (γ L)
      (mfderiv 𝓘(ℝ, ℝ) I γ L (1 : ℝ)) vL := by
    rw [hSval]
    simp only [sub_self]
    rw [hE0]
    ring
  let C : C2LowerSupportAt (squaredRiemannianDistanceDefect (I := I) g p β) J r₀ :=
    { left := left
      right := right
      center_mem := hcenter
      interval_subset := hsubJ
      support := fun r : ℝ => r ^ 2 - L * energy r
      contDiffOn_support := hsupport_contDiff
      support_le := hsupport_le
      support_eq := hsupport_eq
      secondDeriv_nonneg := hsupport_second_nonneg }
  refine ⟨S, hS, C, ?_⟩
  change deriv (fun r : ℝ => r ^ 2 - L * energy r) r₀ = _
  rw [hsupport_deriv]
  simp only [sub_self]
  rw [hE0]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
    [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem exists_squaredDistanceLowerSupport_of_zero
    (g : SmoothRiemannianMetric I M) (p : M) (β : ℝ → M)
    (J : Set ℝ) (r₀ : ℝ) (hJ : r₀ ∈ interior J)
    (hzero : riemannianDistance (I := I) g p (β r₀) = 0)
    (hlocal : ∀ᶠ r in 𝓝 r₀,
      riemannianDistance (I := I) g p (β r) ≤ |r - r₀|) :
    ∃ S : LowerSupportAt
        (squaredRiemannianDistanceDefect (I := I) g p β) J r₀,
      S.supportDeriv r₀ = 2 * r₀ ∧ S.supportSecondDeriv = 0 ∧
        ∃ C : C2LowerSupportAt
            (squaredRiemannianDistanceDefect (I := I) g p β) J r₀,
          deriv C.support r₀ = 2 * r₀ ∧
            deriv (deriv C.support) r₀ = 0 := by
  have hJnhds : J ∈ 𝓝 r₀ := mem_interior_iff_mem_nhds.mp hJ
  let U : Set ℝ :=
    {r | riemannianDistance (I := I) g p (β r) ≤ |r - r₀|} ∩ J
  have hU : U ∈ 𝓝 r₀ := inter_mem hlocal hJnhds
  have hUJ : U ⊆ J := inter_subset_right
  let S := lowerSupportAtSqSubSqOfZero hU hUJ
    (fun r _hr ↦ ENNReal.toReal_nonneg)
    (fun _r hr ↦ hr.1) hzero
  obtain ⟨left, right, hcenter, hinterval⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp hU
  let C : C2LowerSupportAt
      (squaredRiemannianDistanceDefect (I := I) g p β) J r₀ :=
    { left := left
      right := right
      center_mem := hcenter
      interval_subset := fun r hr ↦ hUJ (hinterval hr)
      support := fun r ↦ 2 * r₀ * r - r₀ ^ 2
      contDiffOn_support :=
        ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn
      support_le := by
        intro r hr
        unfold squaredRiemannianDistanceDefect
        have hdistNonneg :
            0 ≤ riemannianDistance (I := I) g p (β r) := ENNReal.toReal_nonneg
        have hdistLe := (hinterval hr).1
        have hsq : riemannianDistance (I := I) g p (β r) ^ 2 ≤
            |r - r₀| ^ 2 :=
          (sq_le_sq₀ hdistNonneg (abs_nonneg _)).2 hdistLe
        rw [sq_abs] at hsq
        nlinarith
      support_eq := by
        unfold squaredRiemannianDistanceDefect
        rw [hzero]
        ring
      secondDeriv_nonneg := by
        simp }
  exact ⟨S, by simp [S, lowerSupportAtSqSubSqOfZero],
    by simp [S, lowerSupportAtSqSubSqOfZero], C, by simp [C], by simp [C]⟩

end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/SquaredDistanceSupport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/SquaredDistanceDefectConvexity.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ENNReal Manifold ContDiff Topology

namespace DifferentialGeometry.Toponogov

open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [BoundarylessManifold I M]

structure UnitSpeedGeodesicOn (g : SmoothRiemannianMetric I M)
    (beta : ℝ → M) (J : Set ℝ) : Prop where
  continuousOn : ContinuousOn beta J
  smoothOn_interior : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ beta (interior J)
  geodesicAt_shift : ∀ r ∈ J,
    IsGeodesicAt (I := I) g (fun s : ℝ ↦ beta (r + s)) 0
  unitSpeed : ∀ r ∈ J,
    g.inner (beta r)
      (mfderiv 𝓘(ℝ, ℝ) I beta r (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I beta r (1 : ℝ)) = 1

omit [FiniteDimensional ℝ E] [CompleteSpace E]
    [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
theorem mfderiv_shift_zero_apply_one
    {beta : ℝ → M} {r : ℝ}
    (hbeta : MDifferentiableAt 𝓘(ℝ, ℝ) I beta r) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ beta (r + s)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) I beta r (1 : ℝ) := by
  have hshift : HasDerivAt ((fun _ : ℝ ↦ r) + id) 1 0 :=
    by simpa only [zero_add] using
      (hasDerivAt_const (x := 0) r).add (hasDerivAt_id 0)
  have hbetaZero : MDifferentiableAt 𝓘(ℝ, ℝ) I beta (r + 0) := by
    simpa only [add_zero] using hbeta
  have hcomp := hbetaZero.hasMFDerivAt.comp 0 hshift.hasFDerivAt.hasMFDerivAt
  have happly := congrArg (fun D ↦ D (1 : ℝ)) hcomp.mfderiv
  change mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ beta (r + s)) 0 (1 : ℝ) =
    mfderiv 𝓘(ℝ, ℝ) I beta (r + 0)
      ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) 1) at happly
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at happly
  rw [add_zero] at happly
  exact happly

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
theorem riemannianDistance_le_sub_of_unitSpeed
    (g : SmoothRiemannianMetric I M) {beta : ℝ → M} {J : Set ℝ}
    (hJ : Convex ℝ J) (hbeta : UnitSpeedGeodesicOn (I := I) g beta J)
    {s t : ℝ} (hs : s ∈ interior J) (ht : t ∈ interior J) (hst : s ≤ t) :
    riemannianDistance (I := I) g (beta s) (beta t) ≤ t - s := by
  have hInteriorConvex : Convex ℝ (interior J) := hJ.interior
  have hIcc : Icc s t ⊆ interior J := hInteriorConvex.ordConnected.out hs ht
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 beta (Icc s t) :=
    (hbeta.smoothOn_interior.mono hIcc).of_le (by norm_num)
  let speedSq : ℝ → ℝ := fun u ↦
    g.inner (beta u)
      (mfderiv 𝓘(ℝ, ℝ) I beta u (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I beta u (1 : ℝ))
  have hspeed : Set.EqOn speedSq (fun _ : ℝ ↦ 1) (Icc s t) := by
    intro u hu
    exact hbeta.unitSpeed u (interior_subset (hIcc hu))
  have hspeedIntegrable : IntegrableOn speedSq (Icc s t) := by
    rw [integrableOn_congr_fun hspeed measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  have henergy : curveEnergy (I := I) g beta s t = t - s := by
    unfold curveEnergy
    calc
      ∫ u in s..t, speedSq u = ∫ _u in s..t, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hst] at hu
        exact hspeed hu
      _ = t - s := by simp
  have hsq := riemannianEDistOf_toReal_sq_le_curveEnergy
    (I := I) g hst hsmooth hspeedIntegrable
  rw [henergy] at hsq
  change riemannianDistance (I := I) g (beta s) (beta t) ^ 2 ≤
    (t - s) * (t - s) at hsq
  have hdistNonneg : 0 ≤ riemannianDistance (I := I) g (beta s) (beta t) :=
    ENNReal.toReal_nonneg
  have hsubNonneg : 0 ≤ t - s := sub_nonneg.mpr hst
  exact (sq_le_sq₀ hdistNonneg hsubNonneg).mp (by simpa [pow_two] using hsq)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [CompleteSpace E]
    [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
private theorem riemannianDistance_comm
    (g : SmoothRiemannianMetric I M) (x y : M) :
    riemannianDistance (I := I) g x y =
      riemannianDistance (I := I) g y x := by
  unfold riemannianDistance
  let : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
    ⟨g.toRiemannianMetric⟩
  change (Manifold.riemannianEDist I x y).toReal =
    (Manifold.riemannianEDist I y x).toReal
  rw [Manifold.riemannianEDist_comm]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
private theorem continuousOn_riemannianDistance_comp
    (g : SmoothRiemannianMetric I M) (p : M) {beta : ℝ → M} {J : Set ℝ}
    (hbeta : ContinuousOn beta J)
    (hfinite : ∀ r ∈ J, riemannianEDistOf (I := I) g p (beta r) ≠ ⊤) :
    ContinuousOn (fun r : ℝ ↦ riemannianDistance (I := I) g p (beta r)) J := by
  have hed : Continuous (fun q : M ↦ riemannianEDistOf (I := I) g p q) := by
    simpa only [riemannianEDistOf] using
      (continuous_riemannianEDist (I := I) g p)
  intro r hr
  unfold riemannianDistance
  have hcomp : ContinuousWithinAt
      ((fun q : M ↦ riemannianEDistOf (I := I) g p q) ∘ beta) J r :=
    hed.continuousAt.comp_continuousWithinAt (hbeta r hr)
  have hout := (ENNReal.continuousAt_toReal (hfinite r hr)).tendsto.comp hcomp
  change Tendsto (fun r : ℝ ↦ (riemannianEDistOf (I := I) g p (beta r)).toReal)
    (nhdsWithin r J) (nhds (riemannianEDistOf (I := I) g p (beta r)).toReal)
  simpa only [Function.comp_def] using hout

omit [T2Space (TangentBundle I M)] in
theorem squaredDistanceDefect_convexOn_of_realizedConnectors
    (g : SmoothRiemannianMetric I M)
    (hsec : HasNonnegativeSectionalCurvature (I := I) g)
    (p : M) (beta : ℝ → M) (J : Set ℝ)
    (hJ : Convex ℝ J)
    (hbeta : UnitSpeedGeodesicOn (I := I) g beta J)
    (hconnectors : RealizedConnectors (I := I) g p beta J) :
    ConvexOn ℝ J (squaredRiemannianDistanceDefect (I := I) g p beta) := by
  have hfinite : ∀ r ∈ J,
      riemannianEDistOf (I := I) g p (beta r) ≠ ⊤ := by
    intro r hr
    obtain ⟨c⟩ := hconnectors r hr
    rw [c.realizes]
    exact ENNReal.ofReal_ne_top
  have hdistContinuous : ContinuousOn
      (fun r : ℝ ↦ riemannianDistance (I := I) g p (beta r)) J :=
    continuousOn_riemannianDistance_comp (I := I) g p hbeta.continuousOn hfinite
  have hdefectContinuous : ContinuousOn
      (squaredRiemannianDistanceDefect (I := I) g p beta) J := by
    exact (continuousOn_id.pow 2).sub (hdistContinuous.pow 2)
  apply convexOn_of_lowerSupport hJ hdefectContinuous
  intro r₀ hr₀
  apply Classical.choice
  let c := Classical.choice (hconnectors r₀ (interior_subset hr₀))
  rcases eq_or_lt_of_le c.length_nonneg with hzero | hpositive
  · have hp : p = beta r₀ := by
      calc
        p = c.curve 0 := c.source.symm
        _ = c.curve c.length := by rw [hzero]
        _ = beta r₀ := c.target
    have hdistZero : riemannianDistance (I := I) g p (beta r₀) = 0 := by
      rw [hp]
      unfold riemannianDistance
      rw [riemannianEDistOf_self, ENNReal.toReal_zero]
    have hlocal : ∀ᶠ r in 𝓝 r₀,
        riemannianDistance (I := I) g p (beta r) ≤ |r - r₀| := by
      filter_upwards [isOpen_interior.mem_nhds hr₀] with r hr
      rw [hp]
      rcases le_total r₀ r with hle | hle
      · simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using
          riemannianDistance_le_sub_of_unitSpeed
            (I := I) g hJ hbeta hr₀ hr hle
      · rw [riemannianDistance_comm (I := I)]
        simpa [abs_of_nonpos (sub_nonpos.mpr hle)] using
          riemannianDistance_le_sub_of_unitSpeed
            (I := I) g hJ hbeta hr hr₀ hle
    obtain ⟨S, _hfirst, _hsecond⟩ :=
      exists_squaredDistanceLowerSupport_of_zero
        (I := I) g p beta J r₀ hr₀ hdistZero hlocal
    exact ⟨S⟩
  · let gamma := Classical.choice c.exists_smoothGeodesicRepresentative
    have hdist : riemannianDistance (I := I) g p (beta r₀) = c.length := by
      unfold riemannianDistance
      rw [c.realizes, ENNReal.toReal_ofReal c.length_nonneg]
    have hbetaDiff : MDifferentiableAt 𝓘(ℝ, ℝ) I beta r₀ :=
      ((hbeta.smoothOn_interior r₀ hr₀).mdifferentiableWithinAt
        (by norm_num)).mdifferentiableAt (isOpen_interior.mem_nhds hr₀)
    have htarget : gamma.curve c.length = beta r₀ :=
      gamma.toSmoothRepresentative.target
    let v : TangentSpace I (gamma.curve c.length) :=
      (mfderiv 𝓘(ℝ, ℝ) I beta r₀ (1 : ℝ) : E)
    have hv : g.inner (gamma.curve c.length) v v = 1 := by
      rw [htarget]
      exact hbeta.unitSpeed r₀ (interior_subset hr₀)
    have hvel :
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ beta (r₀ + s)) 0 (1 : ℝ) : E) = v := by
      simpa only [v] using mfderiv_shift_zero_apply_one hbetaDiff
    obtain ⟨S, _hfirst⟩ := exists_squaredDistanceLowerSupport_of_positive
      (I := I) g hsec p beta gamma.curve J r₀ c.length hr₀ hpositive
        gamma.smooth gamma.geodesicOn (gamma.unitSpeed_Icc hpositive)
        gamma.toSmoothRepresentative.source gamma.toSmoothRepresentative.target
        hdist v hv (hbeta.geodesicAt_shift r₀ (interior_subset hr₀)) hvel
    exact ⟨S⟩

theorem squaredDistanceDefect_convexOn_of_complete
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsec : HasNonnegativeSectionalCurvature (I := I) g)
    (p : M) (beta : ℝ → M) (J : Set ℝ)
    (hJ : Convex ℝ J)
    (hbeta : UnitSpeedGeodesicOn (I := I) g beta J) :
    ConvexOn ℝ J (squaredRiemannianDistanceDefect (I := I) g p beta) := by
  exact squaredDistanceDefect_convexOn_of_realizedConnectors
    (I := I) g hsec p beta J hJ hbeta
      (realizedConnectors_of_complete (I := I) g hcomplete p beta J)

end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/SquaredDistanceDefectConvexity.lean ======
