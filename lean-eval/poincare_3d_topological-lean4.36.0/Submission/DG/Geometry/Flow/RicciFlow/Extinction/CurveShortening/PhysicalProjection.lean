-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/CurveProjection.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/PhysicalProjection.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Submission.DG.Analysis.Calculus.Displacement
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.PhysicalCoordinates

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/CurveProjection.lean ======
section


open Set MeasureTheory
open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem inner_ge_one_sub_of_tangent_variation {T : ℝ → E} {a b x₀ ε : ℝ}
    (hx₀ : x₀ ∈ Icc a b) (hT : ContinuousOn T (Icc a b))
    (hdT : DifferentiableOn ℝ T (Ioo a b))
    (hi : IntervalIntegrable (fun s => ‖deriv T s‖) volume a b)
    (hvar : (∫ s in a..b, ‖deriv T s‖) ≤ ε) (hunit : ‖T x₀‖ = 1)
    {s : ℝ} (hs : s ∈ Icc a b) : 1 - ε ≤ ⟪T s, T x₀⟫_ℝ := by
  have hn := (norm_sub_le_integral_norm_deriv_of_mem_Icc hT hdT hi hs hx₀).trans hvar
  have hc := real_inner_le_norm (T x₀ - T s) (T x₀)
  rw [inner_sub_left, real_inner_self_eq_norm_sq, hunit, norm_sub_rev] at hc
  nlinarith only [hn, hc]

theorem mul_sub_le_inner_sub_of_tangent_variation {γ T : ℝ → E} {v : ℝ → ℝ}
    {a b x₀ C ε : ℝ} (hx₀ : x₀ ∈ Icc a b) (hC : 0 ≤ C) (hε : ε ≤ 1)
    (hγ : ContinuousOn γ (Icc a b))
    (hdγ : ∀ s ∈ Ioo a b, HasDerivAt γ (v s • T s) s)
    (hv : ∀ s ∈ Ioo a b, C ≤ v s)
    (hT : ContinuousOn T (Icc a b)) (hdT : DifferentiableOn ℝ T (Ioo a b))
    (hi : IntervalIntegrable (fun s => ‖deriv T s‖) volume a b)
    (hvar : (∫ s in a..b, ‖deriv T s‖) ≤ ε) (hunit : ‖T x₀‖ = 1)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    C * (1 - ε) * (y - x) ≤ ⟪γ y - γ x, T x₀⟫_ℝ := by
  let p := fun s => ⟪γ s, T x₀⟫_ℝ
  have hp : ContinuousOn p (Icc a b) := hγ.inner continuousOn_const
  have hdir (s : ℝ) (hs : s ∈ Icc a b) : 1 - ε ≤ ⟪T s, T x₀⟫_ℝ :=
    inner_ge_one_sub_of_tangent_variation hx₀ hT hdT hi hvar hunit hs
  have hder (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt p (v s * ⟪T s, T x₀⟫_ℝ) s := by
    simpa only [real_inner_smul_left, inner_zero_right, zero_add] using
      (hdγ s hs).inner ℝ (hasDerivAt_const s (T x₀))
  have hlow (s : ℝ) (hs : s ∈ interior (Icc a b)) : C * (1 - ε) ≤ deriv p s := by
    rw [interior_Icc] at hs
    rw [(hder s hs).deriv]
    exact mul_le_mul (hv s hs) (hdir s (Ioo_subset_Icc_self hs)) (sub_nonneg.mpr hε)
      (hC.trans (hv s hs))
  have h := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hp
    (fun s hs => (hder s (by simpa only [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
    hlow x hx y hy hxy
  simpa only [p, inner_sub_left] using h

theorem mul_integral_le_inner_sub_of_tangent_variation {γ T : ℝ → E} {v : ℝ → ℝ}
    {a b x₀ ε : ℝ} (hx₀ : x₀ ∈ Icc a b)
    (hγ : ContinuousOn γ (Icc a b))
    (hdγ : ∀ s ∈ Ioo a b, HasDerivAt γ (v s • T s) s)
    (hv : ∀ s ∈ Ioo a b, 0 ≤ v s)
    (hvi : IntervalIntegrable v volume a b)
    (hT : ContinuousOn T (Icc a b)) (hdT : DifferentiableOn ℝ T (Ioo a b))
    (hi : IntervalIntegrable (fun s => ‖deriv T s‖) volume a b)
    (hvar : (∫ s in a..b, ‖deriv T s‖) ≤ ε) (hunit : ‖T x₀‖ = 1)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    (1 - ε) * (∫ s in x..y, v s) ≤ ⟪γ y - γ x, T x₀⟫_ℝ := by
  let p := fun s => ⟪γ s, T x₀⟫_ℝ
  have hp : ContinuousOn p (Icc a b) := hγ.inner continuousOn_const
  have hdir (s : ℝ) (hs : s ∈ Icc a b) : 1 - ε ≤ ⟪T s, T x₀⟫_ℝ :=
    inner_ge_one_sub_of_tangent_variation hx₀ hT hdT hi hvar hunit hs
  have hder (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt p (v s * ⟪T s, T x₀⟫_ℝ) s := by
    simpa only [real_inner_smul_left, inner_zero_right, zero_add] using
      (hdγ s hs).inner ℝ (hasDerivAt_const s (T x₀))
  have hint : IntervalIntegrable (fun s => (1 - ε) * v s) volume x y := by
    apply (hvi.const_mul (1 - ε)).mono_set
    rw [uIcc_of_le hxy, uIcc_of_le (hx.1.trans hx.2)]
    exact Icc_subset_Icc hx.1 hy.2
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hxy
    (hp.mono (Icc_subset_Icc hx.1 hy.2))
    (fun s hs => (hder s (Ioo_subset_Ioo hx.1 hy.2 hs)).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mp hint)
    (fun s hs => by
      have hsab := Ioo_subset_Ioo hx.1 hy.2 hs
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (hdir s (Ioo_subset_Icc_self hsab)) (hv s hsab))
  simpa only [p, intervalIntegral.integral_const_mul, inner_sub_left] using h

theorem strictMonoOn_inner_of_tangent_variation {γ T : ℝ → E} {v : ℝ → ℝ}
    {a b x₀ ε : ℝ} (hx₀ : x₀ ∈ Icc a b) (hε : ε < 1)
    (hγ : ContinuousOn γ (Icc a b))
    (hdγ : ∀ s ∈ Ioo a b, HasDerivAt γ (v s • T s) s)
    (hv : ∀ s ∈ Ioo a b, 0 < v s)
    (hT : ContinuousOn T (Icc a b)) (hdT : DifferentiableOn ℝ T (Ioo a b))
    (hi : IntervalIntegrable (fun s => ‖deriv T s‖) volume a b)
    (hvar : (∫ s in a..b, ‖deriv T s‖) ≤ ε) (hunit : ‖T x₀‖ = 1) :
    StrictMonoOn (fun s => ⟪γ s, T x₀⟫_ℝ) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) (hγ.inner continuousOn_const)
  intro s hs
  rw [interior_Icc] at hs
  have hder : HasDerivAt (fun s => ⟪γ s, T x₀⟫_ℝ) (v s * ⟪T s, T x₀⟫_ℝ) s := by
    simpa only [real_inner_smul_left, inner_zero_right, zero_add] using
      (hdγ s hs).inner ℝ (hasDerivAt_const s (T x₀))
  rw [hder.deriv]
  exact mul_pos (hv s hs) ((sub_pos.mpr hε).trans_le
    (inner_ge_one_sub_of_tangent_variation hx₀ hT hdT hi hvar hunit (Ioo_subset_Icc_self hs)))

theorem exists_unique_inner_projection_of_tangent_variation {γ T : ℝ → E} {v : ℝ → ℝ}
    {a b x₀ C ε : ℝ} (hx₀ : x₀ ∈ Icc a b) (hC : 0 < C) (hε : ε < 1)
    (hγ : ContinuousOn γ (Icc a b))
    (hdγ : ∀ s ∈ Ioo a b, HasDerivAt γ (v s • T s) s)
    (hv : ∀ s ∈ Ioo a b, C ≤ v s)
    (hT : ContinuousOn T (Icc a b)) (hdT : DifferentiableOn ℝ T (Ioo a b))
    (hi : IntervalIntegrable (fun s => ‖deriv T s‖) volume a b)
    (hvar : (∫ s in a..b, ‖deriv T s‖) ≤ ε) (hunit : ‖T x₀‖ = 1)
    {z : ℝ} (hz : z ∈ Ioo (-C * (1 - ε) * (x₀ - a)) (C * (1 - ε) * (b - x₀))) :
    ∃! s, s ∈ Ioo a b ∧ ⟪γ s - γ x₀, T x₀⟫_ℝ = z := by
  let p := fun s => ⟪γ s - γ x₀, T x₀⟫_ℝ
  have hab := hx₀.1.trans hx₀.2
  have hleft := mul_sub_le_inner_sub_of_tangent_variation hx₀ hC.le hε.le hγ hdγ hv hT hdT hi
    hvar hunit ⟨le_rfl, hab⟩ hx₀ hx₀.1
  have hright := mul_sub_le_inner_sub_of_tangent_variation hx₀ hC.le hε.le hγ hdγ hv hT hdT hi
    hvar hunit hx₀ ⟨hab, le_rfl⟩ hx₀.2
  have hp : ContinuousOn p (Icc a b) := (hγ.sub continuousOn_const).inner continuousOn_const
  have hmem : z ∈ Ioo (p a) (p b) := by
    dsimp only [p]
    simp only [mem_Ioo, inner_sub_left] at hleft hright ⊢
    constructor <;> linarith only [hleft, hright, hz.1, hz.2]
  obtain ⟨s, hs, hsz⟩ := intermediate_value_Ioo hab hp hmem
  have hmono := strictMonoOn_inner_of_tangent_variation hx₀ hε hγ hdγ
    (fun s hs => hC.trans_le (hv s hs)) hT hdT hi hvar hunit
  refine ⟨s, ⟨hs, hsz⟩, ?_⟩
  intro w hw
  apply hmono.injOn (Ioo_subset_Icc_self hw.1) (Ioo_subset_Icc_self hs)
  have heq := hw.2.trans hsz.symm
  simp only [p, inner_sub_left] at heq
  linarith only [heq]

theorem exists_unique_inner_projection_of_tangent_variation_of_integrable_speed {γ T : ℝ → E} {v : ℝ → ℝ}
    {a b x₀ ε : ℝ} (hx₀ : x₀ ∈ Icc a b) (hε : ε < 1)
    (hγ : ContinuousOn γ (Icc a b))
    (hdγ : ∀ s ∈ Ioo a b, HasDerivAt γ (v s • T s) s)
    (hv : ∀ s ∈ Ioo a b, 0 < v s)
    (hvi : IntervalIntegrable v volume a b)
    (hT : ContinuousOn T (Icc a b)) (hdT : DifferentiableOn ℝ T (Ioo a b))
    (hi : IntervalIntegrable (fun s => ‖deriv T s‖) volume a b)
    (hvar : (∫ s in a..b, ‖deriv T s‖) ≤ ε) (hunit : ‖T x₀‖ = 1)
    {z : ℝ} (hz : z ∈ Ioo (-(1 - ε) * (∫ s in a..x₀, v s))
      ((1 - ε) * (∫ s in x₀..b, v s))) :
    ∃! s, s ∈ Ioo a b ∧ ⟪γ s - γ x₀, T x₀⟫_ℝ = z := by
  let p := fun s => ⟪γ s - γ x₀, T x₀⟫_ℝ
  have hab := hx₀.1.trans hx₀.2
  have hleft := mul_integral_le_inner_sub_of_tangent_variation hx₀ hγ hdγ
    (fun s hs => (hv s hs).le) hvi hT hdT hi
    hvar hunit ⟨le_rfl, hab⟩ hx₀ hx₀.1
  have hright := mul_integral_le_inner_sub_of_tangent_variation hx₀ hγ hdγ
    (fun s hs => (hv s hs).le) hvi hT hdT hi
    hvar hunit hx₀ ⟨hab, le_rfl⟩ hx₀.2
  have hp : ContinuousOn p (Icc a b) := (hγ.sub continuousOn_const).inner continuousOn_const
  have hmem : z ∈ Ioo (p a) (p b) := by
    dsimp only [p]
    simp only [mem_Ioo, inner_sub_left] at hleft hright ⊢
    constructor <;> linarith only [hleft, hright, hz.1, hz.2]
  obtain ⟨s, hs, hsz⟩ := intermediate_value_Ioo hab hp hmem
  have hmono := strictMonoOn_inner_of_tangent_variation hx₀ hε hγ hdγ hv hT hdT hi hvar hunit
  refine ⟨s, ⟨hs, hsz⟩, ?_⟩
  intro w hw
  apply hmono.injOn (Ioo_subset_Icc_self hw.1) (Ioo_subset_Icc_self hs)
  have heq := hw.2.trans hsz.symm
  simp only [p, inner_sub_left] at heq
  linarith only [heq]


end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Calculus/CurveProjection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/PhysicalProjection.lean ======
section


noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem exists_physical_chart_projection_of_small_arcTotalCurvature (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (A : (E × ℝ) →L[ℝ] F) (β : M × ℝ)
    {p q x₀ C K : ℝ} (hx₀ : x₀ ∈ Icc p q) (hC : 0 < C) (hK : 0 ≤ K) :
    let γ := fun x => c.physicalLift lambda x t
    let G := coverProductMetric (g t) 1 zero_lt_one
    let W := fun x => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ x))
    (∀ x ∈ Icc p q, γ x ∈ (chartAt (ModelProd H ℝ) β).source) →
    (∀ x ∈ Icc p q, ∀ V : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ x),
      Real.sqrt (G.inner (γ x) V V) ≤ C *
        ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
          ℝ (γ x) V)‖) →
    (∀ x ∈ Icc p q, ∀ V : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ x),
      ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
        ℝ (γ x) V)‖ ≤ C * Real.sqrt (G.inner (γ x) V V)) →
    (∀ x ∈ Icc p q, ∀ u v : E × ℝ,
      ‖A (chartChristoffelContraction G β u v (chartCurve (I := I.prod 𝓘(ℝ, ℝ)) β γ x))‖ ≤
        K * ‖A u‖ * ‖A v‖) →
    C ^ 2 * c.arcTotalCurvature g lambda p q t + K * C * c.arcLength g lambda p q t ≤ 1 / 2 →
    ∃ L : F →L[ℝ] ℝ, ‖L‖ = 1 ∧ ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, x ≤ y →
      c.arcLength g lambda x y t / (2 * C) ≤ L (W y - W x) := by
  dsimp only
  intro hβ hlower hupper hΓ hsmall
  let γ := fun x => c.physicalLift lambda x t
  let V := fun x => c.physicalField lambda (c.unitTangent g lambda) x t
  let W := fun x => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ x))
  let Z := fun x => A (chartRepAtBase β γ V x)
  let T := fun x => NormedSpace.normalize (Z x)
  let v := fun x => c.speed g lambda x t * ‖Z x‖
  have hpq : p ≤ q := hx₀.1.trans hx₀.2
  have hV := c.physical_unitTangent_contMDiff g lambda hlambda hc hi t ht
  have hZ (x : ℝ) (hx : x ∈ Icc p q) : ContDiffAt ℝ 1 Z x :=
    A.contDiff.contDiffAt.comp x (contDiffAt_chartRepAtBase β ((hV x).of_le (by simp)) (hβ x hx))
  have hlow (x : ℝ) (hx : x ∈ Icc p q) : 1 ≤ C * ‖Z x‖ := by
    have h := hlower x hx (V x)
    rw [c.physical_unitTangent_inner_self g lambda hlambda hc hi t ht x,
      Real.sqrt_one] at h
    exact h
  have hZne (x : ℝ) (hx : x ∈ Icc p q) : Z x ≠ 0 := by
    intro hz
    have h := hlow x hx
    rw [hz, norm_zero, mul_zero] at h
    linarith
  have hT (x : ℝ) (hx : x ∈ Icc p q) : ContDiffAt ℝ 1 T x :=
    ((hZ x hx).norm ℝ (hZne x hx)).inv (norm_ne_zero_iff.mpr (hZne x hx)) |>.smul (hZ x hx)
  have hW (x : ℝ) (hx : x ∈ Icc p q) : ContDiffAt ℝ ∞ W x := by
    apply contDiffWithinAt_univ.mp
    exact (c.contDiffWithinAt_physical_chart lambda hc A β x t ht (hβ x hx)).comp
      (f := fun y : ℝ => (y, t)) x (contDiffWithinAt_id.prodMk contDiffWithinAt_const)
      (fun y _ => ⟨mem_univ y, ht⟩)
  have hdW (x : ℝ) (hx : x ∈ Ioo p q) : HasDerivAt W (v x • T x) x := by
    have hs := c.speed_pos_of_immersedOn g lambda hlambda hi x t ht
    have hd := c.physical_chart_arclength_derivative g lambda hlambda hc A β x t ht
      (hβ x (Ioo_subset_Icc_self hx))
    have heq : deriv W x = v x • T x := by
      calc
        deriv W x = c.speed g lambda x t • ((c.speed g lambda x t)⁻¹ • deriv W x) := by
          rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
        _ = c.speed g lambda x t • Z x := congrArg (fun z => c.speed g lambda x t • z) hd
        _ = v x • T x := by rw [show v x = c.speed g lambda x t * ‖Z x‖ from rfl,
          mul_smul, show T x = NormedSpace.normalize (Z x) from rfl, NormedSpace.norm_smul_normalize]
    exact heq ▸ ((hW x (Ioo_subset_Icc_self hx)).differentiableAt (by simp)).hasDerivAt
  have hsp := (c.speed_contDiff_of_immersedOn g lambda hlambda hc hi t ht).continuous
  have hvcont : ContinuousOn v (Icc p q) :=
    hsp.continuousOn.mul (fun x hx => (hZ x hx).continuousAt.norm.continuousWithinAt)
  have hvi : IntervalIntegrable v volume p q := hvcont.intervalIntegrable_of_Icc hpq
  have hti : IntervalIntegrable (fun x => ‖deriv T x‖) volume p q := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hpq]
    intro x hx
    exact (((hT x hx).derivWithin (m := 0) (by norm_num)).continuousAt.norm).continuousWithinAt
  have hvar : (∫ x in p..q, ‖deriv T x‖) ≤ 1 / 2 :=
    (c.integral_norm_deriv_normalize_physical_unitTangent_le g lambda hlambda hc hi t ht
      A β hpq hC hK hβ hlower hupper hΓ).trans hsmall
  have hunit : ‖T x₀‖ = 1 := NormedSpace.norm_normalize (hZne x₀ hx₀)
  refine ⟨innerSL ℝ (T x₀), by rw [innerSL_apply_norm, hunit], ?_⟩
  intro x hx y hy hxy
  have hproj := mul_integral_le_inner_sub_of_tangent_variation hx₀
    (fun z hz => (hW z hz).continuousAt.continuousWithinAt) hdW
    (fun z _ => mul_nonneg (c.speed_nonneg g lambda z t) (norm_nonneg _)) hvi
    (fun z hz => (hT z hz).continuousAt.continuousWithinAt)
    (fun z hz => ((hT z (Ioo_subset_Icc_self hz)).differentiableAt (by norm_num)).differentiableWithinAt)
    hti hvar hunit hx hy hxy
  have hsub : Icc x y ⊆ Icc p q := Icc_subset_Icc hx.1 hy.2
  have hvi' : IntervalIntegrable v volume x y := by
    apply hvi.mono_set
    rw [uIcc_of_le hxy, uIcc_of_le hpq]
    exact hsub
  have hlen : c.arcLength g lambda x y t ≤ C * (∫ z in x..y, v z) := by
    have h := intervalIntegral.integral_mono_on hxy (hsp.intervalIntegrable x y) (hvi'.const_mul C)
      (fun z hz => by
        have hl := mul_le_mul_of_nonneg_left (hlow z (hsub hz)) (c.speed_nonneg g lambda z t)
        simpa only [mul_one, v, mul_left_comm] using hl)
    exact h.trans_eq (intervalIntegral.integral_const_mul _ _)
  change _ ≤ ⟪T x₀, W y - W x⟫_ℝ
  rw [real_inner_comm]
  apply le_trans ((div_le_iff₀ (by positivity : 0 < 2 * C)).mpr ?_) hproj
  nlinarith only [hlen]

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/PhysicalProjection.lean ======
