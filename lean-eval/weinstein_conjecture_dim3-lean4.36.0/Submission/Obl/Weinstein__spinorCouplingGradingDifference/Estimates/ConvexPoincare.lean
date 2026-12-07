-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/ConvexPoincare.lean.
import Submission.Lib.RadialGauge

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.ConvexPoincare

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Interval ENNReal

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The first half of the chord from x to y, parametrized on the unit interval. -/
private def path (x y : X) (t : ℝ) : X := (t/2) • (y-x) + x

private theorem path_affine (x y : X) (t : ℝ) :
    path x y t = (1-t/2) • x + (t/2) • y := by
  simp only [path,smul_sub,sub_smul,one_smul]
  abel

private theorem path_reverse (x y : X) : path x y 1 = path y x 1 := by
  simp only [path_affine]
  rw [show (1 - 1/(2:ℝ)) = 1/2 by norm_num, add_comm]

private theorem path_mem {K : Set X} (hK : Convex ℝ K) {x y : X} (hx : x ∈ K) (hy : y ∈ K)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : path x y t ∈ K :=
  hK.lineMap_mem hx hy (show t/2 ∈ Icc (0:ℝ) 1 from ⟨by linarith [ht.1],by linarith [ht.2]⟩)

private abbrev unitMeasure := (volume : Measure ℝ).restrict (Icc 0 1)

local instance : IsProbabilityMeasure unitMeasure := ⟨by simp [unitMeasure,Real.volume_Icc]⟩

private theorem path_difference (f : X → ℝ) (hf : ContDiff ℝ 1 f) (x y : X) {R : ℝ}
    (hd : ‖y-x‖ ≤ R) :
    (f (path x y 1) - f x)^2 ≤ R^2 * ∫ t, ‖fderiv ℝ f (path x y t)‖^2 ∂unitMeasure := by
  let v : X := (1/2:ℝ) • (y-x)
  let d (t : ℝ) := fderiv ℝ f (path x y t) v
  have hc : Continuous (path x y) := by change Continuous (fun t : ℝ => (t/2) • (y-x) + x); fun_prop
  have hdF := hf.continuous_fderiv (by norm_num)
  have hcd : Continuous d := (hdF.comp hc).clm_apply continuous_const
  have he : (∫ t, d t ∂unitMeasure) = f (path x y 1) - f x := by
    have hD (t : ℝ) : HasDerivAt (fun s => f (path x y s)) (d t) t :=
      (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id t).div_const 2).smul_const (y-x) |>.add_const x)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hcd.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at h
    simpa [path] using h
  have hJ := (Even.convexOn_pow (𝕜 := ℝ) (show Even 2 by decide)).map_integral_le
    (μ := unitMeasure) (f := d) (continuous_id.pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ => trivial)
    (hcd.continuousOn.integrableOn_compact isCompact_Icc)
    ((hcd.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have hv : ‖v‖ ≤ R := by
    rw [show ‖v‖ = |(1/2:ℝ)| * ‖y-x‖ from norm_smul _ _]
    rw [abs_of_nonneg (by norm_num)]
    linarith [norm_nonneg (y-x)]
  rw [← he,← integral_const_mul]
  apply hJ.trans
  apply integral_mono ((hcd.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    ((continuous_const.mul (((hdF.comp hc).norm).pow 2)).continuousOn.integrableOn_compact isCompact_Icc)
  intro t
  change (d t)^2 ≤ R^2 * ‖fderiv ℝ f (path x y t)‖^2
  have hle : ‖d t‖ ≤ R * ‖fderiv ℝ f (path x y t)‖ :=
    ((fderiv ℝ f (path x y t)).le_opNorm v).trans
      (by rw [mul_comm R]; exact mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  simpa only [Real.norm_eq_abs,sq_abs,mul_pow] using
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hv) (norm_nonneg _))).mpr hle

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

private theorem density_along (μ : Measure X) [μ.IsAddHaarMeasure] (hdim : Module.finrank ℝ X = 3)
    {K : Set X} (hK : IsCompact K) (hc : Convex ℝ K) (F : X → ℝ) (hF : Continuous F)
    (hn : ∀ x, 0 ≤ F x) {y : X} (hy : y ∈ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x in K, F (path x y t) ∂μ) ≤ 8 * ∫ x in K, F x ∂μ := by
  classical
  let φ := K.indicator F
  let G (x : X) := φ (x + (t/2) • y)
  let z := 1-t/2
  have hz : 1/2 ≤ z := by dsimp [z]; linarith [ht.2]
  have hz₀ : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hi : Integrable φ μ := (hF.continuousOn.integrableOn_compact hK).integrable_indicator hK.measurableSet
  have hG : Integrable G μ := (measurePreserving_add_right μ ((t/2) • y)).integrable_comp_of_integrable hi
  have hval {x : X} (hx : x ∈ K) : F (path x y t) = G (z • x) := by
    have he := path_affine x y t
    change F (path x y t) = K.indicator F (z • x + (t/2) • y)
    rw [← he,indicator_of_mem (path_mem hc hx hy ht)]
  have hnon (x : X) : 0 ≤ G (z • x) := indicator_nonneg (fun p _ => hn p) _
  calc
    _ = ∫ x in K, G (z • x) ∂μ := setIntegral_congr_fun hK.measurableSet fun _ hx => hval hx
    _ ≤ ∫ x, G (z • x) ∂μ := setIntegral_le_integral (hG.comp_smul hz₀.ne') (ae_of_all _ hnon)
    _ = (z^3)⁻¹ * ∫ x in K, F x ∂μ := by
      rw [Measure.integral_comp_smul_of_nonneg μ G z (hR := hz₀.le),hdim,smul_eq_mul]
      rw [show (∫ x, G x ∂μ) = ∫ x, φ x ∂μ from integral_add_right_eq_self φ _,
        show (∫ x, φ x ∂μ) = ∫ x in K, F x ∂μ from integral_indicator hK.measurableSet]
    _ ≤ _ := by
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hz 3
      exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ (by positivity) (by norm_num)).mpr
        (by norm_num at hp ⊢; linarith)) (integral_nonneg hn)

private theorem half_energy (μ : Measure X) [μ.IsAddHaarMeasure] (hdim : Module.finrank ℝ X = 3)
    {K : Set X} (hK : IsCompact K) (hc : Convex ℝ K) (f : X → ℝ) (hf : ContDiff ℝ 1 f)
    {R : ℝ} (hR : ∀ x ∈ K, ∀ y ∈ K, ‖y-x‖ ≤ R) {y : X} (hy : y ∈ K) :
    (∫ x in K, (f (path x y 1) - f x)^2 ∂μ) ≤ 8*R^2 * ∫ x in K, ‖fderiv ℝ f x‖^2 ∂μ := by
  let F := fun x => ‖fderiv ℝ f x‖^2
  have hF : Continuous F := ((hf.continuous_fderiv (by norm_num)).norm).pow 2
  let G := fun (x : X) (t : ℝ) => F (path x y t)
  have hj : Continuous (Function.uncurry G) := by
    change Continuous (fun p : X × ℝ => F ((p.2/2) • (y - p.1) + p.1))
    fun_prop
  have hi : Integrable (Function.uncurry G) ((μ.restrict K).prod unitMeasure) := by
    rw [Measure.prod_restrict]
    exact hj.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)
  have hc1 : Continuous (fun x : X => (f (path x y 1) - f x)^2) := by
    change Continuous (fun x => (f ((1/(2:ℝ)) • (y-x) + x) - f x)^2)
    have hf' := hf.continuous
    fun_prop
  have hswap := integral_integral_swap (f := G) hi
  calc
    _ ≤ ∫ x in K, R^2 * (∫ t, G x t ∂unitMeasure) ∂μ :=
      integral_mono_ae (hc1.continuousOn.integrableOn_compact hK) (hi.integral_prod_left.const_mul _) <|
        ae_restrict_of_forall_mem hK.measurableSet fun x hx => path_difference f hf x y (hR x hx y hy)
    _ = R^2 * ∫ t, (∫ x in K, G x t ∂μ) ∂unitMeasure := by rw [integral_const_mul,hswap]
    _ ≤ R^2 * ∫ _t, (8 * ∫ x in K, F x ∂μ) ∂unitMeasure := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact integral_mono_ae hi.integral_prod_right (integrable_const _) <|
        ae_restrict_of_forall_mem measurableSet_Icc fun t ht =>
          density_along μ hdim hK hc F hF (fun x => sq_nonneg _) hy ht
    _ = _ := by simp [F,Measure.real]; ring

/-- A mean-zero function on a convex three-dimensional cell obeys an L² Poincaré
inequality with a constant depending only on the cell diameter. -/
theorem mean_zero_energy (μ : Measure X) [μ.IsAddHaarMeasure] (hdim : Module.finrank ℝ X = 3)
    {K : Set X} (hK : IsCompact K) (hc : Convex ℝ K) (hvol : 0 < μ.real K)
    (f : X → ℝ) (hf : ContDiff ℝ 1 f) (hmean : (∫ x in K, f x ∂μ) = 0)
    {R : ℝ} (hR : ∀ x ∈ K, ∀ y ∈ K, ‖y-x‖ ≤ R) :
    (∫ x in K, (f x)^2 ∂μ) ≤ 16*R^2 * ∫ x in K, ‖fderiv ℝ f x‖^2 ∂μ := by
  let ν := μ.restrict K
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let F := fun x => ‖fderiv ℝ f x‖^2
  let A (p : X × X) := (f (path p.2 p.1 1) - f p.2)^2
  let Q (p : X × X) := (f p.2 - f p.1)^2
  have hf' := hf.continuous
  have hf₁ : Integrable f ν := hf'.continuousOn.integrableOn_compact hK
  have hf₂ : Integrable (fun x => (f x)^2) ν := (hf'.pow 2).continuousOn.integrableOn_compact hK
  have hA : Continuous A := by dsimp only [A,path]; fun_prop
  have hQ : Continuous Q := by dsimp only [Q]; fun_prop
  have hprod (g : X × X → ℝ) (hg : Continuous g) : Integrable g (ν.prod ν) := by
    dsimp only [ν]
    rw [Measure.prod_restrict]
    exact hg.continuousOn.integrableOn_compact (hK.prod hK)
  have hAi := hprod A hA
  have hQi := hprod Q hQ
  have hAi' : Integrable (fun p : X × X => A p.swap) (ν.prod ν) := hprod (A ∘ Prod.swap) (hA.comp continuous_swap)
  have point (p : X × X) : Q p ≤ 2*(A p + A p.swap) := by
    dsimp only [Q,A,Prod.swap]
    rw [path_reverse p.1 p.2]
    nlinarith only [sq_nonneg (2*f (path p.2 p.1 1) - f p.1 - f p.2)]
  have bound : (∫ p, A p ∂ν.prod ν) ≤ μ.real K * (8*R^2*∫ x, F x ∂ν) := by
    rw [integral_prod A hAi]
    calc
      _ ≤ ∫ _ : X, (8*R^2*∫ x, F x ∂ν) ∂ν :=
        integral_mono_ae hAi.integral_prod_left (integrable_const _) <|
          ae_restrict_of_forall_mem hK.measurableSet fun y hy => half_energy μ hdim hK hc f hf hR hy
      _ = _ := by rw [show ν = μ.restrict K from rfl,setIntegral_const,smul_eq_mul]
  have swap : (∫ p, A p.swap ∂ν.prod ν) = ∫ p, A p ∂ν.prod ν := integral_prod_swap A
  have hupper : (∫ p, Q p ∂ν.prod ν) ≤ 4*(μ.real K * (8*R^2*∫ x, F x ∂ν)) := by
    calc
      _ ≤ ∫ p, 2*(A p+A p.swap) ∂ν.prod ν := integral_mono hQi ((hAi.add hAi').const_mul _) point
      _ = 2*((∫ p, A p ∂ν.prod ν)+(∫ p, A p ∂ν.prod ν)) := by rw [integral_const_mul,integral_add hAi hAi',swap]
      _ ≤ _ := by linarith only [bound]
  have hinner (y : X) : (∫ x, Q (y,x) ∂ν) = (∫ x, (f x)^2 ∂ν) + μ.real K * (f y)^2 := by
    have hsc := hf₁.const_mul (2*f y)
    have hsub : Integrable (fun x => (f x)^2 - (2*f y)*f x) ν := hf₂.sub hsc
    calc
      _ = ∫ x, (f x)^2 - (2*f y)*f x + (f y)^2 ∂ν := integral_congr_ae <| ae_of_all _ fun x => by dsimp [Q]; ring
      _ = _ := by
        rw [integral_add hsub (integrable_const ((f y)^2)),integral_sub hf₂ hsc,integral_const_mul,
          show (∫ x, f x ∂ν) = 0 from hmean, mul_zero,sub_zero,show ν = μ.restrict K from rfl,setIntegral_const,smul_eq_mul]
  rw [integral_prod Q hQi] at hupper
  simp_rw [hinner] at hupper
  rw [integral_add (integrable_const _) (hf₂.const_mul _),integral_const_mul,show ν = μ.restrict K from rfl,
    setIntegral_const,smul_eq_mul] at hupper
  change (∫ x in K, (f x)^2 ∂μ) ≤ 16*R^2*(∫ x in K, F x ∂μ)
  apply (mul_le_mul_iff_right₀ hvol).mp
  linarith only [hupper]

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.ConvexPoincare
