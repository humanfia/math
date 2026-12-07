import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.CoordinateBoundary
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ParametricEnergy

set_option maxSynthPendingDepth 4

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace CoordinateVariation
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous position, velocity and two parameter jets produce continuous
first and second energy densities on a compact parameter rectangle. -/
theorem energy_densities_continuousOn
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {U : Set F} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U)
    {X : Type*} [TopologicalSpace X] {p q v w A B : X → F} {S : Set X}
    (hpU : MapsTo p S U)
    (hp : ContinuousOn p S)
    (hq : ContinuousOn q S)
    (hv : ContinuousOn v S)
    (hw : ContinuousOn w S)
    (hA : ContinuousOn A S)
    (hB : ContinuousOn B S) :
    ContinuousOn (fun z : X => G (p z) (q z) (q z)) S ∧
    ContinuousOn (fun z : X => firstDensity G (p z) (q z)
      (v z) (w z)) S ∧
    ContinuousOn (fun z : X => secondDensity G (p z) (q z)
      (v z) (w z) (A z) (B z)) S := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (by simp)
  have hDD : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ G)) U :=
    hD.fderiv_of_isOpen hU (by simp)
  have hcG := hG.continuousOn.comp hp hpU
  have hcD := hD.continuousOn.comp hp hpU
  have hcDD := hDD.continuousOn.comp hp hpU
  refine ⟨(hcG.clm_apply hq).clm_apply hq, ?_, ?_⟩
  · exact ((((hcD.clm_apply hv).clm_apply hq).clm_apply hq).add
      ((hcG.clm_apply hw).clm_apply hq)).add ((hcG.clm_apply hq).clm_apply hw)
  · exact (((((((hcDD.clm_apply hv).clm_apply hv).clm_apply hq).clm_apply hq).add
      (((hcD.clm_apply hA).clm_apply hq).clm_apply hq)).add
      ((((hcD.clm_apply hv).clm_apply hw).clm_apply hq).const_mul 2)).add
      ((((hcD.clm_apply hv).clm_apply hq).clm_apply hw).const_mul 2)).add
      (((hcG.clm_apply hw).clm_apply hw).const_mul 2) |>.add
      ((hcG.clm_apply hB).clm_apply hq) |>.add ((hcG.clm_apply hq).clm_apply hB)

/-- Both derivatives of the energy of a coordinate variation. No time derivative
is needed here: the supplied velocity may be differentiated separately. -/
theorem hasDerivAt_energy_pair
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {U : Set F} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U)
    {p q v w A B : ℝ → ℝ → F} {a b c d u : ℝ}
    (hab : a ≤ b) (hu : u ∈ Ioo c d)
    (hpU : ∀ r ∈ Icc c d, ∀ t ∈ Icc a b, p r t ∈ U)
    (hp : ContinuousOn (Function.uncurry p) (Icc c d ×ˢ Icc a b))
    (hq : ContinuousOn (Function.uncurry q) (Icc c d ×ˢ Icc a b))
    (hv : ContinuousOn (Function.uncurry v) (Icc c d ×ˢ Icc a b))
    (hw : ContinuousOn (Function.uncurry w) (Icc c d ×ˢ Icc a b))
    (hA : ContinuousOn (Function.uncurry A) (Icc c d ×ˢ Icc a b))
    (hB : ContinuousOn (Function.uncurry B) (Icc c d ×ˢ Icc a b))
    (hp' : ∀ r ∈ Ioo c d, ∀ t ∈ Icc a b, HasDerivAt (fun s => p s t) (v r t) r)
    (hq' : ∀ r ∈ Ioo c d, ∀ t ∈ Icc a b, HasDerivAt (fun s => q s t) (w r t) r)
    (hv' : ∀ r ∈ Ioo c d, ∀ t ∈ Icc a b, HasDerivAt (fun s => v s t) (A r t) r)
    (hw' : ∀ r ∈ Ioo c d, ∀ t ∈ Icc a b, HasDerivAt (fun s => w s t) (B r t) r) :
    HasDerivAt (fun r => ∫ t in a..b, G (p r t) (q r t) (q r t))
      (∫ t in a..b, firstDensity G (p u t) (q u t) (v u t) (w u t)) u ∧
    HasDerivAt (deriv (fun r => ∫ t in a..b, G (p r t) (q r t) (q r t)))
      (∫ t in a..b, secondDensity G (p u t) (q u t) (v u t) (w u t) (A u t) (B u t)) u := by
  obtain ⟨hc, hc', hc''⟩ := energy_densities_continuousOn hU hG
    (fun z hz => hpU z.1 hz.1 z.2 hz.2) hp hq hv hw hA hB
  have hdG (r) (hr : r ∈ Ioo c d) (t) (ht : t ∈ Icc a b) :=
    (hG.contDiffAt (hU.mem_nhds (hpU r (Ioo_subset_Icc_self hr) t ht))).differentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hfirst : ∀ r ∈ Ioo c d, ∀ t ∈ Icc a b,
      HasDerivAt (fun s => G (p s t) (q s t) (q s t))
        (firstDensity G (p r t) (q r t) (v r t) (w r t)) r := by
    intro r hr t ht
    exact hasDerivAt_metric_density (hdG r hr t ht).hasFDerivAt
      (hp' r hr t ht) (hq' r hr t ht)
  refine ⟨hasDerivAt_intervalIntegral_on_rectangle
    (f := fun r t => G (p r t) (q r t) (q r t))
    (f' := fun r t => firstDensity G (p r t) (q r t) (v r t) (w r t))
    hab hu hc hc' hfirst,
    hasDerivAt_deriv_intervalIntegral_on_rectangle
    (f := fun r t => G (p r t) (q r t) (q r t))
    (f' := fun r t => firstDensity G (p r t) (q r t) (v r t) (w r t))
    (f'' := fun r t => secondDensity G (p r t) (q r t) (v r t) (w r t) (A r t) (B r t))
    hab hu hc hc' hc'' hfirst ?_⟩
  intro r hr t ht
  have hD := (hG.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt
    (hU.mem_nhds (hpU r (Ioo_subset_Icc_self hr) t ht))
  exact hasDerivAt_firstDensity (hdG r hr t ht).hasFDerivAt
    (hD.differentiableAt (by simp)).hasFDerivAt (hp' r hr t ht) (hq' r hr t ht)
    (hv' r hr t ht) (hw' r hr t ht)


/-- The index density of a coordinate variation field. -/
noncomputable def indexDensity (G : F → F →L[ℝ] F →L[ℝ] ℝ)
    (Γ : F → F →L[ℝ] F →L[ℝ] F) (y T J W : ℝ → F) (t : ℝ) : ℝ :=
  G (y t) (W t + Γ (y t) (T t) (J t)) (W t + Γ (y t) (T t) (J t)) -
    G (y t) (coordinateCurvature (Γ (y t)) (fderiv ℝ Γ (y t)) (J t) (T t) (T t)) (J t)

/-- The index density is continuous for smooth metric and connection coefficients
and continuous coordinate data. -/
theorem indexDensity_continuousOn
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {Γ : F → F →L[ℝ] F →L[ℝ] F}
    {U : Set F} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) {y T J W : ℝ → F} {S : Set ℝ}
    (hyU : MapsTo y S U) (hy : ContinuousOn y S) (hT : ContinuousOn T S)
    (hJ : ContinuousOn J S) (hW : ContinuousOn W S) :
    ContinuousOn (indexDensity G Γ y T J W) S := by
  have hcG := hG.continuousOn.comp hy hyU
  have hcΓ := hΓ.continuousOn.comp hy hyU
  have hcD := (hΓ.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn.comp hy hyU
  have hcV := hW.add ((hcΓ.clm_apply hT).clm_apply hJ)
  have hR := ((((hcD.clm_apply hJ).clm_apply hT).clm_apply hT).sub
    (((hcD.clm_apply hT).clm_apply hJ).clm_apply hT)).add
    ((hcΓ.clm_apply hJ).clm_apply ((hcΓ.clm_apply hT).clm_apply hT)) |>.sub
    ((hcΓ.clm_apply hT).clm_apply ((hcΓ.clm_apply hJ).clm_apply hT))
  exact ((hcG.clm_apply hcV).clm_apply hcV).sub ((hcG.clm_apply hR).clm_apply hJ)

/-- The integrated second-variation formula on one coordinate piece of a
geodesic. The acceleration of moving endpoints is retained in `boundaryValue`. -/
theorem integral_secondDensity_eq_index
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {Γ : F → F →L[ℝ] F →L[ℝ] F}
    {U : Set F} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hgs : ∀ x ∈ U, ∀ v w, G x v w = G x w v)
    (hΓs : ∀ x ∈ U, ∀ v w, Γ x v w = Γ x w v)
    (hmetric : ∀ x ∈ U, ∀ u v w,
      fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    {y T J W B C : ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (hyU : MapsTo y (Icc a b) U)
    (hy : ContinuousOn y (Icc a b)) (hT : ContinuousOn T (Icc a b))
    (hJ : ContinuousOn J (Icc a b)) (hW : ContinuousOn W (Icc a b))
    (hB : ContinuousOn B (Icc a b)) (hC : ContinuousOn C (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (T t) t)
    (hT' : ∀ t ∈ Ioo a b, HasDerivAt T (-Γ (y t) (T t) (T t)) t)
    (hJ' : ∀ t ∈ Ioo a b, HasDerivAt J (W t) t)
    (hB' : ∀ t ∈ Ioo a b, HasDerivAt B (C t) t) :
    (∫ t in a..b, secondDensity G (y t) (T t) (J t) (W t) (B t) (C t)) =
      2 * (∫ t in a..b, indexDensity G Γ y T J W t) +
      2 * (boundaryValue G Γ y T J B b - boundaryValue G Γ y T J B a) := by
  have hcG := hG.continuousOn.comp hy hyU
  have hcΓ := hΓ.continuousOn.comp hy hyU
  have hboundary : ContinuousOn (boundaryValue G Γ y T J B) (Icc a b) :=
    (hcG.clm_apply (hB.add ((hcΓ.clm_apply hJ).clm_apply hJ))).clm_apply hT
  have hsecond := (energy_densities_continuousOn hU hG hyU hy hT hJ hW hB hC).2.2
  have hindex := indexDensity_continuousOn hU hG hΓ hyU hy hT hJ hW
  let D : ℝ → ℝ := fun t => G (y t)
    (C t + fderiv ℝ Γ (y t) (T t) (J t) (J t) + Γ (y t) (W t) (J t) +
      Γ (y t) (J t) (W t) + Γ (y t) (T t) (B t + Γ (y t) (J t) (J t))) (T t)
  apply integral_second_variation_with_boundary_of_continuousOn (D := D) hab
    (hsecond.intervalIntegrable_of_Icc hab) (hindex.intervalIntegrable_of_Icc hab) ?_
    hboundary ?_
  · intro t ht
    have hmem := hU.mem_nhds (hyU ht)
    exact second_density_eq_index_at ((hG.contDiffAt hmem).of_le (by simp))
      ((hΓ.contDiffAt hmem).differentiableAt (by simp)).hasFDerivAt
      (hgs _ (hyU ht)) (Filter.eventually_of_mem hmem fun x hx => hΓs x hx)
      (Filter.eventually_of_mem hmem fun x hx => hmetric x hx) (T t) (J t) (W t) (B t) (C t)
  · intro t ht
    have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hmem := hU.mem_nhds (hyU ht')
    exact hasDerivAt_boundaryValue
      ((hG.contDiffAt hmem).differentiableAt (by simp)).hasFDerivAt
      ((hΓ.contDiffAt hmem).differentiableAt (by simp)).hasFDerivAt
      (hmetric _ (hyU ht')) (hy' t ht) (hT' t ht) (hJ' t ht) (hB' t ht)

end CoordinateVariation
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
