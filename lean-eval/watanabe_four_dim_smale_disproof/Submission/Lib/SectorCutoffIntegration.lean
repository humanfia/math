-- Adapted from: here:o011
import Mathlib.MeasureTheory.Function.Jacobian
import Submission.Lib.GraphCutoffFlux

/-!
# Integrating the cutoff error over overlapping configuration charts

The absolute integral is bounded by the sum over a finite cover. Change of
variables on each chart turns the error into the signed tangential coefficient
contracted with the derivative of the local cutoff.
-/

namespace Submission.Lib.SectorCutoffIntegration

open Set Filter MeasureTheory
open scoped Topology ContDiff
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux

noncomputable section

variable {n k : ℕ}

/-- Pullback of a form of any degree between Euclidean coordinate spaces. -/
def pullForm (Φ : Coord n → Coord n) (A : Coord n → Coord n [⋀^Fin k]→L[ℝ] ℝ)
    (x : Coord n) : Coord n [⋀^Fin k]→L[ℝ] ℝ :=
  (A (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x)

theorem top_pullback_apply (L : Coord n →L[ℝ] Coord n) (A : Coord n [⋀^Fin n]→L[ℝ] ℝ) :
    A.compContinuousLinearMap L coordinateFrame = L.det * A coordinateFrame := by
  let b := Pi.basisFun ℝ (Fin n)
  have he : coordinateFrame = (b : Fin n → Coord n) := by
    funext i
    simp [b, coordinateFrame, Pi.basisFun_apply]
  have hh := congrArg (fun z : Coord n [⋀^Fin n]→ₗ[ℝ] ℝ ↦ z (L.toLinearMap ∘ b))
    (A.toAlternatingMap.eq_smul_basis_det b)
  rw [he]
  change A.toAlternatingMap (L.toLinearMap ∘ b) = LinearMap.det L.toLinearMap * A.toAlternatingMap b
  simpa only [smul_apply, smul_eq_mul, Module.Basis.det_comp,
    Module.Basis.det_self, one_mul, mul_one, mul_comm] using hh

/-- The absolute density of a pulled-back top form integrates to its integral
over the chart image. The chart need only be injective on its domain. -/
theorem integral_abs_image (Φ : Coord n → Coord n) {s : Set (Coord n)} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ Φ x) (hinj : InjOn Φ s)
    (A : Coord n → Coord n [⋀^Fin n]→L[ℝ] ℝ) :
    (∫ y in Φ '' s, |A y coordinateFrame|) = ∫ x in s, |pullForm Φ A x coordinateFrame| := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x hx ↦ (hd x hx).hasFDerivAt.hasFDerivWithinAt) hinj]
  simp only [pullForm, top_pullback_apply, abs_mul, smul_eq_mul]

/-- An integral over a finite cover has a direct upper bound even when chart
images overlap on sets of positive measure. -/
theorem integral_abs_le_sum_cover {X ι : Type*} [MeasurableSpace X] {μ : Measure X} (T : Finset ι)
    {s : Set X} (hs : MeasurableSet s) (D : ι → Set X) (hD : ∀ i ∈ T, MeasurableSet (D i))
    (hc : ∀ᵐ x ∂μ, x ∈ s → ∃ j ∈ T, x ∈ D j) {f : X → ℝ}
    (hi : ∀ j ∈ T, IntegrableOn (fun x ↦ |f x|) (D j) μ) :
    (∫ x in s, |f x| ∂μ) ≤ ∑ j ∈ T, ∫ x in D j, |f x| ∂μ := by
  classical
  let g (j : ι) := (D j).indicator (fun x ↦ |f x|)
  have hg (j : ι) (x : X) : 0 ≤ g j x := indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
  calc
    _ = ∫ x, s.indicator (fun y ↦ |f y|) x ∂μ := (integral_indicator hs).symm
    _ ≤ ∫ x, ∑ j ∈ T, g j x ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall (indicator_nonneg fun _ _ ↦ abs_nonneg _))
        (integrable_finsetSum T (fun j hj ↦ (hi j hj).integrable_indicator (hD j hj)))
      filter_upwards [hc] with x hx
      by_cases hxs : x ∈ s
      · obtain ⟨j, hj, hxj⟩ := hx hxs
        rw [indicator_of_mem hxs]
        exact (show |f x| = g j x by simp [g, hxj]).le.trans
          (Finset.single_le_sum (fun l _ ↦ hg l x) hj)
      · rw [indicator_of_notMem hxs]
        exact Finset.sum_nonneg fun j _ ↦ hg j x
    _ = ∑ j ∈ T, ∫ x in D j, |f x| ∂μ := by
      rw [integral_finsetSum T (fun j hj ↦ (hi j hj).integrable_indicator (hD j hj))]
      exact Finset.sum_congr rfl fun j hj ↦ integral_indicator (hD j hj)

private theorem pull_smul {Φ : Coord n → Coord n} (χ : Coord n → ℝ)
    (A : Coord n → Coord n [⋀^Fin k]→L[ℝ] ℝ) (x : Coord n) :
    pullForm Φ (fun y ↦ χ y • A y) x = χ (Φ x) • pullForm Φ A x := by
  ext v
  rfl

/-- Under change of variables, the error from differentiating the global
weighted form is the contraction with the derivative of the local cutoff.
The form and the cutoff are identified only on a neighborhood of the point. -/
theorem cutoff_error_pullback {Φ : Coord (n+1) → Coord (n+1)}
    {A B : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ}
    {χ ψ : Coord (n+1) → ℝ} {x : Coord (n+1)} (hΦ : ContDiffAt ℝ ∞ Φ x)
    (hA : DifferentiableAt ℝ A (Φ x)) (hχ : DifferentiableAt ℝ χ (Φ x))
    (hclosed : extDeriv A (Φ x) = 0) (hB : B =ᶠ[𝓝 x] pullForm Φ A)
    (hdB : DifferentiableAt ℝ B x) (hψ : ψ =ᶠ[𝓝 x] χ ∘ Φ) :
    pullForm Φ (extDeriv (fun y ↦ χ y • A y)) x coordinateFrame =
      normalFlux ψ (normalCoefficients B) x := by
  have he : (fun y ↦ ψ y • B y) =ᶠ[𝓝 x] pullForm Φ (fun y ↦ χ y • A y) := by
    filter_upwards [hψ, hB] with y h1 h2
    rw [pull_smul, h1, h2, Function.comp_apply]
  have hb : extDeriv B x = 0 := by
    rw [hB.extDeriv_eq]
    change extDeriv (fun y ↦ (A (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) x = 0
    rw [extDeriv_pullback hA hΦ (by simp), hclosed]
    ext
    rfl
  have hw : DifferentiableAt ℝ (fun y ↦ χ y • A y) (Φ x) := hχ.smul hA
  have hψ' := (hχ.comp x (hΦ.differentiableAt (by simp))).congr_of_eventuallyEq hψ
  calc
    _ = extDeriv (pullForm Φ (fun y ↦ χ y • A y)) x coordinateFrame :=
      congrArg (fun z ↦ z coordinateFrame) (extDeriv_pullback hw hΦ (by simp)).symm
    _ = extDeriv (fun y ↦ ψ y • B y) x coordinateFrame := congrArg (fun z ↦ z coordinateFrame) he.extDeriv_eq.symm
    _ = _ := by simp [extDeriv_cutoff_apply hψ' hdB, hb]

/-- Vanishing of the absolute error integral may be checked on the individual
members of a finite cover. -/
theorem tendsto_abs_of_finite_cover {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : Finset ι) {s : Set X} (hs : MeasurableSet s) (D : ι → Set X)
    (hD : ∀ i ∈ T, MeasurableSet (D i)) (hc : ∀ᵐ x ∂μ, x ∈ s → ∃ j ∈ T, x ∈ D j)
    {f : ℕ → X → ℝ} (hi : ∀ m j, j ∈ T → IntegrableOn (fun x ↦ |f m x|) (D j) μ)
    (ht : ∀ j ∈ T, Tendsto (fun m ↦ ∫ x in D j, |f m x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x in s, |f m x| ∂μ) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ ↦ integral_nonneg (fun _ ↦ abs_nonneg _))
    (fun m ↦ integral_abs_le_sum_cover T hs D hD hc (hi m))
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum T ht

/-- Vanishing on one chart for a single family of global cutoffs. The chart
description supplies factorizations of its positive scales and the zero
tangential traces of the extended form. -/
theorem cutoff_error_on_image {ι : Type*} [DecidableEq ι] (T : Finset ι) (S : ι → Finset (Fin (n+1)))
    {a b : Coord (n+1)} (ha : ∀ j ∈ T, ∀ i ∈ S j, a i = 0)
    (g : ι → Coord (n+1) → ℝ) (hg : ∀ j ∈ T, ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (g j) x)
    (Φ : Coord (n+1) → Coord (n+1)) (hΦ : ∀ x ∈ openBox a b, ContDiffAt ℝ ∞ Φ x)
    (hinj : InjOn Φ (openBox a b))
    {A B : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ}
    (hA : ∀ x ∈ openBox a b, DifferentiableAt ℝ A (Φ x) ∧ extDeriv A (Φ x) = 0)
    (hB : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 B x) (heB : EqOn B (pullForm Φ A) (openBox a b))
    (hface : ∀ j ∈ T, ∀ i ∈ S j, ∀ x ∈ Icc a b, x i = 0 → normalCoefficients B i x = 0)
    (χ : ℕ → Coord (n+1) → ℝ) (hχ : ∀ m x, x ∈ openBox a b → DifferentiableAt ℝ (χ m) (Φ x))
    (heχ : ∀ m, EqOn (fun y ↦ ∏ j ∈ T, logCut m (S j) (g j) y) (χ m ∘ Φ) (openBox a b)) :
    Tendsto (fun m ↦ ∫ y in Φ '' openBox a b, |extDeriv (fun z ↦ χ m z • A z) y coordinateFrame|)
      atTop (𝓝 0) := by
  have ho : IsOpen (openBox a b) := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
  have hsub : openBox a b ⊆ Icc a b := fun _ hx ↦ ⟨fun i ↦ (hx i trivial).1.le, fun i ↦ (hx i trivial).2.le⟩
  have hc (i : Fin (n+1)) : ContDiffOn ℝ 1 (normalCoefficients B i) (Icc a b) :=
    contDiffOn_const.mul ((ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth coordinateFrame)).contDiff.comp_contDiffOn
      (fun x hx ↦ (hB x hx).contDiffWithinAt))
  apply (integral_abs_product_flux_tendsto_zero T S ha g hg hc hface).congr
  intro m
  rw [integral_abs_image Φ ho.measurableSet (fun x hx ↦ (hΦ x hx).differentiableAt (by simp)) hinj]
  apply setIntegral_congr_fun ho.measurableSet
  intro x hx
  apply congrArg abs
  apply Eq.symm
  apply cutoff_error_pullback (hΦ x hx) (hA x hx).1 (hχ m x hx) (hA x hx).2
    (heB.eventuallyEq_of_mem (ho.mem_nhds hx)) ((hB x (hsub hx)).differentiableAt one_ne_zero)
  exact (heχ m).eventuallyEq_of_mem (ho.mem_nhds hx)

end
end Submission.Lib.SectorCutoffIntegration
