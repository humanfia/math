import Submission.Obl.Clifford__areaFormulas.SphereArea
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Integrating homogeneous functions on a standard Gaussian
The characteristic functions of any two rotation invariant probability measures
on the sphere agree by Fubini, applied to the exponential of an inner product.
-/
open MeasureTheory MeasureTheory.Measure Module Filter Set
open scoped ContDiff Topology ENNReal NNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__areaFormulas
open CliffordGaussianReturn ProbabilityTheory Submission.Lib.CliffordProfile
  Submission.Lib.CliffordReturn Submission.Lib.CliffordLift Submission.Lib.CliffordMean

open scoped RealInnerProductSpace
open Metric

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem charFun_radial {μ : Measure V} (hi : ∀ e : V ≃ₗᵢ[ℝ] V, μ.map e = μ)
    {s t : V} (h : ‖s‖ = ‖t‖) : charFun μ s = charFun μ t := by
  let e : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (s - t))ᗮ.reflection
  have he : e s = t := Submodule.reflection_sub h
  calc
    _ = charFun (μ.map e) (e s) := by
      rw [charFun_apply, charFun_apply, integral_map e.continuous.aemeasurable
        (by fun_prop)]
      simp_rw [e.inner_map_map]
    _ = _ := by rw [hi,he]

variable [FiniteDimensional ℝ V]

theorem same_direction_law {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = 1) (hν : ∀ᵐ x ∂ν, ‖x‖ = 1)
    (hi : ∀ e : V ≃ₗᵢ[ℝ] V, μ.map e = μ) (hj : ∀ e : V ≃ₗᵢ[ℝ] V, ν.map e = ν) :
    μ = ν := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  apply Measure.ext_of_charFun
  funext t
  let f : V → V → ℂ := fun x y => Complex.exp (⟪y, ‖t‖ • x⟫ * Complex.I)
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    apply Integrable.of_bound (by unfold f; fun_prop) 1
    exact ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  have hx : (∫ x, ∫ y, f x y ∂ν ∂μ) = charFun ν t := by
    refine Eq.trans ?_ (show (∫ _ : V, charFun ν t ∂μ) = charFun ν t by simp)
    apply integral_congr_ae
    filter_upwards [hμ] with x h
    exact charFun_radial hj (s := ‖t‖ • x) (by simp [norm_smul,h])
  have hy : (∫ y, ∫ x, f x y ∂μ ∂ν) = charFun μ t := by
    refine Eq.trans ?_ (show (∫ _ : V, charFun μ t ∂ν) = charFun μ t by simp)
    apply integral_congr_ae
    filter_upwards [hν] with y h
    have he : (fun x => f x y) = fun x => Complex.exp (⟪x, ‖t‖ • y⟫ * Complex.I) := by
      funext x
      simp [f,real_inner_smul_right,real_inner_comm y]
    rw [he]
    exact charFun_radial hi (s := ‖t‖ • y) (by simp [norm_smul,h])
  exact hy.symm.trans ((integral_integral_swap hf).symm.trans hx)


theorem stdGaussian_ne {m : ℕ} (hm : 0 < m) : ∀ᵐ x ∂stdGaussian (Rn m), x ≠ 0 := by
  have h : (standard m).map (forget m).symm = stdGaussian (Rn m) := map_pi_eq_stdGaussian
  rw [← h, ae_map_iff (p := fun x => x ≠ 0) (forget m).symm.continuous.aemeasurable
    (measurableSet_singleton (0 : Rn m)).compl]
  have hμ : NullSingletonClass (volume : Measure (E (Fin m))) :=
    Measure.pi_nullSingletonClass (μ := fun _ => (volume : Measure ℝ)) ⟨0,hm⟩
  rw [standard_density]
  filter_upwards [(withDensity_absolutelyContinuous volume prodDensity).ae_le
    (Measure.ae_ne volume (0 : E (Fin m)))] with x hx
  exact (map_ne_zero_iff (forget m).symm (forget m).symm.injective).mpr hx

theorem normalized_directions {d : ℝ}
    (h0 : ∀ᵐ x ∂stdGaussian V, x ≠ 0)
    (hpos : 0 < μH[d] (sphere (0 : V) 1)) (hfin : μH[d] (sphere (0 : V) 1) < ⊤) :
    (stdGaussian V).map (fun x => ‖x‖⁻¹ • x) =
      (μH[d] (sphere (0 : V) 1))⁻¹ • (μH[d] : Measure V).restrict (sphere 0 1) := by
  let D : V → V := fun x => ‖x‖⁻¹ • x
  let μ := (stdGaussian V).map D
  let ν := (μH[d] (sphere (0 : V) 1))⁻¹ • (μH[d] : Measure V).restrict (sphere 0 1)
  have hD : Measurable D := by unfold D; fun_prop
  have : IsProbabilityMeasure μ := ⟨by simp [μ,Measure.map_apply hD]⟩
  have : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = _ from rfl, smul_apply, smul_eq_mul, restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne
  have hs : MeasurableSet (sphere (0 : V) 1) := isClosed_sphere.measurableSet
  apply same_direction_law (μ := μ) (ν := ν)
  · exact (ae_map_iff hD.aemeasurable (measurableSet_eq_fun measurable_norm
      measurable_const)).mpr (h0.mono fun x hx => norm_smul_inv_norm (𝕜 := ℝ) hx)
  · exact Measure.ae_smul_measure ((ae_restrict_mem hs).mono
      fun x hx => mem_sphere_zero_iff_norm.mp hx) _
  · intro e
    have he : (e : V → V) ∘ D = D ∘ e := by
      ext x
      simp [D]
    change ((stdGaussian V).map D).map e = (stdGaussian V).map D
    rw [map_map e.continuous.measurable hD, he, ← map_map hD e.continuous.measurable,
      stdGaussian_map e]
  · intro e
    have he : e ⁻¹' sphere 0 1 = sphere 0 1 := by
      ext x
      simp
    have he' : (μH[d] : Measure V).map e = μH[d] := e.toIsometryEquiv.map_hausdorffMeasure _
    unfold ν
    rw [Measure.map_smul _ e.continuous.aemeasurable, ← he, ← restrict_map e.continuous.measurable hs,
      he, he']

theorem homogeneous_mean {m : ℕ} (hm : 0 < m) {d : ℝ}
    (hpos : 0 < μH[d] (sphere (0 : Rn m) 1)) (hfin : μH[d] (sphere (0 : Rn m) 1) < ⊤)
    {g : Rn m → ℝ≥0∞} (hg : Measurable g)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, g (t • x) = g x) :
    (∫⁻ x in sphere (0 : Rn m) 1, g x ∂μH[d]) / μH[d] (sphere (0 : Rn m) 1) =
      ∫⁻ v, g ((forget m).symm v) ∂standard m := by
  have h : (standard m).map (forget m).symm = stdGaussian (Rn m) := map_pi_eq_stdGaussian
  have hD : Measurable (fun x : Rn m => ‖x‖⁻¹ • x) := by fun_prop
  rw [← lintegral_map hg (forget m).symm.continuous.measurable, h, div_eq_mul_inv, mul_comm,
    ← smul_eq_mul, ← lintegral_smul_measure, ← normalized_directions (stdGaussian_ne hm) hpos hfin,
    lintegral_map hg hD]
  apply lintegral_congr_ae
  filter_upwards [stdGaussian_ne hm] with x hx
  exact hh _ (inv_pos.mpr (norm_pos_iff.mpr hx)) x


end Submission.Obl.Clifford__areaFormulas
