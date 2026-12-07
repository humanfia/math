import Mathlib
import Submission.Obl.br3_smooth_transverse_slice_estimate.Mass

namespace Submission.Obl.br3_smooth_transverse_slice_estimate

open MeasureTheory Set
open Submission.Lib.BR3CharacteristicTools

/-- Fixing one coordinate removes the corresponding diagonal Hessian entry. -/
theorem transverse_derivative_le_mass {n : ℕ}
    (u : (Fin (n + 1) → ℝ) → ℝ) (α : Fin (n + 1))
    (z v : Fin (n + 1) → ℝ) (hv : v α = 0) :
    |fderiv ℝ (coordinateDerivative u α) z v| ≤ ‖v‖ * mixedMass u z := by
  rw [linearFunctional_eq_sum_coordinates]
  change |∑ β, v β * mixedDerivative u α β z| ≤ _
  have hrow : (∑ β, if α = β then 0 else |mixedDerivative u α β z|) ≤ mixedMass u z := by
    apply Finset.single_le_sum (s := Finset.univ) (a := α)
    · intro γ _
      apply Finset.sum_nonneg
      intro β _
      split_ifs <;> positivity
    · exact Finset.mem_univ α
  calc
    _ ≤ ∑ β, |v β * mixedDerivative u α β z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ β, ‖v‖ * (if α = β then 0 else |mixedDerivative u α β z|) := by
      apply Finset.sum_le_sum
      intro β _
      by_cases hαβ : α = β
      · subst β
        simp [hv]
      · simp only [hαβ, ite_false, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v β) (abs_nonneg _)
    _ = ‖v‖ * (∑ β, if α = β then 0 else |mixedDerivative u α β z|) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hrow (norm_nonneg v)

/-- FTC along an offset segment bounds one partial by the mixed mass on that segment. -/
theorem coordinate_segment_bound {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (α : Fin (n + 1)) (x η θ : Fin (n + 1) → ℝ)
    (hfix : η α = θ α) :
    |coordinateDerivative u α (x + η) - coordinateDerivative u α (x + θ)| ≤
      ‖θ - η‖ * ∫ s in Icc (0 : ℝ) 1, mixedMass u (x + η + s • (θ - η)) := by
  let v := θ - η
  let J : ℝ → ℝ := fun s => fderiv ℝ (coordinateDerivative u α) (x + η + s • v) v
  have hpath : Continuous (fun s : ℝ => x + η + s • v) := by fun_prop
  have hJ : Continuous J :=
    (((contDiff_coordinateDerivative hu α).continuous_fderiv (by norm_num)).comp hpath).clm_apply
      continuous_const
  have hE : Continuous (fun s : ℝ => mixedMass u (x + η + s • v)) :=
    (mixedMass_continuous hu).comp hpath
  have hd (s : ℝ) : HasDerivAt
      (fun t : ℝ => coordinateDerivative u α (x + η + t • v)) (J s) s :=
    (((contDiff_coordinateDerivative hu α).differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt
      s (by simpa using (((hasDerivAt_id s).smul_const v).const_add (x + η)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun s _ => hd s) (hJ.intervalIntegrable 0 1)
  have hx1 : x + η + (1 : ℝ) • v = x + θ := by simp [v]
  have hftc' : (∫ s in Icc (0 : ℝ) 1, J s) =
      coordinateDerivative u α (x + θ) - coordinateDerivative u α (x + η) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa only [hx1, zero_smul, add_zero] using hftc
  have hv : v α = 0 := by simp [v, Pi.sub_apply, hfix]
  calc
    _ = |coordinateDerivative u α (x + θ) - coordinateDerivative u α (x + η)| :=
      abs_sub_comm _ _
    _ = |∫ s in Icc (0 : ℝ) 1, J s| := congrArg abs hftc'.symm
    _ ≤ ∫ s in Icc (0 : ℝ) 1, |J s| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm J
    _ ≤ ∫ s in Icc (0 : ℝ) 1, ‖v‖ * mixedMass u (x + η + s • v) := by
      apply integral_mono
        (ContinuousOn.integrableOn_compact isCompact_Icc hJ.abs.continuousOn)
        (ContinuousOn.integrableOn_compact isCompact_Icc (hE.const_mul ‖v‖).continuousOn)
      intro s
      exact transverse_derivative_le_mass u α _ v hv
    _ = _ := integral_const_mul _ _

/-- Uniform slice mass bounds give an L1 bound after integration along the segment. -/
theorem smooth_segment_L1_bound {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) {P : (ℝ × ℝ) → Fin (n + 1) → ℝ} (hP : Continuous P)
    {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (α : Fin (n + 1)) (η θ : Fin (n + 1) → ℝ) (hfix : η α = θ α) (B : ℝ)
    (hmass : ∀ s ∈ Icc (0 : ℝ) 1,
      (∫ q in Q, mixedMass u (P q + η + s • (θ - η))) ≤ B) :
    (∫ q in Q, |coordinateDerivative u α (P q + η) -
      coordinateDerivative u α (P q + θ)|) ≤ B * ‖η - θ‖ := by
  let E : (ℝ × ℝ) × ℝ → ℝ := fun p => mixedMass u (P p.1 + η + p.2 • (θ - η))
  have hEc : Continuous E := (mixedMass_continuous hu).comp (by fun_prop)
  have hEi : Integrable E ((volume.restrict Q).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact (hQ.prod isCompact_Icc) hEc.continuousOn
  have hdiff : Continuous (fun q => |coordinateDerivative u α (P q + η) -
      coordinateDerivative u α (P q + θ)|) := by
    exact (((contDiff_coordinateDerivative hu α).continuous.comp (hP.add continuous_const)).sub
      ((contDiff_coordinateDerivative hu α).continuous.comp (hP.add continuous_const))).abs
  calc
    _ ≤ ∫ q in Q, ‖θ - η‖ * ∫ s in Icc (0 : ℝ) 1, E (q, s) := by
      apply setIntegral_mono_on (ContinuousOn.integrableOn_compact hQ hdiff.continuousOn)
        (hEi.integral_prod_left.const_mul _) hQ.isClosed.measurableSet
      intro q _
      exact coordinate_segment_bound hu α (P q) η θ hfix
    _ = ‖θ - η‖ * ∫ q in Q, ∫ s in Icc (0 : ℝ) 1, E (q, s) := integral_const_mul _ _
    _ = ‖θ - η‖ * ∫ s in Icc (0 : ℝ) 1, ∫ q in Q, E (q, s) := by
      rw [integral_integral_swap hEi]
    _ ≤ ‖θ - η‖ * ∫ s in Icc (0 : ℝ) 1, B := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply setIntegral_mono_on hEi.integral_prod_right
        (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
      exact hmass
    _ = _ := by simp [norm_sub_rev, mul_comm]

end Submission.Obl.br3_smooth_transverse_slice_estimate
