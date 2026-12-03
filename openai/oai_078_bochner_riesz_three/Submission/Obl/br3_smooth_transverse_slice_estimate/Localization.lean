import Submission.Lib.BR3RateClosure

namespace Submission.Obl.br3_smooth_transverse_slice_estimate

open MeasureTheory Set
open Submission.Lib.BR3RateClosure

/-- A flux estimate only needs the energy inequality on the cutoff support. -/
theorem localized_flux_mass_bound {I : Type*} [Fintype I]
    {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (χ energy : (ℝ × ℝ) → ℝ) (g : I → (ℝ × ℝ) → ℝ)
    (a : I → ℝ) (v : I → ℝ × ℝ) (D ν : ℝ)
    (hχ : ContDiff ℝ 1 χ) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hcompact : HasCompactSupport χ) (hD : 0 ≤ D) (hν : 0 ≤ ν)
    (hχpos : ∀ x, 0 ≤ χ x) (ha : ∀ i, 0 ≤ a i)
    (hχone : ∀ x ∈ Q, χ x = 1)
    (hbound : ∀ i x, x ∈ tsupport χ → |g i x| ≤ D)
    (henergy : Continuous energy) (henergypos : ∀ x, 0 ≤ energy x)
    (hflux : ∀ x ∈ tsupport χ,
      ν * energy x ≤ -(∑ i, a i * fderiv ℝ (g i) x (v i))) :
    ν * (∫ x in Q, energy x) ≤
      D * ∑ i, a i * ∫ x, |fderiv ℝ χ x (v i)| := by
  classical
  let F : (ℝ × ℝ) → ℝ := fun x => -(∑ i, a i * fderiv ℝ (g i) x (v i))
  have hFc : Continuous F := by
    apply Continuous.neg
    apply continuous_finsetSum
    intro i _
    exact (((hg i).continuous_fderiv (by norm_num)).clm_apply continuous_const).const_mul _
  have hχFi : Integrable (fun x => χ x * F x) :=
    (hχ.continuous.mul hFc).integrable_of_hasCompactSupport hcompact.mul_right
  have hχFpos (x : ℝ × ℝ) : 0 ≤ χ x * F x := by
    by_cases hx : x ∈ tsupport χ
    · exact mul_nonneg (hχpos x) ((mul_nonneg hν (henergypos x)).trans (hflux x hx))
    · have hx0 : χ x = 0 := by
        by_contra h
        exact hx (subset_tsupport χ h)
      rw [hx0, zero_mul]
  have hχQ : Q ⊆ tsupport χ := by
    intro x hx
    exact subset_tsupport χ (by rw [Function.mem_support, hχone x hx]; norm_num)
  calc
    _ = ∫ x in Q, ν * energy x := (integral_const_mul _ _).symm
    _ ≤ ∫ x in Q, χ x * F x := by
      apply setIntegral_mono_on
        (ContinuousOn.integrableOn_compact hQ (henergy.const_mul ν).continuousOn)
        hχFi.integrableOn hQ.isClosed.measurableSet
      intro x hx
      rw [hχone x hx, one_mul]
      exact hflux x (hχQ hx)
    _ ≤ ∫ x, χ x * F x := setIntegral_le_integral hχFi (Filter.Eventually.of_forall hχFpos)
    _ ≤ _ := compact_flux_integral_bound g a v hχ hg hcompact hD hχpos ha
      hbound hFc (fun _ => le_rfl)

end Submission.Obl.br3_smooth_transverse_slice_estimate
