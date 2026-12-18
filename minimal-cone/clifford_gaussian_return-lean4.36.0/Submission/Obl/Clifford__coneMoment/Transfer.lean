import Submission.Obl.Clifford__areaFormulas

/-! # From the Euclidean source to the two iterated Gaussian means

The Gram density of the cone map and the angular ratio of the first five
coordinates, integrated against the standard law of the source, are the
iterated integrals `linkMean` and `moment`. -/
open MeasureTheory MeasureTheory.Measure Module Filter Set
open scoped ContDiff Topology ENNReal NNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__coneMoment
open CliffordGaussianReturn ProbabilityTheory Submission.Lib.CliffordProfile
  Submission.Lib.CliffordReturn Submission.Lib.CliffordLift Submission.Lib.CliffordMean
  Submission.Lib.CliffordChart Submission.Obl.Clifford__areaFormulas

variable {k : ℕ} {H : Profile} {J : Param}

/-- The angular ratio of the first block, in the split coordinates. -/
def ratio (k : ℕ) (p : Y × E (Fin k)) : ℝ := dot p.1 p.1 / (dot p.1 p.1 + dot p.2 p.2)

theorem measurable_ratio (k : ℕ) : Measurable (ratio k) := by
  delta ratio dot
  fun_prop

theorem measurable_density (k : ℕ) (J : Param) :
    Measurable (fun p : Y × E (Fin k) => density k J p.1 p.2) := by
  simpa only [min_eq_right le_top] using measurable_cap k J ⊤

theorem source_link (hk : 2 ≤ k) (hj : Parametrizes H J) :
    ∫⁻ x, ENNReal.ofReal ((fderiv ℝ (coneMap k J) (WithLp.toLp 2 x)).toLinearMap.normDet)
      ∂standard (k+4) = linkMean k J := by
  have hc := measurable_density k J
  have : IsProbabilityMeasure (standard k) := prob_standard k
  have hs := (split_standard k).lintegral_comp hc
  rw [lintegral_prod _ hc.aemeasurable] at hs
  refine Eq.trans ?_ hs
  apply lintegral_congr_ae
  filter_upwards [standard_ne (m := k+4) (by omega)] with d hd
  exact coneMap_jac hk hj ((map_ne_zero_iff (forget _).symm (forget _).symm.injective).mpr hd)

theorem source_moment (hk : 2 ≤ k) (hj : Parametrizes H J) :
    ∫⁻ x, ENNReal.ofReal ((fderiv ℝ (coneMap k J) (WithLp.toLp 2 x)).toLinearMap.normDet *
        (dot (partX (coneMap k J (WithLp.toLp 2 x)).ofLp)
            (partX (coneMap k J (WithLp.toLp 2 x)).ofLp) /
          dot (coneMap k J (WithLp.toLp 2 x)).ofLp (coneMap k J (WithLp.toLp 2 x)).ofLp))
      ∂standard (k+4) = moment k J := by
  have hm : Measurable (fun p : Y × E (Fin k) =>
      ENNReal.ofReal (ratio k p) * density k J p.1 p.2) :=
    (measurable_ratio k).ennreal_ofReal.mul (measurable_density k J)
  have : IsProbabilityMeasure (standard k) := prob_standard k
  have hs := (split_standard k).lintegral_comp hm
  rw [lintegral_prod _ hm.aemeasurable] at hs
  refine Eq.trans ?_ hs
  apply lintegral_congr_ae
  filter_upwards [standard_ne (m := k+4) (by omega)] with d hd
  have hj' := coneMap_jac hk hj
    ((map_ne_zero_iff (forget _).symm (forget _).symm.injective).mpr hd)
  have hx : dot (partX (coneMap k J (WithLp.toLp 2 d)).ofLp)
      (partX (coneMap k J (WithLp.toLp 2 d)).ofLp) = dot (base k d) (base k d) :=
    hj.radius _ _ (height_nonneg hk _)
  have hr : dot (coneMap k J (WithLp.toLp 2 d)).ofLp (coneMap k J (WithLp.toLp 2 d)).ofLp =
      dot (base k d) (base k d) + dot (extra k d) (extra k d) :=
    (immersion_radius hk hj d).trans (source_dot d)
  rw [hx, hr, ENNReal.ofReal_mul (LinearMap.normDet_nonneg _), mul_comm]
  exact congrArg (fun t => ENNReal.ofReal (ratio k (base k d, extra k d)) * t) hj'

/-- A comparison of the two source integrals is the moment bound. -/
theorem moment_of_source (hk : 2 ≤ k) (hj : Parametrizes H J)
    (h : ∫⁻ x, ENNReal.ofReal ((fderiv ℝ (coneMap k J) (WithLp.toLp 2 x)).toLinearMap.normDet *
        (dot (partX (coneMap k J (WithLp.toLp 2 x)).ofLp)
            (partX (coneMap k J (WithLp.toLp 2 x)).ofLp) /
          dot (coneMap k J (WithLp.toLp 2 x)).ofLp (coneMap k J (WithLp.toLp 2 x)).ofLp))
      ∂standard (k+4) ≤ ENNReal.ofReal (5 / ((k : ℝ) + 4)) *
        ∫⁻ x, ENNReal.ofReal ((fderiv ℝ (coneMap k J) (WithLp.toLp 2 x)).toLinearMap.normDet)
          ∂standard (k+4)) :
    MomentBound k J := by
  rw [source_moment hk hj, source_link hk hj] at h
  exact h

end Submission.Obl.Clifford__coneMoment
