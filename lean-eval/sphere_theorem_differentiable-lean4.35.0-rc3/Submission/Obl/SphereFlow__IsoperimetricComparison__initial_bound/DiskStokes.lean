import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.Stokes
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.Disks
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.CompactExtension

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

/-- Stokes' formula for a one-form `P dx + Q dy` on the parameter disk. -/
theorem integral_disk_curl {P Q : ℝ × ℝ → ℝ}
    (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) :
    (∫ p in parameterDisk, fderiv ℝ Q p (1, 0) - fderiv ℝ P p (0, 1)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        P (Real.cos t, Real.sin t) * (-Real.sin t) +
          Q (Real.cos t, Real.sin t) * Real.cos t := by
  have hPx : (∫ p in parameterDisk, -fderiv ℝ P p (0, 1)) =
      ∫ t in -Real.pi..Real.pi, P (Real.cos t, Real.sin t) * (-Real.sin t) := by
    simpa only [planarJacobian, fderiv_fst, ContinuousLinearMap.coe_fst', Prod.fst,
      mul_zero, mul_one, zero_sub, parameterDisk] using
      integral_unitDisk_planarJacobian hP (contDiff_fst : ContDiff ℝ 2 (Prod.fst : ℝ × ℝ → ℝ))
  have hQy : (∫ p in parameterDisk, fderiv ℝ Q p (1, 0)) =
      ∫ t in -Real.pi..Real.pi, Q (Real.cos t, Real.sin t) * Real.cos t := by
    simpa only [planarJacobian, fderiv_snd, ContinuousLinearMap.coe_snd', Prod.snd,
      mul_zero, mul_one, sub_zero, parameterDisk] using
      integral_unitDisk_planarJacobian hQ (contDiff_snd : ContDiff ℝ 2 (Prod.snd : ℝ × ℝ → ℝ))
  have hiP : IntegrableOn (fun p => -fderiv ℝ P p (0, 1)) parameterDisk :=
    (((hP.continuous_fderiv (by norm_num)).clm_apply continuous_const).neg).continuousOn.integrableOn_compact
      isCompact_parameterDisk
  have hiQ : IntegrableOn (fun p => fderiv ℝ Q p (1, 0)) parameterDisk :=
    ((hQ.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn.integrableOn_compact
      isCompact_parameterDisk
  have hcP : Continuous (fun t => P (Real.cos t, Real.sin t) * (-Real.sin t)) := by fun_prop
  have hcQ : Continuous (fun t => Q (Real.cos t, Real.sin t) * Real.cos t) := by fun_prop
  have hp : Function.Periodic (fun t =>
      P (Real.cos t, Real.sin t) * (-Real.sin t) +
        Q (Real.cos t, Real.sin t) * Real.cos t) (2 * Real.pi) := by
    intro t
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift := hp.intervalIntegral_add_eq (-Real.pi) 0
  have he : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [he, zero_add] at hshift
  calc
    _ = (∫ p in parameterDisk, fderiv ℝ Q p (1, 0)) +
        ∫ p in parameterDisk, -fderiv ℝ P p (0, 1) := by
      simp_rw [sub_eq_add_neg]
      exact integral_add hiQ hiP
    _ = (∫ t in -Real.pi..Real.pi, Q (Real.cos t, Real.sin t) * Real.cos t) +
        ∫ t in -Real.pi..Real.pi, P (Real.cos t, Real.sin t) * (-Real.sin t) := by rw [hPx, hQy]
    _ = ∫ t in -Real.pi..Real.pi,
        P (Real.cos t, Real.sin t) * (-Real.sin t) +
          Q (Real.cos t, Real.sin t) * Real.cos t := by
      rw [intervalIntegral.integral_add (hcP.intervalIntegrable _ _) (hcQ.intervalIntegrable _ _)]
      ring
    _ = _ := hshift

/-- The one-form need only be smooth near the closed parameter disk. -/
theorem integral_disk_curl_local {P Q : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hDU : parameterDisk ⊆ U)
    (hP : ContDiffOn ℝ 2 P U) (hQ : ContDiffOn ℝ 2 Q U) :
    (∫ p in parameterDisk, fderiv ℝ Q p (1, 0) - fderiv ℝ P p (0, 1)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        P (Real.cos t, Real.sin t) * (-Real.sin t) +
          Q (Real.cos t, Real.sin t) * Real.cos t := by
  obtain ⟨P₀, hP₀, heP⟩ := exists_smooth_extension_near_compact isCompact_parameterDisk hU hDU hP
  obtain ⟨Q₀, hQ₀, heQ⟩ := exists_smooth_extension_near_compact isCompact_parameterDisk hU hDU hQ
  have h := integral_disk_curl hP₀ hQ₀
  have hleft : (∫ p in parameterDisk, fderiv ℝ Q₀ p (1, 0) - fderiv ℝ P₀ p (0, 1)) =
      ∫ p in parameterDisk, fderiv ℝ Q p (1, 0) - fderiv ℝ P p (0, 1) := by
    apply setIntegral_congr_fun isCompact_parameterDisk.measurableSet
    intro p hp
    dsimp only
    rw [(heP p hp).fderiv_eq, (heQ p hp).fderiv_eq]
  have hright : (∫ t in (0 : ℝ)..(2 * Real.pi),
      P₀ (Real.cos t, Real.sin t) * (-Real.sin t) +
        Q₀ (Real.cos t, Real.sin t) * Real.cos t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        P (Real.cos t, Real.sin t) * (-Real.sin t) +
          Q (Real.cos t, Real.sin t) * Real.cos t := by
    apply intervalIntegral.integral_congr
    intro t _
    have hc : (Real.cos t, Real.sin t) ∈ parameterDisk := by
      simp [parameterDisk, Real.cos_sq_add_sin_sq]
    dsimp only
    rw [(heP _ hc).eq_of_nhds, (heQ _ hc).eq_of_nhds]
  rw [hleft, hright] at h
  exact h

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
