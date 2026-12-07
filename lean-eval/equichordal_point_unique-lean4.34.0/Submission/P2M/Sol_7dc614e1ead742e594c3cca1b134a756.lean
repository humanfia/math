import Submission.P2M.Context_4d4e45f57b3c4b8a9683422d8dcde757
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
                                                                
                                                    
                                              

open Topology Filter

-- Direct proof by analytic local inversion and removal of the central singularity.
theorem _root_.P2M_Sol_7dc614e1ead742e594c3cca1b134a756.solution (h : ℂ → ℂ) (a : ℂ) (n : ℕ) (hn : 0 < n)
    (hc : ∀ᶠ z in 𝓝 a, ContinuousAt h z)
    (hp : AnalyticAt ℂ (fun z => h z ^ n) a) : AnalyticAt ℂ h a := by
  rcases hp.eventually_eq_zero_or_eventually_ne_zero with hz | hz
  · have hh : h =ᶠ[𝓝 a] fun _ => 0 :=
      hz.mono fun z hz => (pow_eq_zero_iff hn.ne').mp hz
    exact analyticAt_const.congr hh.symm
  · apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      _ hc.self_of_nhds
    filter_upwards [hz, hp.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hc.filter_mono nhdsWithin_le_nhds] with z hz hpz hcz
    have hhz : h z ≠ 0 := by
      intro hh
      exact hz (by rw [hh, zero_pow hn.ne'])
    have hpa : AnalyticAt ℂ (fun w : ℂ => w ^ n) (h z) := analyticAt_id.pow n
    have hpd : deriv (fun w : ℂ => w ^ n) (h z) ≠ 0 := by
      rw [deriv_pow_field]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hhz)
    have hinv := hpa.analyticAt_localInverse hpd
    have hha : AnalyticAt ℂ h z := by
      apply (hinv.comp (f := fun w => h w ^ n) (x := z) hpz).congr
      exact hcz.tendsto.eventually (hpa.hasStrictDerivAt.eventually_left_inverse hpd)
    exact hha.differentiableAt

