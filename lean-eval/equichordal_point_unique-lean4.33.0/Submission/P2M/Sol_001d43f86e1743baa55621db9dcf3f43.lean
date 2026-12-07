import Submission.P2M.Context_54b8b2c9dd1a4731ac038a62f4c349ae
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
                                      
                                              
                                             
                     

open Topology Filter Set

theorem _root_.P2M_Sol_001d43f86e1743baa55621db9dcf3f43.solution {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (Φ : 𝕜 → E) (F : E → E) (μ : 𝕜) (hμ : ‖μ‖ < 1)
    (hzero : AnalyticAt 𝕜 Φ 0)
    (hF : ∀ z, AnalyticAt 𝕜 F (Φ z))
    (heq : ∀ z, Φ z = F (Φ (μ * z))) :
    AnalyticOnNhd 𝕜 Φ univ := by
  have hstep (z : 𝕜) (hz : AnalyticAt 𝕜 Φ (μ * z)) : AnalyticAt 𝕜 Φ z := by
    have hΦ : AnalyticAt 𝕜 (fun w => Φ (μ * w)) z :=
      hz.comp (analyticAt_const.mul analyticAt_id)
    have hc : AnalyticAt 𝕜 (fun w => F (Φ (μ * w))) z :=
      (hF (μ * z)).comp_of_eq hΦ rfl
    exact hc.congr (Filter.Eventually.of_forall fun w => (heq w).symm)
  have hback (n : ℕ) (z : 𝕜) (hz : AnalyticAt 𝕜 Φ (μ ^ n * z)) :
      AnalyticAt 𝕜 Φ z := by
    induction n generalizing z with
    | zero => simpa using hz
    | succ n ih =>
        apply hstep z
        apply ih (μ * z)
        simpa only [pow_succ, mul_assoc] using hz
  intro z _
  have ht : Tendsto (fun n : ℕ => μ ^ n * z) atTop (𝓝 (0 : 𝕜)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμ).mul_const z
  obtain ⟨n, hn⟩ := (ht.eventually hzero.eventually_analyticAt).exists
  exact hback n z hn

