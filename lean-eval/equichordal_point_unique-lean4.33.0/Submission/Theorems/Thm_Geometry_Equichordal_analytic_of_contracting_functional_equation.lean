import Submission.P2M.Sol_001d43f86e1743baa55621db9dcf3f43
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analytic_of_contracting_functional_equation {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (Φ : 𝕜 → E) (F : E → E) (μ : 𝕜) (hμ : ‖μ‖ < 1)
    (hzero : AnalyticAt 𝕜 Φ 0)
    (hF : ∀ z, AnalyticAt 𝕜 F (Φ z))
    (heq : ∀ z, Φ z = F (Φ (μ * z))) :
    AnalyticOnNhd 𝕜 Φ univ := by
  first
    | (revert 𝕜 E Φ F μ hμ hzero hF heq; exact @_root_.P2M_Sol_001d43f86e1743baa55621db9dcf3f43.solution)
    | (revert 𝕜 E Φ F μ hμ hzero hF heq; exact no_implicit_lambda% _root_.P2M_Sol_001d43f86e1743baa55621db9dcf3f43.solution)
    | (revert 𝕜 E Φ F μ hμ hzero hF heq; exact _root_.P2M_Sol_001d43f86e1743baa55621db9dcf3f43.solution)
    | (apply _root_.P2M_Sol_001d43f86e1743baa55621db9dcf3f43.solution <;> assumption)
    | exact _root_.P2M_Sol_001d43f86e1743baa55621db9dcf3f43.solution
    | (intros; apply _root_.P2M_Sol_001d43f86e1743baa55621db9dcf3f43.solution <;> assumption)
