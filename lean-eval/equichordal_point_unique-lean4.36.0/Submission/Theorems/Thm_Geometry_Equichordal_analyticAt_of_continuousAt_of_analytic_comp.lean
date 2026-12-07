import Submission.P2M.Sol_208bc035caf64dc3afc77cf4e5391d35
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

open Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_of_continuousAt_of_analytic_comp {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : E → 𝕜) (g : 𝕜 → 𝕜) (x : E)
    (hf : ContinuousAt f x) (hg : AnalyticAt 𝕜 g (f x))
    (hg' : deriv g (f x) ≠ 0) (hgf : AnalyticAt 𝕜 (g ∘ f) x) :
    AnalyticAt 𝕜 f x := by
  first
    | (revert 𝕜 E f g x hf hg hg' hgf; exact @_root_.P2M_Sol_208bc035caf64dc3afc77cf4e5391d35.solution)
    | (revert 𝕜 E f g x hf hg hg' hgf; exact no_implicit_lambda% _root_.P2M_Sol_208bc035caf64dc3afc77cf4e5391d35.solution)
    | (revert 𝕜 E f g x hf hg hg' hgf; exact _root_.P2M_Sol_208bc035caf64dc3afc77cf4e5391d35.solution)
    | (apply _root_.P2M_Sol_208bc035caf64dc3afc77cf4e5391d35.solution <;> assumption)
    | exact _root_.P2M_Sol_208bc035caf64dc3afc77cf4e5391d35.solution
    | (intros; apply _root_.P2M_Sol_208bc035caf64dc3afc77cf4e5391d35.solution <;> assumption)
