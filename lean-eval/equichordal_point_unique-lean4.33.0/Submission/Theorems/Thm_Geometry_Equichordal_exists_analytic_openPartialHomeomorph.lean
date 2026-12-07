import Submission.P2M.Sol_50773232cc0d4a6f9039333e2485652b
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Set Metric
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.exists_analytic_openPartialHomeomorph {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (f : E → F) (U : Set E)
    (hU : IsOpen U) (hf : AnalyticOnNhd 𝕜 f U)
    (z : E) (hz : z ∈ U) (L : E ≃L[𝕜] F)
    (hL : HasFDerivAt f (L : E →L[𝕜] F) z) :
    ∃ e : OpenPartialHomeomorph E F,
      z ∈ e.source ∧ e.source ⊆ U ∧ (e : E → F) = f ∧
      AnalyticOnNhd 𝕜 e e.source ∧ AnalyticOnNhd 𝕜 e.symm e.target := by
  first
    | (revert 𝕜 E F f U hU hf z hz L hL; exact @_root_.P2M_Sol_50773232cc0d4a6f9039333e2485652b.solution)
    | (revert 𝕜 E F f U hU hf z hz L hL; exact no_implicit_lambda% _root_.P2M_Sol_50773232cc0d4a6f9039333e2485652b.solution)
    | (revert 𝕜 E F f U hU hf z hz L hL; exact _root_.P2M_Sol_50773232cc0d4a6f9039333e2485652b.solution)
    | (apply _root_.P2M_Sol_50773232cc0d4a6f9039333e2485652b.solution <;> assumption)
    | exact _root_.P2M_Sol_50773232cc0d4a6f9039333e2485652b.solution
    | (intros; apply _root_.P2M_Sol_50773232cc0d4a6f9039333e2485652b.solution <;> assumption)
