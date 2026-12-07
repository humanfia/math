import Submission.P2M.Context_67eb44e6f73d4f79b98755717a398756
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
                                                                

open Set Metric
open scoped ContDiff

theorem _root_.P2M_Sol_50773232cc0d4a6f9039333e2485652b.solution {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (f : E → F) (U : Set E)
    (hU : IsOpen U) (hf : AnalyticOnNhd 𝕜 f U)
    (z : E) (hz : z ∈ U) (L : E ≃L[𝕜] F)
    (hL : HasFDerivAt f (L : E →L[𝕜] F) z) :
    ∃ e : OpenPartialHomeomorph E F,
      z ∈ e.source ∧ e.source ⊆ U ∧ (e : E → F) = f ∧
      AnalyticOnNhd 𝕜 e e.source ∧ AnalyticOnNhd 𝕜 e.symm e.target := by
  have hc : ContDiffAt 𝕜 ω f z := (hf z hz).contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let e := hc.toOpenPartialHomeomorph f hL hn
  have he : z ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hL hn
  have hi : AnalyticAt 𝕜 e.symm (f z) :=
    (hc.to_localInverse hL hn).analyticAt
  obtain ⟨r, hr, ha⟩ := hi.exists_ball_analyticOnNhd
  let e1 := e.restrOpen U hU
  let e2 := (e1.symm.restrOpen (ball (f z) r) isOpen_ball).symm
  refine ⟨e2, ?_, ?_, rfl, ?_, ?_⟩
  · exact ⟨⟨he, hz⟩, mem_ball_self hr⟩
  · intro w hw
    exact hw.1.2
  · intro w hw
    exact hf w hw.1.2
  · intro w hw
    exact ha w hw.2

