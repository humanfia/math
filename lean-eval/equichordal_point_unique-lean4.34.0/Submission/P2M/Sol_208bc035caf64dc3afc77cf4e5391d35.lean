import Submission.P2M.Context_8266910cec7b4f4ea444f07b69284029
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
                                                                

open Filter Topology

theorem _root_.P2M_Sol_208bc035caf64dc3afc77cf4e5391d35.solution {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : E → 𝕜) (g : 𝕜 → 𝕜) (x : E)
    (hf : ContinuousAt f x) (hg : AnalyticAt 𝕜 g (f x))
    (hg' : deriv g (f x) ≠ 0) (hgf : AnalyticAt 𝕜 (g ∘ f) x) :
    AnalyticAt 𝕜 f x := by
  let r := hg.hasStrictDerivAt.localInverse g (deriv g (f x)) (f x) hg'
  have hr : AnalyticAt 𝕜 r (g (f x)) := hg.analyticAt_localInverse hg'
  have he : (fun y => r (g (f y))) =ᶠ[𝓝 x] f :=
    hf.tendsto.eventually (hg.hasStrictDerivAt.eventually_left_inverse hg')
  exact (hr.comp (f := g ∘ f) (x := x) hgf).congr he

