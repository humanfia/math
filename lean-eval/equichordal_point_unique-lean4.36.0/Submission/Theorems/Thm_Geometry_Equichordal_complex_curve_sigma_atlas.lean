import Submission.P2M.Sol_c2432acbef1644d9a685bcd453f865e1
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic

open Set Topology Filter
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complex_curve_sigma_atlas {ι E Y : Type*}
    (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ℂ (X i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) ω (X i)]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y] :
    ∃ c : ChartedSpace ℂ (Σ i, X i),
      (letI := c; IsManifold 𝓘(ℂ, ℂ) ω (Σ i, X i) ∧
        (∀ i, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Sigma.mk i : X i → Σ i, X i)) ∧
        ∀ f : (Σ i, X i) → Y,
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f ↔
            ∀ i, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (f ∘ Sigma.mk i)) := by
  first
    | (revert ι E Y X; exact @_root_.P2M_Sol_c2432acbef1644d9a685bcd453f865e1.solution)
    | (revert ι E Y X; exact no_implicit_lambda% _root_.P2M_Sol_c2432acbef1644d9a685bcd453f865e1.solution)
    | (revert ι E Y X; exact _root_.P2M_Sol_c2432acbef1644d9a685bcd453f865e1.solution)
    | (apply _root_.P2M_Sol_c2432acbef1644d9a685bcd453f865e1.solution <;> assumption)
    | exact _root_.P2M_Sol_c2432acbef1644d9a685bcd453f865e1.solution
    | (intros; apply _root_.P2M_Sol_c2432acbef1644d9a685bcd453f865e1.solution <;> assumption)
