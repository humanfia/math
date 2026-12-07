import Submission.Lib.KnotMotion
import Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives.ProjectedPath

open LeanEval.KnotTheory
open Submission.Lib.KnotMotion
open Set Function Filter
open scoped Topology

namespace Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives

/-- Every sufficiently fine common rounding turns a projected polygon motion into a
continuous family of smooth knots with jointly continuous parameter derivatives. -/
theorem round_projectedMotion {P Q : PLKnot} (h : ProjectedMotion P Q) :
    ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε →
      SmoothMotion (roundedImage P φ) (roundedImage Q φ) := by
  obtain ⟨H, h0, h1, hcont, hperi, hproj⟩ := h
  have hlocal : LocallyProjected H := by
    intro t s
    obtain ⟨L, r, m, hr, hm, h⟩ := hproj t s
    exact ⟨_, h, r, hr, m, hm, L, fun _ hz => hz⟩
  obtain ⟨ε, hε, h⟩ := smooth_roundings_of_projected hcont (fun t => (hperi t).1)
    (fun t => (hperi t).2) hlocal
  refine ⟨ε, hε, fun φ hφ => ?_⟩
  obtain ⟨A, hA, hc, hd⟩ := h φ hφ
  refine ⟨A, hc, hd, ?_, ?_⟩
  · rw [hA, h0]; rfl
  · rw [hA]
    rcases h1 with h1 | h1
    · rw [h1]; rfl
    · rw [h1]
      change range (mollify φ (fun y => parameter Q (-y))) = range (mollify φ (parameter Q))
      rw [show mollify φ (fun y => parameter Q (-y)) = fun y => mollify φ (parameter Q) (-y)
        from funext (mollify_reverse φ (parameter Q))]
      exact neg_surjective.range_comp _

end Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives
