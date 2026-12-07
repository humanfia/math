import Mathlib
import ChallengeDeps
import Submission.Lib.KnotTrace
import Submission.Lib.RibbonSurface
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Spanning

open Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk in
theorem Submission.Piccirillo.exciseMinimaOfMorseDisk : ∀ (K : LeanEval.KnotTheory.Knot) (D : Submission.Lib.KnotTrace.TransverseSliceDisk K), Set.Finite {p ∈ LeanEval.KnotTheory.disk2 | fderiv ℝ (Prod.snd ∘ Submission.Lib.KnotTrace.TransverseSliceDisk.disk D) p = 0} → Set.InjOn (Prod.snd ∘ Submission.Lib.KnotTrace.TransverseSliceDisk.disk D) {p ∈ LeanEval.KnotTheory.disk2 | fderiv ℝ (Prod.snd ∘ Submission.Lib.KnotTrace.TransverseSliceDisk.disk D) p = 0} → (∀ p ∈ {p ∈ LeanEval.KnotTheory.disk2 | fderiv ℝ (Prod.snd ∘ Submission.Lib.KnotTrace.TransverseSliceDisk.disk D) p = 0}, Function.Injective (fderiv ℝ (fderiv ℝ (Prod.snd ∘ Submission.Lib.KnotTrace.TransverseSliceDisk.disk D)) p)) → ∃ d : ℕ, Submission.Lib.RibbonSurface.Spans K d := by
  intro K D hfinite hdistinct hregular
  obtain ⟨d, A, hA⟩ := prepare D ⟨hfinite, hdistinct, hregular⟩
  exact ⟨d, hA.spans⟩
