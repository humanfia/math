-- Adapted from: here:o050
import Submission.Lib.KirbyPants.Surface
import Submission.Lib.KirbyPants.Chains

namespace Submission.Lib.KirbyPants

open LeanEval.KnotTheory KirbyBands
open MarkedHandles (loopImage)

/-- Interpret an entire rational slide over the reals, retaining the embedded
surface, all three marked boundary components and the signed complement chains. -/
theorem realData_of_slide {r b g b' : Loop} (h : Slide r b g b') :
    Nonempty (EmbeddedPants (loopImage r) (loopImage b) (loopImage g) (loopImage b')) ∧
    BoundsInComplement (b.map realPoint) (loopImage g) ∧
    BoundsInComplement (b.map realPoint) (loopImage b') ∧
    BoundsInComplement (g.map realPoint) (loopImage b') := by
  have hP := embeddedPants_of_slide h
  obtain ⟨_, _, _, _, _, _, _, _, h₁, h₂, h₃⟩ := h
  exact ⟨hP, boundsInComplement_of_zeroLink h₁, boundsInComplement_of_zeroLink h₂,
    boundsInComplement_of_zeroLink h₃⟩

end Submission.Lib.KirbyPants
