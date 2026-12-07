import Submission.EnvelopingModule
import Submission.Probe

namespace Submission.UnitarySemisimple

open LeanEval.RepresentationTheory
open Submission.E8HighestWeight Submission.Probe

noncomputable section

variable {M : Type*}
  [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [LieRingModule E8Lie M] [LieModule ℂ E8Lie M]
  [FiniteDimensional ℂ M]

theorem enveloping_isSemisimple (h : E8Unitary M) :
    IsSemisimpleModule (UniversalEnvelopingAlgebra ℂ E8Lie) M := by
  letI : ComplementedLattice (LieSubmodule ℂ E8Lie M) :=
    E8Unitary.complementedLieSubmodules h
  exact
    { __ := (Submission.EnvelopingModule.submoduleOrderIso
          (R := ℂ) (L := E8Lie) (M := M)).symm.complementedLattice }

end

end Submission.UnitarySemisimple
