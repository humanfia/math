import Submission.Obl.Piccirillo__projectVertexStep.CompareParameters

theorem Submission.Piccirillo.projectVertexStep :
    ∀ P Q : LeanEval.KnotTheory.PLKnot,
      Submission.Lib.KnotMotion.VertexStep P Q → Submission.Lib.KnotMotion.ProjectedMotion P Q :=
  Submission.Obl.Piccirillo__projectVertexStep.projectedMotion_of_vertexStep
