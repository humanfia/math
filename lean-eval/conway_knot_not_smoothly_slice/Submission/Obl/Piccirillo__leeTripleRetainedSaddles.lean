-- The retained comparison was developed on o004 at dc83f76.
import Submission.Lib.LeeTriple
import Submission.Obl.Piccirillo__leeTripleRetainedSaddles.TripleComparison

theorem Submission.Piccirillo.leeTripleRetainedSaddles : ∀ b : Submission.Lib.LeeTriple.Front,
    b.Valid → Nonempty b.RetainedEquiv := fun b h =>
  ⟨Submission.Obl.Piccirillo__leeTripleRetainedSaddles.Triple.retainedEquiv b h⟩
