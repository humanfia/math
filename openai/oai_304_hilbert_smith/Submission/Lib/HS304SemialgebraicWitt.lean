-- Adapted from: here:o173
import Submission.Lib.HS304SemialgebraicWitt.Presentation
import Submission.Lib.HS304SemialgebraicWitt.ExactSemialgebraic

/-!
# Concrete semialgebraic Witt categories and their native presentation

The actual semialgebraic thick subcategory inherits the specified geometric
exact duality. Its native Witt quotient is additively equivalent to the
fixed free-abelian presentation with semialgebraic lagrangians, and the
comparison agrees exactly with the actual native inclusion map.

The generic helpers transport native lagrangians and native Witt maps,
reflect elementary form relations through full faithful functors, and
reflect native exactness including the bidual connecting square. These
proofs use the accepted categorical forms API through literal data
conversions. No sphere comparison bound, localization theorem, homotopy
invariance, dense doubling, source rank, or degree theorem is asserted.
-/
