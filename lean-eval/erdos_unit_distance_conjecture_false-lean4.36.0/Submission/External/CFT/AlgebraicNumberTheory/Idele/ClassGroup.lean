import Submission.External.CFT.AlgebraicNumberTheory.Idele.ClassGroup.AlgEquiv
import Submission.External.CFT.AlgebraicNumberTheory.Idele.ClassGroup.BaseChange
import Submission.External.CFT.AlgebraicNumberTheory.Idele.ClassGroup.Core
import Submission.External.CFT.AlgebraicNumberTheory.Idele.ClassGroup.NormComparison
import Submission.External.CFT.AlgebraicNumberTheory.Idele.ClassGroup.NormalClosureNorm
import Submission.External.CFT.AlgebraicNumberTheory.Idele.ClassGroup.Tower
import Submission.External.CFT.AlgebraicNumberTheory.Idele.ClassGroup.TowerAlgEquivNaturality
import Submission.External.CFT.AlgebraicNumberTheory.Idele.ClassGroup.TowerBaseChange

set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.ambiguousOpen false
/-!
# Idelic class groups

Public aggregate for the ordinary ideal class quotient of the ideles and its
base-change, norm-comparison, tower, and algebra-equivalence constructions.
-/
