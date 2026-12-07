import Submission.External.CFT.AbstractClassFieldTheory.Reciprocity.ClassFieldAxiom
import Submission.External.CFT.CyclicCohomology.GaloisCohomology

/-!
# Cyclic degree-one vanishing from the class-field axiom

The degree-minus-one clause of a class formation is transported through
finite-cyclic Tate periodicity to ordinary degree-one group cohomology.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits
open ClassFormation

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

/-- Every cyclic subextension in a class formation has vanishing `H¹` for
its fixed coefficient representation. -/
theorem hOne_isZero_of_classFieldAxiom_cyclic
    (A : Rep ℤ G) (hcf : SatisfiesClassFieldAxiom A)
    (K : FiniteAbstractField G) (E : FiniteCyclicSubextension K) :
    IsZero (groupCohomology (E.fixedRepresentation A) 1) := by
  exact (hcf.tateHMinusOne_isZero K E).of_iso
    (CyclicCohomology.cyclic_H1_iso_HminusOne
      (E.fixedRepresentation A) E.generator E.generates)

end Submission.Tower.Cohomology
