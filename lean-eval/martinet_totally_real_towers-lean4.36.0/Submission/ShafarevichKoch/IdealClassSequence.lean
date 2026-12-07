import Submission.ShafarevichKoch.ClassGroupTate
import Submission.ShafarevichKoch.TateExact

/-!
# The equivariant fractional-ideal class sequence

This file connects the terminal class-group Tate vanishing to the canonical
short exact sequence of principal fractional ideals, all invertible
fractional ideals, and the ideal class group. In particular, the class-group
representation occurring here is definitionally the representation used by
the class-number endpoint.
-/

namespace Submission.ShafarevichKoch

open CategoryTheory
open scoped nonZeroDivisors

noncomputable section

set_option linter.style.haveILetI false

variable (F L : Type)
  [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]

local instance fractionalIdealActionInstance :
    MulDistribMulAction (L ≃ₐ[F] L) (FractionalIdealGroup L) :=
  fractionalIdealAction F L

/-- The integral representation on principal fractional ideals. -/
abbrev principalFractionalIdealRep : Rep ℤ (L ≃ₐ[F] L) :=
  EquivariantQuotient.subgroupRep
    (principalFractionalIdealSubgroup L)
    (principalFractionalIdeal_stable F L)

/-- The integral representation on all invertible fractional ideals. -/
abbrev fractionalIdealRep : Rep ℤ (L ≃ₐ[F] L) :=
  EquivariantQuotient.ambientRep
    (G := L ≃ₐ[F] L) (A := FractionalIdealGroup L)

/-- The canonical equivariant ideal-class short complex. -/
abbrev idealClassShortComplex : ShortComplex (Rep ℤ (L ≃ₐ[F] L)) :=
  EquivariantQuotient.shortComplex
    (principalFractionalIdealSubgroup L)
    (principalFractionalIdeal_stable F L)

/-- The quotient term is exactly the class-group representation used by the
terminal class-number vanishing theorem. -/
theorem idealClassShortComplex_X3 :
    (idealClassShortComplex F L).X₃ = classGroupRep F L :=
  rfl

/-- The ideal-class complex is short exact. -/
theorem idealClassShortExact :
    (idealClassShortComplex F L).ShortExact :=
  EquivariantQuotient.shortExact
    (principalFractionalIdealSubgroup L)
    (principalFractionalIdeal_stable F L)

/-- Under the terminal hypotheses, inclusion of principal fractional ideals
into all fractional ideals induces an isomorphism on Tate cohomology in
degree minus one. -/
def principalToFractionalTateNegOneIso
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hclass : ¬ 3 ∣ NumberField.classNumber L) :
    tateCohomology (principalFractionalIdealRep F L) (-1) ≅
      tateCohomology (fractionalIdealRep F L) (-1) := by
  apply tateInclusionIsoOfQuotientIsZero
    (idealClassShortExact F L) (-2)
  · simpa only [idealClassShortComplex_X3] using
      isZero_classGroup_tate_neg_two F L hP hclass
  · rw [idealClassShortComplex_X3]
    convert isZero_classGroup_tate_neg_one F L hP hclass using 1
    norm_num

end

end Submission.ShafarevichKoch
