import Submission.External.CFT.GlobalClassFieldTheory.ClassFieldAxiom.CyclicIdeleClassNormIndex
import Submission.External.CFT.CyclicCohomology.GaloisCohomology

/-!
# Degree-one vanishing for an actual cyclic relative idèle class group

The global cyclic norm-index theorem gives vanishing of Tate degree minus one
for the concrete relative idèle class representation.  Finite cyclic
periodicity transports this directly to ordinary degree-one group cohomology.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits
open RelativeIdeleGroup.Cohomology
open CyclicCohomology
open GlobalClassFieldTheory.ClassFieldAxiom

set_option linter.style.haveILetI false

noncomputable section

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- If a supplied automorphism generates the actual finite Galois group, the
concrete relative idèle class representation has vanishing `H¹`. -/
theorem actualRelativeIdeleClass_hOne_isZero_cyclic
    (sigma : L ≃ₐ[K] L)
    (hsigma : ∀ tau : L ≃ₐ[K] L,
      tau ∈ Subgroup.zpowers sigma) :
    letI := ideleClassMulDistribMulAction K L
    IsZero (groupCohomology
      (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L)) 1) := by
  letI := ideleClassMulDistribMulAction K L
  let A := Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
    (RelativeIdeleGroup.ClassGroup K L)
  have hminus : IsZero (tateCohomology A (-1)) := by
    have hsub : Subsingleton (tateCohomology A (-1)) := by
      change Subsingleton (Multiplicative (tateCohomology A (-1)))
      exact ideleClass_tateHMinusOne_subsingleton_cyclic
        K L sigma hsigma
    letI := hsub
    exact ModuleCat.isZero_of_subsingleton _
  exact hminus.of_iso
    (cyclic_H1_iso_HminusOne A sigma hsigma)

end

end Submission.Tower.Cohomology
