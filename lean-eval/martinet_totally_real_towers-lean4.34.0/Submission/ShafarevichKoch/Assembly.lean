import Submission.ShafarevichKoch.UnitBound
import Submission.ShafarevichKoch.UniversalCoefficient

/-!
# Assembly of the finite Shafarevich--Koch estimate

The universal-coefficient calculation reduces the selected bound to the
character group of integral degree-two group homology.  This file records
the final, lossless linear-algebra step: an injective arithmetic comparison
from those Schur characters to characters of the base-unit norm quotient is
enough to obtain the required `+ 2` estimate.

The construction and injectivity of that comparison are the remaining
Tate--Nakayama/idèle-class part of the controller-approved natural proof.
-/

namespace Submission.ShafarevichKoch

open UniversalCoefficient

set_option linter.style.haveILetI false

noncomputable section

variable (F L : Type)
  [Field F] [Field L] [NumberField F] [NumberField L]
  [NumberField.IsTotallyReal F] [Algebra F L] [IsGalois F L]

local instance unitNormQuotientCharactersModule :
    Module (ZMod 3) (UnitNormQuotientCharacters F L) :=
  @AddMonoidHom.instModule (ZMod 3)
    (Additive (UnitQuotient F (unitNormImage F L))) (ZMod 3)
    inferInstance inferInstance inferInstance inferInstance

omit [IsGalois F L] in
/-- The numerical Schur-character bound supplied by an injective comparison
with characters of the actual unit-norm quotient. -/
theorem schurCharacters_finrank_le_two_of_unitNorm_injection
    (hcubic : Module.finrank ℚ F = 3)
    (comparison :
      SchurCharacters (L ≃ₐ[F] L) →ₗ[ZMod 3]
        UnitNormQuotientCharacters F L)
    (hcomparison : Function.Injective comparison) :
    Module.finrank (ZMod 3) (SchurCharacters (L ≃ₐ[F] L)) ≤ 2 := by
  have hodd : Odd (Module.finrank ℚ F) := by
    rw [hcubic]
    decide
  let e := unitCubeQuotientEquivModThree F hodd
  let _ : Finite (UnitCubeQuotient F) :=
    Finite.of_injective e.toEquiv e.injective
  let _ : Module.Finite (ZMod 3) (UnitCubeQuotientAdd F) :=
    Module.Finite.of_finite
  let _ : Module.Finite (ZMod 3) (UnitNormQuotientCharacters F L) :=
    Module.Finite.of_injective
      (unitQuotientCharacterPullback F (unitNormImage F L))
      (unitQuotientCharacterPullback_injective F (unitNormImage F L))
  calc
    Module.finrank (ZMod 3) (SchurCharacters (L ≃ₐ[F] L)) ≤
        Module.finrank (ZMod 3) (UnitNormQuotientCharacters F L) :=
      LinearMap.finrank_le_finrank_of_injective hcomparison
    _ ≤ 2 := cubic_unitNormQuotientCharacters_finrank_le_two F hcubic L

omit [IsGalois F L] in
/-- Once the arithmetic comparison is injective, the UCT estimate and the
cubic unit calculation assemble to the exact cohomological inequality. -/
theorem cohomology_bound_of_unitNorm_injection
    (hcubic : Module.finrank ℚ F = 3)
    (comparison :
      SchurCharacters (L ≃ₐ[F] L) →ₗ[ZMod 3]
        UnitNormQuotientCharacters F L)
    (hcomparison : Function.Injective comparison) :
    Module.finrank (ZMod 3)
        (groupCohomology.H2
          (Rep.trivial (ZMod 3) (L ≃ₐ[F] L) (ZMod 3))) ≤
      Module.finrank (ZMod 3)
          (groupCohomology.H1
            (Rep.trivial (ZMod 3) (L ≃ₐ[F] L) (ZMod 3))) + 2 := by
  letI : Fintype (L ≃ₐ[F] L) := Fintype.ofFinite (L ≃ₐ[F] L)
  exact (uct_finrank_bound (G := L ≃ₐ[F] L)).trans
    (Nat.add_le_add_left
      (schurCharacters_finrank_le_two_of_unitNorm_injection
        F L hcubic comparison hcomparison)
      (Module.finrank (ZMod 3)
        (groupCohomology.H1
          (Rep.trivial (ZMod 3) (L ≃ₐ[F] L) (ZMod 3)))))

end

end Submission.ShafarevichKoch
