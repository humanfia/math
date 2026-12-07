import Submission.Tower.Cohomology.CyclicInvariantPowerClassBound
import Submission.External.CFT.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.ChosenPlaceAction
import Submission.External.CFT.LocalFieldTheory.NonarchimedeanLocalField.UnramifiedFrobenius
import Submission.External.CFT.LocalFieldTheory.NonarchimedeanLocalField.PowerClassFiniteness
import Mathlib.GroupTheory.PGroup

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open scoped NumberField ValuativeRel NNReal
open NumberField IsDedekindDomain

namespace Submission.Tower.Cohomology

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField
open CyclicCohomology.ProfiniteCohomology.Herbrand

noncomputable section

variable (K L : Type) [Field K] [NumberField K]
  [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- At a chosen unramified finite place of a global Galois three-extension,
the invariant local cube-class quotient costs at most one extra factor of
three over the base local cube-class quotient. -/
theorem chosenFinitePlace_invariantCubeClass_relIndex_le
    (hthree : IsPGroup 3 Gal(L / K))
    (zeta : K) (hzeta : IsPrimitiveRoot zeta 3)
    (w0 : HeightOneSpectrum (𝓞 K))
    (hunram : ChosenFinitePlaceIsUnramified (K := K) (L := L) w0) :
    let Kloc := ChosenFinitePlaceBaseCompletion (K := K) w0
    let Eloc := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w0
    letI : IsUnramifiedValuedExtension Kloc Eloc := by
      simpa [Kloc, Eloc, ChosenFinitePlaceIsUnramified] using hunram
    let sigma := arithmeticFrobeniusOfUnramifiedValuation Kloc Eloc
    letI : MulDistribMulAction (Gal(Eloc / Kloc)) Elocˣ :=
      galoisGroupFieldUnitsMulDistribMulAction Kloc Eloc
    (powMonoidHom 3 : Elocˣ →* Elocˣ).range.relIndex
        (invariantPowerRepresentativeSubgroup
          (G := Gal(Eloc / Kloc)) (A := Elocˣ) 3 sigma) ≤
      Nat.card (Klocˣ ⧸ (powMonoidHom 3 : Klocˣ →* Klocˣ).range) * 3 := by
  dsimp only
  let Kloc := ChosenFinitePlaceBaseCompletion (K := K) w0
  let Eloc := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w0
  letI : IsUnramifiedValuedExtension Kloc Eloc := by
    simpa [Kloc, Eloc, ChosenFinitePlaceIsUnramified] using hunram
  letI : MulDistribMulAction (Gal(Eloc / Kloc)) Elocˣ :=
    galoisGroupFieldUnitsMulDistribMulAction Kloc Eloc
  letI := AlgEquiv.fintype Kloc Eloc
  let sigma := arithmeticFrobeniusOfUnramifiedValuation Kloc Eloc
  have hgen : ∀ g : Gal(Eloc / Kloc), g ∈ Subgroup.zpowers sigma := by
    exact arithmeticFrobeniusOfUnramifiedValuation_generates Kloc Eloc
  let vK := HeightOneSpectrum.adicAbv K w0
  let w := chosenFinitePlaceExtension (L := L) w0
  let D := ChosenFinitePlaceDecompositionGroup (K := K) (L := L) w0
  let eLocal := decompositionGroupEquivAlgebraicLocalizationAut
    vK (RayClass.adicAbv_isNontrivial w0) w
  have hD : IsPGroup 3 D := hthree.to_subgroup D
  have hlocal : IsPGroup 3 Gal(Eloc / Kloc) := by
    exact hD.of_surjective eLocal.toMonoidHom eLocal.surjective
  have hcard : Fintype.card (Gal(Eloc / Kloc)) = 1 ∨
      3 ∣ Fintype.card (Gal(Eloc / Kloc)) := by
    letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hlocal
    have hm' : Fintype.card (Gal(Eloc / Kloc)) = 3 ^ m := by
      simpa using hm
    cases m with
    | zero => left; simpa using hm'
    | succ m =>
        right
        rw [hm', pow_succ]
        exact dvd_mul_left 3 (3 ^ m)
  letI : Finite (Klocˣ ⧸ (powMonoidHom 3 : Klocˣ →* Klocˣ).range) :=
    finite_nthPowerQuotient_of_natCast_ne_zero Kloc 3 (by
      intro hzero
      have hzeroK : (3 : K) = 0 :=
        (algebraMap K Kloc).injective (by
          calc
            algebraMap K Kloc (3 : K) = (3 : Kloc) := by
              exact map_natCast (algebraMap K Kloc) 3
            _ = 0 := hzero
            _ = algebraMap K Kloc (0 : K) := (map_zero _).symm)
      norm_num at hzeroK)
  have hzetaLoc : IsPrimitiveRoot (algebraMap K Kloc zeta) 3 :=
    hzeta.map_of_injective (algebraMap K Kloc).injective
  exact galois_invariantCubeClass_relIndex_le_of_card
    Kloc Eloc (algebraMap K Kloc zeta) hzetaLoc sigma hgen hcard

end

end Submission.Tower.Cohomology
