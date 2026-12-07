import Submission.Tower.Cohomology.ChosenLocalInvariantCubeClassBound
import Submission.Tower.Cohomology.UnramifiedIdeleOutsideH2
import Submission.Tower.CyclotomicThreeLocalPowerBound
import Submission.External.CFT.AlgebraicNumberTheory.Adele.IntegralTensorSupport.FinitePlaceCompletion
import Submission.External.CFT.LocalFieldTheory.GroupTheory.PowerIndex

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open scoped NumberField ValuativeRel NNReal
open NumberField IsDedekindDomain

namespace Submission.Tower.Cohomology

open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField
open CyclicCohomology.ProfiniteCohomology.Herbrand

noncomputable section

variable (K L : Type) [Field K] [NumberField K]
  [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- The local invariant cube-class index at the chosen completion of an
everywhere-unramified finite Galois extension. -/
noncomputable def chosenFinitePlaceInvariantCubeClassIndex
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (v : HeightOneSpectrum (𝓞 K)) : ℕ := by
  let Kloc := ChosenFinitePlaceBaseCompletion (K := K) v
  let Eloc := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  letI : IsUnramifiedValuedExtension Kloc Eloc := by
    exact chosenFinitePlaceIsUnramified_of_everywhereUnramified hunram v
  letI : MulDistribMulAction (Gal(Eloc / Kloc)) Elocˣ :=
    galoisGroupFieldUnitsMulDistribMulAction Kloc Eloc
  let sigma := arithmeticFrobeniusOfUnramifiedValuation Kloc Eloc
  exact (powMonoidHom 3 : Elocˣ →* Elocˣ).range.relIndex
    (invariantPowerRepresentativeSubgroup
      (G := Gal(Eloc / Kloc)) (A := Elocˣ) 3 sigma)

/-- The absolute-value completion used for chosen localization and the
concrete adic completion have equivalent cube-power quotients. -/
theorem chosenBaseCompletion_cubePowerQuotient_natCard_eq_adic
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card
        ((ChosenFinitePlaceBaseCompletion (K := K) v)ˣ ⧸
          (powMonoidHom 3 :
            (ChosenFinitePlaceBaseCompletion (K := K) v)ˣ →*
              (ChosenFinitePlaceBaseCompletion (K := K) v)ˣ).range) =
      Nat.card
        ((v.adicCompletion K)ˣ ⧸
          (powMonoidHom 3 :
            (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range) := by
  let e : (ChosenFinitePlaceBaseCompletion (K := K) v)ˣ ≃*
      (v.adicCompletion K)ˣ :=
    Units.mapEquiv (relativeFinitePlaceCompletionAlgEquiv v).toMulEquiv
  exact Nat.card_congr
    (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv
      (ChosenFinitePlaceBaseCompletion (K := K) v)ˣ
      (v.adicCompletion K)ˣ 3 e).toEquiv

theorem chosenFinitePlaceInvariantCubeClassIndex_le
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (hthree : IsPGroup 3 Gal(L / K))
    (zeta : K) (hzeta : IsPrimitiveRoot zeta 3)
    (v : HeightOneSpectrum (𝓞 K)) :
    chosenFinitePlaceInvariantCubeClassIndex K L hunram v ≤
      Nat.card
          ((v.adicCompletion K)ˣ ⧸
            (powMonoidHom 3 :
              (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range) * 3 := by
  unfold chosenFinitePlaceInvariantCubeClassIndex
  calc
    _ ≤ Nat.card
          ((ChosenFinitePlaceBaseCompletion (K := K) v)ˣ ⧸
            (powMonoidHom 3 :
              (ChosenFinitePlaceBaseCompletion (K := K) v)ˣ →*
                (ChosenFinitePlaceBaseCompletion (K := K) v)ˣ).range) * 3 :=
      chosenFinitePlace_invariantCubeClass_relIndex_le
        K L hthree zeta hzeta v
          (chosenFinitePlaceIsUnramified_of_everywhereUnramified hunram v)
    _ = _ := by
      rw [chosenBaseCompletion_cubePowerQuotient_natCard_eq_adic K v]

theorem chosenFinitePlaceInvariantCubeClassIndex_product_le
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (hthree : IsPGroup 3 Gal(L / K))
    (zeta : K) (hzeta : IsPrimitiveRoot zeta 3)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (∏ v : ↥S, chosenFinitePlaceInvariantCubeClassIndex K L hunram v.1) ≤
      (∏ v : ↥S,
          Nat.card
            ((v.1.adicCompletion K)ˣ ⧸
              (powMonoidHom 3 :
                (v.1.adicCompletion K)ˣ →*
                  (v.1.adicCompletion K)ˣ).range)) *
        3 ^ S.card := by
  calc
    (∏ v : ↥S, chosenFinitePlaceInvariantCubeClassIndex K L hunram v.1) ≤
        ∏ v : ↥S,
          (Nat.card
            ((v.1.adicCompletion K)ˣ ⧸
              (powMonoidHom 3 :
                (v.1.adicCompletion K)ˣ →*
                  (v.1.adicCompletion K)ˣ).range) * 3) := by
      exact Finset.prod_le_prod' fun (v : ↥S) _ ↦
        chosenFinitePlaceInvariantCubeClassIndex_le
          K L hunram hthree zeta hzeta v.1
    _ = (∏ v : ↥S,
          Nat.card
            ((v.1.adicCompletion K)ˣ ⧸
              (powMonoidHom 3 :
                (v.1.adicCompletion K)ˣ →*
                  (v.1.adicCompletion K)ˣ).range)) *
        3 ^ S.card := by
      rw [Finset.prod_mul_distrib]
      simp

/-- For the cyclotomic cubic base, the total invariant local obstruction at
the places above three is at most `3^24`: the existing `3^18` local power
bound and at most six cyclic obstruction factors. -/
theorem cyclotomicThree_invariantLocalCubeClassIndex_product_le
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3)
    (E : Type) [Field E] [NumberField E]
    [Algebra (CyclotomicField 3 F) E]
    [FiniteDimensional (CyclotomicField 3 F) E]
    [IsGalois (CyclotomicField 3 F) E]
    (hunram : Submission.Tower.IsEverywhereUnramified
      (CyclotomicField 3 F) E)
    (hthree : IsPGroup 3 Gal(E / CyclotomicField 3 F))
    (S : Finset (HeightOneSpectrum (𝓞 (CyclotomicField 3 F))))
    (hS : ∀ v : HeightOneSpectrum (𝓞 (CyclotomicField 3 F)),
      v.asIdeal ∣ Ideal.span {((3 : ℕ) : 𝓞 (CyclotomicField 3 F))} → v ∈ S)
    (hcard : S.card ≤ 6) :
    (∏ v : ↥S,
        chosenFinitePlaceInvariantCubeClassIndex
          (CyclotomicField 3 F) E hunram v.1) ≤ 3 ^ 24 := by
  let K := CyclotomicField 3 F
  let zeta : K := IsCyclotomicExtension.zeta 3 F K
  have hzeta : IsPrimitiveRoot zeta 3 :=
    IsCyclotomicExtension.zeta_spec 3 F K
  calc
    (∏ v : ↥S,
        chosenFinitePlaceInvariantCubeClassIndex K E hunram v.1) ≤
      (∏ v : ↥S,
          Nat.card
            ((v.1.adicCompletion K)ˣ ⧸
              (powMonoidHom 3 :
                (v.1.adicCompletion K)ˣ →*
                  (v.1.adicCompletion K)ˣ).range)) *
        3 ^ S.card :=
      chosenFinitePlaceInvariantCubeClassIndex_product_le
        K E hunram hthree zeta hzeta S
    _ ≤ 3 ^ 18 * 3 ^ 6 := by
      exact Nat.mul_le_mul
        (Submission.Tower.cyclotomicThree_finitePlace_cubicPowerQuotient_product_le
          F hcubic S hS hcard)
        (Nat.pow_le_pow_right (by norm_num) hcard)
    _ = 3 ^ 24 := by norm_num [← pow_add]

end

end Submission.Tower.Cohomology
