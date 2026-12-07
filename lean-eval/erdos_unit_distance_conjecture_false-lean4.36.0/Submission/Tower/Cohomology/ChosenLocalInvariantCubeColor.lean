import Submission.Tower.Cohomology.ChosenLocalInvariantCubeClassBound
import Submission.Tower.Cohomology.CyclotomicInvariantLocalCubeProductBound
import Submission.Tower.Cohomology.UnramifiedIdeleOutsideH2

/-!
# Chosen local invariant cube colors

This file packages the global-to-local unit map and the two nested subgroups
used by the finite-stage local obstruction.  Naming these dependent objects
keeps later Frobenius/localization proofs from repeatedly unfolding the full
chosen-completion construction.
-/

open scoped NumberField ValuativeRel NNReal
open NumberField IsDedekindDomain

namespace Submission.Tower.Cohomology

set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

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

/-- Localization of global extension-field units at the chosen place over a
base finite place. -/
noncomputable def chosenFinitePlaceLocalizationUnitMap
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Lˣ →*
      (ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v)ˣ :=
  Units.map (AbsoluteValue.toAlgebraicLocalization
    (HeightOneSpectrum.adicAbv K v)
    (chosenFinitePlaceExtension (L := L) v).1
    (chosenFinitePlaceExtension (L := L) v).2)

/-- Cubes in the chosen localized unit group. -/
noncomputable def chosenFinitePlaceCubePowerSubgroup
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Subgroup
      (ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v)ˣ :=
  (powMonoidHom 3 :
    (ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v)ˣ →*
      (ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v)ˣ).range

/-- Arithmetic Frobenius at the chosen unramified localization. -/
noncomputable def chosenFinitePlaceArithmeticFrobenius
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Gal(
      ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v /
      ChosenFinitePlaceBaseCompletion (K := K) v) := by
  let Kloc := ChosenFinitePlaceBaseCompletion (K := K) v
  let Eloc := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  letI : IsUnramifiedValuedExtension Kloc Eloc := by
    exact chosenFinitePlaceIsUnramified_of_everywhereUnramified hunram v
  exact arithmeticFrobeniusOfUnramifiedValuation Kloc Eloc

/-- The multiplicative Frobenius coboundary `a ↦ Frob(a) / a` on chosen
localized units. -/
noncomputable def chosenFinitePlaceFrobeniusCoboundaryHom
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v)ˣ →*
      (ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v)ˣ :=
  Units.map
      (chosenFinitePlaceArithmeticFrobenius K L hunram v).toMonoidHom /
    MonoidHom.id _

/-- Local units whose cube class is fixed by arithmetic Frobenius. -/
noncomputable def chosenFinitePlaceInvariantCubeSubgroup
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Subgroup
      (ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v)ˣ :=
  (chosenFinitePlaceCubePowerSubgroup K L v).comap
    (chosenFinitePlaceFrobeniusCoboundaryHom K L hunram v)

/-- A global unit that is invariant modulo cubes localizes to the chosen
invariant cube subgroup.  The proof uses the actual decomposition-group
equivalence and its compatibility with the canonical localization map. -/
theorem chosenFinitePlaceLocalization_mem_invariantCubeSubgroup
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (a : Lˣ)
    (hinv : ∀ sigma : L ≃ₐ[K] L, ∃ b : Lˣ,
      Units.map sigma a / a = b ^ 3)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    chosenFinitePlaceLocalizationUnitMap K L v a ∈
      chosenFinitePlaceInvariantCubeSubgroup K L hunram v := by
  let Kloc := ChosenFinitePlaceBaseCompletion (K := K) v
  let Eloc := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  let sigma : Gal(Eloc / Kloc) :=
    chosenFinitePlaceArithmeticFrobenius K L hunram v
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let loc : L →+* Eloc :=
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  let eLocal : absoluteValueDecompositionGroup K w.1 ≃*
      Gal(Eloc / Kloc) :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK (RayClass.adicAbv_isNontrivial v) w
  let deltaD : absoluteValueDecompositionGroup K w.1 :=
    eLocal.symm sigma
  let delta : Gal(L / K) := deltaD
  obtain ⟨b, hb⟩ := hinv delta
  change Units.map sigma.toMonoidHom (Units.map loc a) /
      Units.map loc a ∈
    (powMonoidHom 3 : Elocˣ →* Elocˣ).range
  refine ⟨Units.map loc b, ?_⟩
  have hcomm :
      Units.map sigma.toMonoidHom (Units.map loc a) =
        Units.map loc (Units.map delta.toMonoidHom a) := by
    apply Units.ext
    change sigma (loc (a : L)) = loc (delta (a : L))
    have h :=
      localizationRamificationGroups_decompositionGroupEquiv_toLocalization
        vK (RayClass.adicAbv_isNontrivial v) w deltaD (a : L)
    change eLocal deltaD (loc (a : L)) = loc (delta (a : L)) at h
    rw [show eLocal deltaD = sigma by
      exact eLocal.apply_symm_apply sigma] at h
    exact h
  change (Units.map loc b) ^ 3 =
    Units.map sigma.toMonoidHom (Units.map loc a) *
      (Units.map loc a)⁻¹
  rw [hcomm]
  change Units.map delta.toMonoidHom a / a = b ^ 3 at hb
  calc
    (Units.map loc.toMonoidHom b) ^ 3 =
        Units.map loc.toMonoidHom (b ^ 3) := by rw [map_pow]
    _ = Units.map loc.toMonoidHom
        (Units.map delta.toMonoidHom a / a) :=
      congrArg (Units.map loc.toMonoidHom) hb.symm
    _ = Units.map loc.toMonoidHom
          (Units.map delta.toMonoidHom a) *
        (Units.map loc.toMonoidHom a)⁻¹ := by
      rw [map_div, div_eq_mul_inv]

/-- Every local cube belongs to the invariant-cube subgroup. -/
theorem chosenFinitePlaceCubePowerSubgroup_le_invariantCubeSubgroup
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    chosenFinitePlaceCubePowerSubgroup K L v ≤
      chosenFinitePlaceInvariantCubeSubgroup K L hunram v := by
  rintro _ ⟨a, rfl⟩
  let sigma := chosenFinitePlaceArithmeticFrobenius K L hunram v
  change Units.map sigma.toMonoidHom (a ^ 3) / a ^ 3 ∈
    (powMonoidHom 3 :
      (ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v)ˣ →*
        (ChosenFinitePlaceLocalizedCompletion
          (K := K) (L := L) v)ˣ).range
  refine ⟨Units.map sigma.toMonoidHom a / a, ?_⟩
  change (Units.map sigma.toMonoidHom a / a) ^ 3 =
    Units.map sigma.toMonoidHom (a ^ 3) / a ^ 3
  rw [map_pow, div_pow]

/-- The invariant local cube class at the chosen completion. -/
abbrev ChosenFinitePlaceInvariantCubeClass
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :=
  chosenFinitePlaceInvariantCubeSubgroup K L hunram v ⧸
    (chosenFinitePlaceCubePowerSubgroup K L v).subgroupOf
      (chosenFinitePlaceInvariantCubeSubgroup K L hunram v)

/-- The local invariant-cube color of a globally invariant-modulo-cubes
unit. -/
noncomputable def chosenFinitePlaceInvariantCubeColor
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (a : Lˣ)
    (hinv : ∀ sigma : L ≃ₐ[K] L, ∃ b : Lˣ,
      Units.map sigma a / a = b ^ 3)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    ChosenFinitePlaceInvariantCubeClass K L hunram v :=
  QuotientGroup.mk'
    ((chosenFinitePlaceCubePowerSubgroup K L v).subgroupOf
      (chosenFinitePlaceInvariantCubeSubgroup K L hunram v))
    ⟨chosenFinitePlaceLocalizationUnitMap K L v a,
      chosenFinitePlaceLocalization_mem_invariantCubeSubgroup
        K L hunram a hinv v⟩

/-- Equality of chosen local colors says exactly that the quotient of the two
localized radicands is a cube. -/
theorem chosenFinitePlaceInvariantCubeColor_eq_implies_div_mem_cubePower
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (a b : Lˣ)
    (hinvA : ∀ sigma : L ≃ₐ[K] L, ∃ c : Lˣ,
      Units.map sigma a / a = c ^ 3)
    (hinvB : ∀ sigma : L ≃ₐ[K] L, ∃ c : Lˣ,
      Units.map sigma b / b = c ^ 3)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (heq : chosenFinitePlaceInvariantCubeColor K L hunram a hinvA v =
      chosenFinitePlaceInvariantCubeColor K L hunram b hinvB v) :
    chosenFinitePlaceLocalizationUnitMap K L v (a / b) ∈
      chosenFinitePlaceCubePowerSubgroup K L v := by
  have hmem := QuotientGroup.eq_iff_div_mem.mp heq
  change chosenFinitePlaceLocalizationUnitMap K L v a /
      chosenFinitePlaceLocalizationUnitMap K L v b ∈
    chosenFinitePlaceCubePowerSubgroup K L v at hmem
  simpa only [map_div] using hmem

/-- Inclusion of invariant cube representatives induces a map from the
invariant local color to the full local cube-class group. -/
noncomputable def chosenFinitePlaceInvariantCubeClassMap
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    ChosenFinitePlaceInvariantCubeClass K L hunram v →*
      (ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v)ˣ ⧸
        chosenFinitePlaceCubePowerSubgroup K L v :=
  QuotientGroup.map
    ((chosenFinitePlaceCubePowerSubgroup K L v).subgroupOf
      (chosenFinitePlaceInvariantCubeSubgroup K L hunram v))
    (chosenFinitePlaceCubePowerSubgroup K L v)
    (chosenFinitePlaceInvariantCubeSubgroup K L hunram v).subtype
    (by
      intro x hx
      exact hx)

/-- The map from invariant local colors to all local cube classes is
injective. -/
theorem chosenFinitePlaceInvariantCubeClassMap_injective
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Function.Injective
      (chosenFinitePlaceInvariantCubeClassMap K L hunram v) := by
  intro q r hqr
  induction q using QuotientGroup.induction_on' with
  | _ x =>
      induction r using QuotientGroup.induction_on' with
      | _ y =>
          apply QuotientGroup.eq_iff_div_mem.mpr
          change (x.1 / y.1) ∈ chosenFinitePlaceCubePowerSubgroup K L v
          apply QuotientGroup.eq_iff_div_mem.mp
          change
            ((x.1 :
                (ChosenFinitePlaceLocalizedCompletion
                  (K := K) (L := L) v)ˣ) :
              (ChosenFinitePlaceLocalizedCompletion
                (K := K) (L := L) v)ˣ ⧸
                  chosenFinitePlaceCubePowerSubgroup K L v) =
            (y.1 :
              (ChosenFinitePlaceLocalizedCompletion
                (K := K) (L := L) v)ˣ) at hqr
          exact hqr

/-- The invariant local cube-color space is genuinely finite.  It injects
into the full cube-class group of the chosen nonarchimedean local field. -/
noncomputable instance finite_chosenFinitePlaceInvariantCubeClass
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Finite (ChosenFinitePlaceInvariantCubeClass K L hunram v) := by
  let Eloc := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let loc : L →+* Eloc :=
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  have hfiniteFull : Finite
      (Elocˣ ⧸ (powMonoidHom 3 : Elocˣ →* Elocˣ).range) :=
    finite_nthPowerQuotient_of_natCast_ne_zero Eloc 3 (by
      intro hzero
      have hzeroL : (3 : L) = 0 :=
        loc.injective (by
          calc
            loc (3 : L) = (3 : Eloc) := by
              exact map_natCast loc 3
            _ = 0 := hzero
            _ = loc (0 : L) := (map_zero _).symm)
      norm_num at hzeroL)
  letI : Finite
      ((ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v)ˣ ⧸
        chosenFinitePlaceCubePowerSubgroup K L v) := by
    change Finite
      (Elocˣ ⧸ (powMonoidHom 3 : Elocˣ →* Elocˣ).range)
    exact hfiniteFull
  exact Finite.of_injective
    (chosenFinitePlaceInvariantCubeClassMap K L hunram v)
    (chosenFinitePlaceInvariantCubeClassMap_injective K L hunram v)

/-- The explicit chosen invariant subgroup is the cyclic-action subgroup used
by the previously proved relative-index bound. -/
theorem chosenFinitePlaceInvariantCubeSubgroup_eq_invariantPowerRepresentative
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    let Kloc := ChosenFinitePlaceBaseCompletion (K := K) v
    let Eloc := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
    letI : IsUnramifiedValuedExtension Kloc Eloc := by
      exact chosenFinitePlaceIsUnramified_of_everywhereUnramified hunram v
    letI : MulDistribMulAction (Gal(Eloc / Kloc)) Elocˣ :=
      galoisGroupFieldUnitsMulDistribMulAction Kloc Eloc
    chosenFinitePlaceInvariantCubeSubgroup K L hunram v =
      invariantPowerRepresentativeSubgroup
        (G := Gal(Eloc / Kloc)) (A := Elocˣ) 3
          (arithmeticFrobeniusOfUnramifiedValuation Kloc Eloc) := by
  dsimp only
  apply Subgroup.ext
  intro a
  rfl

/-- The cardinal of the actual local color type is exactly the relative index
bounded by `chosenFinitePlaceInvariantCubeClassIndex`. -/
theorem chosenFinitePlaceInvariantCubeClass_natCard_eq_index
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Nat.card (ChosenFinitePlaceInvariantCubeClass K L hunram v) =
      chosenFinitePlaceInvariantCubeClassIndex K L hunram v := by
  unfold chosenFinitePlaceInvariantCubeClassIndex
  dsimp only
  rw [← chosenFinitePlaceInvariantCubeSubgroup_eq_invariantPowerRepresentative
    K L hunram v]
  rfl

end

end Submission.Tower.Cohomology
