import Submission.Tower.Cohomology.ChosenLocalInvariantCubeColor
import Submission.External.CFT.AlgebraicNumberTheory.Completion.Comparison
import Submission.External.CFT.LocalClassFieldTheory.ClassFormation.LocalBlocks.Tensor

/-!
# Transporting a chosen local cube to every place above it

For a Galois extension, a global element invariant modulo cubes is a local
cube at every place over a fixed base place as soon as it is a cube in the
one chosen algebraic localization.  The proof transports roots through the
actual conjugate completions and then through the comparison with concrete
adic completions.
-/

open scoped NumberField ValuativeRel NNReal
open NumberField IsDedekindDomain

namespace Submission.Tower.Cohomology

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

noncomputable section

variable (K L : Type) [Field K] [NumberField K]
  [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- The centre in `L` of the chosen extension of a finite place of `K`. -/
abbrev ChosenFinitePlaceCentre
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :=
  finitePlaceExtensionCentre (K := K) (L := L) v
    (chosenFinitePlaceExtension (L := L) v)

/-- The chosen algebraic localization, compared with the concrete adic
completion at its centre. -/
noncomputable def chosenFinitePlaceLocalizedAdicCompletionRingEquiv
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v ≃+*
      (ChosenFinitePlaceCentre K L v).adicCompletion L := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  exact
    (localizedCompletionEquivCompletion vK
      (RayClass.adicAbv_isNontrivial v) w).toRingEquiv.trans
      (finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) v w)

/-- The chosen local-to-adic comparison commutes with the copy of the
global extension field. -/
@[simp]
theorem chosenFinitePlaceLocalizedAdicCompletionRingEquiv_localization
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (x : L) :
    chosenFinitePlaceLocalizedAdicCompletionRingEquiv K L v
        (AbsoluteValue.toAlgebraicLocalization
          (HeightOneSpectrum.adicAbv K v)
          (chosenFinitePlaceExtension (L := L) v).1
          (chosenFinitePlaceExtension (L := L) v).2 x) =
      algebraMap L
        ((ChosenFinitePlaceCentre K L v).adicCompletion L) x := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  change
    finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) v w
        (localizedCompletionEquivCompletion vK
          (RayClass.adicAbv_isNontrivial v) w
          (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x)) = _
  rw [localizedCompletionEquivCompletion_coe,
    AbsoluteValue.toAlgebraicLocalization_apply,
    finitePlaceExtensionAdicCompletionRingEquiv_toCompletion]
  rfl

/-- A cube in the chosen localization is a cube in the concrete adic
completion at the chosen centre. -/
theorem chosenFinitePlace_localCube_implies_centreAdic_localCube
    (a : Lˣ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (ha : chosenFinitePlaceLocalizationUnitMap K L v a ∈
      chosenFinitePlaceCubePowerSubgroup K L v) :
    Units.map
          (algebraMap L
            ((ChosenFinitePlaceCentre K L v).adicCompletion L)).toMonoidHom a ∈
      (powMonoidHom 3 :
        ((ChosenFinitePlaceCentre K L v).adicCompletion L)ˣ →*
          ((ChosenFinitePlaceCentre K L v).adicCompletion L)ˣ).range := by
  obtain ⟨y, hy⟩ := ha
  rw [powMonoidHom_apply] at hy
  refine ⟨Units.map
    (chosenFinitePlaceLocalizedAdicCompletionRingEquiv K L v).toMonoidHom y, ?_⟩
  rw [powMonoidHom_apply]
  rw [← map_pow, hy]
  apply Units.ext
  exact chosenFinitePlaceLocalizedAdicCompletionRingEquiv_localization
    K L v (a : L)

omit [NumberField L] in
/-- A cube in the chosen algebraic localization is a cube in the ambient
absolute-value completion. -/
theorem chosenFinitePlace_localCube_implies_completion_localCube
    (a : Lˣ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (ha : chosenFinitePlaceLocalizationUnitMap K L v a ∈
      chosenFinitePlaceCubePowerSubgroup K L v) :
    let w := chosenFinitePlaceExtension (L := L) v
    letI := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    Units.map
          (AbsoluteValue.toCompletionAlgHom (K := K) w.1).toMonoidHom a ∈
      (powMonoidHom 3 : w.1.Completionˣ →* w.1.Completionˣ).range := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let e := localizedCompletionEquivCompletion vK
    (RayClass.adicAbv_isNontrivial v) w
  obtain ⟨y, hy⟩ := ha
  rw [powMonoidHom_apply] at hy
  refine ⟨Units.map e.toMonoidHom y, ?_⟩
  rw [powMonoidHom_apply, ← map_pow, hy]
  apply Units.ext
  change
    e (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 (a : L)) =
      AbsoluteValue.toCompletion w.1 (a : L)
  exact localizedCompletionEquivCompletion_coe vK
    (RayClass.adicAbv_isNontrivial v) w _

/-- If a global element is invariant modulo cubes, being a cube at the
chosen localization over `v` makes it a cube in the concrete adic
completion at every place of `L` above `v`. -/
theorem chosenFinitePlace_localCube_implies_all_above_localCube
    (a : Lˣ)
    (hinv : ∀ sigma : L ≃ₐ[K] L, ∃ b : Lˣ,
      Units.map sigma.toMonoidHom a / a = b ^ 3)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (ha : chosenFinitePlaceLocalizationUnitMap K L v a ∈
      chosenFinitePlaceCubePowerSubgroup K L v)
    (W : HeightOneSpectrum (NumberField.RingOfIntegers L))
    (hW : finitePlaceBelow (K := K) W = v) :
    Units.map (algebraMap L (W.adicCompletion L)).toMonoidHom a ∈
      (powMonoidHom 3 :
        (W.adicCompletion L)ˣ →* (W.adicCompletion L)ˣ).range := by
  let Wv : {W : HeightOneSpectrum (NumberField.RingOfIntegers L) //
      finitePlaceBelow (K := K) W = v} := ⟨W, hW⟩
  obtain ⟨w', hw'⟩ :=
    finitePlaceExtensionCentreInFibre_surjective
      (K := K) (L := L) v Wv
  have hcentre :
      finitePlaceExtensionCentre (K := K) (L := L) v w' = W := by
    exact congrArg Subtype.val hw'
  let vK := HeightOneSpectrum.adicAbv K v
  let w₀ := chosenFinitePlaceExtension (L := L) v
  let hvK : vK.IsNontrivial := RayClass.adicAbv_isNontrivial v
  obtain ⟨sigma, hsigma⟩ := absoluteValueConjugacy vK hvK w₀ w'
  subst w'
  let wc := absoluteValueExtensionConjugate vK w₀ sigma
  letI hK₀ := AbsoluteValue.extensionCompletionAlgebra (K := K) w₀.1
  letI : SMul K w₀.1.Completion := hK₀.toSMul
  letI : Algebra vK.Completion w₀.1.Completion :=
    AbsoluteValue.completionAlgebra vK w₀.1 w₀.2
  letI hKc := AbsoluteValue.extensionCompletionAlgebra (K := K) wc.1
  let to₀ := AbsoluteValue.toCompletionAlgHom (K := K) w₀.1
  let toc := AbsoluteValue.toCompletionAlgHom (K := K) wc.1
  let P₀ := (powMonoidHom 3 : w₀.1.Completionˣ →*
    w₀.1.Completionˣ).range
  have ha₀ : Units.map to₀.toMonoidHom a ∈ P₀ := by
    simpa only [vK, w₀, to₀, P₀] using
      chosenFinitePlace_localCube_implies_completion_localCube K L a v ha
  obtain ⟨b, hb⟩ := hinv sigma
  have hratio₀ :
      Units.map to₀.toMonoidHom
          (Units.map sigma.toMonoidHom a / a) ∈ P₀ := by
    refine ⟨Units.map to₀.toMonoidHom b, ?_⟩
    rw [powMonoidHom_apply]
    calc
      (Units.map to₀.toMonoidHom b) ^ 3 =
          Units.map to₀.toMonoidHom (b ^ 3) := by rw [map_pow]
      _ = Units.map to₀.toMonoidHom
          (Units.map sigma.toMonoidHom a / a) :=
        congrArg (Units.map to₀.toMonoidHom) hb.symm
  have hsigma₀ :
      Units.map to₀.toMonoidHom (Units.map sigma.toMonoidHom a) ∈ P₀ := by
    have heq :
        Units.map to₀.toMonoidHom (Units.map sigma.toMonoidHom a) =
          Units.map to₀.toMonoidHom
              (Units.map sigma.toMonoidHom a / a) *
            Units.map to₀.toMonoidHom a := by
      rw [map_div]
      simp
    rw [heq]
    exact P₀.mul_mem hratio₀ ha₀
  obtain ⟨z₀, hz₀⟩ := hsigma₀
  rw [powMonoidHom_apply] at hz₀
  let ec : wc.1.Completion ≃+* w₀.1.Completion :=
    conjugateExtensionCompletionRingEquiv vK w₀ sigma
  let ecUnits : wc.1.Completionˣ ≃* w₀.1.Completionˣ :=
    Units.mapEquiv ec.toMulEquiv
  have hac : Units.map toc.toMonoidHom a ∈
      (powMonoidHom 3 : wc.1.Completionˣ →* wc.1.Completionˣ).range := by
    refine ⟨ecUnits.symm z₀, ?_⟩
    rw [powMonoidHom_apply]
    apply ecUnits.injective
    calc
      ecUnits ((ecUnits.symm z₀) ^ 3) = z₀ ^ 3 := by simp
      _ = Units.map to₀.toMonoidHom
          (Units.map sigma.toMonoidHom a) := hz₀
      _ = ecUnits (Units.map toc.toMonoidHom a) := by
        apply Units.ext
        exact (conjugateExtensionCompletionRingEquiv_toCompletion
          vK w₀ sigma (a : L)).symm
  obtain ⟨zc, hzc⟩ := hac
  rw [powMonoidHom_apply] at hzc
  let eAdic := finitePlaceExtensionAdicCompletionRingEquiv
    (K := K) (L := L) v wc
  have haCentre :
      Units.map
          (algebraMap L
            ((finitePlaceExtensionCentre
              (K := K) (L := L) v wc).adicCompletion L)).toMonoidHom a ∈
        (powMonoidHom 3 :
          ((finitePlaceExtensionCentre
            (K := K) (L := L) v wc).adicCompletion L)ˣ →*
          ((finitePlaceExtensionCentre
            (K := K) (L := L) v wc).adicCompletion L)ˣ).range := by
    refine ⟨Units.map eAdic.toMonoidHom zc, ?_⟩
    rw [powMonoidHom_apply, ← map_pow, hzc]
    apply Units.ext
    exact finitePlaceExtensionAdicCompletionRingEquiv_toCompletion
      (K := K) (L := L) v wc (a : L)
  rw [hcentre] at haCentre
  exact haCentre

end

end Submission.Tower.Cohomology
