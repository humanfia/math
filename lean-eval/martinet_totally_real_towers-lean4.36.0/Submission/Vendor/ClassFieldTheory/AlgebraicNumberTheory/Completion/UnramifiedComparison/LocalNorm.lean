/- Vendored source; module import paths mechanically relocated under Submission.Vendor. -/
import Submission.Vendor.ClassFieldTheory.AlgebraicNumberTheory.Completion.ChosenLocalization
import Submission.Vendor.ClassFieldTheory.LocalClassFieldTheory.Finite.Unramified.Norm
import Submission.Compat.Completion
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

set_option autoImplicit false

/-!
# Local norms at an unramified chosen finite place

This file proves that the concrete adic integer units lie in the actual local
norm subgroup of the chosen localized completion.
-/

open scoped NumberField Classical NNReal ValuativeRel
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- At a chosen finite place which is unramified in `L`, every concrete
adic integer unit is an actual norm from the chosen localization. -/
theorem adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
    (v₀ : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v₀) :
    (v₀.adicCompletionIntegers K).units ≤
      chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v₀ := by
  let vK := HeightOneSpectrum.adicAbv K v₀
  let E :=
    ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v₀
  let :
      IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
        vK.UCompletion E := by
    simpa [ChosenFinitePlaceIsUnramified] using hunram
  intro x hx
  let e :=
    finitePlaceCompletionUnitsContinuousMulEquiv v₀
  let x₀ : vK.UCompletionˣ := e.symm x
  have hx₀map : e x₀ = x :=
    e.apply_symm_apply x
  rw [Submonoid.mem_units_iff] at hx
  have hx₀norm :
      ‖(x₀ : vK.UCompletion)‖ ≤ 1 := by
    have hval :=
      congrArg
        (fun q : (v₀.adicCompletion K)ˣ =>
          (q : v₀.adicCompletion K)) hx₀map
    have hnorm :
        ‖finitePlaceCompletionRingHom v₀
            (x₀ : vK.UCompletion)‖ =
          ‖(x₀ : vK.UCompletion)‖ :=
      (finitePlaceCompletionRingHom_isometry v₀).norm_map_of_map_zero
        (map_zero (finitePlaceCompletionRingHom v₀)) _
    rw [← hnorm]
    rw [show finitePlaceCompletionRingHom v₀
          (x₀ : vK.UCompletion) = (x : v₀.adicCompletion K) by
      exact hval]
    exact norm_le_one_of_mem_adicCompletionIntegers v₀ hx.1
  have hx₀invnorm :
      ‖((x₀⁻¹ : vK.UCompletionˣ) : vK.UCompletion)‖ ≤ 1 := by
    have hval :=
      congrArg
        (fun q : (v₀.adicCompletion K)ˣ =>
          (q : v₀.adicCompletion K))
        (congrArg Inv.inv hx₀map)
    have hnorm :
        ‖finitePlaceCompletionRingHom v₀
            ((x₀⁻¹ : vK.UCompletionˣ) : vK.UCompletion)‖ =
          ‖((x₀⁻¹ : vK.UCompletionˣ) : vK.UCompletion)‖ :=
      (finitePlaceCompletionRingHom_isometry v₀).norm_map_of_map_zero
        (map_zero (finitePlaceCompletionRingHom v₀)) _
    rw [← hnorm]
    rw [show finitePlaceCompletionRingHom v₀
          ((x₀⁻¹ : vK.UCompletionˣ) : vK.UCompletion) =
        ((x⁻¹ : (v₀.adicCompletion K)ˣ) :
          v₀.adicCompletion K) by
      exact hval]
    exact norm_le_one_of_mem_adicCompletionIntegers v₀ hx.2
  have hBaseMem (a : vK.UCompletion) :
      a ∈ 𝒪[vK.UCompletion] ↔ ‖a‖ ≤ 1 := by
    simpa [vK] using
      (finitePlaceCompletion_mem_integers_iff_norm_le_one
        vK (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀) a)
  let x₀O : 𝒪[vK.UCompletion]ˣ :=
    { val := ⟨x₀, (hBaseMem (x₀ : vK.UCompletion)).2 hx₀norm⟩
      inv :=
        ⟨x₀⁻¹,
          by
            simpa using
              (hBaseMem
                ((x₀⁻¹ : vK.UCompletionˣ) :
                  vK.UCompletion)).2 hx₀invnorm⟩
      val_inv := by
        apply Subtype.ext
        simp
      inv_val := by
        apply Subtype.ext
        simp }
  have hx₀O :
      integerUnitsToFieldUnits vK.UCompletion x₀O = x₀ := by
    apply Units.ext
    rfl
  obtain ⟨yO, hyO⟩ :=
    LocalClassFieldTheory.normIntegerUnits_surjective_unramified_of_isIntegralClosure
      vK.UCompletion E x₀O
  have hx₀Norm :
      x₀ ∈ localNormSubgroup vK.UCompletion E := by
    rw [← hx₀O, ← hyO,
      LocalClassFieldTheory.normIntegerUnits_to_fieldUnits]
    exact ⟨integerUnitsToFieldUnits E yO, rfl⟩
  change
    x ∈
      (localNormSubgroup vK.UCompletion E).map e.toMonoidHom
  exact ⟨x₀, hx₀Norm, hx₀map⟩
