import Submission.Obl.Mazur__normalized_finite_j_open_smooth.NormalFibers
namespace Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag
namespace IntermediateNormalization
open scoped TensorProduct nonZeroDivisors
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
noncomputable section
/-- A field factor of the generic fiber of a finite étale cover extends to a
finite étale component of the cover. -/
theorem finite_etale_of_generic_factor (R K C L : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsNoetherianRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing C] [Algebra R C] [Module.Finite R C] [Algebra.Etale R C]
    [Field L] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    (φ : K ⊗[R] C →ₐ[K] L) (hφ : Function.Surjective φ) :
    Module.Finite R (integralClosure R L) ∧ Algebra.Etale R (integralClosure R L) := by
  classical
  let T := K ⊗[R] C
  let := Algebra.TensorProduct.rightAlgebra (R := R) (A := K) (B := C)
  have : Algebra.IsPushout R C K T := Algebra.IsPushout.symm inferInstance
  have : IsIntegrallyClosedIn R K := (isIntegrallyClosed_iff_isIntegrallyClosedIn K).1 inferInstance
  have := integrallyClosedIn_of_smooth_pushout R C K T
  have : IsIntegralClosure C R T := IsIntegralClosure.of_isIntegrallyClosedIn
  have : IsReduced T := Algebra.FormallyUnramified.isReduced_of_field K T
  have : IsArtinianRing T := isArtinian_of_tower K inferInstance
  let F (i : MaximalSpectrum T) := T ⧸ i.asIdeal
  let B (i : MaximalSpectrum T) : Type _ := integralClosure R (F i)
  let e := ((IsIntegralClosure.equiv R C T (integralClosure R T)).trans
    ((IsArtinianRing.equivPi T).restrictScalars R).mapIntegralClosure).trans (integralClosurePi R F)
  let m : MaximalSpectrum T := ⟨RingHom.ker φ.toRingHom, RingHom.ker_isMaximal_of_surjective φ hφ⟩
  let f := (Ideal.quotientKerAlgEquivOfSurjective hφ).restrictScalars R
  let π := (Pi.evalAlgHom R B m).comp e.toAlgHom
  have : Module.Finite R (B m) := Module.Finite.of_surjective π.toLinearMap
    ((Function.surjective_eval m).comp e.surjective)
  have : Algebra.FormallyEtale R (Π i, B i) := Algebra.FormallyEtale.of_equiv e
  have : Algebra.FormallyEtale R (B m) := (Algebra.FormallyEtale.pi_iff B).mp ‹_› m
  have : Algebra.Etale R (B m) := ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let g : B m ≃ₐ[R] integralClosure R L := f.mapIntegralClosure
  exact ⟨.equiv g.toLinearEquiv, .of_equiv g⟩
private def genericIntegralClosure (R K E : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Field E] [Algebra R E] [Algebra K E]
    [IsScalarTower R K E] [FiniteDimensional K E] :
    K ⊗[R] (integralClosure R E) ≃ₐ[K] E := by
  let B := integralClosure R E
  have : IsFractionRing B E := integralClosure.isFractionRing_of_finite_extension K E
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr (by
    apply Function.Injective.of_comp (f := algebraMap B E)
    change Function.Injective ((algebraMap B E).comp (algebraMap R B))
    rw [← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq R K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective R K))
  have : Algebra.IsPushout R B K E := Algebra.isPushout_of_isLocalization R⁰ K B E
  have : Algebra.IsPushout R K B E := Algebra.IsPushout.symm inferInstance
  exact Algebra.IsPushout.equiv R K B E
private theorem etaleTensor (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.Etale R A] [Algebra.Etale R B] :
    Algebra.Etale R (A ⊗[R] B) := Algebra.Etale.comp R A _
/-- The compositum of two finite extensions with finite étale normalizations
again has finite étale normalization. -/
theorem finite_etale_sup (R K Ω : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsNoetherianRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω]
    [Algebra R Ω] [Algebra K Ω] [IsScalarTower R K Ω]
    (E F : IntermediateField K Ω) [FiniteDimensional K E] [FiniteDimensional K F]
    [Module.Finite R (integralClosure R E)] [Algebra.Etale R (integralClosure R E)]
    [Module.Finite R (integralClosure R F)] [Algebra.Etale R (integralClosure R F)] :
    Module.Finite R (integralClosure R ↥(E ⊔ F)) ∧ Algebra.Etale R (integralClosure R ↥(E ⊔ F)) := by
  let A : Type _ := integralClosure R E
  let B : Type _ := integralClosure R F
  let a := (Algebra.TensorProduct.assoc R R K K A B).symm
  let b := (Algebra.TensorProduct.cancelBaseChange R K K (K ⊗[R] A) B).symm
  let c := Algebra.TensorProduct.congr (genericIntegralClosure R K E) (genericIntegralClosure R K F)
  let g := Algebra.TensorProduct.productMap E.val F.val
  have hg : g.range = (E ⊔ F).toSubalgebra := by
    rw [Algebra.TensorProduct.productMap_range, E.range_val, F.range_val,
      IntermediateField.sup_toSubalgebra_of_left]
  let d := Subalgebra.equivOfEq _ _ hg
  let f := d.toAlgHom.comp (g.rangeRestrict.comp ((a.trans b).trans c).toAlgHom)
  have := etaleTensor R A B
  exact finite_etale_of_generic_factor R K (A ⊗[R] B) ↥(E ⊔ F) f
    (d.surjective.comp (g.rangeRestrict_surjective.comp ((a.trans b).trans c).surjective))
/-- Taking the normal closure of a finite extension preserves the existence
of a finite étale normalization. -/
theorem finite_etale_normalClosure (R K F Ω : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsNoetherianRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field F] [Algebra K F] [FiniteDimensional K F] [Algebra R F] [IsScalarTower R K F]
    [Module.Finite R (integralClosure R F)] [Algebra.Etale R (integralClosure R F)]
    [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω] :
    let N := IntermediateField.normalClosure K F Ω
    Module.Finite R (integralClosure R N) ∧ Algebra.Etale R (integralClosure R N) := by
  classical
  let I := F →ₐ[K] Ω
  let W (σ : I) := σ.fieldRange
  let P (E : IntermediateField K Ω) := Module.Finite R (integralClosure R E) ∧
    Algebra.Etale R (integralClosure R E)
  have h (s : Finset I) : FiniteDimensional K ↥(s.sup W) ∧ P (s.sup W) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      have : IsIntegrallyClosedIn R K := (isIntegrallyClosed_iff_isIntegrallyClosedIn K).1 inferInstance
      let d := (IsIntegralClosure.equiv R R K (integralClosure R K)).trans
        ((IntermediateField.botEquiv K Ω).symm.restrictScalars R).mapIntegralClosure
      exact ⟨inferInstance, .equiv d.toLinearEquiv, .of_equiv d⟩
    | insert σ s _ ih =>
      rw [Finset.sup_insert]
      let e := (σ.equivFieldRange.restrictScalars R).mapIntegralClosure
      have : FiniteDimensional K (W σ) := Module.Finite.equiv σ.equivFieldRange.toLinearEquiv
      have : Module.Finite R (integralClosure R (W σ)) := .equiv e.toLinearEquiv
      have : Algebra.Etale R (integralClosure R (W σ)) := .of_equiv e
      obtain ⟨hd,hf,he⟩ := ih
      exact ⟨inferInstance, finite_etale_sup R K Ω (W σ) (s.sup W)⟩
  let := Fintype.ofFinite I
  change P (⨆ σ : I, W σ)
  rw [← Finset.sup_univ_eq_iSup]
  exact (h Finset.univ).2
/-- Every intermediate separable field in the generic field of a finite étale
cover of a normal Noetherian domain has finite étale normalization. -/
theorem finite_etale_intermediate (R S K F L : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsNoetherianRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [FaithfulSMul R S] [Module.Finite R S] [Algebra.Etale R S]
    [Field K] [Field F] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S F] [IsFractionRing S F] [Algebra R F] [Algebra K F]
    [IsScalarTower R S F] [IsScalarTower R K F] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [Algebra.IsSeparable K L] (φ : L →ₐ[K] F) :
    Module.Finite R (integralClosure R L) ∧ Algebra.Etale R (integralClosure R L) := by
  have : Algebra.IsPushout R S K F := Algebra.isPushout_of_isLocalization R⁰ K S F
  have : Algebra.IsPushout R K S F := Algebra.IsPushout.symm inferInstance
  let e := Algebra.IsPushout.equiv R K S F
  have : FiniteDimensional K F := Module.Finite.equiv e.toLinearEquiv
  have : FiniteDimensional K L := .of_injective φ.toLinearMap φ.injective
  obtain ⟨hf,he⟩ := finite_etale_of_generic_factor R K S F e.toAlgHom e.surjective
  let Ω := AlgebraicClosure K
  let N := IntermediateField.normalClosure K F Ω
  obtain ⟨hf',he'⟩ := finite_etale_normalClosure R K F Ω
  let B := integralClosure R N
  have : IsFractionRing B N := integralClosure.isFractionRing_of_finite_extension K N
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr (by
    apply Function.Injective.of_comp (f := algebraMap B N)
    change Function.Injective ((algebraMap B N).comp (algebraMap R B))
    rw [← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq R K N]
    exact (algebraMap K N).injective.comp (IsFractionRing.injective R K))
  let σ : F →ₐ[K] Ω := IsAlgClosed.lift
  let τ : F →ₐ[K] N := σ.codRestrict _ (fun x ↦ σ.fieldRange_le_normalClosure ⟨x, rfl⟩)
  exact finite_etale_integralClosure_of_embedding R B K N L (τ.comp φ)
end
end IntermediateNormalization
end Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag
