import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ParameterChange
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace LocalDifferential
open Polynomial IsLocalRing Module TensorProduct
open scoped TensorProduct KaehlerDifferential Polynomial
universe u
noncomputable section
variable {R M : Type u} [CommRing R] [CommRing M] [Algebra R M]
    (P : Ideal M) [P.IsPrime]
theorem local_line
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap R M)) :
    let E := Localization.AtPrime P
    Nonempty (Ω[E⁄R] ≃ₗ[E] E) := by
  let E := Localization.AtPrime P
  obtain ⟨U,hU,hs⟩ := h
  obtain ⟨s,hsU,hsP⟩ : ∃ s ∈ U, s ∉ P := by
    by_contra! hn
    exact ‹P.IsPrime›.ne_top ((top_le_iff.mp (hU ▸ Ideal.span_le.mpr hn)))
  let B := Localization.Away s
  have H : Algebra.IsStandardSmoothOfRelativeDimension 1 R B := by
    apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mp
    rw [IsScalarTower.algebraMap_eq R M B]
    exact hs s hsU
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := R) (S := B) 1
  have hsm : Submonoid.powers s ≤ P.primeCompl := Submonoid.powers_le.mpr hsP
  let := IsLocalization.localizationAlgebraOfSubmonoidLe B E _ _ hsm
  have : IsScalarTower M B E := IsLocalization.localization_isScalarTower_of_submonoid_le B E _ _ hsm
  have : IsScalarTower R B E := IsScalarTower.of_algebraMap_eq (R := R) (S := B) (A := E) fun r ↦
    (IsScalarTower.algebraMap_apply R M E r).trans (by rw [IsScalarTower.algebraMap_apply M B E,
      ← IsScalarTower.algebraMap_apply R M B])
  have : Algebra.FormallyEtale M E := Algebra.FormallyEtale.of_isLocalization P.primeCompl
  have : Algebra.FormallyEtale B E := Algebra.FormallyEtale.of_restrictScalars (R := M)
  have : Nontrivial B := (algebraMap B E).domain_nontrivial
  have hr : Module.rank B Ω[B⁄R] = 1 := by simpa using Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R) (S := B) 1
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_iff_rank_eq_one.mpr hr
  exact ⟨(KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B E).symm ≪≫ₗ
    e.symm.baseChange B E _ _ ≪≫ₗ AlgebraTensorModule.rid B E E⟩
theorem unit_differential (e : Ω[Localization.AtPrime P⁄R] ≃ₗ[Localization.AtPrime P] Localization.AtPrime P) :
    ∃ g : M, IsUnit (e (KaehlerDifferential.D R _ (algebraMap M _ g))) := by
  let E := Localization.AtPrime P
  let v := algebraMap M E
  let d : Derivation R E E := e.toLinearMap.compDer (KaehlerDifferential.D R E)
  by_contra! hd
  have h (a : M) : d (v a) ∈ maximalIdeal E := (mem_maximalIdeal _).mpr (hd a)
  have hall (y : E) : d y ∈ maximalIdeal E := by
    obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj P.primeCompl y
    have hv : IsUnit (v s) := IsLocalization.map_units E s
    have he := congrArg d hs
    change d (y * v s) = d (v a) at he
    rw [d.leibniz,smul_eq_mul,smul_eq_mul] at he
    have hm : v s * d y ∈ maximalIdeal E := (eq_sub_of_add_eq' he) ▸
      (maximalIdeal E).sub_mem (h a) ((maximalIdeal E).mul_mem_left y (h s))
    exact ((maximalIdeal.isMaximal E).isPrime.mem_or_mem hm).resolve_left (fun z ↦ (mem_maximalIdeal _).mp z hv)
  have htop : (⊤ : Submodule E Ω[E⁄R]) ≤ Submodule.comap e.toLinearMap (maximalIdeal E) := by
    rw [← KaehlerDifferential.span_range_derivation,Submodule.span_le]
    rintro _ ⟨a,rfl⟩
    exact hall a
  have hm := htop (show e.symm 1 ∈ (⊤ : Submodule E Ω[E⁄R]) from trivial)
  change e (e.symm 1) ∈ maximalIdeal E at hm
  rw [e.apply_symm_apply] at hm
  exact (maximalIdeal.isMaximal E).isPrime.one_notMem hm
theorem unramified_of_unit (u : M) (e : Ω[Localization.AtPrime P⁄R] ≃ₗ[Localization.AtPrime P] Localization.AtPrime P)
    (hu : IsUnit (e (KaehlerDifferential.D R _ (algebraMap M _ u)))) :
    let := (aeval (R := R) u).toRingHom.toAlgebra
    Algebra.IsUnramifiedAt R[X] P := by
  let E := Localization.AtPrime P
  let := (aeval (R := R) u).toRingHom.toAlgebra
  have : IsScalarTower R R[X] M := IsScalarTower.of_algebraMap_eq (R := R) (S := R[X]) (A := M)
    fun r ↦ (aeval_C u r).symm
  have : IsScalarTower R R[X] E := IsScalarTower.of_algebraMap_eq (R := R) (S := R[X]) (A := E) fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R M E, IsScalarTower.algebraMap_apply R[X] M E,← IsScalarTower.algebraMap_apply R R[X] M]
  let m := KaehlerDifferential.map R R[X] E E
  let z := KaehlerDifferential.D R E (algebraMap M E u)
  have hz : m z = 0 := by
    rw [show m z = _ from KaehlerDifferential.map_D R R[X] E E (algebraMap M E u)]
    have ht : algebraMap M E u = algebraMap R[X] E X := by rw [IsScalarTower.algebraMap_apply R[X] M E]; exact congrArg _ (aeval_X (R := R) u).symm
    simp [ht]
  change Algebra.FormallyUnramified R[X] E
  rw [Algebra.formallyUnramified_iff]
  apply (subsingleton_iff_forall_eq 0).mpr
  intro y
  obtain ⟨w,rfl⟩ := KaehlerDifferential.map_surjective R R[X] E y
  obtain ⟨a,ha⟩ := hu
  have hw : w = (e w * (↑a⁻¹ : E)) • z := by
    apply e.injective
    rw [map_smul,smul_eq_mul,← show a.val = e z from ha,mul_assoc,Units.inv_mul, mul_one]
  change m w = 0
  rw [hw,map_smul,hz,smul_zero]
/-- A finite parameter can be made unramified at any chosen prime where the
relative curve is smooth of dimension one. -/
theorem exists_finite_unramified [IsDomain R]
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap R M))
    (t : M) (ht : (aeval (R := R) t).toRingHom.Finite) :
    ∃ u : M, (aeval (R := R) u).toRingHom.Finite ∧
      (let := (aeval (R := R) u).toRingHom.toAlgebra; Algebra.IsUnramifiedAt R[X] P) := by
  let E := Localization.AtPrime P
  let v := algebraMap M E
  obtain ⟨e⟩ := local_line P h
  let d : Derivation R E E := e.toLinearMap.compDer (KaehlerDifferential.D R E)
  by_cases hd : IsUnit (d (v t))
  · exact ⟨t,ht,unramified_of_unit P t e hd⟩
  obtain ⟨g,hg⟩ := unit_differential P e
  obtain ⟨n,hn⟩ := ParameterChange.eventually_finite t g ht
  refine ⟨t^n-g,hn n le_rfl,unramified_of_unit P _ e ?_⟩
  change IsUnit (d (v (t^n-g)))
  rw [map_sub,map_pow,map_sub]
  by_contra hn
  have hm : d (v t ^ n) ∈ maximalIdeal E := by
    rw [d.leibniz_pow]
    exact (maximalIdeal E).nsmul_mem ((maximalIdeal E).smul_mem _ ((mem_maximalIdeal _).mpr hd)) _
  apply (mem_maximalIdeal _).mp (show d (v g) ∈ maximalIdeal E from ?_) hg
  simpa only [sub_sub_cancel] using (maximalIdeal E).sub_mem hm ((mem_maximalIdeal _).mpr hn)
end
end LocalDifferential
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
