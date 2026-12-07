import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.LiftFlat
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace PolynomialFibers
open Polynomial IsLocalRing Module TensorProduct Algebra.TensorProduct
open scoped Polynomial TensorProduct
universe u
noncomputable section
theorem injective_over_polynomial {k N : Type u} [Field k] [CommRing N] [IsDomain N]
    [Algebra k[X] N] [Module.Finite k[X] N] (hN : ¬IsField N) : Function.Injective (algebraMap k[X] N) := by
  let g := algebraMap k[X] N
  by_contra h
  let I := RingHom.ker g
  have : I.IsPrime := RingHom.ker_isPrime g
  have hi : I ≠ ⊥ := fun he ↦ h ((RingHom.injective_iff_ker_eq_bot g).mpr he)
  have : I.IsMaximal := Ideal.IsPrime.isMaximal ‹I.IsPrime› hi
  let := (RingHom.kerLift g).toAlgebra
  have : IsScalarTower k[X] (k[X] ⧸ I) N :=
    IsScalarTower.of_algebraMap_eq (R := k[X]) (S := k[X] ⧸ I) (A := N) fun _ ↦ rfl
  have := Finite.of_restrictScalars_finite k[X] (k[X] ⧸ I) N
  exact hN (isField_of_isIntegral_of_isField' (R := k[X] ⧸ I) ((Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mp ‹_›))
theorem free_over_polynomial {k N : Type u} [Field k] [CommRing N] [IsDomain N]
    [Algebra k[X] N] [Module.Finite k[X] N] (hN : ¬IsField N) : Free k[X] N := by
  have hinj := injective_over_polynomial (k := k) hN
  have := (faithfulSMul_iff_algebraMap_injective k[X] N).mpr hinj
  have := Module.isTorsionFree_iff_faithfulSMul.mpr ‹FaithfulSMul k[X] N›
  infer_instance
variable {R M : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing M] [Algebra R M] [Algebra R[X] M] [IsScalarTower R R[X] M]
abbrev reduced := ResidueField R ⊗[R] M
abbrev reduce : M →+* reduced (R := R) (M := M) :=
  (includeRight : M →ₐ[R] _).toRingHom
abbrev reducedParam : (ResidueField R)[X] →+* reduced (R := R) (M := M) :=
  (aeval (R := ResidueField R) (reduce (R := R) (algebraMap R[X] M X))).toRingHom
omit [Algebra R[X] M] [IsScalarTower R R[X] M] in
theorem reduce_surjective : Function.Surjective (reduce (R := R) (M := M)) := by
  let e := quotIdealMapEquivQuotTensor M (maximalIdeal R)
  exact e.surjective.comp (Ideal.Quotient.mk_surjective (I := (maximalIdeal R).map (algebraMap R M)))
omit [Algebra R[X] M] [IsScalarTower R R[X] M] in
theorem reduce_ker : RingHom.ker (reduce (R := R) (M := M)) = (maximalIdeal R).map (algebraMap R M) := by
  let I := (maximalIdeal R).map (algebraMap R M)
  let e := quotIdealMapEquivQuotTensor M (maximalIdeal R)
  ext a
  change e (Ideal.Quotient.mk I a) = 0 ↔ a ∈ I
  rw [map_eq_zero_iff _ e.injective,Ideal.Quotient.eq_zero_iff_mem]
theorem param_reduction : (reducedParam (R := R) (M := M)).comp (mapRingHom (residue R)) =
    (reduce (R := R)).comp (algebraMap R[X] M) := by
  apply Polynomial.ringHom_ext
  · intro r
    change aeval _ (map (residue R) (C r)) = _
    rw [map_C,aeval_C]
    change (residue R r) ⊗ₜ[R] 1 = 1 ⊗ₜ[R] algebraMap R[X] M (C r)
    rw [show algebraMap R[X] M (C r) = algebraMap R M r from (IsScalarTower.algebraMap_apply R R[X] M r).symm]
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := R) _)
  · change aeval _ (map (residue R) X) = _
    rw [map_X,aeval_X]
    rfl
theorem finite_reducedParam [Module.Finite R[X] M] : (reducedParam (R := R) (M := M)).Finite := by
  apply RingHom.Finite.of_comp_finite (f := mapRingHom (residue R))
  rw [param_reduction]
  exact (RingHom.Finite.of_surjective _ reduce_surjective).comp (RingHom.finite_algebraMap.mpr inferInstance)
/-- On the polynomial chart, freeness modulo the uniformizer spreads to a
principal open containing the whole special fiber. -/
theorem universally_flat_away [Module.Finite R[X] M] [Module.IsTorsionFree R M]
    [IsDomain (reduced (R := R) (M := M))] (hN : ¬IsField (reduced (R := R) (M := M))) :
    ∃ h : R[X], h.map (residue R) = 1 ∧
      ∀ (L : Type u) [CommRing L] [Algebra R[X] L], IsUnit (algebraMap R[X] L h) → Flat L (L ⊗[R[X]] M) := by
  let k := ResidueField R
  let N := reduced (R := R) (M := M)
  let f := mapRingHom (residue R)
  let d := reduce (R := R) (M := M)
  let g := reducedParam (R := R) (M := M)
  let := g.toAlgebra
  have hc := param_reduction (R := R) (M := M)
  have ds := reduce_surjective (R := R) (M := M)
  have hg : g.Finite := finite_reducedParam
  have : Module.Finite k[X] N := hg
  have := free_over_polynomial (k := k) hN
  let b := Free.chooseBasis k[X] N
  let ι := Free.ChooseBasisIndex k[X] N
  let : Fintype ι := Fintype.ofFinite _
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hk : RingHom.ker f = Ideal.span {C π} := by
    rw [Polynomial.ker_mapRingHom,ker_residue,hπ.maximalIdeal_eq,Ideal.map_span,Set.image_singleton]
  have dk (m : M) (hm : d m = 0) : ∃ w : M, m = C π • w := by
    have h : m ∈ RingHom.ker d := hm
    rw [show RingHom.ker d = _ from reduce_ker, hπ.maximalIdeal_eq,Ideal.map_span,Set.image_singleton,
      Ideal.mem_span_singleton] at h
    obtain ⟨w,hw⟩ := h
    refine ⟨w,hw.trans ?_⟩
    rw [Algebra.smul_def (C π) w]
    exact congrArg (· * w) (IsScalarTower.algebraMap_apply R R[X] M π)
  have reg (m : M) (hm : C π • m = 0) : m = 0 := by
    have : π • m = 0 := (IsScalarTower.algebraMap_smul R[X] π m) ▸ hm
    exact (smul_eq_zero.mp this).resolve_left hπ.ne_zero
  obtain ⟨h,hh,l,s,e⟩ := LiftFlat.split_of_free_reduction (C π) f d
    (Polynomial.map_surjective _ residue_surjective) ds hk dk reg
    (fun a ↦ (RingHom.congr_fun hc a).symm) b
  refine ⟨h,hh,?_⟩
  intro L _ _ hu
  exact LiftFlat.flat_of_split L hu l s e
theorem flat_near_special [Module.Finite R[X] M] [Module.IsTorsionFree R M]
    [IsDomain (reduced (R := R) (M := M))] (hN : ¬IsField (reduced (R := R) (M := M))) :
    ∃ h : R[X], h.map (residue R) = 1 ∧
      Flat (Localization.Away h) ((Localization.Away h) ⊗[R[X]] M) := by
  obtain ⟨h,hh,hs⟩ := universally_flat_away hN
  exact ⟨h,hh,hs _ (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h)⟩
end
end PolynomialFibers
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
