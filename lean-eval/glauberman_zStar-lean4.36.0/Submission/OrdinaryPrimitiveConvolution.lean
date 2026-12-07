import Submission.InvolutionComplexProjectedTraceSum

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance ordinaryPrimitiveConvolutionDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

theorem representationGroupAlgebraActionOf_trace_complex
    {H V : Type} [Group H] [Finite H]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ H V) (a : MonoidAlgebra ℂ H) :
    LinearMap.trace ℂ V (representationGroupAlgebraActionOf ρ a) =
      ∑ h : H, a.coeff h * LinearMap.trace ℂ V (ρ h) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
      classical
      simp only [MonoidAlgebra.of_apply, representationGroupAlgebraActionOf,
        Representation.asAlgebraHom_single, one_smul,
        MonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  | add left right hleft hright =>
      rw [map_add, map_add, hleft, hright]
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul,
        Finset.sum_add_distrib]
  | smul r element helement =>
      rw [map_smul, map_smul]
      change r * LinearMap.trace ℂ V
          (representationGroupAlgebraActionOf ρ element) = _
      rw [helement, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      simp [smul_eq_mul, mul_assoc]

noncomputable def complexifiedOrdinaryPrimitiveIdempotent
    {H : Type} [Group H] [Finite H] (ψ : OrdinaryIrrep H) :
    MonoidAlgebra ℂ H :=
  MonoidAlgebra.mapRingHom H
    brauerWittAlgebraicClosureEquivComplex.toRingHom
    (ordinaryPrimitiveIdempotent ψ)

noncomputable def classFunctionGroupAlgebraPairing
    {H : Type} [Group H] [Finite H]
    (f : Representation.ClassFunction H) (a : MonoidAlgebra ℂ H) : ℂ :=
  ∑ h : H, a.coeff h * f (ConjClasses.mk h)

theorem ordinaryIrrepFamily_groupAlgebraPairing_eq_trace
    {H : Type} [Group H] [Finite H]
    (φ : OrdinaryIrrep H) (a : MonoidAlgebra ℂ H) :
    classFunctionGroupAlgebraPairing (ordinaryIrrepFamily H φ) a =
      LinearMap.trace ℂ φ.rep
        (representationGroupAlgebraActionOf (FDRep.ρ φ.rep) a) := by
  rw [representationGroupAlgebraActionOf_trace_complex]
  apply Finset.sum_congr rfl
  intro h _
  rfl

theorem ordinaryIrrepFamily_pairing_single_mul_primitive
    {H : Type} [Group H] [Finite H]
    (ψ φ : OrdinaryIrrep H) (v : H) :
    classFunctionGroupAlgebraPairing (ordinaryIrrepFamily H φ)
        (MonoidAlgebra.single v 1 *
          complexifiedOrdinaryPrimitiveIdempotent ψ) =
      if ψ = φ then ψ.character v else 0 := by
  rw [ordinaryIrrepFamily_groupAlgebraPairing_eq_trace]
  let ρ := FDRep.ρ φ.rep
  have hsingle : representationGroupAlgebraActionOf ρ
      (MonoidAlgebra.single v 1) = ρ v := by
    simp [representationGroupAlgebraActionOf]
  have hprimitive : representationGroupAlgebraActionOf ρ
      (complexifiedOrdinaryPrimitiveIdempotent ψ) =
        if φ = ψ then 1 else 0 := by
    change ordinaryTwoAdicGroupAlgebraAction φ
      (ordinaryPrimitiveIdempotent ψ) = if φ = ψ then 1 else 0
    exact ordinaryPrimitiveIdempotent_action_eq_if_eq ψ φ
  rw [map_mul, hsingle, hprimitive]
  by_cases heq : ψ = φ
  · subst φ
    rw [if_pos rfl, if_pos rfl, mul_one]
    rfl
  · have hne : φ ≠ ψ := fun h ↦ heq h.symm
    rw [if_neg heq, if_neg hne, mul_zero]
    exact map_zero (LinearMap.trace ℂ φ.rep)

theorem classFunctionGroupAlgebraPairing_single_mul_primitive
    {H : Type} [Group H] [Finite H]
    (f : Representation.ClassFunction H) (ψ : OrdinaryIrrep H) (v : H) :
    classFunctionGroupAlgebraPairing f
        (MonoidAlgebra.single v 1 *
          complexifiedOrdinaryPrimitiveIdempotent ψ) =
      Representation.classFunctionInner f (ordinaryIrrepFamily H ψ) *
        ψ.character v := by
  let coefficient := fun φ : OrdinaryIrrep H ↦
    Representation.classFunctionInner f (ordinaryIrrepFamily H φ)
  let a := MonoidAlgebra.single v 1 *
    complexifiedOrdinaryPrimitiveIdempotent ψ
  have hfull : ∀ h : H,
      f (ConjClasses.mk h) =
        ∑ φ : OrdinaryIrrep H, coefficient φ * φ.character h := by
    intro h
    simpa [coefficient, OrdinaryIrrep.character_eq_family] using
      Representation.completeFamily_apply_eq_sum_inner
        (ordinaryIrrepFamily_complete H) f (ConjClasses.mk h)
  have hirrep : ∀ φ : OrdinaryIrrep H,
      classFunctionGroupAlgebraPairing (ordinaryIrrepFamily H φ) a =
        if ψ = φ then ψ.character v else 0 := by
    intro φ
    exact ordinaryIrrepFamily_pairing_single_mul_primitive ψ φ v
  calc
    classFunctionGroupAlgebraPairing f a =
        ∑ h : H, a.coeff h *
          (∑ φ : OrdinaryIrrep H, coefficient φ * φ.character h) := by
      unfold classFunctionGroupAlgebraPairing
      apply Finset.sum_congr rfl
      intro h _
      rw [hfull h]
    _ = ∑ φ : OrdinaryIrrep H, coefficient φ *
          (∑ h : H, a.coeff h * φ.character h) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro φ _
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ = ∑ φ : OrdinaryIrrep H, coefficient φ *
          classFunctionGroupAlgebraPairing (ordinaryIrrepFamily H φ) a := by
      rfl
    _ = ∑ φ : OrdinaryIrrep H, coefficient φ *
          (if ψ = φ then ψ.character v else 0) := by
      apply Finset.sum_congr rfl
      intro φ _
      rw [hirrep φ]
    _ = coefficient ψ * ψ.character v := by
      simp only [mul_ite, mul_zero]
      simpa only [Finset.mem_univ, if_true] using
        Finset.sum_ite_eq (Finset.univ : Finset (OrdinaryIrrep H)) ψ
          (fun φ ↦ coefficient φ * ψ.character v)
    _ = Representation.classFunctionInner f (ordinaryIrrepFamily H ψ) *
        ψ.character v := rfl

end

end Submission
