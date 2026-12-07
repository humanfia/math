import Submission.PrincipalBlocks
import Submission.OddCore

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance {α : Type*} : DecidableEq α := Classical.decEq α

local instance subgroupMembershipDecidable
    {G : Type*} [Group G] (H : Subgroup G) : DecidablePred (fun g => g ∈ H) :=
  Classical.decPred _

private theorem trivialOrdinaryIrrep_rho_eq_one
    {G : Type*} [Group G] [Finite G] (g : G) :
    FDRep.ρ (trivialOrdinaryIrrep G).rep g = 1 := by
  let isomorphism := (trivialOrdinaryIrrep_rep_iso G).some
  let equiv := FDRep.isoToLinearEquiv isomorphism
  apply LinearMap.ext
  intro v
  apply equiv.injective
  have hconj := FDRep.Iso.conj_ρ isomorphism g
  have happ := LinearMap.congr_fun hconj (equiv v)
  simpa [equiv, LinearEquiv.conj_apply, Representation.trivial_apply] using
    happ.symm

private theorem ordinaryWittRepresentation_trivial_eq_one
    {G : Type*} [Group G] [Finite G] (g : G) :
    ordinaryWittRepresentation (trivialOrdinaryIrrep G) g = 1 := by
  let basis := Pi.basisFun BrauerWittAlgebraicClosure
    (OrdinaryWittIndex (trivialOrdinaryIrrep G))
  apply LinearEquiv.toLinearMap_injective
  apply (LinearMap.toMatrix basis basis).injective
  apply Matrix.map_injective brauerWittAlgebraicClosureEquivComplex.injective
  have hm := ordinaryWittRepresentation_matrix_compatible
    (trivialOrdinaryIrrep G) g
  rw [trivialOrdinaryIrrep_rho_eq_one] at hm
  simpa [basis, LinearMap.toMatrix_id] using hm

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryDescendedRepresentation_trivial_eq_one
    {G : Type*} [Group G] [Finite G] (g : G) :
    ordinaryDescendedRepresentation (trivialOrdinaryIrrep G) g = 1 := by
  let basis := Pi.basisFun
    (OrdinaryRepresentationField (trivialOrdinaryIrrep G))
    (OrdinaryWittIndex (trivialOrdinaryIrrep G))
  apply LinearEquiv.toLinearMap_injective
  apply (LinearMap.toMatrix basis basis).injective
  apply Matrix.map_injective
    (algebraMap
      (OrdinaryRepresentationField (trivialOrdinaryIrrep G))
      BrauerWittAlgebraicClosure).injective
  rw [LinearEquiv.coe_toLinearMap_one, LinearMap.toMatrix_id]
  dsimp only
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  have hm := descendedRepresentation_toMatrix_map
    (K := BrauerWittFractionField)
    (ordinaryWittRepresentation (trivialOrdinaryIrrep G))
    (Pi.basisFun BrauerWittAlgebraicClosure
      (OrdinaryWittIndex (trivialOrdinaryIrrep G))) g
  conv_rhs at hm =>
    rw [ordinaryWittRepresentation_trivial_eq_one]
    rw [LinearEquiv.coe_toLinearMap_one, LinearMap.toMatrix_id]
  simpa only [ordinaryDescendedRepresentation, OrdinaryRepresentationField,
    basis] using hm

private theorem ordinaryReducedRepresentation_trivial_rho_eq_one
    {G : Type*} [Group G] [Finite G] (g : G) :
    FDRep.ρ (ordinaryReducedRepresentation (trivialOrdinaryIrrep G)) g = 1 := by
  rw [ordinaryReducedRepresentation_rho]
  apply LinearMap.ext
  intro tensor
  change stableLatticeReductionEndRepresentation (k := BrauerField)
      (ordinaryDescendedRepresentation (trivialOrdinaryIrrep G))
      (ordinaryStableLattice (trivialOrdinaryIrrep G)) g tensor = tensor
  induction tensor using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
      rw [stableLatticeReductionEndRepresentation_tmul]
      congr 1
      apply Subtype.ext
      change ordinaryDescendedRepresentation (trivialOrdinaryIrrep G) g x.1 = x.1
      rw [ordinaryDescendedRepresentation_trivial_eq_one]
      rfl
  | add left right hleft hright =>
      calc
        stableLatticeReductionEndRepresentation (k := BrauerField)
            (ordinaryDescendedRepresentation (trivialOrdinaryIrrep G))
            (ordinaryStableLattice (trivialOrdinaryIrrep G)) g
            (left + right) =
            stableLatticeReductionEndRepresentation (k := BrauerField)
              (ordinaryDescendedRepresentation (trivialOrdinaryIrrep G))
              (ordinaryStableLattice (trivialOrdinaryIrrep G)) g left +
            stableLatticeReductionEndRepresentation (k := BrauerField)
              (ordinaryDescendedRepresentation (trivialOrdinaryIrrep G))
              (ordinaryStableLattice (trivialOrdinaryIrrep G)) g right :=
          map_add _ _ _
        _ = left + right := congrArg₂ (· + ·) hleft hright

theorem ordinaryReducedRepresentation_trivial_rho
    {G : Type*} [Group G] [Finite G] (g : G) :
    FDRep.ρ (ordinaryReducedRepresentation (trivialOrdinaryIrrep G)) g = 1 :=
  ordinaryReducedRepresentation_trivial_rho_eq_one g

private noncomputable def oddCoreSum
    (G : Type*) [Group G] [Finite G] : MonoidAlgebra BrauerField G :=
  ∑ n : oddCore G, MonoidAlgebra.single (n : G) 1

@[simp]
private theorem oddCoreSum_coeff
    {G : Type*} [Group G] [Finite G] (g : G) :
    (oddCoreSum G).coeff g = if g ∈ oddCore G then 1 else 0 := by
  classical
  by_cases hg : g ∈ oddCore G
  · let n : oddCore G := ⟨g, hg⟩
    rw [oddCoreSum, if_pos hg]
    calc
      (∑ c : oddCore G,
          MonoidAlgebra.single (c : G) (1 : BrauerField)).coeff g =
          (∑ c : oddCore G,
            (MonoidAlgebra.single (c : G) (1 : BrauerField)).coeff) g := by
        exact congrArg (fun f : G →₀ BrauerField => f g)
          (MonoidAlgebra.coeff_sum Finset.univ
            (fun c : oddCore G =>
              MonoidAlgebra.single (c : G) (1 : BrauerField)))
      _ =
          ∑ c : oddCore G,
            (MonoidAlgebra.single (c : G) (1 : BrauerField)).coeff g := by
        exact Finset.sum_apply' g
      _ = 1 := by
        rw [Fintype.sum_eq_single n]
        · simp [n]
        · intro b hbn
          change (Finsupp.single (b : G) (1 : BrauerField)) g = 0
          rw [Finsupp.single_apply]
          rw [if_neg]
          intro hbg
          apply hbn
          exact Subtype.ext hbg
  · rw [oddCoreSum, if_neg hg]
    calc
      (∑ c : oddCore G,
          MonoidAlgebra.single (c : G) (1 : BrauerField)).coeff g =
          (∑ c : oddCore G,
            (MonoidAlgebra.single (c : G) (1 : BrauerField)).coeff) g := by
        exact congrArg (fun f : G →₀ BrauerField => f g)
          (MonoidAlgebra.coeff_sum Finset.univ
            (fun c : oddCore G =>
              MonoidAlgebra.single (c : G) (1 : BrauerField)))
      _ =
          ∑ c : oddCore G,
            (MonoidAlgebra.single (c : G) (1 : BrauerField)).coeff g := by
        exact Finset.sum_apply' g
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro n _
        change (Finsupp.single (n : G) (1 : BrauerField)) g = 0
        rw [Finsupp.single_apply]
        rw [if_neg]
        intro hng
        apply hg
        rw [← hng]
        exact n.property

private theorem oddCore_card_cast_ne_zero
    (G : Type*) [Group G] [Finite G] :
    (Nat.card (oddCore G) : BrauerField) ≠ 0 := by
  intro hzero
  exact (odd_card_oddCore G).not_two_dvd_nat
    ((CharP.cast_eq_zero_iff BrauerField 2 _).mp hzero)

private theorem oddCoreSum_commutes_single
    {G : Type*} [Group G] [Finite G] (g : G) (r : BrauerField) :
    oddCoreSum G * MonoidAlgebra.single g r =
      MonoidAlgebra.single g r * oddCoreSum G := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro h
  rw [MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply]
  simp only [oddCoreSum_coeff]
  have hmem : h * g⁻¹ ∈ oddCore G ↔ g⁻¹ * h ∈ oddCore G := by
    constructor
    · intro hx
      have hconj := (oddCore_normal G).conj_mem (h * g⁻¹) hx g⁻¹
      simpa [mul_assoc] using hconj
    · intro hx
      have hconj := (oddCore_normal G).conj_mem (g⁻¹ * h) hx g
      simpa [mul_assoc] using hconj
  rw [if_congr hmem rfl rfl]
  split <;> simp [mul_comm]

private theorem oddCoreSum_central
    {G : Type*} [Group G] [Finite G] :
    ∀ z : MonoidAlgebra BrauerField G,
      oddCoreSum G * z = z * oddCoreSum G := by
  intro z
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add left right hleft hright => simp [mul_add, add_mul, hleft, hright]
  | single g r => exact oddCoreSum_commutes_single g r

private theorem oddCoreSum_mul_self
    {G : Type*} [Group G] [Finite G] :
    oddCoreSum G * oddCoreSum G =
      (Nat.card (oddCore G) : BrauerField) • oddCoreSum G := by
  classical
  simp only [oddCoreSum, Finset.sum_mul, Finset.mul_sum,
    MonoidAlgebra.single_mul_single, one_mul]
  calc
    ∑ x : oddCore G, ∑ y : oddCore G,
        MonoidAlgebra.single ((y : G) * (x : G)) (1 : BrauerField) =
        ∑ _x : oddCore G, ∑ y : oddCore G,
          MonoidAlgebra.single (y : G) (1 : BrauerField) := by
      apply Finset.sum_congr rfl
      intro x _
      simpa only [Equiv.coe_mulRight, Subgroup.coe_mul] using
        (Equiv.sum_comp (Equiv.mulRight x)
          (fun y : oddCore G =>
            MonoidAlgebra.single (y : G) (1 : BrauerField)))
    _ = Fintype.card (oddCore G) •
        ∑ y : oddCore G,
          MonoidAlgebra.single (y : G) (1 : BrauerField) := by
      simp
    _ = (Fintype.card (oddCore G) : BrauerField) •
        ∑ y : oddCore G,
          MonoidAlgebra.single (y : G) (1 : BrauerField) := by
      exact (Nat.cast_smul_eq_nsmul BrauerField _ _).symm
    _ = (Nat.card (oddCore G) : BrauerField) •
        ∑ y : oddCore G,
          MonoidAlgebra.single (y : G) (1 : BrauerField) := by
      rw [Nat.card_eq_fintype_card]

private noncomputable def oddCoreAverage
    (G : Type*) [Group G] [Finite G] : MonoidAlgebra BrauerField G :=
  (Nat.card (oddCore G) : BrauerField)⁻¹ • oddCoreSum G

private theorem oddCoreAverage_idempotent
    {G : Type*} [Group G] [Finite G] :
    IsIdempotentElem (oddCoreAverage G) := by
  rw [IsIdempotentElem]
  simp only [oddCoreAverage, smul_mul_smul_comm, oddCoreSum_mul_self,
    smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ (oddCore_card_cast_ne_zero G), mul_one]

private theorem oddCoreAverage_central
    {G : Type*} [Group G] [Finite G] :
    ∀ z : MonoidAlgebra BrauerField G,
      oddCoreAverage G * z = z * oddCoreAverage G := by
  intro z
  simp only [oddCoreAverage, smul_mul_assoc, mul_smul_comm]
  rw [oddCoreSum_central]

private theorem oddCoreAverage_trivial_reduction_action
    {G : Type*} [Group G] [Finite G] :
    modularRepresentationAction
      (ordinaryReducedRepresentation (trivialOrdinaryIrrep G))
      (oddCoreAverage G) = 1 := by
  simp [oddCoreAverage, oddCoreSum, modularRepresentationAction,
    Representation.asAlgebraHom_single,
    ordinaryReducedRepresentation_trivial_rho_eq_one]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.smul_apply, Module.End.natCast_apply,
    Module.End.one_apply]
  rw [← Nat.cast_smul_eq_nsmul BrauerField]
  have hcard : (Fintype.card (oddCore G) : BrauerField) ≠ 0 := by
    simpa only [Nat.card_eq_fintype_card] using oddCore_card_cast_ne_zero G
  rw [inv_smul_smul₀ hcard]

private theorem oddCoreAverage_trivial_neighbor_action
    {G : Type*} [Group G] [Finite G] :
    modularGroupAlgebraAction
      (ordinaryIrrepBrauerNeighbor (trivialOrdinaryIrrep G))
      (oddCoreAverage G) = 1 := by
  apply modularGroupAlgebraAction_eq_one_of_compositionMultiplicity_ne_zero
    (ordinaryReducedRepresentation (trivialOrdinaryIrrep G))
    (oddCoreAverage G) oddCoreAverage_trivial_reduction_action
  have hdecomposition :=
    ordinaryIrrepBrauerNeighbor_decompositionNumber_ne_zero
      (trivialOrdinaryIrrep G)
  rw [decompositionNumberAtOne_eq_compositionMultiplicity] at hdecomposition
  intro hzero
  apply hdecomposition
  simp [hzero]

private theorem brauerIrrep_rep_nontrivial_local
    {G : Type*} [Group G] (φ : BrauerIrrep G) : Nontrivial φ.rep := by
  letI : Representation.IsIrreducible (FDRep.ρ φ.rep) :=
    IrrepIndex.rep_isIrreducible φ
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton φ.rep := hsub
  apply bot_ne_top (α := Subrepresentation (FDRep.ρ φ.rep))
  apply le_antisymm bot_le
  intro v _
  exact Subsingleton.elim v 0

private theorem oddCoreAverage_mul_blockIdempotent_eq
    {G : Type*} [Group G] [Finite G]
    (φ : PrincipalBrauerIrrep G) :
    oddCoreAverage G * brauerIrrepBlockIdempotent φ.1 =
      brauerIrrepBlockIdempotent φ.1 := by
  let e := brauerIrrepBlockIdempotent φ.1
  let f := oddCoreAverage G * e
  have hePrimitive : IsPrimitiveCentralIdempotent e :=
    brauerIrrepBlockIdempotent_primitive φ.1
  have hfIdempotent : IsIdempotentElem f := by
    change (oddCoreAverage G * e) * (oddCoreAverage G * e) =
      oddCoreAverage G * e
    calc
      (oddCoreAverage G * e) * (oddCoreAverage G * e) =
          oddCoreAverage G * (e * oddCoreAverage G) * e := by group
      _ = oddCoreAverage G * (oddCoreAverage G * e) * e := by
        rw [← oddCoreAverage_central e]
      _ = (oddCoreAverage G * oddCoreAverage G) * (e * e) := by group
      _ = oddCoreAverage G * e := by
        rw [oddCoreAverage_idempotent.eq, hePrimitive.1.eq]
  have hfCentral : ∀ z, f * z = z * f := by
    intro z
    change (oddCoreAverage G * e) * z = z * (oddCoreAverage G * e)
    calc
      (oddCoreAverage G * e) * z = oddCoreAverage G * (e * z) := by
        rw [mul_assoc]
      _ = oddCoreAverage G * (z * e) := by rw [hePrimitive.2.1 z]
      _ = (oddCoreAverage G * z) * e := by rw [mul_assoc]
      _ = (z * oddCoreAverage G) * e := by rw [oddCoreAverage_central z]
      _ = z * (oddCoreAverage G * e) := by rw [mul_assoc]
  have hfLe : f * e = f := by
    change (oddCoreAverage G * e) * e = oddCoreAverage G * e
    rw [mul_assoc, hePrimitive.1.eq]
  have hrelated : BlockRelated
      (Sum.inr φ.1 : BlockVertex G)
      (Sum.inl (trivialOrdinaryIrrep G) : BlockVertex G) := by
    exact Quotient.exact φ.property
  have hlabel : e =
      ordinaryIrrepBlockIdempotent (trivialOrdinaryIrrep G) := by
    exact blockRelated_idempotent_eq hrelated
  have heNeighbor : modularGroupAlgebraAction
      (ordinaryIrrepBrauerNeighbor (trivialOrdinaryIrrep G)) e = 1 := by
    rw [hlabel]
    exact brauerIrrepBlockIdempotent_action _
  have hfNeighbor : modularGroupAlgebraAction
      (ordinaryIrrepBrauerNeighbor (trivialOrdinaryIrrep G)) f = 1 := by
    change modularGroupAlgebraAction
      (ordinaryIrrepBrauerNeighbor (trivialOrdinaryIrrep G))
      (oddCoreAverage G * e) = 1
    rw [map_mul, oddCoreAverage_trivial_neighbor_action, heNeighbor, one_mul]
  have hfNe : f ≠ 0 := by
    intro hfZero
    letI : Nontrivial
        (ordinaryIrrepBrauerNeighbor (trivialOrdinaryIrrep G)).rep :=
      brauerIrrep_rep_nontrivial_local _
    have hzero : modularGroupAlgebraAction
        (ordinaryIrrepBrauerNeighbor (trivialOrdinaryIrrep G)) f = 0 := by
      rw [hfZero, map_zero]
    exact zero_ne_one (hzero.symm.trans hfNeighbor)
  rcases hePrimitive.2.2.2 f hfIdempotent hfCentral hfLe with
    hfZero | hfEq
  · exact (hfNe hfZero).elim
  · exact hfEq

private theorem oddCoreAverage_action_principal_eq_one
    {G : Type*} [Group G] [Finite G]
    (φ : PrincipalBrauerIrrep G) :
    modularGroupAlgebraAction φ.1 (oddCoreAverage G) = 1 := by
  have hproduct := congrArg (modularGroupAlgebraAction φ.1)
    (oddCoreAverage_mul_blockIdempotent_eq φ)
  rw [map_mul, brauerIrrepBlockIdempotent_action, mul_one] at hproduct
  exact hproduct

private theorem oddCore_single_mul_average
    {G : Type*} [Group G] [Finite G] (n : oddCore G) :
    MonoidAlgebra.single (n : G) (1 : BrauerField) * oddCoreAverage G =
      oddCoreAverage G := by
  have hsum : MonoidAlgebra.single (n : G) (1 : BrauerField) * oddCoreSum G =
      oddCoreSum G := by
    classical
    simp only [oddCoreSum, Finset.mul_sum,
      MonoidAlgebra.single_mul_single, one_mul]
    simpa only [Equiv.coe_mulLeft, Subgroup.coe_mul] using
      Equiv.sum_comp (Equiv.mulLeft n)
        (fun x : oddCore G =>
          MonoidAlgebra.single (x : G) (1 : BrauerField))
  simp only [oddCoreAverage, mul_smul_comm]
  rw [hsum]

theorem principalBlock_brauerRep_oddCore_smul
    {G : Type*} [Group G] [Finite G]
    (φ : PrincipalBrauerIrrep G) (n : oddCore G) :
    FDRep.ρ φ.1.rep n = 1 := by
  have hproduct := congrArg (modularGroupAlgebraAction φ.1)
    (oddCore_single_mul_average n)
  rw [map_mul, oddCoreAverage_action_principal_eq_one] at hproduct
  have hsingle : modularGroupAlgebraAction φ.1
      (MonoidAlgebra.single (n : G) (1 : BrauerField)) = 1 := by
    simpa only [mul_one] using hproduct
  simpa [modularGroupAlgebraAction,
    Representation.asAlgebraHom_single] using hsingle

end
end Submission
