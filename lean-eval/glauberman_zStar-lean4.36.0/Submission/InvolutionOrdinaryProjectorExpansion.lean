import Submission.InvolutionConcreteRangeTraceTransport
import Submission.LocalBrauerOrdinaryDecomposition

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance involutionProjectorExpansionDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α
local instance involutionProjectorExpansionDecidableProp
    (P : Prop) : Decidable P := Classical.propDecidable P

theorem sum_ordinaryPrimitiveIdempotents_eq_one
    (H : Type) [Group H] [Finite H] :
    ∑ ψ : OrdinaryIrrep H, ordinaryPrimitiveIdempotent ψ = 1 := by
  apply ordinaryTwoAdicCentral_ext
  · intro z
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ψ _
    exact ordinaryPrimitiveIdempotent_central ψ z
  · intro z
    simp
  · intro ψ
    rw [map_sum, map_one]
    simp_rw [ordinaryPrimitiveIdempotent_action_eq_if_eq]
    simpa only [Finset.mem_univ, if_true] using
      Finset.sum_ite_eq (Finset.univ : Finset (OrdinaryIrrep H)) ψ
        (fun _ ↦ (1 : Module.End ℂ ψ.rep))

theorem one_sub_localBrauerTwoAdicBlockFilter_eq_sum_offFilter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    1 - localBrauerTwoAdicBlockFilter Q hQ B =
      ∑ ψ ∈ Finset.univ.filter fun ψ : OrdinaryIrrep
          (Subgroup.centralizer (Q : Set G)) ↦
        ψ ∉ localOrdinaryIrrepsInBrauerFilter Q hQ B,
        ordinaryPrimitiveIdempotent ψ := by
  let H := Subgroup.centralizer (Q : Set G)
  let support := localOrdinaryIrrepsInBrauerFilter Q hQ B
  let offFilter : Finset (OrdinaryIrrep H) :=
    Finset.univ.filter fun ψ ↦ ψ ∉ support
  have hfilter : localBrauerTwoAdicBlockFilter Q hQ B =
      ∑ ψ ∈ support, ordinaryPrimitiveIdempotent ψ :=
    localBrauerTwoAdicBlockFilter_eq_sum_ordinaryPrimitiveIdempotents Q hQ B
  have hall : (∑ ψ : OrdinaryIrrep H, ordinaryPrimitiveIdempotent ψ) = 1 :=
    sum_ordinaryPrimitiveIdempotents_eq_one H
  have hpartition :
      (∑ ψ ∈ support, ordinaryPrimitiveIdempotent ψ) +
          ∑ ψ ∈ offFilter, ordinaryPrimitiveIdempotent ψ =
        ∑ ψ : OrdinaryIrrep H, ordinaryPrimitiveIdempotent ψ := by
    simpa [offFilter, support] using
      Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (OrdinaryIrrep H))
        (fun ψ ↦ ψ ∈ support) ordinaryPrimitiveIdempotent
  calc
    1 - localBrauerTwoAdicBlockFilter Q hQ B =
        (∑ ψ : OrdinaryIrrep H, ordinaryPrimitiveIdempotent ψ) -
          ∑ ψ ∈ support, ordinaryPrimitiveIdempotent ψ :=
      congrArg₂ (· - ·) hall.symm hfilter
    _ = ((∑ ψ ∈ support, ordinaryPrimitiveIdempotent ψ) +
          ∑ ψ ∈ offFilter, ordinaryPrimitiveIdempotent ψ) -
        ∑ ψ ∈ support, ordinaryPrimitiveIdempotent ψ :=
      congrArg
        (fun z ↦ z - ∑ ψ ∈ support, ordinaryPrimitiveIdempotent ψ)
        hpartition.symm
    _ = ∑ ψ ∈ offFilter, ordinaryPrimitiveIdempotent ψ :=
      add_sub_cancel_left _ _

theorem involutionOrdinaryTwoAdicBlockComplement_eq_sum_offFilter
    {G : Type} [Group G] [Finite G]
    (t : G) (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (B : BrauerBlock G) :
    1 - MonoidAlgebra.domCongr OrdinaryTwoAdicField OrdinaryTwoAdicField
        (MulEquiv.subgroupCongr
          (centralizer_zpowers_eq_centralizer_singleton t))
        (localBrauerTwoAdicBlockFilter (Subgroup.zpowers t) hQ B) =
      ∑ ψ ∈ Finset.univ.filter fun ψ : OrdinaryIrrep
          (Subgroup.centralizer (Subgroup.zpowers t : Set G)) ↦
        ψ ∉ localOrdinaryIrrepsInBrauerFilter
          (Subgroup.zpowers t) hQ B,
        MonoidAlgebra.domCongr OrdinaryTwoAdicField OrdinaryTwoAdicField
          (MulEquiv.subgroupCongr
            (centralizer_zpowers_eq_centralizer_singleton t))
          (ordinaryPrimitiveIdempotent ψ) := by
  let transport := MonoidAlgebra.domCongr
    OrdinaryTwoAdicField OrdinaryTwoAdicField
    (MulEquiv.subgroupCongr
      (centralizer_zpowers_eq_centralizer_singleton t))
  have hcomplement :=
    one_sub_localBrauerTwoAdicBlockFilter_eq_sum_offFilter
      (Subgroup.zpowers t) hQ B
  calc
    1 - transport
        (localBrauerTwoAdicBlockFilter (Subgroup.zpowers t) hQ B) =
      transport
        (1 - localBrauerTwoAdicBlockFilter (Subgroup.zpowers t) hQ B) := by
        rw [map_sub, map_one]
    _ = transport
        (∑ ψ ∈ Finset.univ.filter fun ψ : OrdinaryIrrep
            (Subgroup.centralizer (Subgroup.zpowers t : Set G)) ↦
          ψ ∉ localOrdinaryIrrepsInBrauerFilter
            (Subgroup.zpowers t) hQ B,
          ordinaryPrimitiveIdempotent ψ) := congrArg transport hcomplement
    _ = ∑ ψ ∈ Finset.univ.filter fun ψ : OrdinaryIrrep
          (Subgroup.centralizer (Subgroup.zpowers t : Set G)) ↦
        ψ ∉ localOrdinaryIrrepsInBrauerFilter
          (Subgroup.zpowers t) hQ B,
        transport (ordinaryPrimitiveIdempotent ψ) := by
      rw [map_sum]

end

end Submission
