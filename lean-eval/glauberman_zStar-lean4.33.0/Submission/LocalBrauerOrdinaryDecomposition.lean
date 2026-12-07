import Submission.LocalBrauerCompositionSupport

namespace Submission

open CategoryTheory
open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance localBrauerOrdinaryDecompositionDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α
local instance localBrauerOrdinaryDecompositionDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

noncomputable def localOrdinaryIrrepsInBrauerFilter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    Finset (OrdinaryIrrep (Subgroup.centralizer (Q : Set G))) :=
  Finset.univ.filter fun ψ ↦
    ordinaryTwoAdicGroupAlgebraAction ψ
      (localBrauerTwoAdicBlockFilter Q hQ B) = 1

@[simp]
theorem mem_localOrdinaryIrrepsInBrauerFilter
    {G : Type} [Group G] [Finite G]
    {Q : Subgroup G} {hQ : IsPGroup 2 Q} {B : BrauerBlock G}
    {ψ : OrdinaryIrrep (Subgroup.centralizer (Q : Set G))} :
    ψ ∈ localOrdinaryIrrepsInBrauerFilter Q hQ B ↔
      ordinaryTwoAdicGroupAlgebraAction ψ
        (localBrauerTwoAdicBlockFilter Q hQ B) = 1 := by
  simp [localOrdinaryIrrepsInBrauerFilter]

private theorem ordinaryIrrep_eq_of_rep_iso_for_filter
    {H : Type*} [Group H] {χ ψ : OrdinaryIrrep H}
    (hiso : Nonempty (χ.rep ≅ ψ.rep)) : χ = ψ := by
  rw [← IrrepIndex.mk_rep χ, ← IrrepIndex.mk_rep ψ]
  apply Quotient.sound
  exact hiso

theorem ordinaryPrimitiveIdempotent_action_eq_if_eq
    {H : Type} [Group H] [Finite H]
    (χ ψ : OrdinaryIrrep H) :
    ordinaryTwoAdicGroupAlgebraAction ψ
        (ordinaryPrimitiveIdempotent χ) =
      if ψ = χ then 1 else 0 := by
  rw [ordinaryPrimitiveIdempotent_action]
  by_cases heq : ψ = χ
  · subst ψ
    rw [if_pos ⟨Iso.refl χ.rep⟩, if_pos rfl]
  · have hnoIso : ¬ Nonempty (ψ.rep ≅ χ.rep) := by
      intro hiso
      exact heq (ordinaryIrrep_eq_of_rep_iso_for_filter hiso)
    rw [if_neg hnoIso, if_neg heq]

private theorem localOrdinaryPrimitiveIdempotentSum_central
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    ∀ z,
      (∑ ψ ∈ localOrdinaryIrrepsInBrauerFilter Q hQ B,
          ordinaryPrimitiveIdempotent ψ) * z =
        z * (∑ ψ ∈ localOrdinaryIrrepsInBrauerFilter Q hQ B,
          ordinaryPrimitiveIdempotent ψ) := by
  intro z
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ψ _
  exact ordinaryPrimitiveIdempotent_central ψ z

private theorem localOrdinaryPrimitiveIdempotentSum_action
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (ψ : OrdinaryIrrep (Subgroup.centralizer (Q : Set G))) :
    ordinaryTwoAdicGroupAlgebraAction ψ
        (∑ χ ∈ localOrdinaryIrrepsInBrauerFilter Q hQ B,
          ordinaryPrimitiveIdempotent χ) =
      if ψ ∈ localOrdinaryIrrepsInBrauerFilter Q hQ B then 1 else 0 := by
  rw [map_sum]
  simp_rw [ordinaryPrimitiveIdempotent_action_eq_if_eq]
  simpa only using Finset.sum_ite_eq
    (localOrdinaryIrrepsInBrauerFilter Q hQ B) ψ
    (fun _ : OrdinaryIrrep (Subgroup.centralizer (Q : Set G)) ↦
      (1 : Module.End ℂ ψ.rep))

private theorem localBrauerTwoAdicBlockFilter_action_eq_if
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (ψ : OrdinaryIrrep (Subgroup.centralizer (Q : Set G))) :
    ordinaryTwoAdicGroupAlgebraAction ψ
        (localBrauerTwoAdicBlockFilter Q hQ B) =
      if ψ ∈ localOrdinaryIrrepsInBrauerFilter Q hQ B then 1 else 0 := by
  by_cases hmem : ψ ∈ localOrdinaryIrrepsInBrauerFilter Q hQ B
  · rw [if_pos hmem]
    exact mem_localOrdinaryIrrepsInBrauerFilter.mp hmem
  · rw [if_neg hmem]
    rcases localBrauerTwoAdicBlockFilter_action_eq_zero_or_one
      Q hQ B ψ with hzero | hone
    · exact hzero
    · exact (hmem (mem_localOrdinaryIrrepsInBrauerFilter.mpr hone)).elim

theorem localBrauerTwoAdicBlockFilter_eq_sum_ordinaryPrimitiveIdempotents
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    localBrauerTwoAdicBlockFilter Q hQ B =
      ∑ ψ ∈ localOrdinaryIrrepsInBrauerFilter Q hQ B,
        ordinaryPrimitiveIdempotent ψ := by
  apply ordinaryTwoAdicCentral_ext
    (localBrauerTwoAdicBlockFilter_central Q hQ B)
    (localOrdinaryPrimitiveIdempotentSum_central Q hQ B)
  intro ψ
  rw [localBrauerTwoAdicBlockFilter_action_eq_if,
    localOrdinaryPrimitiveIdempotentSum_action]

end

end Submission
