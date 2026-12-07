import Submission.TwoSubgroupConjugationTraceFixedPoints

namespace Submission

noncomputable section

theorem nonidentity_fixed_normalizerCoset_strict_twoSubgroup
    {G : Type*} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (g : G)
    (hfixed :
      (g : G ⧸ Subgroup.normalizer (Q : Set G)) ∈
        MulAction.fixedPoints Q (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hnonidentity :
      (g : G ⧸ Subgroup.normalizer (Q : Set G)) ≠
        ((1 : G) : G ⧸ Subgroup.normalizer (Q : Set G))) :
    Q < Q ⊔ Q.map (MulAut.conj g⁻¹).toMonoidHom ∧
      IsPGroup 2
        ((Q ⊔ Q.map (MulAut.conj g⁻¹).toMonoidHom) : Subgroup G) := by
  let Qg := Q.map (MulAut.conj g⁻¹).toMonoidHom
  have hQgNormalizer : Qg ≤ Subgroup.normalizer (Q : Set G) := by
    intro x hx
    obtain ⟨q, hqQ, rfl⟩ := hx
    have hqFixed := MulAction.mem_fixedPoints.mp hfixed ⟨q, hqQ⟩
    change
      (((q * g : G)) : G ⧸ Subgroup.normalizer (Q : Set G)) =
        (g : G ⧸ Subgroup.normalizer (Q : Set G)) at hqFixed
    have hmem := QuotientGroup.eq.mp hqFixed
    have hinv := (Subgroup.normalizer (Q : Set G)).inv_mem hmem
    simpa [MulAut.conj_apply, mul_inv_rev, mul_assoc] using hinv
  have hQg : IsPGroup 2 Qg :=
    hQ.map (MulAut.conj g⁻¹).toMonoidHom
  have hgenerated : IsPGroup 2 ((Q ⊔ Qg) : Subgroup G) := by
    have hreverse := IsPGroup.to_sup_of_normal_right'
      hQg hQ hQgNormalizer
    rw [sup_comm]
    exact hreverse
  have hstrict : Q < Q ⊔ Qg := by
    apply lt_of_le_of_ne le_sup_left
    intro heq
    have hQgLe : Qg ≤ Q := by
      rw [heq]
      exact le_sup_right
    have hcard : Nat.card Q ≤ Nat.card Qg := by
      rw [Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective]
    have hQgEq : Qg = Q :=
      Subgroup.eq_of_le_of_card_ge hQgLe hcard
    have hgInvNormalizer : g⁻¹ ∈ Subgroup.normalizer (Q : Set G) := by
      apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
      exact hQgEq
    have hgNormalizer : g ∈ Subgroup.normalizer (Q : Set G) := by
      have := (Subgroup.normalizer (Q : Set G)).inv_mem hgInvNormalizer
      simpa only [inv_inv] using this
    apply hnonidentity
    apply QuotientGroup.eq.mpr
    simpa using (Subgroup.normalizer (Q : Set G)).inv_mem hgNormalizer
  exact ⟨hstrict, hgenerated⟩

end

end Submission
