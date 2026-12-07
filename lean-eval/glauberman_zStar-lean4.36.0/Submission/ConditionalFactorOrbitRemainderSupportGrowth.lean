import Submission.ConditionalFactorOrbitRemainderGrowth

namespace Submission

noncomputable section

noncomputable def fixedNormalizerCosetTraceSupportTwoSubgroup
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) : Subgroup G :=
  Q ⊔ Q.map
    (MulAut.conj (fixedNormalizerCosetRepresentative Q q)).toMonoidHom

theorem fixedNormalizerCoset_inverseConjugate_le_normalizer
    {G : Type} [Group G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    Q.map (MulAut.conj
        (fixedNormalizerCosetRepresentative Q q)⁻¹).toMonoidHom ≤
      Subgroup.normalizer (Q : Set G) := by
  intro x hx
  obtain ⟨a, haQ, rfl⟩ := hx
  have haFixed := MulAction.mem_fixedPoints.mp q.2 ⟨a, haQ⟩
  rw [← fixedNormalizerCosetRepresentative_mk Q q] at haFixed
  change
    (((a * fixedNormalizerCosetRepresentative Q q : G)) :
        G ⧸ Subgroup.normalizer (Q : Set G)) =
      ((fixedNormalizerCosetRepresentative Q q : G) :
        G ⧸ Subgroup.normalizer (Q : Set G)) at haFixed
  have hmem := QuotientGroup.eq.mp haFixed
  have hinv := (Subgroup.normalizer (Q : Set G)).inv_mem hmem
  simpa [MulAut.conj_apply, mul_inv_rev, mul_assoc] using hinv

theorem fixedNormalizerCoset_le_normalizer_traceSupportConjugate
    {G : Type} [Group G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    Q ≤ Subgroup.normalizer
      (Q.map (MulAut.conj
        (fixedNormalizerCosetRepresentative Q q)).toMonoidHom : Set G) := by
  let g := fixedNormalizerCosetRepresentative Q q
  have hinverse := fixedNormalizerCoset_inverseConjugate_le_normalizer Q q
  have hmapped := Subgroup.map_mono
    (f := (MulAut.conj g).toMonoidHom) hinverse
  have hcancel :
      (Q.map (MulAut.conj g⁻¹).toMonoidHom).map
          (MulAut.conj g).toMonoidHom = Q := by
    rw [Subgroup.map_map]
    convert Subgroup.map_id Q
    ext a
    simp [MulAut.conj_apply, mul_assoc]
  rw [hcancel, Subgroup.map_equiv_normalizer_eq Q (MulAut.conj g)] at hmapped
  exact hmapped

theorem nonidentityFixedNormalizerCoset_strict_traceSupportTwoSubgroup
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hq : q ∈ nonidentityFixedNormalizerCosets Q) :
    Q < fixedNormalizerCosetTraceSupportTwoSubgroup Q q ∧
      IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) := by
  let g := fixedNormalizerCosetRepresentative Q q
  let Qg := Q.map (MulAut.conj g).toMonoidHom
  have hQg : IsPGroup 2 Qg :=
    hQ.map (MulAut.conj g).toMonoidHom
  have hQNormalizer : Q ≤ Subgroup.normalizer (Qg : Set G) := by
    exact fixedNormalizerCoset_le_normalizer_traceSupportConjugate Q q
  have hgenerated : IsPGroup 2 ((Q ⊔ Qg) : Subgroup G) :=
    hQ.to_sup_of_normal_right' hQg hQNormalizer
  have hstrict : Q < Q ⊔ Qg := by
    apply lt_of_le_of_ne le_sup_left
    intro heq
    have hQgLe : Qg ≤ Q := by
      rw [heq]
      exact le_sup_right
    have hcard : Nat.card Q ≤ Nat.card Qg := by
      rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]
    have hQgEq : Qg = Q :=
      Subgroup.eq_of_le_of_card_ge hQgLe hcard
    have hgNormalizer : g ∈ Subgroup.normalizer (Q : Set G) := by
      apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
      exact hQgEq
    have hqNonidentity :=
      (mem_nonidentityFixedNormalizerCosets Q q).mp hq
    apply hqNonidentity
    apply Subtype.ext
    calc
      q.1 = (g : G ⧸ Subgroup.normalizer (Q : Set G)) :=
        (fixedNormalizerCosetRepresentative_mk Q q).symm
      _ = ((1 : G) : G ⧸ Subgroup.normalizer (Q : Set G)) := by
        apply QuotientGroup.eq.mpr
        simpa using (Subgroup.normalizer (Q : Set G)).inv_mem hgNormalizer
      _ = (normalizerIdentityFixedCoset Q).1 := rfl
  change Q < Q ⊔ Qg ∧ IsPGroup 2 ((Q ⊔ Qg) : Subgroup G)
  exact ⟨hstrict, hgenerated⟩

end

end Submission
