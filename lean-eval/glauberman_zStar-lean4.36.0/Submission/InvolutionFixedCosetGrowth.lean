import Submission.InvolutionCenterTransferRemainder
import Submission.InvolutionPowersNormalizer
import Submission.SecondInvolutionCharacterColumns

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem nonidentity_fixed_centralizerCoset_strict_zpowers
    {G : Type} [Group G] [Finite G]
    (t : G) (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G)
    (hfixed : t • (g : G ⧸ Subgroup.centralizer ({t} : Set G)) =
      (g : G ⧸ Subgroup.centralizer ({t} : Set G)))
    (hnonidentity :
      (g : G ⧸ Subgroup.centralizer ({t} : Set G)) ≠
        ((1 : G) : G ⧸ Subgroup.centralizer ({t} : Set G))) :
    Subgroup.zpowers t <
        (Subgroup.zpowers t ⊔ Subgroup.zpowers (g⁻¹ * t * g)) ∧
      IsPGroup 2
        ((Subgroup.zpowers t ⊔ Subgroup.zpowers (g⁻¹ * t * g)) :
          Subgroup G) := by
  let s := g⁻¹ * t * g
  have htOrder : orderOf t = 2 :=
    orderOf_eq_two_of_involution t ht1 ht2
  have hcomm : s * t = t * s := by
    exact (involution_fixed_centralizerCoset_mk_iff t htOrder g).mp hfixed
  have hs1 : s ≠ 1 := by
    intro hs
    apply ht1
    apply (MulAut.conj g⁻¹).injective
    simpa only [MulAut.conj_apply, inv_inv, map_one] using hs
  have hs2 : s * s = 1 := by
    dsimp only [s]
    calc
      (g⁻¹ * t * g) * (g⁻¹ * t * g) = g⁻¹ * (t * t) * g := by group
      _ = 1 := by rw [ht2]; simp
  have hsNeT : s ≠ t := by
    intro hsEq
    change g⁻¹ * t * g = t at hsEq
    apply hnonidentity
    apply QuotientGroup.eq.mpr
    have hgCentral : g ∈ Subgroup.centralizer ({t} : Set G) := by
      rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
      calc
        g * t = g * (g⁻¹ * t * g) := by rw [hsEq]
        _ = t * g := by group
    simpa using (Subgroup.centralizer ({t} : Set G)).inv_mem hgCentral
  have hsNotMem : s ∉ Subgroup.zpowers t := by
    intro hsMem
    rcases mem_zpowers_involution_eq_one_or_self t s ht1 ht2 hsMem with
      hsOne | hsSelf
    · exact hs1 hsOne
    · exact hsNeT hsSelf
  have hstrict : Subgroup.zpowers t <
      Subgroup.zpowers t ⊔ Subgroup.zpowers s := by
    apply lt_of_le_of_ne le_sup_left
    intro heq
    apply hsNotMem
    rw [heq]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers s)
  have htGroup : IsPGroup 2 (Subgroup.zpowers t) :=
    zpowers_isPGroup_two_of_involution t ht1 ht2
  have hsGroup : IsPGroup 2 (Subgroup.zpowers s) :=
    zpowers_isPGroup_two_of_involution s hs1 hs2
  have hnormalizes : Subgroup.zpowers s ≤
      Subgroup.normalizer (Subgroup.zpowers t : Set G) := by
    apply le_trans _ (Subgroup.centralizer_le_normalizer _)
    rw [Subgroup.le_centralizer_iff, Subgroup.zpowers_le]
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact Commute.zpow_left (show Commute s t from hcomm) n
  have htwoGroup := IsPGroup.to_sup_of_normal_right'
    hsGroup htGroup hnormalizes
  have htwoGroup' : IsPGroup 2
      ((Subgroup.zpowers t ⊔ Subgroup.zpowers s) : Subgroup G) := by
    rw [sup_comm]
    exact htwoGroup
  exact ⟨hstrict, htwoGroup'⟩

end

end Submission
