import Submission.FinalCharacterArithmetic

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem weaklyClosedIn_isolated_involution
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Sylow 2 G) (ht1 : t ≠ 1) (ht2 : t * t = 1)
    (hweak : WeaklyClosedIn t P) :
    ∀ g : G,
      (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t := by
  intro g hcomm
  let s := g * t * g⁻¹
  have hs1 : s ≠ 1 := by
    intro hs
    apply ht1
    apply (MulAut.conj g).injective
    simpa only [MulAut.conj_apply, map_one] using hs
  have hs2 : s * s = 1 := by
    dsimp only [s]
    calc
      (g * t * g⁻¹) * (g * t * g⁻¹) = g * (t * t) * g⁻¹ := by group
      _ = 1 := by rw [ht2]; simp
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
  have hsup := IsPGroup.to_sup_of_normal_right'
    hsGroup htGroup hnormalizes
  obtain ⟨Q, hQ⟩ := hsup.exists_le_sylow
  have htQ : t ∈ Q :=
    hQ (show t ∈ Subgroup.zpowers s ⊔ Subgroup.zpowers t from
      Subgroup.mem_sup_right (Subgroup.mem_zpowers t))
  have hsQ : s ∈ Q :=
    hQ (show s ∈ Subgroup.zpowers s ⊔ Subgroup.zpowers t from
      Subgroup.mem_sup_left (Subgroup.mem_zpowers s))
  have hQweak : WeaklyClosedIn t Q :=
    weaklyClosedIn_sylow_of_weaklyClosedIn t P Q hweak htQ
  exact hQweak.2 g hsQ

theorem principalBlock_final_sum_eq_zero_of_counterexample
    {G : Type} [Group G] [Fintype G]
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (X : SecondInvolutionWitness t P) :
    ∑ χ : PrincipalOrdinaryIrrep G,
      (χ.1.character 1 + χ.1.character t) * χ.1.character X.1 = 0 := by
  exact principalBlock_final_sum_eq_zero_of_isolated
    t P X hcounter.1 hcounter.2.1
      (weaklyClosedIn_isolated_involution
        t P hcounter.1 hcounter.2.1 hcounter.2.2.1)

end

end Submission
