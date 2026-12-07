import Submission.BrauerPairUniqueness

namespace Submission

noncomputable section

theorem mem_zpowers_involution_eq_one_or_self
    {G : Type} [Group G] [Finite G]
    (u x : G) (hu1 : u ≠ 1) (hu2 : u * u = 1)
    (hx : x ∈ Subgroup.zpowers u) : x = 1 ∨ x = u := by
  classical
  have huPow : u ^ 2 = 1 := by simpa [pow_two] using hu2
  have huOrder : orderOf u = 2 := orderOf_eq_prime huPow hu1
  have hxRange := mem_zpowers_iff_mem_range_orderOf.mp hx
  rw [huOrder] at hxRange
  simp only [Finset.mem_image, Finset.mem_range] at hxRange
  obtain ⟨n, hn, hpow⟩ := hxRange
  interval_cases n
  · left
    simpa using hpow.symm
  · right
    simpa using hpow.symm

theorem normalizer_zpowers_eq_centralizer_of_involution
    {G : Type} [Group G] [Finite G]
    (u : G) (hu1 : u ≠ 1) (hu2 : u * u = 1) :
    Subgroup.normalizer (Subgroup.zpowers u : Set G) =
      Subgroup.centralizer (Subgroup.zpowers u : Set G) := by
  apply le_antisymm
  · intro g hg
    rw [centralizer_zpowers_eq_centralizer_singleton,
      Subgroup.mem_centralizer_iff]
    intro x hx
    have hxEq : x = u := by simpa using hx
    subst x
    have huMem : u ∈ Subgroup.zpowers u := Subgroup.mem_zpowers u
    have hconjMem : g * u * g⁻¹ ∈ Subgroup.zpowers u :=
      (Subgroup.mem_normalizer_iff.mp hg u).mp huMem
    rcases mem_zpowers_involution_eq_one_or_self u (g * u * g⁻¹)
        hu1 hu2 hconjMem with hconjOne | hconjU
    · exfalso
      apply hu1
      calc
        u = g⁻¹ * (g * u * g⁻¹) * g := by group
        _ = 1 := by rw [hconjOne]; group
    · exact ((mul_inv_eq_iff_eq_mul).mp hconjU).symm
  · exact Subgroup.centralizer_le_normalizer _

end

end Submission
