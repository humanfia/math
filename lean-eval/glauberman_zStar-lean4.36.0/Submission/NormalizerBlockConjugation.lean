import Submission.BlockConjugation

namespace Submission

noncomputable section

def normalizerCentralizerConjugation
    {G : Type} [Group G] (Q : Subgroup G)
    (n : Subgroup.normalizer (Q : Set G)) :
    Subgroup.centralizer (Q : Set G) ≃*
      Subgroup.centralizer (Q : Set G) where
  toFun c := ⟨(n : G) * (c : G) * (n : G)⁻¹, by
    rw [Subgroup.mem_centralizer_iff]
    intro q hq
    have hnInv : (n : G)⁻¹ ∈ Subgroup.normalizer (Q : Set G) :=
      Subgroup.inv_mem _ n.property
    have hqn : (n : G)⁻¹ * q * (n : G) ∈ Q := by
      simpa using (Subgroup.mem_normalizer_iff.mp hnInv q).mp hq
    have hc := (Subgroup.mem_centralizer_iff.mp c.property)
      ((n : G)⁻¹ * q * (n : G)) hqn
    calc
      q * ((n : G) * (c : G) * (n : G)⁻¹) =
          (n : G) * (((n : G)⁻¹ * q * (n : G)) * (c : G)) * (n : G)⁻¹ := by
        group
      _ = (n : G) * ((c : G) * ((n : G)⁻¹ * q * (n : G))) * (n : G)⁻¹ := by
        rw [hc]
      _ = ((n : G) * (c : G) * (n : G)⁻¹) * q := by group⟩
  invFun c := ⟨(n : G)⁻¹ * (c : G) * (n : G), by
    rw [Subgroup.mem_centralizer_iff]
    intro q hq
    have hqn : (n : G) * q * (n : G)⁻¹ ∈ Q :=
      (Subgroup.mem_normalizer_iff.mp n.property q).mp hq
    have hc := (Subgroup.mem_centralizer_iff.mp c.property)
      ((n : G) * q * (n : G)⁻¹) hqn
    calc
      q * ((n : G)⁻¹ * (c : G) * (n : G)) =
          (n : G)⁻¹ * (((n : G) * q * (n : G)⁻¹) * (c : G)) * (n : G) := by
        group
      _ = (n : G)⁻¹ * ((c : G) * ((n : G) * q * (n : G)⁻¹)) * (n : G) := by
        rw [hc]
      _ = ((n : G)⁻¹ * (c : G) * (n : G)) * q := by group⟩
  left_inv c := by ext; simp; group
  right_inv c := by ext; simp; group
  map_mul' c d := by ext; simp

noncomputable def normalizerCentralizerGroupAlgebraConjugation
    {G : Type} [Group G] (Q : Subgroup G)
    (n : Subgroup.normalizer (Q : Set G)) :
    MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) ≃ₐ[BrauerField]
      MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) :=
  MonoidAlgebra.domCongr BrauerField BrauerField
    (normalizerCentralizerConjugation Q n)

@[simp]
theorem normalizerCentralizerGroupAlgebraConjugation_single
    {G : Type} [Group G] (Q : Subgroup G)
    (n : Subgroup.normalizer (Q : Set G))
    (c : Subgroup.centralizer (Q : Set G)) (r : BrauerField) :
    normalizerCentralizerGroupAlgebraConjugation Q n
        (MonoidAlgebra.single c r) =
      MonoidAlgebra.single (normalizerCentralizerConjugation Q n c) r := by
  simp [normalizerCentralizerGroupAlgebraConjugation]

theorem normalizerCentralizerGroupAlgebraConjugation_blockIdempotent_of_involution
    {G : Type} [Group G] [Finite G]
    (u : G) (hu1 : u ≠ 1) (hu2 : u * u = 1)
    (n : Subgroup.normalizer (Subgroup.zpowers u : Set G))
    (b : BrauerBlock
      (Subgroup.centralizer (Subgroup.zpowers u : Set G))) :
    normalizerCentralizerGroupAlgebraConjugation (Subgroup.zpowers u) n
        (blockIdempotent b) = blockIdempotent b := by
  let H := Subgroup.centralizer (Subgroup.zpowers u : Set G)
  have hnH : (n : G) ∈ H := by
    change (n : G) ∈ Subgroup.centralizer (Subgroup.zpowers u : Set G)
    rw [← normalizer_zpowers_eq_centralizer_of_involution u hu1 hu2]
    exact n.property
  let nH : H := ⟨n, hnH⟩
  have hconjugation : normalizerCentralizerConjugation (Subgroup.zpowers u) n =
      MulAut.conj nH := by
    ext c
    rfl
  rw [normalizerCentralizerGroupAlgebraConjugation, hconjugation]
  exact groupAlgebraConjugation_blockIdempotent nH b

end

end Submission
