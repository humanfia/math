import Submission.BrauerImageFactorOrbitSum

namespace Submission

open scoped BigOperators
noncomputable section

attribute [local instance] Fintype.ofFinite
local instance brauerImageFactorOrbitInvariantDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

theorem image_smul_brauerImageFactorOrbitFinset
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (n : Subgroup.normalizer (Q : Set G))
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    (brauerImageFactorOrbitFinset Q hQ B x).image (fun y => n • y) =
      brauerImageFactorOrbitFinset Q hQ B x := by
  ext y
  simp only [Finset.mem_image,
    mem_brauerImageFactorOrbitFinset Q hQ B x]
  constructor
  · rintro ⟨z, ⟨m, hm⟩, hz⟩
    refine ⟨n * m, ?_⟩
    calc
      (n * m) • x = n • (m • x) := mul_smul n m x
      _ = n • z := congrArg (fun w => n • w) hm
      _ = y := hz
  · rintro ⟨m, hm⟩
    refine ⟨n⁻¹ • y, ?_, ?_⟩
    · refine ⟨n⁻¹ * m, ?_⟩
      calc
        (n⁻¹ * m) • x = n⁻¹ • (m • x) := mul_smul n⁻¹ m x
        _ = n⁻¹ • y := congrArg (fun w => n⁻¹ • w) hm
    · simp

theorem normalizerCentralizerGroupAlgebraConjugation_factorOrbitSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (n : Subgroup.normalizer (Q : Set G))
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    normalizerCentralizerGroupAlgebraConjugation Q n
        (brauerImageFactorOrbitSum Q hQ B x) =
      brauerImageFactorOrbitSum Q hQ B x := by
  let orbit := brauerImageFactorOrbitFinset Q hQ B x
  change normalizerCentralizerGroupAlgebraConjugation Q n
      (∑ y ∈ orbit, y.1) = ∑ y ∈ orbit, y.1
  rw [map_sum]
  change (∑ y ∈ orbit, (n • y).1) = ∑ y ∈ orbit, y.1
  calc
    (∑ y ∈ orbit, (n • y).1) =
        ∑ z ∈ orbit.image (fun y => n • y), z.1 := by
          symm
          rw [Finset.sum_image (MulAction.injective n).injOn]
    _ = ∑ y ∈ orbit, y.1 := by
      rw [image_smul_brauerImageFactorOrbitFinset Q hQ B n x]

end

end Submission
