import Submission.NormalizerBrauerIdempotentUniqueness

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

theorem normalizerInvariantCentralIdempotent_eq_zero_or_factorOrbitSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (d : MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)))
    (hdIdempotent : IsIdempotentElem d)
    (hdCentral : ∀ z, d * z = z * d)
    (hdInvariant : ∀ n : Subgroup.normalizer (Q : Set G),
      normalizerCentralizerGroupAlgebraConjugation Q n d = d)
    (hdSuborbit : d * brauerImageFactorOrbitSum Q hQ B x = d) :
    d = 0 ∨ d = brauerImageFactorOrbitSum Q hQ B x := by
  have hdxIdempotent : IsIdempotentElem (d * x.1) := by
    change (d * x.1) * (d * x.1) = d * x.1
    calc
      (d * x.1) * (d * x.1) = d * (x.1 * d) * x.1 := by group
      _ = d * (d * x.1) * x.1 := by rw [← hdCentral x.1]
      _ = (d * d) * (x.1 * x.1) := by group
      _ = d * x.1 := by rw [hdIdempotent.eq, x.2.1.1.eq]
  have hdxCentral : ∀ z, (d * x.1) * z = z * (d * x.1) := by
    intro z
    calc
      (d * x.1) * z = d * (x.1 * z) := mul_assoc _ _ _
      _ = d * (z * x.1) := by rw [x.2.1.2.1 z]
      _ = (d * z) * x.1 := (mul_assoc _ _ _).symm
      _ = (z * d) * x.1 := by rw [hdCentral z]
      _ = z * (d * x.1) := mul_assoc _ _ _
  have hdxSub : (d * x.1) * x.1 = d * x.1 := by
    rw [mul_assoc, x.2.1.1.eq]
  rcases x.2.1.2.2.2 (d * x.1) hdxIdempotent hdxCentral hdxSub with
    hdxZero | hdxOne
  · left
    have hfactorZero (y : BrauerImagePrimitiveFactor Q hQ B)
        (hy : y ∈ brauerImageFactorOrbitFinset Q hQ B x) :
        d * y.1 = 0 := by
      obtain ⟨n, hn⟩ :=
        (mem_brauerImageFactorOrbitFinset Q hQ B x y).mp hy
      have hmapped := congrArg
        (normalizerCentralizerGroupAlgebraConjugation Q n) hdxZero
      rw [map_mul, hdInvariant n, map_zero] at hmapped
      rw [← hn]
      exact hmapped
    have hsumZero :
        d * brauerImageFactorOrbitSum Q hQ B x = 0 := by
      rw [brauerImageFactorOrbitSum, Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro y hy
      exact hfactorZero y hy
    exact hdSuborbit.symm.trans hsumZero
  · right
    have hfactorOne (y : BrauerImagePrimitiveFactor Q hQ B)
        (hy : y ∈ brauerImageFactorOrbitFinset Q hQ B x) :
        d * y.1 = y.1 := by
      obtain ⟨n, hn⟩ :=
        (mem_brauerImageFactorOrbitFinset Q hQ B x y).mp hy
      have hmapped := congrArg
        (normalizerCentralizerGroupAlgebraConjugation Q n) hdxOne
      rw [map_mul, hdInvariant n] at hmapped
      rw [← hn]
      exact hmapped
    have hsumOne : d * brauerImageFactorOrbitSum Q hQ B x =
        brauerImageFactorOrbitSum Q hQ B x := by
      rw [brauerImageFactorOrbitSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      exact hfactorOne y hy
    exact hdSuborbit.symm.trans hsumOne

end

end Submission
