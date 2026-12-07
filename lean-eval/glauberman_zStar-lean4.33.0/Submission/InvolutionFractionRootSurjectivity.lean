import Submission.InvolutionSpectralSpanning

namespace Submission


noncomputable section

attribute [local instance] Fintype.ofFinite

set_option maxHeartbeats 1000000 in
theorem exists_brauerRoot_lifting_fractionRoot
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (n : ℕ) (hn : Odd n)
    (μ : OrdinaryRepresentationField χ) (hμ : μ ^ n = 1) :
    ∃ ν : BrauerField, ν ^ n = 1 ∧
      ordinaryCentralizerFractionEigenvalue χ ν = μ := by
  have hμ0 : μ ≠ 0 := by
    intro hzero
    subst μ
    rw [zero_pow hn.pos.ne'] at hμ
    exact zero_ne_one hμ
  let μC := ordinaryRepresentationFieldComplexEmbedding χ μ
  have hμC0 : μC ≠ 0 := by
    intro hzero
    apply hμ0
    apply ordinaryRepresentationFieldComplexEmbedding_injective χ
    simpa only [map_zero] using hzero
  let uC : ℂˣ := Units.mk0 μC hμC0
  have huC : uC ^ n = 1 := by
    apply Units.ext
    change μC ^ n = 1
    dsimp only [μC]
    rw [← map_pow, hμ, map_one]
  let rootC : rootsOfUnity n ℂ := ⟨uC, huC⟩
  let rootB : rootsOfUnity n BrauerField := (oddRootsEquiv n hn).symm rootC
  let ν : BrauerField := ((rootB : BrauerFieldˣ) : BrauerField)
  refine ⟨ν, ?_, ?_⟩
  · have hrootB : (rootB : BrauerFieldˣ) ^ n = 1 := rootB.property
    exact congrArg Units.val hrootB
  · apply ordinaryRepresentationFieldComplexEmbedding_injective χ
    calc
      ordinaryRepresentationFieldComplexEmbedding χ
          (ordinaryCentralizerFractionEigenvalue χ ν) =
          brauerRamifiedComplexEmbedding (OrdinaryRepresentationField χ)
            (ordinaryCentralizerIntegralEigenvalue χ ν) := rfl
      _ = ((brauerLift n hn rootB : ℂˣ) : ℂ) :=
        brauerRamifiedTeichmullerLift_complex_root
          (OrdinaryRepresentationField χ) n hn rootB
      _ = μC := by
        change ((((oddRootsEquiv n hn) rootB : rootsOfUnity n ℂ) : ℂˣ) : ℂ) = μC
        rw [MulEquiv.apply_symm_apply]
        rfl
      _ = ordinaryRepresentationFieldComplexEmbedding χ μ := rfl

end

end Submission
