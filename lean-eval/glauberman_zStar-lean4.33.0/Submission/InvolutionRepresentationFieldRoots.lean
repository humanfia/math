import Submission.InvolutionSpectralTraceRecombination
import Submission.StableLatticeRoots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

noncomputable def ordinaryRepresentationFieldComplexEmbedding
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    OrdinaryRepresentationField χ →+* ℂ :=
  brauerWittAlgebraicClosureEquivComplex.toRingHom.comp
    (algebraMap (OrdinaryRepresentationField χ) BrauerWittAlgebraicClosure)

theorem ordinaryRepresentationFieldComplexEmbedding_injective
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Function.Injective (ordinaryRepresentationFieldComplexEmbedding χ) :=
  brauerWittAlgebraicClosureEquivComplex.injective.comp
    (algebraMap (OrdinaryRepresentationField χ)
      BrauerWittAlgebraicClosure).injective

set_option maxHeartbeats 1000000 in
theorem ordinaryRepresentationField_exists_isPrimitiveRoot
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G)
    (n : ℕ) (hn : Odd n) :
    ∃ ζ : OrdinaryRepresentationField χ, IsPrimitiveRoot ζ n := by
  letI : NeZero (n : ℂ) := ⟨Nat.cast_ne_zero.mpr hn.pos.ne'⟩
  obtain ⟨ζC, hζC⟩ := HasEnoughRootsOfUnity.prim (M := ℂ) (n := n)
  have hζC0 : ζC ≠ 0 := hζC.ne_zero hn.pos.ne'
  let uC : ℂˣ := Units.mk0 ζC hζC0
  have huC : uC ^ n = 1 := by
    apply Units.ext
    exact hζC.pow_eq_one
  let rootC : rootsOfUnity n ℂ := ⟨uC, huC⟩
  let rootB : rootsOfUnity n BrauerField := (oddRootsEquiv n hn).symm rootC
  let ν : BrauerField := ((rootB : BrauerFieldˣ) : BrauerField)
  let ζ := ordinaryCentralizerFractionEigenvalue χ ν
  refine ⟨ζ, ?_⟩
  apply IsPrimitiveRoot.of_map_of_injective
    (f := ordinaryRepresentationFieldComplexEmbedding χ) ?_
    (ordinaryRepresentationFieldComplexEmbedding_injective χ)
  have himage : ordinaryRepresentationFieldComplexEmbedding χ ζ = ζC := by
    calc
      ordinaryRepresentationFieldComplexEmbedding χ ζ =
          brauerRamifiedComplexEmbedding (OrdinaryRepresentationField χ)
            (ordinaryCentralizerIntegralEigenvalue χ ν) := rfl
      _ = ((brauerLift n hn rootB : ℂˣ) : ℂ) :=
        brauerRamifiedTeichmullerLift_complex_root
          (OrdinaryRepresentationField χ) n hn rootB
      _ = ζC := by
        change ((((oddRootsEquiv n hn) rootB : rootsOfUnity n ℂ) : ℂˣ) : ℂ) = ζC
        rw [MulEquiv.apply_symm_apply]
        rfl
  rw [himage]
  exact hζC

theorem ordinaryRepresentationField_X_pow_sub_one_splits
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G)
    (n : ℕ) (hn : Odd n) :
    (Polynomial.X ^ n - Polynomial.C 1 :
      Polynomial (OrdinaryRepresentationField χ)).Splits := by
  obtain ⟨ζ, hζ⟩ := ordinaryRepresentationField_exists_isPrimitiveRoot χ n hn
  exact Polynomial.X_pow_sub_one_splits hζ

end

end Submission
