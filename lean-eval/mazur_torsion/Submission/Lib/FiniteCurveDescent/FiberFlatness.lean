import Mathlib
namespace Submission.Lib.FiniteCurveDescent
noncomputable section
open IsLocalRing Module TensorProduct
open scoped nonZeroDivisors
/-- Lifts of a residue basis form a basis if their number is at most the dimension
after an injective field extension. -/
private theorem free_of_residue_finrank_le (R K M : Type*) [CommRing R] [IsLocalRing R]
    [Field K] [Algebra R K] [FaithfulSMul R K] [AddCommGroup M] [Module R M]
    [Module.Finite R M]
    (h : finrank (ResidueField R) ((ResidueField R) ⊗[R] M) ≤ finrank K (K ⊗[R] M)) :
    Free R M := by
  classical
  let k := ResidueField R
  let b := Module.finBasis k (k ⊗[R] M)
  choose v hv using fun i ↦ TensorProduct.mk_surjective R M k Ideal.Quotient.mk_surjective (b i)
  have hspan := IsLocalRing.span_eq_top_of_tmul_eq_basis v b hv
  let u := TensorProduct.mk R K M 1
  have hs : Submodule.span K (Set.range (u ∘ v)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.baseChange_span, hspan, Submodule.baseChange_top]
  have hli := linearIndependent_of_top_le_span_of_card_le_finrank hs.ge (by simpa [b, k] using h)
  exact .of_basis (Basis.mk ((hli.restrict_scalars' R).of_comp u) hspan.ge)
/-- A finite module over a domain is flat if the dimension of each geometric closed fiber
is at most its generic rank. -/
theorem flat_of_geometric_fiber_finrank_le (R K M : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : ∀ (m : Ideal R) [m.IsMaximal],
      let L := AlgebraicClosure m.ResidueField
      finrank L (L ⊗[R] M) ≤ finrank K (K ⊗[R] M)) :
    Flat R M := by
  apply Module.flat_of_localized_maximal
  intro m hm
  let T := Localization.AtPrime m
  let k := m.ResidueField
  let L := AlgebraicClosure k
  let : Algebra T K := IsLocalization.localizationAlgebraOfSubmonoidLe T K m.primeCompl R⁰
    m.primeCompl_le_nonZeroDivisors
  have : IsScalarTower R T K := IsLocalization.localization_isScalarTower_of_submonoid_le T K
    m.primeCompl R⁰ m.primeCompl_le_nonZeroDivisors
  have : IsFractionRing T K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization m.primeCompl T K
  let N := T ⊗[R] M
  have hdim : finrank (ResidueField T) ((ResidueField T) ⊗[T] N) ≤ finrank K (K ⊗[T] N) := by
    calc
      finrank k (k ⊗[T] N) = finrank k (k ⊗[R] M) :=
        (AlgebraTensorModule.cancelBaseChange R T k k M).finrank_eq
      _ = finrank L (L ⊗[k] (k ⊗[R] M)) := finrank_baseChange.symm
      _ = finrank L (L ⊗[R] M) := (AlgebraTensorModule.cancelBaseChange R k L L M).finrank_eq
      _ ≤ finrank K (K ⊗[R] M) := h m
      _ = finrank K (K ⊗[T] N) := (AlgebraTensorModule.cancelBaseChange R T K K M).finrank_eq.symm
  have := free_of_residue_finrank_le T K N hdim
  have := Module.Flat.trans R T N
  exact Module.Flat.of_linearEquiv ((LocalizedModule.equivTensorProduct m.primeCompl M).restrictScalars R)
end
end Submission.Lib.FiniteCurveDescent
