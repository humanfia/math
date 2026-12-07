import Submission.RamifiedRootCompatibility
import Submission.BrauerCharacters

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

theorem brauerRamifiedComplexEmbedding_injective
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E] :
    Function.Injective (brauerRamifiedComplexEmbedding E) :=
  brauerWittAlgebraicClosureEquivComplex.injective.comp
    ((algebraMap E BrauerWittAlgebraicClosure).injective.comp
      (IsFractionRing.injective (BrauerRamifiedRing E) E))

private theorem eq_one_of_odd_pow_eq_one_of_map_eq_one
    {R k : Type*} [CommRing R] [IsDomain R] [Field k] [CharP k 2]
    (reduction : R →+* k) (n : ℕ) (hn : Odd n) (x : R)
    (hpow : x ^ n = 1) (hreduction : reduction x = 1) :
    x = 1 := by
  let geometricSum : R := Finset.sum (Finset.range n) (fun i => x ^ i)
  have hproduct : (x - 1) * geometricSum = 0 := by
    dsimp only [geometricSum]
    rw [mul_geom_sum, hpow, sub_self]
  rcases mul_eq_zero.mp hproduct with hroot | hsum
  · exact sub_eq_zero.mp hroot
  · have hsumMapped : reduction geometricSum = 0 := by
      rw [hsum, map_zero]
    have hnzero : (n : k) = 0 := by
      dsimp only [geometricSum] at hsumMapped
      rw [map_sum] at hsumMapped
      simpa [hreduction] using hsumMapped
    exact (hn.not_two_dvd_nat
      ((CharP.cast_eq_zero_iff k 2 n).mp hnzero)).elim

theorem ringHom_injective_on_odd_roots_of_char_two
    {R k : Type*} [CommRing R] [IsDomain R] [Field k] [CharP k 2]
    (reduction : R →+* k) (n : ℕ) (hn : Odd n) {x y : R}
    (hx : x ^ n = 1) (hy : y ^ n = 1)
    (hreduction : reduction x = reduction y) :
    x = y := by
  have hnzero : n ≠ 0 := (Odd.pos hn).ne'
  let z := x * y ^ (n - 1)
  have hzpow : z ^ n = 1 := by
    change (x * y ^ (n - 1)) ^ n = 1
    rw [mul_pow, hx, one_mul, ← pow_mul, Nat.mul_comm, pow_mul, hy,
      one_pow]
  have hzreduction : reduction z = 1 := by
    change reduction (x * y ^ (n - 1)) = 1
    rw [map_mul, map_pow, hreduction, mul_pow_sub_one hnzero,
      ← map_pow, hy, map_one]
  have hz : z = 1 :=
    eq_one_of_odd_pow_eq_one_of_map_eq_one reduction n hn z hzpow hzreduction
  calc
    x = x * 1 := (mul_one x).symm
    _ = x * (y ^ (n - 1) * y) := by
      rw [pow_sub_one_mul hnzero, hy]
    _ = z * y := by dsimp only [z]; rw [mul_assoc]
    _ = y := by rw [hz, one_mul]

theorem brauerRamifiedReduction_injective_on_odd_roots
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E]
    (n : ℕ) (hn : Odd n) {x y : BrauerRamifiedRing E}
    (hx : x ^ n = 1) (hy : y ^ n = 1)
    (hreduction :
      algebraMap (BrauerRamifiedRing E) BrauerField x =
        algebraMap (BrauerRamifiedRing E) BrauerField y) :
    x = y :=
  ringHom_injective_on_odd_roots_of_char_two
    (algebraMap (BrauerRamifiedRing E) BrauerField) n hn hx hy hreduction

theorem linearMap_charpoly_root_pow_eq_one
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Free K V] [Module.Finite K V]
    (f : Module.End K V) (n : ℕ) (hpowMap : f ^ n = 1)
    {root : K} (hroot : root ∈ f.charpoly.roots) :
    root ^ n = 1 := by
  have hroot' : f.charpoly.IsRoot root :=
    (Polynomial.mem_roots (LinearMap.charpoly_monic f).ne_zero).mp hroot
  have heigen : f.HasEigenvalue root :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 hroot'
  rcases heigen.exists_hasEigenvector with ⟨vector, hvector⟩
  have hvectorPow : (f ^ n) vector = root ^ n • vector :=
    hvector.pow_apply n
  have hvectorEq : vector = root ^ n • vector := by
    simpa [hpowMap] using hvectorPow
  have hsmul : (1 - root ^ n) • vector = 0 := by
    rw [sub_smul, one_smul, ← hvectorEq, sub_self]
  rcases smul_eq_zero.mp hsmul with hzero | hzero
  · exact (sub_eq_zero.mp hzero).symm
  · exact (hvector.2 hzero).elim

theorem ordinaryStableLattice_charpoly_map_ramifiedComplex
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) (g : G) :
    (stableLatticeIntegralCharpoly (ordinaryDescendedRepresentation χ)
      (ordinaryStableLattice χ) g).map
        (brauerRamifiedComplexEmbedding (OrdinaryRepresentationField χ)) =
      LinearMap.charpoly (FDRep.ρ χ.rep g) := by
  exact ordinaryStableLattice_charpoly_map_complex χ g

theorem ordinaryStableLattice_complexRoot_mem_ramifiedRange
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G)
    (g : TwoRegularElements G) {root : ℂ}
    (hroot : root ∈
      ((stableLatticeIntegralCharpoly (ordinaryDescendedRepresentation χ)
        (ordinaryStableLattice χ) (g : G)).map
          (brauerRamifiedComplexEmbedding
            (OrdinaryRepresentationField χ))).roots) :
    root ∈ Set.range (brauerRamifiedComplexEmbedding
      (OrdinaryRepresentationField χ)) := by
  let n := orderOf (g : G)
  have hrootComplex : root ∈
      (LinearMap.charpoly (FDRep.ρ χ.rep (g : G))).roots := by
    rw [← ordinaryStableLattice_charpoly_map_ramifiedComplex]
    exact hroot
  have hactionPow : (FDRep.ρ χ.rep (g : G)) ^ n = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hrootPow : root ^ n = 1 :=
    linearMap_charpoly_root_pow_eq_one _ n hactionPow hrootComplex
  have hnzero : n ≠ 0 := (Odd.pos g.property).ne'
  have hrootNonzero : root ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow hnzero] at hrootPow
    exact zero_ne_one hrootPow
  let rootUnit : ℂˣ := Units.mk0 root hrootNonzero
  have hrootUnitPow : rootUnit ^ n = 1 := by
    apply Units.ext
    exact hrootPow
  let complexRoot : rootsOfUnity n ℂ := ⟨rootUnit, hrootUnitPow⟩
  obtain ⟨modularRoot, hmodularRoot⟩ :=
    (brauerWittOddRootsEquiv n g.property).surjective complexRoot
  refine ⟨brauerRamifiedTeichmullerLift
    (OrdinaryRepresentationField χ)
      ((modularRoot : BrauerFieldˣ) : BrauerField), ?_⟩
  rw [brauerRamifiedTeichmullerLift_complex_root
    (OrdinaryRepresentationField χ) n g.property modularRoot]
  change (((brauerWittOddRootsEquiv n g.property modularRoot :
    rootsOfUnity n ℂ) : ℂˣ) : ℂ) = root
  rw [hmodularRoot]
  rfl

theorem ordinaryStableLattice_integralCharpoly_splits
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G)
    (g : TwoRegularElements G) :
    (stableLatticeIntegralCharpoly (ordinaryDescendedRepresentation χ)
      (ordinaryStableLattice χ) (g : G)).Splits := by
  apply Polynomial.Splits.of_splits_map_of_injective
    (brauerRamifiedComplexEmbedding_injective
      (OrdinaryRepresentationField χ))
  · rw [ordinaryStableLattice_charpoly_map_ramifiedComplex]
    exact IsAlgClosed.splits _
  · intro root hroot
    exact RingHom.mem_range.mpr
      (Set.mem_range.mp (ordinaryStableLattice_complexRoot_mem_ramifiedRange χ g hroot))

theorem ordinaryStableLattice_integralRoot_pow_orderOf
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G)
    (g : TwoRegularElements G)
    {root : OrdinaryCoefficientRing χ}
    (hroot : root ∈
      (stableLatticeIntegralCharpoly (ordinaryDescendedRepresentation χ)
        (ordinaryStableLattice χ) (g : G)).roots) :
    root ^ orderOf (g : G) = 1 := by
  have hmapRoot :
      brauerRamifiedComplexEmbedding (OrdinaryRepresentationField χ) root ∈
        ((stableLatticeIntegralCharpoly (ordinaryDescendedRepresentation χ)
          (ordinaryStableLattice χ) (g : G)).map
            (brauerRamifiedComplexEmbedding
              (OrdinaryRepresentationField χ))).roots := by
    rw [(ordinaryStableLattice_integralCharpoly_splits χ g).roots_map_of_ne_zero]
    · exact Multiset.mem_map_of_mem
        (brauerRamifiedComplexEmbedding (OrdinaryRepresentationField χ)) hroot
    · rw [ordinaryStableLattice_charpoly_map_ramifiedComplex]
      exact (LinearMap.charpoly_monic _).ne_zero
  have hcomplexRoot :
      brauerRamifiedComplexEmbedding (OrdinaryRepresentationField χ) root ∈
        (LinearMap.charpoly (FDRep.ρ χ.rep (g : G))).roots := by
    rw [← ordinaryStableLattice_charpoly_map_ramifiedComplex]
    exact hmapRoot
  apply (brauerRamifiedComplexEmbedding_injective
    (OrdinaryRepresentationField χ))
  rw [map_pow, map_one]
  apply linearMap_charpoly_root_pow_eq_one
    (FDRep.ρ χ.rep (g : G)) (orderOf (g : G))
  · rw [← map_pow, pow_orderOf_eq_one, map_one]
  · exact hcomplexRoot

theorem ordinaryStableLattice_integralRoot_eq_teichmuller
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G)
    (g : TwoRegularElements G)
    {root : OrdinaryCoefficientRing χ}
    (hroot : root ∈
      (stableLatticeIntegralCharpoly (ordinaryDescendedRepresentation χ)
        (ordinaryStableLattice χ) (g : G)).roots) :
    root = brauerRamifiedTeichmullerLift
      (OrdinaryRepresentationField χ)
        (algebraMap (OrdinaryCoefficientRing χ) BrauerField root) := by
  let n := orderOf (g : G)
  have hrootPow : root ^ n = 1 :=
    ordinaryStableLattice_integralRoot_pow_orderOf χ g hroot
  have hreductionPow :
      (algebraMap (OrdinaryCoefficientRing χ) BrauerField root) ^ n = 1 := by
    rw [← map_pow, hrootPow, map_one]
  apply brauerRamifiedReduction_injective_on_odd_roots
    (OrdinaryRepresentationField χ) n g.property
  · exact hrootPow
  · rw [brauerRamifiedTeichmullerLift]
    rw [← map_pow]
    rw [← map_pow, hreductionPow, map_one, map_one]
  · rw [brauerRamifiedTeichmullerLift_reduction]

theorem ordinaryReducedRepresentation_roots_eq_integralRoots_map
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G)
    (g : TwoRegularElements G) :
    (LinearMap.charpoly
      (FDRep.ρ (ordinaryReducedRepresentation χ) (g : G))).roots =
      (stableLatticeIntegralCharpoly (ordinaryDescendedRepresentation χ)
        (ordinaryStableLattice χ) (g : G)).roots.map
          (algebraMap (OrdinaryCoefficientRing χ) BrauerField) := by
  rw [ordinaryReducedRepresentation_charpoly]
  apply (ordinaryStableLattice_integralCharpoly_splits χ g).roots_map_of_ne_zero
  rw [← ordinaryReducedRepresentation_charpoly]
  exact (LinearMap.charpoly_monic _).ne_zero

theorem ordinaryComplexRepresentation_roots_eq_integralRoots_map
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G)
    (g : TwoRegularElements G) :
    (LinearMap.charpoly (FDRep.ρ χ.rep (g : G))).roots =
      (stableLatticeIntegralCharpoly (ordinaryDescendedRepresentation χ)
        (ordinaryStableLattice χ) (g : G)).roots.map
          (brauerRamifiedComplexEmbedding
            (OrdinaryRepresentationField χ)) := by
  rw [← ordinaryStableLattice_charpoly_map_ramifiedComplex]
  apply (ordinaryStableLattice_integralCharpoly_splits χ g).roots_map_of_ne_zero
  rw [ordinaryStableLattice_charpoly_map_ramifiedComplex]
  exact (LinearMap.charpoly_monic _).ne_zero

theorem brauerLiftValue_reduction_integralRoot
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G)
    (g : TwoRegularElements G)
    {root : OrdinaryCoefficientRing χ}
    (hroot : root ∈
      (stableLatticeIntegralCharpoly (ordinaryDescendedRepresentation χ)
        (ordinaryStableLattice χ) (g : G)).roots) :
    brauerLiftValue (twoRegularOrder g)
        (algebraMap (OrdinaryCoefficientRing χ) BrauerField root) =
      brauerRamifiedComplexEmbedding (OrdinaryRepresentationField χ) root := by
  let n := orderOf (g : G)
  have hn : Odd n := g.property
  let residue := algebraMap (OrdinaryCoefficientRing χ) BrauerField root
  have hrootPow : root ^ n = 1 :=
    ordinaryStableLattice_integralRoot_pow_orderOf χ g hroot
  have hresiduePow : residue ^ n = 1 := by
    dsimp only [residue]
    rw [← map_pow, hrootPow, map_one]
  have hnzero : n ≠ 0 := (Odd.pos g.property).ne'
  have hresidueNonzero : residue ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow hnzero] at hresiduePow
    exact zero_ne_one hresiduePow
  let residueUnit : BrauerFieldˣ := Units.mk0 residue hresidueNonzero
  have hresidueUnitPow : residueUnit ^ n = 1 := by
    apply Units.ext
    exact hresiduePow
  let residueRoot : rootsOfUnity n BrauerField :=
    ⟨residueUnit, hresidueUnitPow⟩
  change brauerLiftValue ⟨n, hn⟩ residue = _
  calc
    brauerLiftValue ⟨n, hn⟩ residue =
        ((brauerLiftOdd ⟨n, hn⟩ residueRoot : ℂˣ) : ℂ) :=
      brauerLiftValue_of_root ⟨n, hn⟩ residueRoot
    _ = brauerRamifiedComplexEmbedding (OrdinaryRepresentationField χ)
        (brauerRamifiedTeichmullerLift (OrdinaryRepresentationField χ)
          residue) :=
      (brauerRamifiedTeichmullerLift_complex_root
        (OrdinaryRepresentationField χ) n hn residueRoot).symm
    _ = brauerRamifiedComplexEmbedding (OrdinaryRepresentationField χ)
        root := congrArg (brauerRamifiedComplexEmbedding
          (OrdinaryRepresentationField χ))
            (ordinaryStableLattice_integralRoot_eq_teichmuller χ g hroot).symm

end

end Submission
