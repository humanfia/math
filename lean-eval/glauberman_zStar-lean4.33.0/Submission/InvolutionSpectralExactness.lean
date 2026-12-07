import Submission.InvolutionFractionTrace

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

noncomputable def endomorphismOnRangeOfCommute
    {R V : Type} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (T P : Module.End R V) (hcomm : T * P = P * T) :
    Module.End R (LinearMap.range P) where
  toFun x := ⟨T x.1, by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨T y, ?_⟩
    have h := LinearMap.congr_fun hcomm y
    simpa only [Module.End.mul_apply, hy] using h.symm⟩
  map_add' x y := by
    apply Subtype.ext
    exact T.map_add x.1 y.1
  map_smul' r x := by
    apply Subtype.ext
    exact T.map_smul r x.1

@[simp]
theorem endomorphismOnRangeOfCommute_coe
    {R V : Type} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (T P : Module.End R V) (hcomm : T * P = P * T)
    (x : LinearMap.range P) :
    (endomorphismOnRangeOfCommute T P hcomm x : V) = T x :=
  rfl

theorem endomorphismOnRangeOfCommute_ker_eq_range
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (T P : Module.End k V) (hP : IsIdempotentElem P)
    (hcomm : T * P = P * T)
    (hexact : LinearMap.ker T = LinearMap.range T) :
    LinearMap.ker (endomorphismOnRangeOfCommute T P hcomm) =
      LinearMap.range (endomorphismOnRangeOfCommute T P hcomm) := by
  apply le_antisymm
  · intro x hx
    have hTx : T x.1 = 0 := by
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hxker : x.1 ∈ LinearMap.ker T := LinearMap.mem_ker.mpr hTx
    rw [hexact] at hxker
    obtain ⟨y, hy⟩ := hxker
    let z : LinearMap.range P := ⟨P y, LinearMap.mem_range_self P y⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    change T (P y) = x.1
    calc
      T (P y) = P (T y) := LinearMap.congr_fun hcomm y
      _ = P x.1 := congrArg P hy
      _ = x.1 := by
        obtain ⟨w, hw⟩ := x.property
        have hpw := LinearMap.congr_fun hP w
        simpa only [Module.End.mul_apply, hw] using hpw
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    have hrange : T x.1 ∈ LinearMap.range T :=
      LinearMap.mem_range_self T x.1
    rw [← hexact] at hrange
    exact LinearMap.mem_ker.mp hrange

theorem endomorphismOnRangeOfCommute_twice_finrank
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (T P : Module.End k V) (hP : IsIdempotentElem P)
    (hcomm : T * P = P * T)
    (hexact : LinearMap.ker T = LinearMap.range T) :
    2 * Module.finrank k
        (LinearMap.range (endomorphismOnRangeOfCommute T P hcomm)) =
      Module.finrank k (LinearMap.range P) := by
  exact twice_finrank_range_eq_of_ker_eq_range
    (endomorphismOnRangeOfCommute T P hcomm)
    (endomorphismOnRangeOfCommute_ker_eq_range T P hP hcomm hexact)

set_option synthInstance.maxHeartbeats 200000

noncomputable local instance spectralResidueAlgebra
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Algebra (OrdinaryCoefficientRing χ) BrauerField :=
  brauerRamifiedRing_brauerField_algebra (OrdinaryRepresentationField χ)

noncomputable local instance spectralResidueModule
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module (OrdinaryCoefficientRing χ) BrauerField :=
  @Algebra.toModule _ _ _ _ (spectralResidueAlgebra χ)

noncomputable local instance spectralStableComplementAddCommGroup
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    AddCommGroup (ordinaryCentralizerStableBlockComplement χ t hQ) :=
  @Submodule.addCommGroup (OrdinaryCoefficientRing χ)
    (ordinaryCentralizerStableLattice χ t).carrier inferInstance inferInstance
    inferInstance (ordinaryCentralizerStableBlockComplement χ t hQ)

set_option maxHeartbeats 2000000 in
theorem ordinaryCentralizerStableBlockComplementResidueRelativeTrace_twice_finrank_on_idempotentRange
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (P : Module.End BrauerField
      (TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableBlockComplement χ t hQ)))
    (hP : IsIdempotentElem P)
    (hcomm :
      ordinaryCentralizerStableBlockComplementResidueRelativeTrace χ t hQ * P =
        P * ordinaryCentralizerStableBlockComplementResidueRelativeTrace χ t hQ) :
    2 * Module.finrank BrauerField
        (LinearMap.range
          (endomorphismOnRangeOfCommute
            (ordinaryCentralizerStableBlockComplementResidueRelativeTrace χ t hQ)
            P hcomm)) =
      Module.finrank BrauerField (LinearMap.range P) := by
  exact endomorphismOnRangeOfCommute_twice_finrank
    (ordinaryCentralizerStableBlockComplementResidueRelativeTrace χ t hQ)
    P hP hcomm
    (ordinaryCentralizerStableBlockComplementResidue_relativeTrace_exact
      χ t ht2 hQ)

end

end Submission
