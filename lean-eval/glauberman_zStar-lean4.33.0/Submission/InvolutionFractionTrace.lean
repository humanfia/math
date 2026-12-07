import Submission.InvolutionFractionBalance

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem idempotent_trace_eq_finrank_range
    {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] (f : Module.End K M) (hf : IsIdempotentElem f) :
    LinearMap.trace K M f = (Module.finrank K (LinearMap.range f) : K) := by
  letI : Module.Free K (LinearMap.range f) :=
    @Module.Free.of_divisionRing K (LinearMap.range f)
      (inferInstance : DivisionRing K)
      (inferInstance : AddCommGroup (LinearMap.range f))
      (inferInstance : Module K (LinearMap.range f))
  letI : Module.Finite K (LinearMap.range f) :=
    Module.Finite.of_injective (LinearMap.range f).subtype
      (LinearMap.range f).injective_subtype
  letI : Module.Free K (LinearMap.ker f) :=
    @Module.Free.of_divisionRing K (LinearMap.ker f)
      (inferInstance : DivisionRing K)
      (inferInstance : AddCommGroup (LinearMap.ker f))
      (inferInstance : Module K (LinearMap.ker f))
  letI : Module.Finite K (LinearMap.ker f) :=
    Module.Finite.of_injective (LinearMap.ker f).subtype
      (LinearMap.ker f).injective_subtype
  have hprojection : LinearMap.IsProj (LinearMap.range f) f := by
    constructor
    · intro x
      exact ⟨x, rfl⟩
    · intro x hx
      obtain ⟨y, rfl⟩ := hx
      exact LinearMap.congr_fun hf y
  exact hprojection.trace

theorem half_one_add_involution_isIdempotent
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (A : Module.End K V) (hA : A * A = 1) (htwo : (2 : K) ≠ 0) :
    IsIdempotentElem ((2 : K)⁻¹ • (LinearMap.id + A)) := by
  apply LinearMap.ext
  intro x
  have hAx : A (A x) = x := by
    have := congrArg (fun f : Module.End K V ↦ f x) hA
    simpa only [Module.End.mul_apply, Module.End.one_apply] using this
  have hinv : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by
    calc
      (2 : K)⁻¹ + (2 : K)⁻¹ = (2 : K)⁻¹ * 2 := by ring
      _ = 1 := inv_mul_cancel₀ htwo
  change (2 : K)⁻¹ • ((2 : K)⁻¹ • (x + A x) +
    A ((2 : K)⁻¹ • (x + A x))) = (2 : K)⁻¹ • (x + A x)
  rw [map_smul, map_add, hAx, add_comm (A x) x, ← add_smul, hinv,
    one_smul]

theorem half_one_sub_involution_isIdempotent
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (A : Module.End K V) (hA : A * A = 1) (htwo : (2 : K) ≠ 0) :
    IsIdempotentElem ((2 : K)⁻¹ • (LinearMap.id - A)) := by
  apply LinearMap.ext
  intro x
  have hAx : A (A x) = x := by
    have := congrArg (fun f : Module.End K V ↦ f x) hA
    simpa only [Module.End.mul_apply, Module.End.one_apply] using this
  have hinv : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by
    calc
      (2 : K)⁻¹ + (2 : K)⁻¹ = (2 : K)⁻¹ * 2 := by ring
      _ = 1 := inv_mul_cancel₀ htwo
  change (2 : K)⁻¹ • ((2 : K)⁻¹ • (x - A x) -
    A ((2 : K)⁻¹ • (x - A x))) = (2 : K)⁻¹ • (x - A x)
  rw [map_smul, map_sub, hAx]
  have hswap : A x - x = -(x - A x) := by abel
  rw [hswap, smul_neg, sub_neg_eq_add, ← add_smul, hinv, one_smul]

theorem trace_eq_zero_of_involution_eigenspaces_balanced
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V]
    (A : Module.End K V) (hA : A * A = 1) (htwo : (2 : K) ≠ 0)
    (hbalance : Module.finrank K (A.eigenspace 1) =
      Module.finrank K (A.eigenspace (-1))) :
    LinearMap.trace K V A = 0 := by
  let P : Module.End K V := (2 : K)⁻¹ • (LinearMap.id + A)
  let Q : Module.End K V := (2 : K)⁻¹ • (LinearMap.id - A)
  have hP : IsIdempotentElem P :=
    half_one_add_involution_isIdempotent A hA htwo
  have hQ : IsIdempotentElem Q :=
    half_one_sub_involution_isIdempotent A hA htwo
  have hPrange : LinearMap.range P = A.eigenspace 1 := by
    calc
      LinearMap.range P = LinearMap.range (LinearMap.id + A) := by
        exact LinearMap.range_smul _ _ (inv_ne_zero htwo)
      _ = A.eigenspace 1 :=
        involution_one_add_range_eq_eigenspace_one A hA htwo
  have hQrange : LinearMap.range Q = A.eigenspace (-1) := by
    calc
      LinearMap.range Q = LinearMap.range (LinearMap.id - A) := by
        exact LinearMap.range_smul _ _ (inv_ne_zero htwo)
      _ = A.eigenspace (-1) :=
        involution_one_sub_range_eq_eigenspace_neg_one A hA htwo
  have hAeq : A = P - Q := by
    apply LinearMap.ext
    intro x
    dsimp only [P, Q]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply]
    have hinv : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by
      calc
        (2 : K)⁻¹ + (2 : K)⁻¹ = (2 : K)⁻¹ * 2 := by ring
        _ = 1 := inv_mul_cancel₀ htwo
    calc
      A x = 1 • A x := (one_smul K (A x)).symm
      _ = ((2 : K)⁻¹ + (2 : K)⁻¹) • A x := by rw [hinv]
      _ = (2 : K)⁻¹ • A x + (2 : K)⁻¹ • A x := add_smul _ _ _
      _ = (2 : K)⁻¹ • (x + A x) - (2 : K)⁻¹ • (x - A x) := by
        rw [smul_add, smul_sub]
        abel
  rw [hAeq, map_sub, idempotent_trace_eq_finrank_range P hP,
    idempotent_trace_eq_finrank_range Q hQ, hPrange, hQrange, hbalance,
    sub_self]

set_option synthInstance.maxHeartbeats 200000

noncomputable local instance fractionTraceAlgebra
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Algebra (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ) :=
  brauerRamifiedRing_algebra (OrdinaryRepresentationField χ)

noncomputable local instance fractionTraceModule
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ) :=
  @Algebra.toModule _ _ _ _ (fractionTraceAlgebra χ)

noncomputable local instance fractionTraceStableComplementAddCommGroup
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    AddCommGroup (ordinaryCentralizerStableBlockComplement χ t hQ) :=
  @Submodule.addCommGroup (OrdinaryCoefficientRing χ)
    (ordinaryCentralizerStableLattice χ t).carrier inferInstance inferInstance
    inferInstance (ordinaryCentralizerStableBlockComplement χ t hQ)

set_option maxHeartbeats 3000000 in
theorem ordinaryCentralizerBlockComplementFractionInvolution_trace_eq_zero
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    LinearMap.trace (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ)
          (ordinaryCentralizerStableBlockComplement χ t hQ))
        (ordinaryCentralizerBlockComplementFractionInvolution χ t hQ) = 0 := by
  let A := ordinaryCentralizerStableBlockComplementInvolution χ t hQ
  let AF := ordinaryCentralizerBlockComplementFractionInvolution χ t hQ
  have hbase : A.baseChange (OrdinaryRepresentationField χ) = AF :=
    ordinaryCentralizerStableBlockComplementInvolution_baseChange_fraction χ t hQ
  have hA : A * A = 1 :=
    ordinaryCentralizerStableBlockComplementInvolution_sq χ t ht2 hQ
  have hAF : AF * AF = 1 := by
    calc
      AF * AF = A.baseChange (OrdinaryRepresentationField χ) *
          A.baseChange (OrdinaryRepresentationField χ) :=
        congrArg₂ (· * ·) hbase.symm hbase.symm
      _ = (A * A).baseChange (OrdinaryRepresentationField χ) :=
        (LinearMap.baseChange_mul A A).symm
      _ = (1 : Module.End (OrdinaryCoefficientRing χ)
          (ordinaryCentralizerStableBlockComplement χ t hQ)).baseChange
            (OrdinaryRepresentationField χ) :=
        congrArg (fun f ↦ f.baseChange (OrdinaryRepresentationField χ)) hA
      _ = 1 := LinearMap.baseChange_one
        (A := OrdinaryRepresentationField χ) (OrdinaryCoefficientRing χ)
        (ordinaryCentralizerStableBlockComplement χ t hQ)
  exact trace_eq_zero_of_involution_eigenspaces_balanced AF hAF (by norm_num)
    (ordinaryCentralizerBlockComplementFractionInvolution_eigenspaces_balanced
      χ t ht2 hQ)

end

end Submission
