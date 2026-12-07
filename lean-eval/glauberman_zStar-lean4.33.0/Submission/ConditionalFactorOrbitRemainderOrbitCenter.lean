import Submission.ConditionalFactorOrbitRemainderCentralizerAction

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

noncomputable def factorOrbitCentralizerOrbitTrace
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) :=
  ∑ r : MulAction.orbit (Subgroup.centralizer (Q : Set G)) q,
    factorOrbitRestrictedTraceTerm Q hQ B x r.1

@[simp]
theorem centralizer_smul_fixedNormalizerCosetOrbit_val
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (c : Subgroup.centralizer (Q : Set G))
    (r : MulAction.orbit (Subgroup.centralizer (Q : Set G)) q) :
    (c • r).1 = c • r.1 := rfl

set_option maxHeartbeats 1000000 in
theorem factorOrbitCentralizerOrbitTrace_mem_center
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    factorOrbitCentralizerOrbitTrace Q hQ B x q ∈
      Subalgebra.center BrauerField
        (MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G))) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using MonoidAlgebra.induction_on with
  | of c =>
      let term := fun r : MulAction.orbit
          (Subgroup.centralizer (Q : Set G)) q ↦
        factorOrbitRestrictedTraceTerm Q hQ B x r.1
      change MonoidAlgebra.single c 1 *
          (∑ r, term r) = (∑ r, term r) * MonoidAlgebra.single c 1
      rw [Finset.mul_sum, Finset.sum_mul]
      have hterm
          (r : MulAction.orbit (Subgroup.centralizer (Q : Set G)) q) :
          MonoidAlgebra.single c 1 * term r =
            term (c • r) * MonoidAlgebra.single c 1 := by
        have hequivariant :=
          factorOrbitRestrictedTraceTerm_centralizer_smul
            Q hQ B x c r.1
        have hmapped := congrArg
          (fun z : MonoidAlgebra BrauerField
              (Subgroup.centralizer (Q : Set G)) ↦
            z * MonoidAlgebra.single c 1) hequivariant
        dsimp only [term]
        rw [centralizer_smul_fixedNormalizerCosetOrbit_val Q q]
        simpa only [groupAlgebraConjugation_apply, mul_assoc,
          MonoidAlgebra.single_mul_single, one_mul, inv_mul_cancel,
          ← MonoidAlgebra.one_def, mul_one] using hmapped.symm
      calc
        (∑ r, MonoidAlgebra.single c 1 * term r) =
            ∑ r, term (c • r) * MonoidAlgebra.single c 1 := by
                apply Finset.sum_congr rfl
                intro r _
                exact hterm r
        _ = ∑ r, term r * MonoidAlgebra.single c 1 := by
          let summand := fun r : MulAction.orbit
              (Subgroup.centralizer (Q : Set G)) q ↦
            term r * MonoidAlgebra.single c 1
          change (∑ r, summand ((MulAction.toPerm c) r)) = ∑ r, summand r
          exact Equiv.sum_comp (MulAction.toPerm c) summand
  | add a b ha hb =>
      simpa [add_mul, mul_add] using congrArg₂ (· + ·) ha hb
  | smul r a ha =>
      simpa [Algebra.smul_mul_assoc, Algebra.mul_smul_comm] using
        congrArg (r • ·) ha

noncomputable def factorOrbitCentralizerOrbitTraceCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    ModularGroupAlgebraCenter (Subgroup.centralizer (Q : Set G)) :=
  ⟨factorOrbitCentralizerOrbitTrace Q hQ B x q,
    factorOrbitCentralizerOrbitTrace_mem_center Q hQ B x q⟩

end

end Submission
