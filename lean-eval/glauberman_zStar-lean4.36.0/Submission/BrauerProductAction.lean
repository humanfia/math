import Submission.BlockIdempotentAction
import Submission.BrauerPairs

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem brauerHomomorphism_blockIdempotent_isIdempotent
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    IsIdempotentElem
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) := by
  change brauerHomomorphism Q hQ (blockIdempotentFixed Q B) *
      brauerHomomorphism Q hQ (blockIdempotentFixed Q B) =
    brauerHomomorphism Q hQ (blockIdempotentFixed Q B)
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  exact blockIdempotent_mul_self B

theorem brauerHomomorphism_blockIdempotent_central
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    ∀ z : MonoidAlgebra BrauerField
        (Subgroup.centralizer (Q : Set G)),
      brauerHomomorphism Q hQ (blockIdempotentFixed Q B) * z =
        z * brauerHomomorphism Q hQ (blockIdempotentFixed Q B) := by
  intro z
  induction z using MonoidAlgebra.induction_on with
  | of c =>
      let cFixed : brauerFixedSubalgebra Q :=
        ⟨MonoidAlgebra.single (c : G) 1, by
          rw [mem_brauerFixedSubalgebra]
          intro q
          rw [groupAlgebraConjugation_apply]
          simp only [MonoidAlgebra.single_mul_single, mul_one]
          congr 1
          have hcomm :=
            (Subgroup.mem_centralizer_iff.mp c.property) (q : G) q.property
          rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]⟩
      have hcomm : blockIdempotentFixed Q B * cFixed =
          cFixed * blockIdempotentFixed Q B := by
        apply Subtype.ext
        exact blockIdempotent_mem_center B _
      have hmapped := congrArg (brauerHomomorphism Q hQ) hcomm
      have hcMapped : brauerHomomorphism Q hQ cFixed =
          MonoidAlgebra.single c 1 := by
        ext d
        simp [cFixed, brauerHomomorphism, brauerProjection]
      change brauerHomomorphism Q hQ (blockIdempotentFixed Q B) *
          MonoidAlgebra.single c 1 =
        MonoidAlgebra.single c 1 *
          brauerHomomorphism Q hQ (blockIdempotentFixed Q B)
      simpa only [map_mul, hcMapped] using hmapped
  | add left right hleft hright =>
      rw [mul_add, add_mul, hleft, hright]
  | smul r element helement =>
      simpa only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] using
        congrArg (fun z => r • z) helement

theorem brauerHomomorphism_blockIdempotent_action_eq_zero_or_one
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    modularGroupAlgebraAction φ
          (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 0 ∨
      modularGroupAlgebraAction φ
          (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 1 := by
  letI : Representation.IsIrreducible (FDRep.ρ φ.rep) :=
    IrrepIndex.rep_isIrreducible φ
  exact irreducible_groupAlgebraAction_eq_zero_or_one
    (FDRep.ρ φ.rep)
    (brauerHomomorphism Q hQ (blockIdempotentFixed Q B))
    (brauerHomomorphism_blockIdempotent_isIdempotent Q hQ B)
    (brauerHomomorphism_blockIdempotent_central Q hQ B)

theorem brauerProduct_ne_zero_of_action_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (haction : modularGroupAlgebraAction φ
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) ≠ 0) :
    brauerHomomorphism Q hQ (blockIdempotentFixed Q B) *
        blockIdempotent
          (Quotient.mk' (Sum.inr φ :
            BlockVertex (Subgroup.centralizer (Q : Set G)))) ≠ 0 := by
  intro hzero
  apply haction
  have hactionZero := congrArg (modularGroupAlgebraAction φ) hzero
  rw [map_mul, blockIdempotent_action, if_pos rfl, map_zero, mul_one]
    at hactionZero
  exact hactionZero

end

end Submission
