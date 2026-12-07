import Submission.BrauerCartanConnectivity

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem exists_blockIdempotent
    {G : Type} [Group G] [Finite G] (B : BrauerBlock G) :
    ∃ e : MonoidAlgebra BrauerField G,
      IsPrimitiveCentralIdempotent e ∧ RepresentsBlock e B := by
  obtain ⟨φ, hφ⟩ := exists_brauerIrrep_mem_block B
  refine ⟨brauerIrrepBlockIdempotent φ,
    brauerIrrepBlockIdempotent_primitive φ, ?_⟩
  intro ψ
  constructor
  · intro hψ
    have hrelated : BlockRelated
        (Sum.inr ψ : BlockVertex G) (Sum.inr φ : BlockVertex G) :=
      Quotient.exact (hψ.trans hφ.symm)
    have hlabel : brauerIrrepBlockIdempotent φ =
        brauerIrrepBlockIdempotent ψ :=
      (brauerIrrepBlockIdempotent_eq_of_blockRelated ψ φ hrelated).symm
    exact (brauerIrrepBlockIdempotent_eq_iff_action φ ψ).mp hlabel
  · intro haction
    have hlabel : brauerIrrepBlockIdempotent φ =
        brauerIrrepBlockIdempotent ψ :=
      (brauerIrrepBlockIdempotent_eq_iff_action φ ψ).mpr haction
    have hrelated : BlockRelated
        (Sum.inr φ : BlockVertex G) (Sum.inr ψ : BlockVertex G) :=
      blockRelated_of_brauerIrrepBlockIdempotent_eq φ ψ hlabel
    exact (Quotient.sound hrelated).symm.trans hφ

theorem blockIdempotent_unique
    {G : Type} [Group G] [Finite G] (B : BrauerBlock G)
    (e f : MonoidAlgebra BrauerField G)
    (he : IsPrimitiveCentralIdempotent e ∧ RepresentsBlock e B)
    (hf : IsPrimitiveCentralIdempotent f ∧ RepresentsBlock f B) :
    e = f := by
  obtain ⟨φ, hφ⟩ := exists_brauerIrrep_mem_block B
  exact primitiveCentralIdempotent_eq_of_actions_one φ he.1 hf.1
    ((he.2 φ).mp hφ) ((hf.2 φ).mp hφ)

noncomputable def blockIdempotent
    {G : Type} [Group G] [Finite G] (B : BrauerBlock G) :
    MonoidAlgebra BrauerField G :=
  Classical.choose (exists_blockIdempotent B)

theorem blockIdempotent_primitive
    {G : Type} [Group G] [Finite G] (B : BrauerBlock G) :
    IsPrimitiveCentralIdempotent (blockIdempotent B) :=
  (Classical.choose_spec (exists_blockIdempotent B)).1

theorem blockIdempotent_represents
    {G : Type} [Group G] [Finite G] (B : BrauerBlock G) :
    RepresentsBlock (blockIdempotent B) B :=
  (Classical.choose_spec (exists_blockIdempotent B)).2

theorem blockIdempotent_mul_self
    {G : Type} [Group G] [Finite G] (B : BrauerBlock G) :
    blockIdempotent B * blockIdempotent B = blockIdempotent B :=
  (blockIdempotent_primitive B).1.eq

theorem blockIdempotent_mem_center
    {G : Type} [Group G] [Finite G] (B : BrauerBlock G) :
    ∀ z : MonoidAlgebra BrauerField G,
      blockIdempotent B * z = z * blockIdempotent B :=
  (blockIdempotent_primitive B).2.1

end

end Submission
