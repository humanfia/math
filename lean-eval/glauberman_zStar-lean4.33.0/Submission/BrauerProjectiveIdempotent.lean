import Submission.IncidenceBlockLabels
import Submission.BrauerBlocks
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Artinian.Ring

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

private theorem exists_brauerIrrepQuotientIdempotent
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    ∃ q : ModularSemisimpleQuotient G,
      IsIdempotentElem q ∧ brauerIrrepIdeal φ = Ideal.span {q} :=
  IsSemisimpleRing.ideal_eq_span_idempotent (brauerIrrepIdeal φ)

noncomputable def brauerIrrepQuotientIdempotent
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    ModularSemisimpleQuotient G :=
  Classical.choose (exists_brauerIrrepQuotientIdempotent φ)

theorem brauerIrrepQuotientIdempotent_isIdempotent
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    IsIdempotentElem (brauerIrrepQuotientIdempotent φ) :=
  (Classical.choose_spec (exists_brauerIrrepQuotientIdempotent φ)).1

theorem brauerIrrepIdeal_eq_span_quotientIdempotent
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    brauerIrrepIdeal φ = Ideal.span {brauerIrrepQuotientIdempotent φ} :=
  (Classical.choose_spec (exists_brauerIrrepQuotientIdempotent φ)).2

theorem brauerIrrepQuotientIdempotent_span_isSimpleModule
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    IsSimpleModule (ModularSemisimpleQuotient G)
      (Ideal.span {brauerIrrepQuotientIdempotent φ}) := by
  rw [← brauerIrrepIdeal_eq_span_quotientIdempotent]
  exact brauerIrrepIdeal_isSimpleModule φ

private theorem modularJacobson_quotient_ker_isNilpotent
    {G : Type*} [Group G] [Finite G]
    (x : ModularGroupAlgebra G)
    (hx : x ∈ RingHom.ker
      (Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G)))) :
    IsNilpotent x := by
  have hxJacobson : x ∈ Ring.jacobson (ModularGroupAlgebra G) := by
    exact Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hnil := IsArtinianRing.isNilpotent_jacobson_bot
    (R := ModularGroupAlgebra G)
  rw [Ideal.jacobson_bot] at hnil
  obtain ⟨n, hn⟩ := hnil
  refine ⟨n, ?_⟩
  have hpow : x ^ n ∈ (Ring.jacobson (ModularGroupAlgebra G)) ^ n :=
    Ideal.pow_mem_pow hxJacobson n
  rw [hn] at hpow
  change x ^ n = 0 at hpow
  exact hpow

private theorem exists_brauerIrrepProjectiveIdempotent
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    ∃ p : ModularGroupAlgebra G,
      IsIdempotentElem p ∧
        Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G)) p =
          brauerIrrepQuotientIdempotent φ := by
  apply exists_isIdempotentElem_eq_of_ker_isNilpotent
    (Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G)))
    modularJacobson_quotient_ker_isNilpotent
  · exact Ideal.Quotient.mk_surjective _
  · exact brauerIrrepQuotientIdempotent_isIdempotent φ

noncomputable def brauerIrrepProjectiveIdempotent
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    ModularGroupAlgebra G :=
  Classical.choose (exists_brauerIrrepProjectiveIdempotent φ)

theorem brauerIrrepProjectiveIdempotent_isIdempotent
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    IsIdempotentElem (brauerIrrepProjectiveIdempotent φ) :=
  (Classical.choose_spec (exists_brauerIrrepProjectiveIdempotent φ)).1

theorem brauerIrrepProjectiveIdempotent_quotient
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G))
        (brauerIrrepProjectiveIdempotent φ) =
      brauerIrrepQuotientIdempotent φ :=
  (Classical.choose_spec (exists_brauerIrrepProjectiveIdempotent φ)).2

end

end Submission
