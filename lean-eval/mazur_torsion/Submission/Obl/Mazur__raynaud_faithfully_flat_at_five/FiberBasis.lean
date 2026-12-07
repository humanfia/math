import Mathlib
namespace Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open TensorProduct Module
/-- Under an integral injection, a free scalar extension gives every maximal
fiber of a finite module a basis of the same cardinality. -/
theorem fiber_basis_of_integral_injection {B A M ι : Type*} [CommRing B] [CommRing A]
    [Algebra B A] [Algebra.IsIntegral B A] [AddCommGroup M] [Module B M]
    [Module.Finite B M] [Fintype ι] (hinj : Function.Injective (algebraMap B A))
    (a : Basis ι A (A ⊗[B] M)) (P : Ideal B) [P.IsMaximal] :
    Nonempty (Basis ι (B ⧸ P) ((B ⧸ P) ⊗[B] M)) := by
  classical
  obtain ⟨Q, hQ, rfl⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  let k := B ⧸ Q.under B
  let K := A ⧸ Q
  let : Field k := Ideal.Quotient.field _
  let : Field K := Ideal.Quotient.field _
  let : Algebra k K := Ideal.quotientAlgebra
  have : IsScalarTower B k K := .of_algebraMap_eq fun _ ↦ rfl
  let e := (AlgebraTensorModule.cancelBaseChange B k K K M).trans
    (AlgebraTensorModule.cancelBaseChange B A K K M).symm
  have h : finrank k (k ⊗[B] M) = Fintype.card ι := by
    rw [← finrank_baseChange (R := K), e.finrank_eq]
    exact finrank_eq_card_basis (a.baseChange K)
  exact ⟨(finBasisOfFinrankEq k _ h).reindex (Fintype.equivFin ι).symm⟩
end Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
