import Submission.PrincipalLocalBrauerPair

namespace Submission

noncomputable section

theorem primitiveCentralIdempotent_eq_of_mul_ne_zero
    {G : Type} [Group G]
    {e f : MonoidAlgebra BrauerField G}
    (he : IsPrimitiveCentralIdempotent e)
    (hf : IsPrimitiveCentralIdempotent f)
    (hef : e * f ≠ 0) : e = f := by
  let ef := e * f
  have hefIdempotent : IsIdempotentElem ef := by
    change (e * f) * (e * f) = e * f
    calc
      (e * f) * (e * f) = e * (f * e) * f := by group
      _ = e * (e * f) * f := by rw [hf.2.1 e]
      _ = (e * e) * (f * f) := by group
      _ = e * f := by rw [he.1.eq, hf.1.eq]
  have hefCentral : ∀ z, ef * z = z * ef := by
    intro z
    dsimp only [ef]
    rw [mul_assoc, hf.2.1 z, ← mul_assoc, he.2.1 z, mul_assoc]
  have hefLeE : ef * e = ef := by
    dsimp only [ef]
    calc
      (e * f) * e = e * (f * e) := by rw [mul_assoc]
      _ = e * (e * f) := by rw [hf.2.1 e]
      _ = (e * e) * f := by rw [mul_assoc]
      _ = e * f := by rw [he.1.eq]
  have hefLeF : ef * f = ef := by
    dsimp only [ef]
    rw [mul_assoc, hf.1.eq]
  rcases he.2.2.2 ef hefIdempotent hefCentral hefLeE with hzero | heq
  · exact (hef hzero).elim
  rcases hf.2.2.2 ef hefIdempotent hefCentral hefLeF with hzero | hfeq
  · exact (hef hzero).elim
  exact heq.symm.trans hfeq

theorem blockIdempotent_injective
    {G : Type} [Group G] [Finite G]
    {b c : BrauerBlock G}
    (h : blockIdempotent b = blockIdempotent c) : b = c := by
  obtain ⟨φ, hφ⟩ := exists_brauerIrrep_mem_block b
  have hbAction : modularGroupAlgebraAction φ (blockIdempotent b) = 1 :=
    (blockIdempotent_represents b φ).mp hφ
  have hcAction : modularGroupAlgebraAction φ (blockIdempotent c) = 1 := by
    rw [← h]
    exact hbAction
  have hφc : Quotient.mk' (Sum.inr φ : BlockVertex G) = c :=
    (blockIdempotent_represents c φ).mpr hcAction
  exact hφ.symm.trans hφc

theorem blockIdempotent_mul_eq_zero_of_ne
    {G : Type} [Group G] [Finite G]
    {b c : BrauerBlock G} (hbc : b ≠ c) :
    blockIdempotent b * blockIdempotent c = 0 := by
  by_contra hproduct
  exact hbc (blockIdempotent_injective
    (primitiveCentralIdempotent_eq_of_mul_ne_zero
      (blockIdempotent_primitive b) (blockIdempotent_primitive c) hproduct))

theorem brauerPair_eq_of_brauerImage_primitive
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (hprimitive : IsPrimitiveCentralIdempotent
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)))
    {b c : BrauerBlock (Subgroup.centralizer (Q : Set G))}
    (hb : IsBrauerPair Q b B) (hc : IsBrauerPair Q c B) : b = c := by
  obtain ⟨hbQ, hbProduct⟩ := hb
  obtain ⟨hcQ, hcProduct⟩ := hc
  have hbProduct' : brauerHomomorphism Q hQ (blockIdempotentFixed Q B) *
      blockIdempotent b ≠ 0 := by
    simpa only [Subsingleton.elim hbQ hQ] using hbProduct
  have hcProduct' : brauerHomomorphism Q hQ (blockIdempotentFixed Q B) *
      blockIdempotent c ≠ 0 := by
    simpa only [Subsingleton.elim hcQ hQ] using hcProduct
  apply blockIdempotent_injective
  exact (primitiveCentralIdempotent_eq_of_mul_ne_zero hprimitive
      (blockIdempotent_primitive b) hbProduct').symm.trans
    (primitiveCentralIdempotent_eq_of_mul_ne_zero hprimitive
      (blockIdempotent_primitive c) hcProduct')

end

end Submission
