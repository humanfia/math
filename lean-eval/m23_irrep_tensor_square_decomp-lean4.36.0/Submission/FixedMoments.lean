import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.GroupAction.Quotient
import Submission.Helpers

namespace Submission.FixedMoments

open MulAction

attribute [local instance] Helpers.fixedByFintype

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]

def fixedEmbeddingEquiv (r : ℕ) (g : G) :
    (Fin r ↪ fixedBy X g) ≃ fixedBy (Fin r ↪ X) g where
  toFun e := ⟨⟨fun i => (e i).1, fun _ _ h => e.injective (Subtype.ext h)⟩, by
    ext i
    exact (e i).property⟩
  invFun e := ⟨fun i => ⟨e.1 i, by
      have h := DFunLike.congr_fun e.property i
      exact h⟩, fun _ _ h => e.1.injective (congrArg Subtype.val h)⟩
  left_inv e := by ext i; rfl
  right_inv e := by ext i; rfl

omit [Fintype G] in
theorem card_fixedBy_embedding (r : ℕ) (g : G) :
    Fintype.card (fixedBy (Fin r ↪ X) g) =
      (Fintype.card (fixedBy X g)).descFactorial r := by
  rw [← Fintype.card_congr (fixedEmbeddingEquiv r g), Fintype.card_embedding_eq,
    Fintype.card_fin]

theorem sum_descFactorial_eq_card (r : ℕ)
    [Nonempty (Fin r ↪ X)] [IsMultiplyPretransitive G X r] :
    ∑ g : G, (Fintype.card (fixedBy X g)).descFactorial r = Fintype.card G := by
  let Q := orbitRel.Quotient G (Fin r ↪ X)
  letI : Unique Q :=
    (pretransitive_iff_unique_quotient_of_nonempty G (Fin r ↪ X)).mp inferInstance |>.some
  letI : Fintype Q := Fintype.ofFinite Q
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group G (Fin r ↪ X)
  rw [show Fintype.card Q = 1 by exact Fintype.card_unique, one_mul] at h
  simpa only [card_fixedBy_embedding] using h

end Submission.FixedMoments
