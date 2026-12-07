import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Types

open Cardinal Set

namespace Submission.ModelTheory

open FirstOrder FirstOrder.Language

universe u v w w' z

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The complete theory of `M` after naming every element of the parameter set `A`. -/
abbrev TheoryOver (A : Set M) : L[[A]].Theory :=
  L[[A]].completeTheory M

/-- Complete `β`-types over the parameter set `A` in `M`. -/
abbrev TypeOver (A : Set M) (β : Type w') :=
  (TheoryOver (L := L) A).CompleteType β

section BaseModel

variable [Nonempty M]

theorem theoryOver_isComplete (A : Set M) : (TheoryOver (L := L) A).IsComplete :=
  completeTheory.isComplete L[[A]] M

/-- The type over `A` realized by a tuple `v` in the base model. -/
def typeOverOf (A : Set M) {β : Type w'} (v : β → M) : TypeOver (L := L) A β :=
  (TheoryOver (L := L) A).typeOf v

/-- A type over `A` is realized in a model of the complete parameter theory. -/
def IsRealizedIn {A : Set M} {β : Type w'}
    (p : TypeOver (L := L) A β)
    (N : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A)) : Prop :=
  p ∈ (TheoryOver (L := L) A).realizedTypes N β

/-- A type over `A` is omitted by a model when no tuple in that model realizes it. -/
def IsOmittedBy {A : Set M} {β : Type w'}
    (p : TypeOver (L := L) A β)
    (N : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A)) : Prop :=
  ¬IsRealizedIn p N

/-- A type is isolated when one formula in it belongs to no other complete type. -/
def IsIsolated {A : Set M} {β : Type w'} (p : TypeOver (L := L) A β) : Prop :=
  ∃ φ : L[[A]][[β]].Sentence, φ ∈ p ∧ ∀ q : TypeOver (L := L) A β, φ ∈ q → q = p

@[simp]
theorem typeOverOf_isRealized (A : Set M) {β : Type w'} (v : β → M) :
    IsRealizedIn (typeOverOf (L := L) A v)
      ((inferInstance : M ⊨ TheoryOver (L := L) A).bundled) := by
  exact ⟨v, rfl⟩

end BaseModel

theorem theoryOver_realize_iff (A : Set M)
    (N : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A))
    (φ : L[[A]].Sentence) : N ⊨ φ ↔ M ⊨ φ :=
  realize_iff_of_model_completeTheory M N φ

theorem exists_model_realizing {A : Set M} {β : Type w'} (p : TypeOver (L := L) A β) :
    ∃ N : Theory.ModelType.{max u w, v, max (max u w) v w'} (TheoryOver (L := L) A),
      IsRealizedIn p N := by
  simpa only [IsRealizedIn] using
    Theory.exists_modelType_is_realized_in (TheoryOver (L := L) A) p

theorem isIsolated_iff_unique {A : Set M} {β : Type w'} (p : TypeOver (L := L) A β) :
    IsIsolated p ↔
      ∃ φ : L[[A]][[β]].Sentence,
        φ ∈ p ∧ (TheoryOver (L := L) A).typesWith φ = {p} := by
  constructor
  · rintro ⟨φ, hp, hφ⟩
    refine ⟨φ, hp, Set.Subset.antisymm ?_ ?_⟩
    · intro q hq
      exact Set.mem_singleton_iff.mpr (hφ q hq)
    · rintro q rfl
      exact hp
  · rintro ⟨φ, hp, hφ⟩
    refine ⟨φ, hp, fun q hq => ?_⟩
    exact Set.mem_singleton_iff.mp (hφ ▸ hq)

/-- The underlying complete theory of a type embeds into the powerset of sentences. -/
def typeOverTheoryEmbedding (A : Set M) (β : Type w') :
    TypeOver (L := L) A β ↪ Set L[[A]][[β]].Sentence where
  toFun p := p
  inj' := SetLike.coe_injective

theorem mk_typeOver_le_powerset (A : Set M) (β : Type w') :
    #(TypeOver (L := L) A β) ≤ #(Set L[[A]][[β]].Sentence) :=
  Cardinal.mk_le_of_injective (typeOverTheoryEmbedding (L := L) A β).injective

theorem countable_typeOver_sentences [Countable L.Symbols] {α : Type w} [Countable α]
    {β : Type w'} [Countable β] : Countable L[[α]][[β]].Sentence :=
  inferInstance

/-- A theory is ω-stable in Mathlib's canonical model universe when it has only countably many
complete one-types over every countable parameter set. -/
def OmegaStable (T : L.Theory) : Prop :=
  ∀ (N : Theory.ModelType.{u, v, max u v} T) (A : Set N), #A ≤ ℵ₀ →
    #(TypeOver (L := L) A (Fin 1)) ≤ ℵ₀

end Submission.ModelTheory
