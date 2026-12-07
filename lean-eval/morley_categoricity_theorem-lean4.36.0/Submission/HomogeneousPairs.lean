import Submission.PairTheory

open Cardinal

namespace Submission.ModelTheory

open FirstOrder FirstOrder.Language

namespace Vaughtian

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

/-- A finite partial elementary map, represented by source and target tuples of the same type. -/
structure FinitePartialElementaryMap (M N : Theory.ModelType.{0, 0, 0} T) where
  arity : ℕ
  source : Fin arity → M
  target : Fin arity → N
  type_eq : T.typeOf source = T.typeOf target

namespace FinitePartialElementaryMap

def code {M N : Theory.ModelType.{0, 0, 0} T}
    (finiteMap : FinitePartialElementaryMap M N) :
    Σ arity, (Fin arity → M) × (Fin arity → N) :=
  ⟨finiteMap.arity, finiteMap.source, finiteMap.target⟩

theorem code_injective {M N : Theory.ModelType.{0, 0, 0} T} :
    Function.Injective (code : FinitePartialElementaryMap M N →
      Σ arity, (Fin arity → M) × (Fin arity → N)) := by
  intro left right hequal
  cases left with
  | mk leftArity leftSource leftTarget leftType =>
    cases right with
    | mk rightArity rightSource rightTarget rightType =>
      simp only [code] at hequal
      cases hequal
      rfl

instance {M N : Theory.ModelType.{0, 0, 0} T} [Countable M] [Countable N] :
    Countable (FinitePartialElementaryMap M N) :=
  code_injective.countable

end FinitePartialElementaryMap

/-- The countable requests used to make both sides homogeneous and copy ambient finite types. -/
inductive PairExtensionRequest (pair : VaughtianPair T)
  | predicatePoint (finiteMap : FinitePartialElementaryMap pair.small pair.small)
      (extendTarget : Bool) (element : pair.small)
  | ambientPoint (finiteMap : FinitePartialElementaryMap pair.large pair.large)
      (extendTarget : Bool) (element : pair.large)
  | copyAmbientType (arity : ℕ) (tuple : Fin arity → pair.large)

namespace PairExtensionRequest

def code (pair : VaughtianPair T) : PairExtensionRequest pair →
    Sum (FinitePartialElementaryMap pair.small pair.small × Bool × pair.small)
      (Sum (FinitePartialElementaryMap pair.large pair.large × Bool × pair.large)
        (Σ arity, Fin arity → pair.large))
  | .predicatePoint finiteMap direction element =>
      Sum.inl (finiteMap, direction, element)
  | .ambientPoint finiteMap direction element =>
      Sum.inr (Sum.inl (finiteMap, direction, element))
  | .copyAmbientType arity tuple => Sum.inr (Sum.inr ⟨arity, tuple⟩)

theorem code_injective (pair : VaughtianPair T) : Function.Injective (code pair) := by
  intro left right hequal
  cases left <;> cases right <;>
    simp only [code, Sum.inl.injEq, Sum.inr.injEq] at hequal
  all_goals try contradiction
  all_goals cases hequal; rfl

instance (pair : VaughtianPair T) [Countable pair.small] [Countable pair.large] :
    Countable (PairExtensionRequest pair) :=
  (code_injective pair).countable

end PairExtensionRequest

/-- An elementary extension of both sides of a Vaughtian pair, commuting with the inclusion. -/
structure PairExtension (source target : VaughtianPair T) where
  smallEmbedding : source.small ↪ₑ[L] target.small
  largeEmbedding : source.large ↪ₑ[L] target.large
  commutes : ∀ element,
    target.embedding (smallEmbedding element) = largeEmbedding (source.embedding element)

namespace PairExtensionRequest

def IsSatisfiedBy {source target : VaughtianPair T}
    (request : PairExtensionRequest source) (extension : PairExtension source target) : Prop :=
  match request with
  | .predicatePoint finiteMap false element =>
      ∃ targetElement : target.small,
        T.typeOf (Fin.snoc (extension.smallEmbedding ∘ finiteMap.source)
          (extension.smallEmbedding element)) =
        T.typeOf (Fin.snoc (extension.smallEmbedding ∘ finiteMap.target) targetElement)
  | .predicatePoint finiteMap true element =>
      ∃ sourceElement : target.small,
        T.typeOf (Fin.snoc (extension.smallEmbedding ∘ finiteMap.source) sourceElement) =
        T.typeOf (Fin.snoc (extension.smallEmbedding ∘ finiteMap.target)
          (extension.smallEmbedding element))
  | .ambientPoint finiteMap false element =>
      ∃ targetElement : target.large,
        T.typeOf (Fin.snoc (extension.largeEmbedding ∘ finiteMap.source)
          (extension.largeEmbedding element)) =
        T.typeOf (Fin.snoc (extension.largeEmbedding ∘ finiteMap.target) targetElement)
  | .ambientPoint finiteMap true element =>
      ∃ sourceElement : target.large,
        T.typeOf (Fin.snoc (extension.largeEmbedding ∘ finiteMap.source) sourceElement) =
        T.typeOf (Fin.snoc (extension.largeEmbedding ∘ finiteMap.target)
          (extension.largeEmbedding element))
  | .copyAmbientType arity tuple =>
      ∃ predicateTuple : Fin arity → target.small,
        T.typeOf predicateTuple = T.typeOf (extension.largeEmbedding ∘ tuple)

end PairExtensionRequest

end


end Vaughtian

end Submission.ModelTheory
