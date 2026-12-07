import Submission.Obl.FixedPriceModels.Counting
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-! Counting restrictions of uniform permutations. -/

namespace Submission.Obl.FixedPriceModels

open scoped BigOperators Classical

/-- Relabeling target vertices identifies any two fibers of permutation restriction. -/
noncomputable def restrictionFiberEquiv {S V : Type*} [Fintype S]
    (a : S ↪ V) (f g : S ↪ V) :
    {σ : Equiv.Perm V // a.trans σ.toEmbedding = f} ≃
      {σ : Equiv.Perm V // a.trans σ.toEmbedding = g} := by
  let h := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  let τ := Classical.choose h
  have hτ := Classical.choose_spec h
  apply Equiv.subtypeEquiv (Equiv.mulLeft τ)
  intro σ
  constructor
  · intro h
    ext x
    change τ (σ (a x)) = g x
    rw [show σ (a x) = f x from congrArg (fun e : S ↪ V => e x) h, hτ x]
  · intro h
    ext x
    apply τ.injective
    change τ (σ (a x)) = τ (f x)
    rw [hτ x]
    exact congrArg (fun e : S ↪ V => e x) h

/-- A uniform permutation restricts to a uniform injection. -/
lemma probability_restriction {S V : Type*} [Fintype S] [Fintype V] [DecidableEq S] [DecidableEq V]
    (a : S ↪ V) (p : (S ↪ V) → Prop) :
    probability (fun σ : Equiv.Perm V => p (a.trans σ.toEmbedding)) = probability p :=
  probability_comp_of_fiber_equiv _ (restrictionFiberEquiv a) p

lemma probability_restriction_eq {S V : Type*} [Fintype S] [Fintype V] [DecidableEq S] [DecidableEq V]
    (a f : S ↪ V) :
    probability (fun σ : Equiv.Perm V => a.trans σ.toEmbedding = f) =
      1 / (Fintype.card V).descFactorial (Fintype.card S) := by
  rw [probability_restriction a (· = f), probability_eq_card]
  simp

/-- Exact probability that a fixed set is mapped into a prescribed target set. -/
lemma probability_mapsTo {S V : Type*} [Fintype S] [Fintype V] [DecidableEq S] [DecidableEq V]
    (a : S ↪ V) (C : Finset V) :
    probability (fun σ : Equiv.Perm V => ∀ x, σ (a x) ∈ C) =
      ((C.card).descFactorial (Fintype.card S) : ℝ) /
        (Fintype.card V).descFactorial (Fintype.card S) := by
  change probability (fun σ : Equiv.Perm V =>
    (fun f : S ↪ V => ∀ x, f x ∈ C) (a.trans σ.toEmbedding)) = _
  rw [probability_restriction a (fun f => ∀ x, f x ∈ C),
    probability_eq_card, Fintype.card_embedding_eq]
  congr 1
  rw [← Nat.card_coe_set_eq]
  change (Nat.card {f : S ↪ V // ∀ x, f x ∈ (C : Set V)} : ℝ) = _
  rw [Nat.card_congr (Equiv.codRestrict S (C : Set V))]
  simp [Nat.card_eq_fintype_card]

end Submission.Obl.FixedPriceModels
