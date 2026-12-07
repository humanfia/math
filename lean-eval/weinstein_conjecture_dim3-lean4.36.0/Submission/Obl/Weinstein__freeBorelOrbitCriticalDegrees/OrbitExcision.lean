-- From this LOT tree, o064/x0166 at 150d5db, OrbitExcision.lean.
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.RankTransport

/-! Computing a single marked filtration step in a common open chart of
the physical sublevel and the pointed index. -/

noncomputable section

namespace Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.OrbitExcision

open Set Topology MorseFiltration CellHomology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

structure Same (U A : Set X) (V B : Set Y) (n : ℕ) : Prop where
  exactness : ExactPair U A n ↔ ExactPair V B n
  rank : RankPair U A n ↔ RankPair V B n

theorem Same.trans {U A : Set X} {V B : Set Y} {W C : Set Z} {n : ℕ}
    (h : Same U A V B n) (h' : Same V B W C n) : Same U A W C n :=
  ⟨h.exactness.trans h'.exactness,h.rank.trans h'.rank⟩

theorem Same.symm {U A : Set X} {V B : Set Y} {n : ℕ} (h : Same U A V B n) : Same V B U A n :=
  ⟨h.exactness.symm,h.rank.symm⟩

theorem restrict (j : C(Y,X)) (hj : IsOpenEmbedding j) (U K : Set X) (closed : IsClosed K)
    (cover : U ∩ K ⊆ range j) (n : ℕ) :
    Same U (U \ K) (j ⁻¹' U) (j ⁻¹' U \ j ⁻¹' K) (n+1) := by
  let f : C(j ⁻¹' U,U) := ⟨U.restrictPreimage j,(hj.restrictPreimage U).continuous⟩
  let A := (Subtype.val : U → X) ⁻¹' (U \ K)
  have hA : A = (Subtype.val : U → X) ⁻¹' Kᶜ := by
    ext x; exact ⟨fun h => h.2,fun h => ⟨x.property,h⟩⟩
  have ha : IsOpen A := by rw [hA]; exact closed.isOpen_compl.preimage continuous_subtype_val
  have hf : ∀ x : U, x ∈ range f ∨ x ∈ A := by
    intro x
    by_cases h : x.val ∈ K
    · obtain ⟨y,hy⟩ := cover ⟨x.property,h⟩
      exact Or.inl ⟨⟨y,show j y ∈ U from hy.symm ▸ x.property⟩,Subtype.ext hy⟩
    · exact Or.inr ⟨x.property,h⟩
  have he := exactMod_excision f (hj.restrictPreimage U) ha (Subset.rfl : A ⊆ A) hf n
  have hr := rank_excision f (hj.restrictPreimage U) ha (Subset.rfl : A ⊆ A) hf n
  let V := j ⁻¹' U
  let B := V \ j ⁻¹' K
  change ExactMod A n ↔ ExactMod ((Subtype.val : V → Y) ⁻¹' B) n at he
  change RankMod A n ↔ RankMod ((Subtype.val : V → Y) ⁻¹' B) n at hr
  exact ⟨(exactPair_iff (U := U) (A := U \ K) n).trans (he.trans (exactPair_iff (U := V) (A := B) n).symm),
    (rank_subtype (U := U) (A := U \ K) n).trans (hr.trans (rank_subtype (U := V) (A := B) n).symm)⟩

end Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.OrbitExcision
