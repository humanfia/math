-- Adapted from: here:o005
import Submission.Lib.BraidLee

namespace Submission.Lib.LeeComputation

open Lib.BraidLee

variable {b : KnotBraid}

private def successorLevel (j : Crossing b) : Crossing b :=
  ⟨nextLevel j, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

private def rightPosition (j : Crossing b) : Fin b.strands :=
  ⟨b.word[j].natAbs, (b.valid _ (List.getElem_mem j.isLt)).2⟩

local instance (j : Crossing b) (k : Fin b.strands) : Decidable (atCrossing j k) := by
  unfold atCrossing
  infer_instance

private def resolutionEdgesAt (s : Resolution b) (j : Crossing b) (k : Fin b.strands) :
    List (Node b × Node b) :=
  let vertical := s j = decide (b.word[j] < 0)
  (if vertical ∨ ¬atCrossing j k then [((j,k),(successorLevel j,k))] else []) ++
  (if ¬vertical ∧ k.val + 1 = b.word[j].natAbs then
    [((j,k),(j,rightPosition j)), ((successorLevel j,k),(successorLevel j,rightPosition j))]
   else [])

private def resolutionEdges (s : Resolution b) : List (Node b × Node b) :=
  (List.finRange b.word.length).flatMap fun j =>
    (List.finRange b.strands).flatMap (resolutionEdgesAt s j)

/-- The generated edge list covers precisely the relation defining the quotient. -/
private theorem mem_resolutionEdges (s : Resolution b) (p q : Node b) :
    (p,q) ∈ resolutionEdges s ↔ joined s p q := by
  simp only [resolutionEdges, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, k, e⟩
    refine ⟨j, ?_⟩
    simp only [resolutionEdgesAt, List.mem_append] at e
    rcases e with e | e
    · split at e <;> simp_all only [List.mem_singleton, List.not_mem_nil]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact Or.inl ⟨rfl, rfl, rfl, by assumption⟩
    · split at e <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rename_i hg
      rcases e with e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      · exact Or.inr ⟨hg.1, hg.2, rfl, Or.inl ⟨rfl,rfl⟩⟩
      · exact Or.inr ⟨hg.1, hg.2, rfl, Or.inr ⟨rfl,rfl⟩⟩
  · rintro ⟨j, h⟩
    refine ⟨j,p.2,?_⟩
    simp only [resolutionEdgesAt, List.mem_append]
    rcases h with ⟨hj, hn, hk, hv⟩ | ⟨hv, hk, hq, hpair⟩
    · left
      rw [ite_eq_left hv, List.mem_singleton]
      exact Prod.ext (Prod.ext hj rfl) (Prod.ext (Fin.ext hn) hk.symm)
    · right
      rw [ite_eq_left ⟨hv,hk⟩]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hpair with ⟨hp, hq'⟩ | ⟨hp, hq'⟩
      · exact Or.inl (Prod.ext (Prod.ext hp rfl) (Prod.ext hq' (Fin.ext hq)))
      · exact Or.inr (Prod.ext (Prod.ext (Fin.ext hp) rfl) (Prod.ext (Fin.ext hq') (Fin.ext hq)))

private abbrev Table (b : KnotBraid) := Vector (Vector (Node b) b.strands) b.word.length

private def lookup (T : Table b) (p : Node b) := T[p.1][p.2]

private def initialTable (b : KnotBraid) : Table b :=
  Vector.ofFn fun j => Vector.ofFn fun k => (j,k)

private theorem lookup_initial (p : Node b) : lookup (initialTable b) p = p := by
  simp [lookup, initialTable]

private def mergeEdge (T : Table b) (e : Node b × Node b) : Table b :=
  let target := lookup T e.2
  let source := lookup T e.1
  T.map fun row => row.map fun r => if r = target then source else r

private theorem lookup_merge (T : Table b) (e : Node b × Node b) (p : Node b) :
    lookup (mergeEdge T e) p = if lookup T p = lookup T e.2 then lookup T e.1 else lookup T p := by
  by_cases h : lookup T p = lookup T e.2 <;> simp_all [lookup, mergeEdge]

private theorem merge_correct (s : Resolution b) (es : List (Node b × Node b))
    (hedges : ∀ e ∈ es, joined s e.1 e.2) (T : Table b)
    (hT : ∀ p, circleOf s (lookup T p) = circleOf s p) :
    let lab := lookup (es.foldl mergeEdge T)
    (∀ p, circleOf s (lab p) = circleOf s p) ∧
    (∀ p q, lookup T p = lookup T q → lab p = lab q) ∧
    (∀ e ∈ es, lab e.1 = lab e.2) := by
  induction es generalizing T with
  | nil => exact ⟨hT, fun _ _ => id, by simp⟩
  | cons e es ih =>
    have hstep (p : Node b) : circleOf s (lookup (mergeEdge T e) p) = circleOf s p := by
      rw [lookup_merge]
      split_ifs with h
      · exact (hT e.1).trans ((Quot.sound (hedges e List.mem_cons_self)).trans
          ((hT e.2).symm.trans ((congrArg (circleOf s) h.symm).trans (hT p))))
      · exact hT p
    obtain ⟨h₁,h₂,h₃⟩ := ih (fun e' he' => hedges e' (List.mem_cons_of_mem _ he')) _ hstep
    refine ⟨h₁, fun p q heq => h₂ p q (by simp only [lookup_merge, heq]), ?_⟩
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | h
    · exact h₂ _ _ (by simp only [lookup_merge, ↓reduceIte, ite_self])
    · exact h₃ _ h

/-- Label each node by a representative of its circle. Merging two labels stores
the result in the table before processing the next edge. -/
def circleRepresentative (s : Resolution b) : Node b → Node b :=
  lookup ((resolutionEdges s).foldl mergeEdge (initialTable b))

private theorem representative_correct (s : Resolution b) :
    (∀ p, circleOf s (circleRepresentative s p) = circleOf s p) ∧
    (∀ p q, joined s p q → circleRepresentative s p = circleRepresentative s q) := by
  obtain ⟨h, _, he⟩ := merge_correct s (resolutionEdges s)
    (fun e he => (mem_resolutionEdges s e.1 e.2).mp he) (initialTable b)
    (fun p => by rw [lookup_initial])
  exact ⟨h, fun p q hpq => he (p,q) ((mem_resolutionEdges s p q).mpr hpq)⟩

/-- A finite, decidable set of actual nodes indexing the resolution circles. -/
abbrev CircleCode (s : Resolution b) := {p : Node b // circleRepresentative s p = p}

def decodeCircle (s : Resolution b) : Circle s → Node b :=
  Quot.lift (circleRepresentative s) (representative_correct s).2

def circleEquiv (s : Resolution b) : Circle s ≃ CircleCode s where
  toFun c := ⟨decodeCircle s c, Quot.inductionOn c fun p =>
    congrArg (decodeCircle s) ((representative_correct s).1 p)⟩
  invFun c := circleOf s c.val
  left_inv c := Quot.inductionOn c (representative_correct s).1
  right_inv c := Subtype.ext c.property

theorem circle_count (s : Resolution b) :
    Nat.card (Circle s) = Fintype.card (CircleCode s) := by
  rw [Nat.card_congr (circleEquiv s), Nat.card_eq_fintype_card]

end Submission.Lib.LeeComputation
