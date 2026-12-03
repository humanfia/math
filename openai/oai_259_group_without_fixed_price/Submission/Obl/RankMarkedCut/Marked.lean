import Mathlib
import Submission.Obl.RankLinearSegment.Lists

namespace Submission.Obl.RankMarkedCut

variable {X : Type*}

/-- The final marked letter belongs to any suffix containing a marked letter. -/
theorem last_filter_mem_suffix (E : X → Bool) (L R : List X) {z : X}
    (hne : R.filter E ≠ []) (hz : ((L ++ R).filter E).getLast? = some z) :
    z ∈ R := by
  rw [List.filter_append, List.getLast?_append_of_ne_nil _ hne] at hz
  exact List.mem_of_mem_filter (List.mem_of_getLast? hz)

/-- A tail with at most one marked letter determines the final marked letter
as soon as it contains one. -/
theorem last_filter_eq_of_tail (E : X → Bool) (P T : List X)
    (ht : (T.filter E).length ≤ 1) {b : X} (hb : b ∈ T) (he : E b = true) :
    ((P ++ T).filter E).getLast? = some b := by
  have hm : b ∈ T.filter E := List.mem_filter.mpr ⟨hb, he⟩
  have hs : T.filter E = [b] := by
    cases hF : T.filter E with
    | nil => simp [hF] at hm
    | cons c R =>
      have hR : R = [] := List.length_eq_zero_iff.mp (by have := ht; simp only [hF, List.length_cons] at this; omega)
      subst R
      have hbc : b = c := by simpa [hF] using hm
      simpa [hF, hbc]
  simp [List.filter_append, hs]

/-- An interval ending with a marked letter either stays in `P` or contains
the last marked letter of `P ++ T`. -/
theorem linear_infix_or_last_mem (E : X → Bool) {P T U : List X} {b z : X}
    (ht : (T.filter E).length ≤ 1) (hb : U.getLast? = some b) (he : E b = true)
    (hz : ((P ++ T).filter E).getLast? = some z) (hu : U <:+: P ++ T) :
    U <:+: P ∨ z ∈ U := by
  rcases List.infix_append_iff_ne_nil.mp hu with hp | hT | ⟨U₁, U₂, h₁, h₂, hU, hP, hT⟩
  · exact Or.inl hp
  · have hbt : b ∈ T := hT.subset (List.mem_of_getLast? hb)
    have hzb : z = b := Option.some.inj (hz.symm.trans (last_filter_eq_of_tail E P T ht hbt he))
    exact Or.inr (by simpa [hzb] using List.mem_of_getLast? hb)
  · have hb₂ : U₂.getLast? = some b := by
      simpa [hU, List.getLast?_append_of_ne_nil _ h₂] using hb
    have hbt : b ∈ T := hT.subset (List.mem_of_getLast? hb₂)
    have hzb : z = b := Option.some.inj (hz.symm.trans (last_filter_eq_of_tail E P T ht hbt he))
    exact Or.inr (by simpa [hzb] using List.mem_of_getLast? hb)

/-- A cyclic interval with marked endpoints which misses the final marked
letter is a literal interval of the prefix before a short marked tail. -/
theorem cyclic_infix_or_last_mem (E : X → Bool) {P T I : List X} {a b z : X}
    (ht : (T.filter E).length ≤ 1) (ha : E a = true) (hb : E b = true)
    (hz : ((P ++ T).filter E).getLast? = some z)
    (hc : ∃ j, ([a] ++ I ++ [b]) <:+: (P ++ T).rotate j) :
    ([a] ++ I ++ [b]) <:+: P ∨ z ∈ [a] ++ I ++ [b] := by
  obtain ⟨j, L, R, h⟩ := hc
  have hrot : (P ++ T).drop (j % (P ++ T).length) ++
      (P ++ T).take (j % (P ++ T).length) = L ++ [a] ++ I ++ [b] ++ R := by
    simpa [List.rotate_eq_drop_append_take_mod, List.append_assoc] using h.symm
  rcases Submission.Obl.RankLinearSegment.pair_across_rotation hrot with
    ⟨L', R', hW⟩ | ⟨L', M', R', hW, hI⟩
  · simp only [List.take_append_drop] at hW
    have hu : ([a] ++ I ++ [b]) <:+: P ++ T :=
      ⟨L', R', by simpa [List.append_assoc] using hW.symm⟩
    exact linear_infix_or_last_mem E ht (by simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]) hb hz hu
  · right
    simp only [List.take_append_drop] at hW
    have hs : z ∈ [a] ++ R' := by
      apply last_filter_mem_suffix E (L' ++ [b] ++ M') ([a] ++ R')
      · intro hn
        have : a ∈ ([a] ++ R').filter E := by simp [ha]
        rw [hn] at this
        simpa using this
      · rw [hW] at hz
        simpa [List.append_assoc] using hz
    rcases List.mem_append.mp hs with hzA | hzR
    · exact List.mem_append_left _ (List.mem_append_left _ hzA)
    · exact List.mem_append_left _ (List.mem_append_right _ (hI ▸ List.mem_append_left _ hzR))

/-- Split off the two marked endpoints of a nontrivial marked interval. -/
theorem split_marked_ends (E : X → Bool) (U : List X) (hlen : 2 ≤ U.length)
    (hh : ∀ a, U.head? = some a → E a = true)
    (hl : ∀ b, U.getLast? = some b → E b = true) :
    ∃ a I b, U = [a] ++ I ++ [b] ∧ E a = true ∧ E b = true := by
  cases U with
  | nil => simp at hlen
  | cons a V =>
    rcases List.eq_nil_or_concat V with rfl | ⟨I, b, rfl⟩
    · simp at hlen
    · refine ⟨a, I, b, by simp [List.concat_eq_append], hh a (by simp), ?_⟩
      apply hl b
      simp only [List.concat_eq_append, ← List.cons_append, List.getLast?_append,
        List.getLast?_singleton, Option.some_or]

/-- Endpoint formulation of the marked cyclic-cut alternative. -/
theorem marked_cyclic_infix_or_last_mem (E : X → Bool) {P T U : List X} {z : X}
    (ht : (T.filter E).length ≤ 1) (hlen : 2 ≤ U.length)
    (hh : ∀ a, U.head? = some a → E a = true)
    (hl : ∀ b, U.getLast? = some b → E b = true)
    (hz : ((P ++ T).filter E).getLast? = some z)
    (hc : ∃ j, U <:+: (P ++ T).rotate j) : U <:+: P ∨ z ∈ U := by
  obtain ⟨a, I, b, rfl, ha, hb⟩ := split_marked_ends E U hlen hh hl
  exact cyclic_infix_or_last_mem E ht ha hb hz hc

/-- Of two cyclic marked intervals disjoint on marked letters, one survives
an arbitrary cut with at most one marked letter in its discarded tail. -/
theorem two_cyclic_intervals (E : X → Bool) {P T U V : List X}
    (ht : (T.filter E).length ≤ 1)
    (huLen : 2 ≤ U.length) (hvLen : 2 ≤ V.length)
    (huHead : ∀ a, U.head? = some a → E a = true)
    (huLast : ∀ a, U.getLast? = some a → E a = true)
    (hvHead : ∀ a, V.head? = some a → E a = true)
    (hvLast : ∀ a, V.getLast? = some a → E a = true)
    (hu : ∃ j, U <:+: (P ++ T).rotate j)
    (hv : ∃ j, V <:+: (P ++ T).rotate j)
    (hd : ∀ a, E a = true → a ∈ U → a ∈ V → False) :
    U <:+: P ∨ V <:+: P := by
  obtain ⟨a, I, b, rfl, ha, hb⟩ := split_marked_ends E U huLen huHead huLast
  obtain ⟨a₂, I₂, b₂, rfl, ha₂, hb₂⟩ := split_marked_ends E V hvLen hvHead hvLast
  have hmark : a ∈ (P ++ T).filter E := by
    obtain ⟨j, hj⟩ := hu
    exact List.mem_filter.mpr ⟨List.mem_rotate.mp (hj.subset (by simp)), ha⟩
  have hne : (P ++ T).filter E ≠ [] := by
    intro hn
    rw [hn] at hmark
    simp at hmark
  let z := ((P ++ T).filter E).getLast hne
  have hz : ((P ++ T).filter E).getLast? = some z := List.getLast?_eq_some_getLast hne
  rcases cyclic_infix_or_last_mem E ht ha hb hz hu with hU | hU
  · exact Or.inl hU
  rcases cyclic_infix_or_last_mem E ht ha₂ hb₂ hz hv with hV | hV
  · exact Or.inr hV
  exact (hd z (List.mem_filter.mp (List.getLast_mem hne)).2 hU hV).elim

end Submission.Obl.RankMarkedCut
