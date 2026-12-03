import Submission.Obl.RankLinearSegment.Defs

namespace Submission.Obl.RankLinearSegment

variable {n : ℕ} {G : Type*} [Group G]

/-- A cancellation in the word with an appended inverse generator either
    contradicts linear reduction or leaves a null prefix. -/
lemma null_prefix_of_pair {x : Fin n → G} {A : Finset (Fin n)}
    {W before inside after : List (Fin n × Bool)} {j u : Fin n} {b : Bool}
    (hj : j ∉ A) (hw : value x W = x j) (hr : Reduced x A W)
    (hc : (outside A W).length ≠ 1)
    (he : W ++ [(j,false)] = before ++ [(u,b)] ++ inside ++ [(u,!b)] ++ after)
    (hu : u ∉ A) (hi : Coeff A inside) (hv : value x inside = 1) :
    ∃ U, U <:+: W ∧ value x U = 1 ∧ 0 < (outside A U).length := by
  rcases last_letter_split he with ⟨after', hW, _⟩ | ⟨rfl, hat, hW⟩
  · exact False.elim (hr before inside after' u b hW hu hi hv)
  · have huj : u = j := congrArg Prod.fst hat
    subst u
    have hb : b = true := by
      cases b <;> simp_all
    subst b
    have hval : value x before * x j = 1 * x j := by
      simpa only [hW, value_append, value_singleton, ite_true, hv, mul_one, one_mul] using hw
    have hcount : (outside A W).length = (outside A before).length + 1 := by
      rw [hW, outside_append, outside_append, outside_eq_nil hi]
      have hs : outside A [(j,true)] = [(j,true)] := by simp [outside, hj]
      simp [hs, Nat.add_comm]
    refine ⟨before, ⟨[], [(j,true)] ++ inside, ?_⟩, mul_right_cancel hval, ?_⟩
    · simpa only [List.nil_append, List.append_assoc] using hW.symm
    · omega

/-- A cancellation through the closing seam leaves a null suffix when the
    appended inverse generator is an endpoint of the pair. -/
lemma null_suffix_of_pair {x : Fin n → G} {A : Finset (Fin n)}
    {W before middle after : List (Fin n × Bool)} {j u : Fin n} {b : Bool}
    (hj : j ∉ A) (hw : value x W = x j)
    (hc : (outside A W).length ≠ 1)
    (he : W ++ [(j,false)] = before ++ [(u,!b)] ++ middle ++ [(u,b)] ++ after)
    (hi : Coeff A (after ++ before)) (hv : value x (after ++ before) = 1) :
    ∃ U, U <:+: W ∧ value x U = 1 ∧ 0 < (outside A U).length := by
  rcases last_letter_split he with ⟨after', hW, ha⟩ | ⟨rfl, hat, hW⟩
  · have hmem : (j,false) ∈ after ++ before := by simp [ha]
    exact False.elim (hj (hi _ hmem))
  · have huj : u = j := congrArg Prod.fst hat
    subst u
    have hb : b = false := congrArg Prod.snd hat
    subst b
    simp only [Bool.not_false] at hW
    have hi' : Coeff A before := by simpa using hi
    have hv' : value x before = 1 := by simpa using hv
    have hval : x j * value x middle = x j * 1 := by
      simpa only [hW, value_append, value_singleton, ite_true, hv', one_mul, mul_one] using hw
    have hcount : (outside A W).length = 1 + (outside A middle).length := by
      rw [hW, outside_append, outside_append, outside_eq_nil hi']
      have hs : outside A [(j,true)] = [(j,true)] := by simp [outside, hj]
      simp [hs, Nat.add_comm]
    refine ⟨middle, ⟨before ++ [(j,true)], [], ?_⟩, mul_left_cancel hval, ?_⟩
    · simpa only [Bool.not_false, List.append_nil] using hW.symm
    · omega

end Submission.Obl.RankLinearSegment
