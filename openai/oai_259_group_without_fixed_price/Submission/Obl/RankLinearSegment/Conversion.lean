import Submission.Obl.RankLinearSegment.Append
import Submission.Obl.RankLinearSegment.Core

namespace Submission.Obl.RankLinearSegment

variable {n : ℕ} {G : Type*} [Group G]

/-- Appending the inverse represented generator either gives a cyclically
reduced null word, or exposes a positive-exterior null infix of the original. -/
lemma generator_seam {x : Fin n → G} {A : Finset (Fin n)}
    {W : List (Fin n × Bool)} {j : Fin n}
    (hj : j ∉ A) (hw : value x W = x j) (hr : Reduced x A W)
    (hc : (outside A W).length ≠ 1) :
    Cyclic x A (W ++ [(j,false)]) ∨
      ∃ U, U <:+: W ∧ Reduced x A U ∧ value x U = 1 ∧ 0 < (outside A U).length := by
  classical
  by_cases hcyc : Cyclic x A (W ++ [(j,false)])
  · exact Or.inl hcyc
  · right
    simp only [Cyclic, Reduced, ne_eq] at hcyc
    push Not at hcyc
    obtain ⟨pre, post, hW, before, inside, after, u, b, he, hu, hi, hv⟩ := hcyc
    rcases pair_across_rotation he with ⟨L, R, hpair⟩ | ⟨L, M, R, hpair, hgap⟩
    · obtain ⟨U, hU, hvU, hcU⟩ :=
        null_prefix_of_pair hj hw hr hc (hW.trans hpair) hu hi hv
      exact ⟨U, hU, reduced_of_infix hU hr, hvU, hcU⟩
    · obtain ⟨U, hU, hvU, hcU⟩ :=
        null_suffix_of_pair hj hw hc (hW.trans hpair)
          (by rw [← hgap]; exact hi) (by rw [← hgap]; exact hv)
      exact ⟨U, hU, reduced_of_infix hU hr, hvU, hcU⟩

theorem cyclic_to_linear {x : Fin n → G} {A : Finset (Fin n)}
    (hyp : CyclicProperty x A) (j : Fin n) (hj : j ∉ A)
    (W : List (Fin n × Bool)) (hw : value x W = x j)
    (hr : Reduced x A W) (hc : (outside A W).length ≠ 1) : Segment x A W := by
  rcases generator_seam hj hw hr hc with hcyc | ⟨U, hU, hrU, hvU, hcU⟩
  · apply hyp W [(j,false)]
    · simp only [value_append, value_singleton, Bool.false_eq_true, ite_false, hw,
        mul_inv_cancel]
    · exact hcyc
    · have hs : outside A [(j,false)] = [(j,false)] := by simp [outside, hj]
      rw [outside_append, hs]
      simp only [List.length_append, List.length_singleton]
      omega
    · simp [outside, hj]
  · obtain ⟨C, hCU, hvC, hcC, hcycC⟩ := null_cyclic_core x A U hrU hvU hcU
    apply segment_of_infix (hCU.trans hU)
    apply hyp C []
    · simpa using hvC
    · simpa using hcycC
    · simpa using hcC
    · simp [outside]

end Submission.Obl.RankLinearSegment
